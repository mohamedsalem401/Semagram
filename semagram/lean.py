"""A thin, deterministic wrapper around Lean 4: the loop's only judge of what is true.

The loop's agents may guess, imagine and brute-force; nothing they write counts until this module
says Lean accepted it. Three questions are asked of Lean, and each answer is plain data (JSON):

- `check(code)`: does this Lean text compile, and what did Lean say about it?
- `axioms(name)`: which axioms does a declaration rest on? A proof that leans on `sorryAx`, or on
  an axiom someone added, is not a proof.
- `verify(name)`: is the declaration there, free of `sorry`, and built only on Lean's three
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`)?

The cycle's gate (`gate.py`) asks two more: `compile_module` compiles one file to an `.olean` in a
scratch folder, and `run` runs a Lean program of ours, such as the gate's checker.

There are two Lean packages: the core library in `lean/` (`import Semagram`) and the Mathlib side
package in `lean-mathlib/` (`import SemagramMathlib`). `check`, `axioms`, `verify`, `fidelity` and
`build` take a `project`; a declaration's own project is found from its name (`project_for`), so a
proof in `SemagramMathlib.` is checked in `lean-mathlib/` without being told.

Determinism: Lean is deterministic given the same toolchain, the same library and the same text,
when work is bounded by heartbeats (`maxHeartbeats`), not wall time. So every answer is cached under
a hash of those three things, and a repeat question costs nothing. Wall time is still capped with a
timeout so a runaway tactic cannot hang the loop, but a timeout is reported as `timeout`, never as
a failed proof.
"""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
LEAN_PROJECT = REPO / "lean"
MATHLIB_PROJECT = REPO / "lean-mathlib"
MATHLIB_LIBRARY = "SemagramMathlib"
CACHE_DIR = REPO / ".semagram" / "cache" / "lean"

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

# Constructs that make Lean trust something it did not check. A shelved result may use none of them.
# `native_decide` trusts the compiler (it adds `Lean.ofReduceBool`, which `axioms` also catches).
TRUST_ESCAPES = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe|axiom)\b")

# Lean 4.36 quotes it with backticks; older versions used single quotes.
_SORRY_RE = re.compile(r"declaration uses [`']sorry[`']")
IMPORT_RE = re.compile(r"import\s+\S+")

DEFAULT_HEARTBEATS = 400_000  # 2x Lean's default; deterministic, unlike a clock
DEFAULT_TIMEOUT_S = 300


class LeanNotFoundError(RuntimeError):
    pass


@dataclass
class Message:
    severity: str  # "error" | "warning" | "information"
    line: int
    column: int
    text: str


@dataclass
class CheckResult:
    ok: bool  # compiled with no errors
    status: str  # "ok" | "error" | "timeout"
    messages: list[Message] = field(default_factory=list)
    sorries: int = 0  # `declaration uses 'sorry'` warnings
    escapes: list[str] = field(default_factory=list)  # trust escapes found in the source text
    seconds: float = 0.0
    key: str = ""  # cache key: toolchain + library + text
    cached: bool = False

    @property
    def errors(self) -> list[Message]:
        return [m for m in self.messages if m.severity == "error"]

    @property
    def answered(self) -> bool:
        """Lean judged the text: it did not time out, and nothing came back without a position.

        A message at line 0 is Lean's stderr or a line that is not JSON: Lean could not start or
        could not open the file (a wrong path, a missing toolchain). Such a result says nothing about
        the text, so it is not cached; the next ask runs Lean again.
        """
        return self.status != "timeout" and not any(m.line == 0 for m in self.errors)

    def to_json(self) -> dict:
        d = asdict(self)
        d["errors"] = len(self.errors)
        return d

    @classmethod
    def from_json(cls, d: dict, key: str = "") -> CheckResult:
        """A result saved with `to_json`, as it was answered."""
        return cls(
            ok=d["ok"],
            status=d["status"],
            messages=[Message(**m) for m in d.get("messages", [])],
            sorries=d.get("sorries", 0),
            escapes=d.get("escapes", []),
            seconds=d.get("seconds", 0.0),
            key=key or d.get("key", ""),
            cached=True,
        )


@dataclass
class RunResult:
    """What a Lean program of ours printed (`run`)."""

    status: str  # "ok" | "error" | "timeout"
    stdout: str = ""
    stderr: str = ""
    seconds: float = 0.0


@dataclass
class AxiomsResult:
    name: str
    found: bool
    axioms: list[str]
    nonstandard: list[str]  # anything outside STANDARD_AXIOMS, `sorryAx` included
    check: CheckResult

    @property
    def verified(self) -> bool:
        return self.found and not self.nonstandard and self.check.ok

    def to_json(self) -> dict:
        return {
            "name": self.name,
            "found": self.found,
            "verified": self.verified,
            "axioms": self.axioms,
            "nonstandard": self.nonstandard,
            "check": self.check.to_json(),
        }


def find_tool(name: str) -> str:
    """`lake` or `lean`: on PATH, else in elan's default folder (elan may not have touched PATH)."""
    found = shutil.which(name)
    if found:
        return found
    exe = name + (".exe" if os.name == "nt" else "")
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    candidate = elan_home / "bin" / exe
    if candidate.exists():
        return str(candidate)
    raise LeanNotFoundError(
        f"`{name}` was not found on PATH or in {elan_home / 'bin'}. "
        "Install Lean with elan: https://lean-lang.org/install/"
    )


def _project(project: Path | None) -> Path:
    """The project asked for, or the core library's (read late, so tests can move it)."""
    return LEAN_PROJECT if project is None else project


def library(project: Path | None = None) -> str:
    """The root module a project's library is imported by: `Semagram` or `SemagramMathlib`."""
    return MATHLIB_LIBRARY if _project(project).name == MATHLIB_PROJECT.name else "Semagram"


def project_for(name: str) -> Path:
    """The project a declaration lives in, from its name: `SemagramMathlib.` is in `lean-mathlib/`."""
    return MATHLIB_PROJECT if name.split(".")[0] == MATHLIB_LIBRARY else LEAN_PROJECT


def toolchain(project: Path | None = None) -> str:
    return (_project(project) / "lean-toolchain").read_text(encoding="utf-8").strip()


def _library_digest(project: Path | None = None) -> str:
    """A hash of every .lean file in the library, so a cached answer goes stale when the library changes.

    The root file (`Semagram.lean`) counts too: it holds the imports, so adding a file changes what
    `import Semagram` brings in even when no file under `Semagram/` changed. So does the lake
    manifest when it pins packages (Mathlib's commit), so an answer goes stale when Mathlib moves.
    """
    project = _project(project)
    lib = library(project)
    h = hashlib.sha256()
    root = [project / f"{lib}.lean"] if (project / f"{lib}.lean").exists() else []
    for p in root + sorted((project / lib).rglob("*.lean")) + _pinned_packages(project):
        h.update(p.relative_to(project).as_posix().encode())
        h.update(b"\0")
        h.update(p.read_bytes().replace(b"\r\n", b"\n"))
        h.update(b"\0")
    return h.hexdigest()


def _pinned_packages(project: Path) -> list[Path]:
    """The lake manifest, when it pins any package. The core library's pins none, so its hash is
    unchanged by this."""
    manifest = project / "lake-manifest.json"
    try:
        pins = json.loads(manifest.read_text(encoding="utf-8")).get("packages")
    except (OSError, json.JSONDecodeError):
        return []
    return [manifest] if pins else []


def answer_key(*parts: str, project: Path | None = None) -> str:
    """A cache key for an answer that depends on the toolchain, the library and `parts`."""
    h = hashlib.sha256()
    for part in (toolchain(project), _library_digest(project), *parts):
        h.update(part.encode())
        h.update(b"\0")
    return h.hexdigest()[:24]


def cache_key(code: str, heartbeats: int, project: Path | None = None) -> str:
    return answer_key(str(heartbeats), code.replace("\r\n", "\n"), project=project)


def build_is_current(project: Path | None = None) -> bool:
    """The library's built `.olean` files match its sources.

    Lean answers from the built `.olean` files, not from the sources, while the cache key hashes
    the sources. So an answer from a stale build (after a pull, before `lean build`) must not be
    cached under the new sources' key, or it would be replayed after the build catches up.

    The quick test is by time: every source has an `.olean` at least as new as itself. But a
    rebase, a checkout or a restored CI cache gives unchanged files new times, and Lake, which
    compares contents, then rightly builds nothing. So when the times disagree, Lake is asked
    (`lake build --no-build` fails on anything out of date), and when it says the build is current,
    the outputs are stamped with the time, so that the next ask is quick again.
    """
    project = _project(project)
    older = _oleans_older_than_sources(project)
    if not older:
        return True
    if not _lake_says_current(project):
        return False
    now = time.time()
    for olean in older:
        os.utime(olean, (now, now))
    return True


def _oleans_older_than_sources(project: Path) -> list[Path]:
    lib = library(project)
    build = project / ".lake" / "build" / "lib" / "lean"
    older = []
    for source in [project / f"{lib}.lean", *(project / lib).rglob("*.lean")]:
        if not source.exists():
            continue
        olean = build / source.relative_to(project).with_suffix(".olean")
        if not olean.exists() or olean.stat().st_mtime < source.stat().st_mtime:
            older.append(olean)
    return older


def _lake_says_current(project: Path) -> bool:
    """Lake's own verdict, by content: `lake build --no-build` exits 0 only if nothing needs building."""
    try:
        proc = subprocess.run(
            [find_tool("lake"), "build", "--no-build"], cwd=project, capture_output=True, timeout=300
        )
    except (LeanNotFoundError, OSError, subprocess.TimeoutExpired):
        return False
    return proc.returncode == 0


def cache_get(key: str) -> dict | None:
    p = CACHE_DIR / f"{key}.json"
    if p.exists():
        try:
            return json.loads(p.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            return None
    return None


def cache_put(key: str, data: dict) -> None:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    # A unique temporary name, so swarm jobs checking the same text at once cannot collide.
    fd, tmp = tempfile.mkstemp(suffix=".tmp", dir=CACHE_DIR)
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(json.dumps(data, indent=1))
    os.replace(tmp, CACHE_DIR / f"{key}.json")


def parse_messages(stdout: str) -> list[Message]:
    """Lean's `--json` output: one JSON object per line. Lines that are not JSON are kept as errors,
    so nothing Lean says is lost."""
    out: list[Message] = []
    for raw in stdout.splitlines():
        raw = raw.strip()
        if not raw:
            continue
        try:
            d = json.loads(raw)
        except json.JSONDecodeError:
            out.append(Message("error", 0, 0, raw))
            continue
        pos = d.get("pos") or {}
        out.append(
            Message(
                severity=str(d.get("severity", "information")),
                line=int(pos.get("line", 0)),
                column=int(pos.get("column", 0)),
                text=str(d.get("data", "")).strip(),
            )
        )
    return out


def find_escapes(code: str) -> list[str]:
    """Trust escapes in the text, ignoring comments. Crude on purpose: `axioms` is the real check."""
    no_block = re.sub(r"/-.*?-/", " ", code, flags=re.S)
    no_line = re.sub(r"--[^\n]*", " ", no_block)
    return sorted(set(TRUST_ESCAPES.findall(no_line)))


def _with_heartbeats(code: str, heartbeats: int) -> tuple[str, tuple[int, int]]:
    """Put `set_option maxHeartbeats` after the header (imports must come first in a Lean file).

    Returns the new text and (line after which lines moved, by how many) to map positions back.
    """
    code = code.replace("\r\n", "\n")
    at = _header_end(code)
    line = code.count("\n", 0, at) + 1  # 1-based line of the first command after the header
    option = f"set_option maxHeartbeats {heartbeats}"
    start = code.rfind("\n", 0, at) + 1
    if not code[start:at].strip():
        # The option takes that line; everything from it on moves down by one.
        return code[:start] + option + "\n" + code[start:], (line, 1)
    # The header ends mid-line (`/- c -/ theorem ...`): the option gets a line of its own, and the
    # rest of the line goes below it.
    return code[:at] + "\n" + option + "\n" + code[at:], (line + 1, 2)


def _header_end(code: str) -> int:
    """Where the header ends: past the imports and any comments before or between them.

    Doc comments (`/--`, `/-!`) belong to what follows them, so the header ends before one.
    """
    i, n = 0, len(code)
    while i < n:
        if code[i].isspace():
            i += 1
        elif code.startswith("--", i):
            newline = code.find("\n", i)
            i = n if newline < 0 else newline + 1
        elif code.startswith("/-", i) and not code.startswith(("/--", "/-!"), i):
            depth, i = 1, i + 2
            while i < n and depth:  # block comments nest
                if code.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif code.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif (m := IMPORT_RE.match(code, i)) is not None:
            i = m.end()
        else:
            break
    return i


def check(
    code: str,
    *,
    heartbeats: int = DEFAULT_HEARTBEATS,
    timeout_s: float = DEFAULT_TIMEOUT_S,
    use_cache: bool = True,
    project: Path | None = None,
) -> CheckResult:
    """Compile `code` as one Lean file inside a project, so `import Semagram` (or, in `lean-mathlib/`,
    `import SemagramMathlib`) works.

    Run `build()` first when the code imports the library: a stale build makes imports fail.
    """
    project = _project(project)
    key = cache_key(code, heartbeats, project)
    if use_cache and (hit := cache_get(key)) is not None:
        return CheckResult.from_json(hit, key)

    lake = find_tool("lake")
    body, shift = _with_heartbeats(code, heartbeats)
    scratch = project / ".scratch"
    scratch.mkdir(exist_ok=True)
    fd, name = tempfile.mkstemp(suffix=".lean", prefix="check_", dir=scratch)
    started = time.monotonic()
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(body)
        try:
            proc = subprocess.run(
                [lake, "env", "lean", "--json", name],
                cwd=project,
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=timeout_s,
            )
        except subprocess.TimeoutExpired:
            return _timed_out(code, started, key)
    finally:
        with contextlib.suppress(OSError):
            os.unlink(name)

    result = _compiled(proc, code, started, key, shift)
    if result.answered and build_is_current(project):
        data = result.to_json()
        for derived in ("errors", "key", "cached"):
            data.pop(derived, None)
        cache_put(key, data)
    return result


def _timed_out(code: str, started: float, key: str = "") -> CheckResult:
    return CheckResult(
        ok=False, status="timeout", seconds=time.monotonic() - started, key=key, escapes=find_escapes(code)
    )


def _compiled(
    proc: subprocess.CompletedProcess,
    code: str,
    started: float,
    key: str = "",
    shift: tuple[int, int] = (0, 0),
) -> CheckResult:
    """What Lean said about `code`, read from its `--json` output."""
    messages = parse_messages(proc.stdout)
    # Lean counts positions in the file it saw; give them back in the caller's numbering.
    for m in messages:
        if m.line > shift[0]:
            m.line -= shift[1]
    if proc.stderr.strip():
        messages.append(Message("error", 0, 0, proc.stderr.strip()))
    has_error = any(m.severity == "error" for m in messages) or proc.returncode != 0
    return CheckResult(
        ok=not has_error,
        status="error" if has_error else "ok",
        messages=messages,
        sorries=sum(1 for m in messages if _SORRY_RE.search(m.text)),
        escapes=find_escapes(code),
        seconds=round(time.monotonic() - started, 3),
        key=key,
    )


def compile_module(
    code: str,
    root: Path,
    module: str,
    *,
    heartbeats: int = DEFAULT_HEARTBEATS,
    timeout_s: float = DEFAULT_TIMEOUT_S,
) -> CheckResult:
    """Compile `code` as the module `module` under the folder `root`, its `.olean` beside its source.

    It may import the library and any module compiled under `root` before it. The answer is not
    cached, because what a caller needs is the `.olean`. Lean writes none when the file has an error.
    """
    lake = find_tool("lake")
    source = root.joinpath(*module.split(".")).with_suffix(".lean")
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_text(code, encoding="utf-8", newline="\n")
    olean = source.with_suffix(".olean")
    with contextlib.suppress(FileNotFoundError):
        olean.unlink()  # an old one would pass for this file's
    started = time.monotonic()
    try:
        proc = subprocess.run(
            [lake, "env", "lean", "--json", "-D", f"maxHeartbeats={heartbeats}"]
            + ["-R", str(root), "-o", str(olean), str(source)],
            cwd=LEAN_PROJECT,
            env={**os.environ, "LEAN_PATH": str(root)},  # `lake env` adds the library after it
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return _timed_out(code, started)
    return _compiled(proc, code, started)


def run(source: Path, stdin: str, *, timeout_s: float = DEFAULT_TIMEOUT_S) -> RunResult:
    """Run `main` in a Lean file of our own (`lean --run`) inside the project, `stdin` as its input."""
    lake = find_tool("lake")
    started = time.monotonic()
    try:
        proc = subprocess.run(
            [lake, "env", "lean", "--run", str(source)],
            cwd=LEAN_PROJECT,
            input=stdin,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return RunResult("timeout", seconds=round(time.monotonic() - started, 3))
    status = "ok" if proc.returncode == 0 else "error"
    return RunResult(status, proc.stdout, proc.stderr, round(time.monotonic() - started, 3))


# Names may contain apostrophes (`sum_odd_eq_sq'`), so the closing quote is found by what follows it.
_AXIOMS_RE = re.compile(r"'(?P<name>.+?)' depends on axioms: \[(?P<list>[^\]]*)\]", re.S)
_NO_AXIOMS_RE = re.compile(r"'(?P<name>.+?)' does not depend on any axioms")


def parse_axioms(text: str) -> list[str] | None:
    """The axiom list from `#print axioms` output, or None if the output is not that."""
    m = _AXIOMS_RE.search(text)
    if m:
        return [a.strip() for a in m.group("list").replace("\n", " ").split(",") if a.strip()]
    if _NO_AXIOMS_RE.search(text):
        return []
    return None


def axioms(
    name: str,
    *,
    imports: tuple[str, ...] | None = None,
    use_cache: bool = True,
    project: Path | None = None,
) -> AxiomsResult:
    """Which axioms `name` rests on, according to Lean itself, asked in the name's own project."""
    project = project_for(name) if project is None else project
    imports = (library(project),) if imports is None else imports
    code = "".join(f"import {i}\n" for i in imports) + f"#print axioms {name}\n"
    res = check(code, use_cache=use_cache, project=project)
    found_axioms: list[str] | None = None
    for m in res.messages:
        parsed = parse_axioms(m.text)
        if parsed is not None:
            found_axioms = parsed
            break
    if found_axioms is None:
        return AxiomsResult(name, found=False, axioms=[], nonstandard=[], check=res)
    nonstandard = sorted(a for a in found_axioms if a not in STANDARD_AXIOMS)
    return AxiomsResult(name, found=True, axioms=found_axioms, nonstandard=nonstandard, check=res)


def verify(name: str, **kw) -> AxiomsResult:
    """True proof or not: the declaration exists and rests only on the standard axioms."""
    return axioms(name, **kw)


@dataclass
class FidelityItem:
    kind: str  # "statement": a name proves the statement; "check": an expression evaluates to true
    name: str  # the Lean name, or the check's id
    ok: bool
    detail: str = ""  # what Lean said, when not ok


def fidelity(
    statement: str,
    names: list[str],
    checks: list[tuple[str, str]],
    *,
    imports: tuple[str, ...] | None = None,
    use_cache: bool = True,
    project: Path | None = None,
) -> list[FidelityItem]:
    """Is each proof about the claim? One Lean run answers two questions:

    - does every name in `names` prove exactly `statement` (up to unfolding definitions)?
    - does every `(id, expression)` in `checks` evaluate to `true`?

    The texts are pasted into the file as single terms; `sgm.validate` refuses anything that could
    escape that (a new command, unbalanced brackets, a trust escape).

    It runs in the project of the first name (`project_for`) unless told otherwise.
    """
    if project is None:
        project = project_for(names[0]) if names else LEAN_PROJECT
    imports = (library(project),) if imports is None else imports
    lines = [f"import {i}" for i in imports]
    planned: list[tuple[str, str, int]] = []
    for name in names:
        lines.append(f"example : {statement} := @{name}")
        planned.append(("statement", name, len(lines)))
    for check_id, expr in checks:
        lines.append(f"#eval (({expr}) : Bool)")
        planned.append(("check", check_id, len(lines)))
    res = check("\n".join(lines) + "\n", use_cache=use_cache, project=project)

    # An error outside the planned lines (a failed import, a timeout) fails every item.
    planned_lines = {line for _, _, line in planned}
    general = [m.text for m in res.errors if m.line not in planned_lines]
    if res.status == "timeout":
        general.append("Lean timed out")
    items: list[FidelityItem] = []
    for kind, name, line in planned:
        errors = [m.text for m in res.errors if m.line == line] + general
        if errors:
            items.append(FidelityItem(kind, name, False, errors[0]))
        elif kind == "check":
            said = [m.text for m in res.messages if m.line == line and m.severity == "information"]
            ok = said == ["true"]
            detail = "" if ok else f"evaluates to {', '.join(said) or 'nothing'}"
            items.append(FidelityItem(kind, name, ok, detail))
        else:
            items.append(FidelityItem(kind, name, True))
    return items


def build(timeout_s: float = 1800, project: Path | None = None) -> CheckResult:
    """`lake build` a project's library. Needed before `check` can import it.

    `lean-mathlib/` needs Mathlib's build cache first (`lake exe cache get` there), or Mathlib is
    compiled from source, which takes hours.
    """
    lake = find_tool("lake")
    started = time.monotonic()
    try:
        proc = subprocess.run(
            [lake, "build"],
            cwd=_project(project),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return CheckResult(ok=False, status="timeout", seconds=time.monotonic() - started)
    text = (proc.stdout + "\n" + proc.stderr).strip()
    msgs = [Message("error" if proc.returncode else "information", 0, 0, text)] if text else []
    return CheckResult(
        ok=proc.returncode == 0,
        status="ok" if proc.returncode == 0 else "error",
        messages=msgs,
        seconds=round(time.monotonic() - started, 3),
    )
