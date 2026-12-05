"""The hole replay: how much of the library's Lean was in reach of automation alone.

A finished proof is cut into holes. A hole is one step whose goal is stated where it stands: a
`have name : T := by <block>` (the type is written, so the goal does not depend on the proof), or a
bullet `· <block>`. One hole at a time, its block is replaced by one tactic of a fixed list, and
Lean is asked whether the file still compiles; the rest of the file is left as it was. The tactics
are tried in a fixed order and the first that closes the hole is recorded.

It measures the first rung of the "holes in the sketch" funnel (research/hole-replay-plan.md): what
the free rung would close before any model is asked. The plan's bars were committed before the run.

- `find_holes(code)` cuts a file into holes; `with_tactic` puts a tactic in one;
- `truncated` drops the declarations after a hole's own, which cannot change whether it closes
  (Lean reads a file top to bottom), so each check costs less;
- `replay` runs every hole of the library through the list and writes `research/hole-replay.json`;
  `report` writes `research/hole-replay.md` from it.

A truncated file is checked once with its original block, as a control: if that fails, the cut was
wrong and the hole is tried in the whole file instead.
"""

from __future__ import annotations

import hashlib
import json
import re
import statistics
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass, field
from pathlib import Path

from . import lean, paths

# The free rung, in the order tried (frozen by research/hole-replay-plan.md).
CORE_TACTICS = ("decide", "omega", "simp", "simp_all", "grind", "exact?")
MATHLIB_TACTICS = CORE_TACTICS + ("norm_num", "positivity", "nlinarith", "aesop")
# What the Mathlib side needs imported for its extra tactics; added to the file's own imports.
MATHLIB_TACTIC_IMPORTS = (
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.Linarith",
    "Aesop",
)

HAVE_RE = re.compile(r"have\b")
BULLET = "·"
# A line at column 0 that starts with one of these begins a new command: the hole's declaration is over.
COMMAND_STARTS = (
    "theorem ", "lemma ", "def ", "abbrev ", "instance", "example", "structure ", "inductive ",
    "/--", "/-!", "@[", "private ", "protected ", "noncomputable ", "namespace ", "section",
    "end", "open ", "set_option ", "#", "variable", "attribute ", "macro", "syntax ", "notation",
)  # fmt: skip


@dataclass
class Hole:
    file: str  # path from the repository root, with `/`
    line: int  # 1-based line of the `have` or the bullet
    kind: str  # "have" | "bullet"
    start: int  # where the block starts (just after `by` or after `· `)
    end: int  # where the block ends (end of its last line of code)
    lines: int  # lines of tactic code in the block
    block: str  # the original block, as written

    @property
    def id(self) -> str:
        return f"{self.file}:{self.line}"

    @property
    def trivial(self) -> bool:
        """The block is already one tactic of the list, bare: it would close by construction."""
        return self.block.strip() in MATHLIB_TACTICS


@dataclass
class Outcome:
    hole: str
    file: str
    line: int
    kind: str
    lines: int
    trivial: bool
    closed_by: str = ""  # the first tactic that closed it; "" if none did
    tries: dict[str, str] = field(default_factory=dict)  # tactic -> "closed" | "error" | "timeout"
    truncated: bool = True  # checked in the file cut after its declaration (the control passed)
    control: str = "ok"  # the original block in the same file: "ok", or why it failed
    cap: float = 0.0  # each try's wall-time cap: twice the control's own time, plus 10 seconds
    seconds: float = 0.0


def _indent(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


def _is_code(line: str) -> bool:
    s = line.strip()
    return bool(s) and not s.startswith("--")


def _line_starts(code: str) -> list[int]:
    starts = [0]
    for i, ch in enumerate(code):
        if ch == "\n":
            starts.append(i + 1)
    return starts


def _block_end(lines: list[str], starts: list[int], first: int, col: int) -> tuple[int, int]:
    """The block that opens on line `first` (0-based) at column `col`: (its last line, its end offset).

    It runs until the next line of code indented no deeper than `col`; blank and comment lines
    between do not end it, and are not counted as its last line.
    """
    last = first
    for j in range(first + 1, len(lines)):
        if not _is_code(lines[j]):
            continue
        if _indent(lines[j]) <= col:
            break
        last = j
    return last, starts[last] + len(lines[last])


def find_holes(code: str, file: str = "") -> list[Hole]:
    """Every `have name : T := by` block and every bullet in `code`, in order of line."""
    code = code.replace("\r\n", "\n")
    lines = code.split("\n")
    starts = _line_starts(code)
    holes: list[Hole] = []
    for i, line in enumerate(lines):
        stripped = line.lstrip(" ")
        col = _indent(line)
        if stripped.startswith(BULLET + " "):
            start = starts[i] + col + len(BULLET) + 1
            last, end = _block_end(lines, starts, i, col)
            holes.append(_hole(code, file, i, "bullet", start, end, lines[i : last + 1], start - starts[i]))
        elif HAVE_RE.match(stripped):
            found = _have_block(code, lines, starts, i, col)
            if found is not None:
                start, end, by_line, last = found
                block_lines = lines[by_line : last + 1]
                holes.append(_hole(code, file, i, "have", start, end, block_lines, start - starts[by_line]))
    return holes


def _have_block(code: str, lines: list[str], starts: list[int], i: int, col: int):
    """For a `have` on line i: (block start, block end, line of `by`, last line), or None.

    None when the `have` states no type (`have h := ...`: its goal comes from its proof) or is
    proved by a term rather than a tactic block.
    """
    last, header_end = _block_end(lines, starts, i, col)
    text = code[starts[i] : header_end]
    # The first `:=` outside brackets ends the header. Before it there must be a `:` outside
    # brackets (a colon in a binder, `(x : Nat)`, does not state the goal); after it, `by`.
    depth, typed, at = 0, False, -1
    for k, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == ":" and depth == 0:
            if text.startswith(":=", k):
                at = k
                break
            typed = True
    by = re.compile(r":=\s*by\b").match(text, at) if at >= 0 else None
    if not typed or by is None:
        return None
    start = starts[i] + by.end()
    by_line = code.count("\n", 0, start)
    return start, header_end, by_line, last


def _hole(
    code: str, file: str, i: int, kind: str, start: int, end: int, block_lines: list[str], skip: int
) -> Hole:
    first = block_lines[0][skip:]
    counted = [first] + block_lines[1:]
    return Hole(
        file=file,
        line=i + 1,
        kind=kind,
        start=start,
        end=end,
        lines=sum(1 for ln in counted if _is_code(ln)),
        block=code[start:end],
    )


def with_tactic(code: str, hole: Hole, tactic: str) -> str:
    """`code` with the hole's block replaced by `tactic`, on the line where the block began."""
    code = code.replace("\r\n", "\n")
    gap = " " if hole.kind == "have" else ""  # `:= by` needs a space before the tactic; `· ` has one
    return code[: hole.start] + gap + tactic + code[hole.end :]


def truncated(code: str, hole: Hole) -> str:
    """`code` cut before the first command after the hole's block, so later declarations are not checked."""
    code = code.replace("\r\n", "\n")
    starts = _line_starts(code)
    after = code.count("\n", 0, hole.end) + 1
    lines = code.split("\n")
    for j in range(after, len(lines)):
        if lines[j].startswith(COMMAND_STARTS):
            return code[: starts[j]]
    return code


def plain_header(code: str, *, mathlib: bool) -> str:
    """A file checked on its own: no `module` line, `public import` read as `import`, and for the
    Mathlib side the imports its extra tactics need."""
    code = code.replace("\r\n", "\n")
    code = re.sub(r"^module[ \t]*\n", "", code, count=1, flags=re.M)
    code = re.sub(r"^public import ", "import ", code, flags=re.M)
    if mathlib:
        extra = "".join(f"import {m}\n" for m in MATHLIB_TACTIC_IMPORTS)
        first = re.search(r"^import ", code, flags=re.M)
        at = first.start() if first else 0
        code = code[:at] + extra + code[at:]
    return code


def library_files() -> list[tuple[Path, bool]]:
    """The library's Lean files, each with whether it is on the Mathlib side."""
    core = sorted((lean.LEAN_PROJECT / "Semagram").glob("*.lean"))
    side = sorted((lean.MATHLIB_PROJECT / "SemagramMathlib").glob("*.lean"))
    return [(p, False) for p in core] + [(p, True) for p in side]


def _status(r: lean.CheckResult) -> str:
    if r.status == "timeout":
        return "timeout"
    return "closed" if r.ok and r.sorries == 0 else "error"


def _try_hole(code: str, hole: Hole, mathlib: bool, control_timeout_s: float, cap_s: float | None) -> Outcome:
    """One hole through the list. The control's own time sets each try's cap, so the cap is measured
    under the same load as the tries (research/hole-replay-plan.md, "One change")."""
    project = lean.MATHLIB_PROJECT if mathlib else lean.LEAN_PROJECT
    tactics = MATHLIB_TACTICS if mathlib else CORE_TACTICS
    started = time.monotonic()
    out = Outcome(hole.id, hole.file, hole.line, hole.kind, hole.lines, hole.trivial)
    text = truncated(code, hole)
    control = lean.check(text, project=project, timeout_s=control_timeout_s)
    if _status(control) != "closed":
        out.truncated = False
        text = code
        control = lean.check(text, project=project, timeout_s=control_timeout_s)
    out.control = "ok" if _status(control) == "closed" else _status(control)
    out.cap = round(cap_s if cap_s is not None else 2 * max(control.seconds, 1.0) + 10, 1)
    if out.control == "ok":
        for tactic in tactics:
            status = _status(lean.check(with_tactic(text, hole, tactic), project=project, timeout_s=out.cap))
            out.tries[tactic] = status
            if status == "closed":
                out.closed_by = tactic
                break
    out.seconds = round(time.monotonic() - started, 1)
    return out


def _log(text: str) -> None:
    print(text, flush=True)  # a long run's log is read while it runs


def progress_path() -> Path:
    """Each finished hole, one JSON line: a run that stops is resumed from here, not started again."""
    return paths.state() / "runs" / "hole-replay.jsonl"


def _hole_key(code: str, hole: Hole) -> str:
    """A finished hole is reused only while its file's text and the list are what they were."""
    text = "\n".join([code, hole.id, *MATHLIB_TACTICS])
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def _finished() -> dict[str, dict]:
    p = progress_path()
    if not p.exists():
        return {}
    done = {}
    for line in p.read_text(encoding="utf-8").splitlines():
        if line.strip():
            d = json.loads(line)
            done[d.pop("key")] = d
    return done


def _try_hole_retrying(*job) -> Outcome:
    """`_try_hole`, retried when the machine is out of memory (Windows cannot start Lean, or Python
    cannot read a cached answer): that is other work on the machine, not the hole, and it passes
    once memory is freed."""
    for attempt in range(6):
        try:
            return _try_hole(*job)
        except (OSError, MemoryError):
            if attempt == 5:
                raise
            time.sleep(60)
    raise AssertionError("unreachable")


def replay(*, workers: int = 4, timeout_s: float | None = None, log=_log) -> dict:
    """Every hole of the library through the list; writes research/hole-replay.json and returns it.

    Each try's wall time is capped at twice its hole's control time plus 10 seconds (`timeout_s`
    overrides it); the control gets ten times the whole file's time plus a minute. Work inside Lean
    is bounded by `lean.DEFAULT_HEARTBEATS`.
    """
    jobs = []
    files = []
    trivial: list[Outcome] = []  # reported, not tried: each would close by its own tactic
    for path, mathlib in library_files():
        code = plain_header(path.read_text(encoding="utf-8"), mathlib=mathlib)
        rel = path.relative_to(lean.REPO).as_posix()
        project = lean.MATHLIB_PROJECT if mathlib else lean.LEAN_PROJECT
        base = lean.check(code, project=project, timeout_s=1800)
        holes = find_holes(code, rel)
        files.append(
            {
                "file": rel,
                "mathlib": mathlib,
                "check": _status(base),
                "seconds": base.seconds,
                "holes": len(holes),
            }
        )
        log(f"{rel}: {len(holes)} holes, whole file {_status(base)} in {base.seconds:.1f}s")
        if _status(base) != "closed":
            continue
        control_timeout = 10 * max(base.seconds, 1.0) + 60
        jobs += [
            (_hole_key(code, h), (code, h, mathlib, control_timeout, timeout_s))
            for h in holes
            if not h.trivial
        ]
        trivial += [
            Outcome(h.id, h.file, h.line, h.kind, h.lines, True, control="trivial")
            for h in holes
            if h.trivial
        ]

    finished = _finished()
    outcomes: list[Outcome] = list(trivial) + [Outcome(**finished[key]) for key, _ in jobs if key in finished]
    todo = [(key, job) for key, job in jobs if key not in finished]
    log(f"{len(jobs) - len(todo)} holes already finished in {progress_path()}, {len(todo)} to try")
    progress_path().parent.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=workers) as pool, progress_path().open("a", encoding="utf-8") as f:
        running = {pool.submit(_try_hole_retrying, *job): key for key, job in todo}
        for k, done in enumerate(as_completed(running), 1):
            out = done.result()
            outcomes.append(out)
            f.write(json.dumps({"key": running[done], **asdict(out)}, ensure_ascii=False) + "\n")
            f.flush()
            log(
                f"[{k}/{len(todo)}] {out.hole} {out.kind} {out.lines}L -> "
                + (out.closed_by or ("open" if out.control == "ok" else f"control {out.control}"))
            )
    outcomes.sort(key=lambda o: (o.file, o.line))
    data = {
        "about": "The hole replay (research/hole-replay-plan.md): each hole of the library, and the "
        "first tactic of the free rung that closed it.",
        "heartbeats": lean.DEFAULT_HEARTBEATS,
        "toolchain": lean.toolchain(),
        "core_tactics": list(CORE_TACTICS),
        "mathlib_tactics": list(MATHLIB_TACTICS),
        "files": files,
        "holes": [asdict(o) for o in outcomes],
    }
    data["summary"] = summarize(data["holes"])
    paths.write_atomic(result_path(), json.dumps(data, ensure_ascii=False, indent=1) + "\n")
    return data


def result_path() -> Path:
    return paths.root() / "research" / "hole-replay.json"


def summarize(holes: list[dict]) -> dict:
    """The counts the plan's bars read: counted holes (not trivial, a control that passed), closed."""
    counted = [h for h in holes if not h["trivial"] and h["control"] == "ok"]
    closed = [h for h in counted if h["closed_by"]]
    residue = [h for h in counted if not h["closed_by"]]
    bigger = [h for h in counted if h["lines"] >= 2]
    return {
        "holes": len(holes),
        "trivial": sum(1 for h in holes if h["trivial"]),
        "control_failed": sum(1 for h in holes if not h["trivial"] and h["control"] != "ok"),
        "counted": len(counted),
        "closed": len(closed),
        "share": round(len(closed) / len(counted), 4) if counted else 0.0,
        "bigger_counted": len(bigger),
        "bigger_closed": sum(1 for h in bigger if h["closed_by"]),
        "residue_median_lines": statistics.median(h["lines"] for h in residue) if residue else 0,
        "closed_by": dict(Counter(h["closed_by"] for h in closed).most_common()),
        "timeouts": sum(1 for h in counted for s in h["tries"].values() if s == "timeout"),
    }


def verdict(share: float) -> str:
    """The plan's bars, as written before the run."""
    if share >= 0.5:
        return "build the hole funnel, automation first"
    if share >= 0.2:
        return "build the hole funnel; the cheap-model rung carries it, so measure that next"
    return "tactic-level search is not where the cost is: put the effort into sketches"


def report(data: dict) -> str:
    """research/hole-replay.md: the counts against the plan's bars, by file and by kind."""
    s = data["summary"]
    share = s["share"]
    lines = [
        "# The hole replay: the results",
        "",
        "*Generated by `python -m semagram holes replay` from [hole-replay.json](hole-replay.json). "
        "The bars are in [hole-replay-plan.md](hole-replay-plan.md), committed before the run.*",
        "",
        f"- **Holes:** {s['holes']} in the library; {s['trivial']} trivial (already one bare tactic of "
        f"the list), {s['control_failed']} whose control failed, **{s['counted']} counted**.",
        f"- **Closed by the free rung:** {s['closed']} of {s['counted']}, **{share:.1%}**.",
        f"- **Bar:** {verdict(share)}.",
        f"- **Holes of two or more tactic lines:** {s['bigger_closed']} of {s['bigger_counted']} closed.",
        f"- **The residue:** median {s['residue_median_lines']} tactic lines in the original block "
        "(3 or fewer points towards a step-by-step search).",
        f"- **First closer:** {', '.join(f'`{t}` {n}' for t, n in s['closed_by'].items()) or 'none'}.",
        f"- **Timeouts:** {s['timeouts']} tries, counted as not closed.",
        "",
        "## By file",
        "",
        "| File | Counted | Closed | Share |",
        "|---|---|---|---|",
    ]
    by_file: dict[str, list[dict]] = {}
    for h in data["holes"]:
        if not h["trivial"] and h["control"] == "ok":
            by_file.setdefault(h["file"], []).append(h)
    for f in sorted(by_file):
        hs = by_file[f]
        closed = sum(1 for h in hs if h["closed_by"])
        lines.append(f"| `{f}` | {len(hs)} | {closed} | {closed / len(hs):.0%} |")
    lines += [
        "",
        "## By kind and size",
        "",
        "| Kind | Tactic lines | Counted | Closed |",
        "|---|---|---|---|",
    ]
    groups: dict[tuple[str, str], list[dict]] = {}
    for hs in by_file.values():
        for h in hs:
            size = (
                "1" if h["lines"] <= 1 else "2-3" if h["lines"] <= 3 else "4-9" if h["lines"] <= 9 else "10+"
            )
            groups.setdefault((h["kind"], size), []).append(h)
    order = {"1": 0, "2-3": 1, "4-9": 2, "10+": 3}
    for kind, size in sorted(groups, key=lambda k: (k[0], order[k[1]])):
        hs = groups[(kind, size)]
        lines.append(f"| {kind} | {size} | {len(hs)} | {sum(1 for h in hs if h['closed_by'])} |")
    return "\n".join(lines) + "\n"


def write_report(data: dict) -> Path:
    out = result_path().with_suffix(".md")
    paths.write_atomic(out, report(data))
    return out
