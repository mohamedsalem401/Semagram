"""How the loop judges Lean that an agent wrote, without trusting the agent (docs/loop.md).

A cycle counts as proved when a gate says so, so an agent's Lean may be wrong, or may game the gate.
No agent text ever shares a file with the lines that reach the verdict. In a scratch folder:

1. The formalizer's definitions are a module of their own, `SemagramGate.Defs`.
2. A module of ours, `SemagramGate.Pinned`, imports them and pins the statement as
   `SemagramGate.pinned`. Lean elaborates it, and runs each check, before any prover has written a
   line.
3. Each prover's file is a module of its own. It imports the definitions, never the statement.
4. A checker of ours (`lean/Gate/Check.lean`) runs in a separate `lean` process. It imports only the
   library, reads the modules above as data (their constants, nothing else), and replays them
   through the kernel. Then it reads the statement again over those constants alone. The kernel must
   find that reading equal to `SemagramGate.pinned`, and must accept
   `theorem SemagramGate.proof : SemagramGate.pinned := @<name>`. Last, it collects the axioms.

So nothing an agent writes reaches the verdict except as a constant the kernel has checked. A macro,
a notation, an instance, an attribute, or an option such as `debug.skipKernelTC` acts only while
its own module compiles. A false statement does not pass, even when the scanner misses one.

Comments are still blanked (`strip_comments`) and the scanner still runs (`scan`): compiling an
agent's module runs its elaboration-time code (`#eval`), so the scanner guards this machine.
Soundness no longer rests on it.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path

from . import lean, sgm

FRAME = "SemagramGate"
NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")

# Characters that continue a Lean identifier, ASCII only.
_ID = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_'!?")
# Plain name characters: the only ones the scanner lets join a word to a longer name. Any other
# character counts as a break, which makes the scanner refuse more, never less.
_PLAIN = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_")

# Words refused wherever they stand as a token of their own.
DENIED = (
    # change how later lines parse or elaborate
    "macro_rules", "macro", "syntax", "elab_rules", "elab", "notation", "infixl", "infixr", "infix",
    "prefix", "postfix", "binder_predicate", "unif_hint", "export", "simproc", "dsimproc",
    # run code, or bring in more than the library
    "run_cmd", "run_elab", "run_meta", "run_tac", "initialize", "builtin_initialize", "import",
    "prelude", "IO", "EIO", "BaseIO", "EStateM", "RealWorld", "System", "include_str", "include_bin",
    # trust what Lean did not check, or compile and run code to decide (`decide +native`)
    "sorry", "admit", "axiom", "native_decide", "native", "bv_decide", "implemented_by", "extern",
)  # fmt: skip
# Also refused in the formalizer's definitions, which Lean reads before the statement: each could
# add an instance or a hypothesis that changes how it reads (`deriving instance Ord for Int`).
DENIED_IN_DEFS = ("instance", "deriving", "variable", "include", "omit")
# Refused as a token's start: families of commands.
DENIED_PREFIXES = ("register_", "declare_", "builtin_")
# Refused anywhere, even inside a longer name.
DENIED_ANYWHERE = (
    "unsafe", "Unsafe", FRAME, "sorryAx", "lcProof", "ofReduceBool", "ofReduceNat", "trustCompiler",
    "«", "»",
)  # fmt: skip
ALLOWED_COMMANDS = ("#check", "#print", "#reduce")
ALLOWED_OPTIONS = ("maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize")
ALLOWED_ATTRIBUTES = frozenset(
    {
        *("simp", "reducible", "irreducible", "semireducible", "inline", "noinline", "specialize"),
        *("match_pattern", "induction_eliminator", "cases_eliminator", "elab_as_elim", "ext"),
        *("grind", "norm_cast", "refl", "symm", "trans", "inherit_doc", "deprecated"),
    }
)
ATTRIBUTE_MODIFIERS = ("local", "scoped")


@dataclass
class Pin:
    """What every proof must prove, and the checks that tie its definitions to the claim."""

    statement: str
    checks: list[tuple[str, str]]
    name: str  # the theorem every prover must declare, fully qualified
    source: str  # "the target" or the formalizer's job id
    claim: str = ""
    defs: str = ""  # the formalizer's definitions, as Lean judged them: no comments, imports blanked


@dataclass
class Gate:
    ok: bool
    detail: str
    name: str = ""  # the theorem that passed, for a proof
    code: str = ""  # the agent's file as it wrote it, to send back with Lean's answer
    judged: str = ""  # what Lean judged, as a file: no comments, `import Semagram`
    errors: list[str] = field(default_factory=list)  # every error Lean gave the file, by its own lines
    # Lean and its kernel passed every declaration of the file, whatever the verdict on the pinned
    # theorem: its lemmas are proved, so a later job may copy them (`drafts.pool`).
    compiled: bool = False


# ---------------------------------------------------------------- reading an agent's file


def strip_comments(code: str) -> str:
    """The code with every comment blanked out, lines and columns kept; strings and characters stay.

    A string or character literal is skipped whole, so `"--"` is not a comment and `'"'` opens no
    string. Raises ValueError on a comment or string that never ends, which Lean would refuse anyway.
    The gate gives Lean this text, not the original, so a place where it reads Lean differently can
    break a file but never hide part of it.
    """
    code = code.replace("\r\n", "\n")
    out: list[str] = []
    i, n = 0, len(code)
    while i < n:
        if code.startswith("--", i):
            j = code.find("\n", i)
            j = n if j < 0 else j
        elif code.startswith("/-", i):
            depth, j = 0, i
            while j < n:
                if code.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif code.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                    if depth == 0:
                        break
                else:
                    j += 1
            if depth:
                raise ValueError("a comment `/-` is never closed")
        else:
            after_name = i > 0 and code[i - 1] in _ID
            if not after_name and (m := _CHAR_RE.match(code, i)):
                j = m.end()  # after a name, `'` is part of the name (`f'`), not a character
            elif not after_name and (m := _RAW_STRING_RE.match(code, i)):
                close = code.find('"' + m.group(1), m.end())
                if close < 0:
                    raise ValueError("a raw string is never closed")
                j = close + 1 + len(m.group(1))
            elif code[i] == '"':
                j = i + 1
                while j < n and code[j] != '"':
                    j += 2 if code[j] == "\\" else 1
                if j >= n:
                    raise ValueError("a string is never closed")
                j += 1
            else:
                j = i + 1
            out.append(code[i:j])
            i = j
            continue
        out.append(re.sub(r"[^\n]", " ", code[i:j]))
        i = j
    return "".join(out)


_CHAR_RE = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'")
_RAW_STRING_RE = re.compile(r'r(#*)"')


def read_file(code: str) -> tuple[list[str], str]:
    """An agent's file as the gate reads it: its lines with comments and imports blanked, or why not.

    Only `import Semagram` and its modules may be imported; the gate's modules import the whole
    library.
    """
    try:
        text = strip_comments(code)
    except ValueError as e:
        return [], str(e)
    end = lean._header_end(text)
    for module in re.findall(r"import\s+(\S+)", text[:end]):
        if module != "Semagram" and not module.startswith("Semagram."):
            return [], f"`import {module}` is not allowed: only `import Semagram` and its modules"
    text = re.sub(r"[^\n]", " ", text[:end]) + text[end:]
    return [line.rstrip() for line in text.split("\n")], ""


def _token(text: str, start: int, end: int, *, whole: bool = True) -> bool:
    """Could Lean read text[start:end] as a token of its own? It errs towards yes.

    It is not one only inside a longer run of plain name characters (ASCII letters, digits, `_`)
    that starts with a letter or `_` (`mymacro`), or, when `whole`, that goes on after it
    (`macro_rules` holds no token `macro`). Lean reads such a run from its first character as one
    name, whatever stands before it. Two kinds of token end inside a run like that: numbers
    (`1.e5macro`), caught here, and `#` commands (`#checkmacro`), which `scan` refuses as a whole.
    Any other character is a break: `'\n'macro_rules` is a character, then `macro_rules`.
    """
    if whole and end < len(text) and text[end] in _PLAIN:
        return False
    j = start
    while j > 0 and text[j - 1] in _PLAIN:
        j -= 1
    run = text[j:start]
    if not run or not (run[0].isalpha() or run[0] == "_"):
        return True
    return j >= 2 and text[j - 1] == "." and text[j - 2].isdigit()


def _words(text: str, word: str, *, whole: bool = True):
    for m in re.finditer(re.escape(word), text):
        if _token(text, m.start(), m.end(), whole=whole):
            yield m


def _bracketed(text: str, i: int) -> tuple[str, int]:
    """The text inside the `[` at `i`, up to its matching `]`, and the index past that `]`."""
    depth, j = 0, i
    while j < len(text):
        if text[j] == "[":
            depth += 1
        elif text[j] == "]":
            depth -= 1
            if depth == 0:
                return text[i + 1 : j], j + 1
        j += 1
    return text[i + 1 :], len(text)


def _attribute_problem(inside: str) -> str:
    if '"' in inside or "'" in inside:
        # A `]` inside a string or a character would end the list early for this reader, not Lean.
        return f"the attribute list `[{inside.strip()}...]` may not hold a string or a character"
    depth, part, parts = 0, "", []
    for ch in inside:
        depth += ch in "([{⟨"
        depth -= ch in ")]}⟩"
        if ch == "," and depth == 0:
            parts.append(part)
            part = ""
        else:
            part += ch
    parts.append(part)
    for p in parts:
        words = p.split()
        while words and words[0] in ATTRIBUTE_MODIFIERS:
            words = words[1:]
        m = re.match(r"-?([A-Za-z_][\w.]*)", words[0]) if words else None
        if not m or m.group(1) not in ALLOWED_ATTRIBUTES:
            return f"the attribute `{p.strip() or '(none)'}` is not allowed"
    return ""


def scan(text: str, *, defs: bool = False) -> str:
    """Why the gate refuses this Lean text, or "" if Lean may compile it here.

    `text` has its comments blanked already (see `read_file`). `defs`: the formalizer's definitions,
    which Lean reads before the statement, so they may not declare instances or variables either,
    nor names that could pass for others.
    """
    if why := sgm.hidden_char(text) or (sgm.lookalike(text) if defs else ""):
        return why
    for word in DENIED_ANYWHERE:
        if word in text:
            return f"`{word}` is not allowed"
    for word in DENIED + (DENIED_IN_DEFS if defs else ()):
        for m in _words(text, word):
            before = text[m.start() - 1] if m.start() else " "
            joined = before in _ID or (not before.isascii() and before.isalpha())
            hint = " (if it is part of a longer name, rename it: only ASCII letters, digits and `_` join)"
            return f"`{word}` is not allowed{_WHY.get(word, '')}{hint if joined else ''}"
    for word in DENIED_PREFIXES:
        for m in _words(text, word, whole=False):
            name = re.match(r"[\w]*", text[m.start() :]).group(0)
            return f"`{name}` is not allowed"
    for m in re.finditer(r"#([A-Za-z_][A-Za-z0-9_'!?]*)", text):
        if "#" + m.group(1) not in ALLOWED_COMMANDS:
            return (
                f"`#{m.group(1)}` is not allowed: of the `#` commands only {', '.join(ALLOWED_COMMANDS)} are"
            )
    for m in _words(text, "set_option"):
        option = re.match(r"\s+([A-Za-z_][\w.]*)\s+\d+(?![\w.])", text[m.end() :])
        if not option or option.group(1) not in ALLOWED_OPTIONS:
            return f"this `set_option` is not allowed: only {', '.join(ALLOWED_OPTIONS)}, with a number"
    for m in _words(text, "attribute"):
        at = re.match(r"\s*\[", text[m.end() :])
        if not at:
            return "`attribute` must be followed by `[...]`"
        inside, _ = _bracketed(text, m.end() + at.end() - 1)
        if why := _attribute_problem(inside):
            return why
    for m in re.finditer(r"@\[", text):
        inside, _ = _bracketed(text, m.end() - 1)
        if why := _attribute_problem(inside):
            return why
    return ""


_WHY = {
    "import": ": the gate imports `Semagram` for you",
    "instance": " in the definitions: an instance could change how the statement reads",
    "deriving": " in the definitions: a derived instance could change how the statement reads",
    "native": ": it compiles and runs code instead of checking a proof",
    "variable": " in the definitions: the statement must not depend on section variables",
    "sorry": ": a proof must be complete",
    "IO": ": the gate runs the checks on this machine, so nothing may do input or output",
}


def term_problem(text: str) -> str:
    """Why a statement or a check cannot be pasted into the pinned module as one term, or ""."""
    if "\n" in text or "\r" in text:
        return "it must be on one line"
    if "--" in text or "/-" in text:
        return "it may not hold a comment"
    return sgm.unsafe_lean(text) or scan(text, defs=True)


# ---------------------------------------------------------------- the modules and the checker

CHECKER = lean.LEAN_PROJECT / "Gate" / "Check.lean"
DEFS_MODULE = f"{FRAME}.Defs"
PINNED_MODULE = f"{FRAME}.Pinned"
PROOF_PREFIX = "Proof_"  # a prover's module is `SemagramGate.Proof_<hash of its text>`
_DEFS_HEADER = ["import Semagram"]
_PROOF_HEADER = ["import Semagram", f"import {DEFS_MODULE}"]
_STATEMENT_LINE = 3  # in the pinned module: the two imports, then the statement, then the checks


def _defs_module(defs: list[str]) -> str:
    return "\n".join(_DEFS_HEADER + defs) + "\n"


def _pinned_module(statement: str, checks: list[tuple[str, str]]) -> str:
    lines = ["import Semagram", f"import {DEFS_MODULE}", f"def {FRAME}.pinned : Prop := ({statement})"]
    lines += [f"#eval (({expr}) : Bool)" for _, expr in checks]
    return "\n".join(lines) + "\n"


def _check_lines(checks: list[tuple[str, str]]) -> list[int]:
    return [_STATEMENT_LINE + 1 + i for i in range(len(checks))]


@dataclass
class _Answers:
    """What Lean said at each step. A step that did not run, because one before it failed, is None."""

    defs: lean.CheckResult
    pinned: lean.CheckResult | None = None
    proof: lean.CheckResult | None = None
    checker: dict | None = None  # the checker's `Verdict`, or {"error": why it gave none}

    def timed_out(self) -> bool:
        results = (self.defs, self.pinned, self.proof)
        return (
            any(r and r.status == "timeout" for r in results)
            or (self.checker or {}).get("error") == "timeout"
        )

    def answered(self) -> bool:
        """Lean judged every module it was given: no timeout, and no error from before it read one."""
        return all(r.answered for r in (self.defs, self.pinned, self.proof) if r is not None)

    def to_json(self) -> dict:
        def saved(r: lean.CheckResult | None) -> dict | None:
            return (
                None if r is None else {k: v for k, v in r.to_json().items() if k not in ("errors", "cached")}
            )

        return {
            "defs": saved(self.defs),
            "pinned": saved(self.pinned),
            "proof": saved(self.proof),
            "checker": self.checker,
        }

    @classmethod
    def from_json(cls, d: dict) -> _Answers:
        def read(r: dict | None) -> lean.CheckResult | None:
            return None if r is None else lean.CheckResult.from_json(r)

        return cls(read(d["defs"]), read(d["pinned"]), read(d["proof"]), d["checker"])


def check_modules(oleans: list[Path], statement: str, name: str) -> dict:
    """The checker's verdict on compiled modules, in the order given (`lean/Gate/Check.lean`).

    The result is the checker's `Verdict` as a dict, or {"error": why} when it gave none.
    """
    request = json.dumps({"modules": [str(p) for p in oleans], "statement": statement, "theorem": name})
    res = lean.run(CHECKER, request)
    if res.status == "timeout":
        return {"error": "timeout"}
    last = res.stdout.strip().splitlines()[-1:]
    try:
        verdict = json.loads(last[0]) if last else None
    except json.JSONDecodeError:
        verdict = None
    if res.status != "ok" or not isinstance(verdict, dict):
        return {"error": _first(res.stderr) if res.stderr.strip() else _first(res.stdout)}
    return verdict


def _stem(module: str) -> str:
    """How the checker names a module: its file's name."""
    return module.rsplit(".", 1)[-1]


def _olean(root: Path, module: str) -> Path:
    return root.joinpath(*module.split(".")).with_suffix(".olean")


def _pin_answers(root: Path, defs: str, pinned: str) -> _Answers:
    """The definitions and the pinned statement, compiled under `root`; read back when they were.

    Every proof of one pin is checked against the same two modules, so they are compiled once. Like
    the cache, `pin.json` keeps only Lean's own answers, from a build as new as the library's sources.
    """
    saved = root / "pin.json"
    if saved.exists():
        a = _Answers.from_json(json.loads(saved.read_text(encoding="utf-8")))
        if a.answered() and (not (a.pinned and a.pinned.ok) or _olean(root, PINNED_MODULE).exists()):
            return a
    a = _Answers(lean.compile_module(defs, root, DEFS_MODULE))
    if a.defs.ok:
        a.pinned = lean.compile_module(pinned, root, PINNED_MODULE)
    if a.answered() and lean.build_is_current():
        saved.write_text(json.dumps(a.to_json(), ensure_ascii=False), encoding="utf-8", newline="\n")
    return a


def _ask_lean(
    work: Path, defs: str, statement: str, checks: list[tuple[str, str]], name: str, proof: str | None
) -> _Answers:
    """Compile the modules in order, then run the checker over them; Lean's verdicts are cached.

    `work` is the scratch folder, `proof` the prover's module, None for the statement gate. An answer
    is cached only when Lean judged every module, from a build as new as the library's sources: an
    error from before Lean read a file (a timeout, a path it could not open) is asked again next time.
    """
    work = work.resolve()  # Lean runs in the library's folder, where a relative path misses the file
    pinned = _pinned_module(statement, checks)
    checker = CHECKER.read_text(encoding="utf-8")
    key = lean.answer_key("gate", checker, defs, pinned, proof or "", name, str(lean.DEFAULT_HEARTBEATS))
    if (hit := lean.cache_get(key)) is not None and (cached := _Answers.from_json(hit)).answered():
        return cached
    root = work / lean.answer_key(defs, pinned)[:16]
    a = _pin_answers(root, defs, pinned)
    if a.pinned and a.pinned.ok:
        oleans = [_olean(root, DEFS_MODULE), _olean(root, PINNED_MODULE)]
        if proof is not None:
            module = f"{FRAME}.{PROOF_PREFIX}{lean.answer_key(proof)[:12]}"
            a.proof = lean.compile_module(proof, root, module)
            oleans.append(_olean(root, module))
        if proof is None or a.proof.ok:
            a.checker = check_modules(oleans, statement, name)
    if a.answered() and "error" not in (a.checker or {}) and lean.build_is_current():
        lean.cache_put(key, a.to_json())
    return a


# ---------------------------------------------------------------- the verdicts


def _first(text: str) -> str:
    return text.strip().splitlines()[0] if text.strip() else "(no message)"


def _first_error(res: lean.CheckResult) -> lean.Message:
    return sorted(res.errors, key=lambda m: m.line)[0]


def _at(line: int, text: str) -> str:
    """Lean's message, with the line of the agent's file it is about, if it is about one."""
    return f"line {line}: {text}" if line >= 1 else text


def _check_problems(res: lean.CheckResult, checks: list[tuple[str, str]]) -> list[str]:
    out = []
    for (cid, _), line in zip(checks, _check_lines(checks), strict=True):
        said = [m.text.strip() for m in res.messages if m.line == line]
        if said != ["true"]:
            out.append(f"check `{cid}` gives {_first(said[0]) if said else 'nothing'}")
    return out


def _pin_problems(a: _Answers, checks: list[tuple[str, str]]) -> list[str]:
    """What is wrong with the definitions, the statement or the checks, as Lean compiled them."""
    if not a.defs.ok:
        m = _first_error(a.defs)
        return [_at(m.line - len(_DEFS_HEADER), _first(m.text))]
    if a.pinned is None:
        return []
    problems = []
    if not a.pinned.ok:
        m = _first_error(a.pinned)
        if m.line == _STATEMENT_LINE:
            problems.append(f"the statement does not elaborate: {_first(m.text)}")
        elif m.line not in _check_lines(checks):
            problems.append(f"line {m.line} of the gate: {_first(m.text)}")
    return problems + _check_problems(a.pinned, checks)


def _reading_problem(v: dict) -> str:
    """What the checker found wrong with the definitions or the statement's reading, or ""."""
    if v.get("error"):
        return f"the gate's checker failed: {v['error']}"
    if v["refused"] and v["refusedModule"] in (_stem(DEFS_MODULE), _stem(PINNED_MODULE)):
        return f"Lean's kernel refused the definitions, though they compiled: {_first(v['refused'])}"
    if v["unreadable"]:
        return f"the statement does not read on the definitions' constants alone: {_first(v['unreadable'])}"
    if v["readsDifferently"]:
        return (
            "something in the definitions changes how the statement reads: after them Lean reads "
            f"`{v['pinned']}`, from their constants alone `{v['plain']}`"
        )
    return ""


def _tidy(lines: list[str]) -> str:
    return re.sub(r"\n{3,}", "\n\n", "\n".join(x.rstrip() for x in lines).strip("\n"))


def _defs_lines(pin_defs: str) -> list[str]:
    return pin_defs.split("\n") if pin_defs else []


def statement_gate(code: str, statement: str, checks: list[tuple[str, str]], name: str, work: Path) -> Gate:
    """Does the statement read cleanly after the formalizer's definitions, is every check true, and
    is the theorem to prove still unnamed?

    `code` is the formalizer's Lean file: definitions and small-case examples, with no `sorry`. It is
    "" when the library defines everything. `work` is the scratch folder for the modules. The
    passing gate's `judged` holds the definitions as Lean judged them, which every proof is then
    checked against.
    """
    if why := term_problem(statement):
        return Gate(False, f"the statement cannot be pinned: {why}", code=code)
    for cid, expr in checks:
        if why := term_problem(expr):
            return Gate(False, f"check `{cid}` cannot be run: {why}", code=code)
    if not NAME_RE.fullmatch(name) or FRAME in name:
        return Gate(False, f"`{name}` is not a name the gate can check", code=code)
    defs, why = read_file(code)
    if not why:
        why = scan("\n".join(defs), defs=True)
    if why:
        return Gate(False, why, code=code)
    judged = "\n".join(defs)
    a = _ask_lean(work, _defs_module(defs), statement, checks, name, None)
    if a.timed_out():
        return Gate(False, "Lean timed out", code=code, judged=judged)
    problems = _pin_problems(a, checks)
    if a.checker is not None:
        if why := _reading_problem(a.checker):
            problems.append(why)
        elif a.checker["found"]:
            problems.append(f"`{name}` already exists: the theorem to prove needs a new name")
    if not checks and "Semagram." in statement:
        problems.append("no check ties the library's definitions to the claim")
    if problems:
        return Gate(False, "; ".join(problems), code=code, judged=judged)
    return Gate(
        True, f"the statement elaborates and {len(checks)} check(s) are true", code=code, judged=judged
    )


def proof_gate(code: str, pin: Pin, work: Path) -> Gate:
    """Is `code` a complete proof of exactly the pinned statement, after the formalizer's definitions?

    The file may open with a copy of the formalizer's definitions, which is then dropped (its module
    imports them); any other definition of the same name is an error. What follows is the prover's
    own, compiled as a module of its own in the scratch folder `work`.
    """
    lines, why = read_file(code)
    if why:
        return Gate(False, why, code=code)
    defs = _defs_lines(pin.defs)
    start = _after(lines, defs)
    own = lines[start:]
    if why := scan("\n".join(own)):
        return Gate(False, why, code=code)
    judged = "import Semagram\n\n" + _tidy(defs + [""] + own) + "\n"

    def refused(detail: str, errors: list[str] | None = None, *, compiled: bool = False) -> Gate:
        return Gate(False, detail, code=code, judged=judged, errors=errors or [], compiled=compiled)

    proof = "\n".join(_PROOF_HEADER + own) + "\n"
    a = _ask_lean(work, _defs_module(defs), pin.statement, pin.checks, pin.name, proof)
    if a.timed_out():
        return refused("Lean timed out")
    if problems := _pin_problems(a, pin.checks):
        return refused(f"the formalizer's part no longer passes: {'; '.join(problems)}")
    if a.proof is None:
        return refused("the formalizer's part no longer compiles")
    if not a.proof.ok:
        shift = start - len(_PROOF_HEADER)  # from the module's lines back to the file's
        errors = [_at(m.line + shift, m.text.strip()) for m in sorted(a.proof.errors, key=lambda m: m.line)]
        m = _first_error(a.proof)
        return refused(_at(m.line + shift, _first(m.text)), errors)
    if a.proof.sorries or a.proof.escapes:
        return refused("the proof uses sorry or another trust escape")
    v = a.checker or {"error": "it did not run"}
    if why := _reading_problem(v):
        return refused(why)
    if v["refused"]:
        return refused(
            f"Lean's kernel refused a declaration of the file, though it compiled: {_first(v['refused'])}"
        )
    if not (v["found"] and v["declaredBy"].startswith(PROOF_PREFIX)):
        return refused(f"the file has no theorem `{pin.name}`", compiled=True)
    if not v["proves"]:
        hidden = (
            ", which prints like the pinned statement: an instance, a notation or a macro in the file "
            "changes what it means"
            if v["type"] == v["pinned"]
            else ""
        )
        return refused(
            f"`{pin.name}` does not prove the pinned statement: Lean reads it as `{v['type']}`{hidden}",
            compiled=True,
        )
    if nonstandard := sorted(set(v["axioms"]) - lean.STANDARD_AXIOMS):
        return refused(f"`{pin.name}` rests on {', '.join(nonstandard)}")
    return Gate(
        True,
        f"`{pin.name}` proves the pinned statement on the standard axioms",
        pin.name,
        code,
        judged,
        compiled=True,
    )


def _after(lines: list[str], defs: list[str]) -> int:
    """Where the prover's own text starts: past a copy of the formalizer's definitions, if it opens
    with one (blank lines and trailing spaces aside); else at the top."""
    want = [x for x in defs if x.strip()]
    if not want:
        return 0
    k = 0
    for i, line in enumerate(lines):
        if not line.strip():
            continue
        if line != want[k]:
            return 0
        k += 1
        if k == len(want):
            return i + 1
    return 0
