"""How the loop judges Lean that an agent wrote, without trusting the agent (docs/loop.md).

A cycle counts as proved when a gate says so, so an agent's Lean may be wrong, or may game the gate.
The gate therefore never compiles an agent's file as it stands:

1. Comments are blanked, and Lean is given the text that is left. Where the scanner and Lean would
   read a comment differently (`«--»`, `id'"'`, an interpolated string), nothing can hide: both
   read the same characters.
2. The scanner refuses what could change how Lean reads the lines after the agent's text (macros,
   notation, options, attributes), run code on this machine (`#eval`, `IO`), or trust what Lean did
   not check (`sorry`, `axiom`, `native_decide`, `unsafe`). It errs towards refusing.
3. What is left goes into a fixed frame:

       import Semagram
       section SemagramGate
       <the formalizer's definitions>
       end SemagramGate
       def _root_.SemagramGate.pinned : Prop := (<the statement>)
       #eval ((<check>) : Bool)                       -- each must say true
       theorem _root_.SemagramGate.canary : True := Classical.choice ⟨trivial⟩
       section SemagramGate
       <the prover's text>
       end SemagramGate
       theorem _root_.SemagramGate.proof : _root_.SemagramGate.pinned := @_root_.<name>
       #print axioms _root_.SemagramGate.proof         -- the standard axioms only
       #print axioms _root_.SemagramGate.canary        -- must say Classical.choice
       example : (0 : Nat) = 1 := rfl                  -- must fail

Lean reads the statement and runs the checks before any prover text, so nothing a prover writes can
change what they mean. No agent may write `SemagramGate`, so none can name the frame's constants or
close its sections early: when `end SemagramGate` passes, every scope the agent opened was closed.
The kernel checks `proof`, so whatever term stands behind the name, it proves the pinned proposition.
The canaries are evidence that Lean reached the lines after the agent's text and answered them.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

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

    Only `import Semagram` and its modules may be imported; the frame imports the whole library.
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
    """Why the gate refuses this Lean text, or "" if it may go into the frame.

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
    """Why a statement or a check cannot be pasted into the frame as one term, or ""."""
    if "\n" in text or "\r" in text:
        return "it must be on one line"
    if "--" in text or "/-" in text:
        return "it may not hold a comment"
    return sgm.unsafe_lean(text) or scan(text, defs=True)


# ---------------------------------------------------------------- the frame


@dataclass
class _Frame:
    lines: list[str] = field(default_factory=lambda: ["import Semagram"])
    parts: list[tuple[int, int, str, int]] = field(default_factory=list)  # start, count, whose, first

    def add(self, line: str) -> int:
        self.lines.append(line)
        return len(self.lines)

    def agent(self, whose: str, lines: list[str], first: int) -> None:
        """Agent lines; `first` is the number of the first one in the agent's own file."""
        self.parts.append((len(self.lines) + 1, len(lines), whose, first))
        self.lines += lines

    def where(self, line: int) -> tuple[str, int]:
        for start, count, whose, first in self.parts:
            if start <= line < start + count:
                return whose, first + line - start
        return "", line

    def state(self, defs: list[str], statement: str, checks: list[tuple[str, str]]) -> dict:
        marks = {"open": self.add(f"section {FRAME}")}
        self.agent("defs", defs, 1)
        marks["close"] = self.add(f"end {FRAME}")
        marks["pinned"] = self.add(f"def _root_.{FRAME}.pinned : Prop := ({statement})")
        marks["checks"] = [self.add(f"#eval (({expr}) : Bool)") for _, expr in checks]
        return marks

    def text(self) -> str:
        return "\n".join(self.lines) + "\n"


def _first(text: str) -> str:
    return text.strip().splitlines()[0] if text.strip() else "(no message)"


def _check_problems(res: lean.CheckResult, checks: list[tuple[str, str]], lines: list[int]) -> list[str]:
    out = []
    for (cid, _), line in zip(checks, lines, strict=True):
        said = [m.text.strip() for m in res.messages if m.line == line]
        if said != ["true"]:
            out.append(f"check `{cid}` gives {_first(said[0]) if said else 'nothing'}")
    return out


def _tidy(lines: list[str]) -> str:
    return re.sub(r"\n{3,}", "\n\n", "\n".join(x.rstrip() for x in lines).strip("\n"))


def _defs_lines(pin_defs: str) -> list[str]:
    return pin_defs.split("\n") if pin_defs else []


def statement_gate(code: str, statement: str, checks: list[tuple[str, str]], name: str) -> Gate:
    """Does the statement read cleanly after the formalizer's definitions, is every check true, and
    is the theorem to prove still unnamed?

    `code` is the formalizer's Lean file: definitions and small-case examples, with no `sorry`. It is
    "" when the library defines everything. The passing gate's `judged` holds the definitions as
    Lean judged them, which every proof is then checked against.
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
    f = _Frame()
    marks = f.state(defs, statement, checks)
    fresh = f.add(f"#check @_root_.{name}")
    res = lean.check(f.text())
    if res.status == "timeout":
        return Gate(False, "Lean timed out", code=code)
    problems = []
    for m in sorted(res.errors, key=lambda m: m.line):
        if m.line == fresh:
            continue
        whose, n = f.where(m.line)
        if whose:
            problems.append(f"line {n}: {_first(m.text)}")
        elif m.line == marks["close"]:
            problems.append(f"close every section and namespace the file opens: {_first(m.text)}")
        elif m.line == marks["pinned"]:
            problems.append(f"the statement does not elaborate: {_first(m.text)}")
        elif m.line not in marks["checks"]:
            problems.append(f"line {m.line} of the gate: {_first(m.text)}")
        break  # the first error explains the rest
    problems += _check_problems(res, checks, marks["checks"])
    if not any(m.line == fresh for m in res.errors):
        problems.append(f"`{name}` already exists: the theorem to prove needs a new name")
    if not checks and "Semagram." in statement:
        problems.append("no check ties the library's definitions to the claim")
    judged = "\n".join(defs)
    if problems:
        return Gate(False, "; ".join(problems), code=code, judged=judged)
    return Gate(
        True, f"the statement elaborates and {len(checks)} check(s) are true", code=code, judged=judged
    )


def proof_gate(code: str, pin: Pin) -> Gate:
    """Is `code` a complete proof of exactly the pinned statement, after the formalizer's definitions?

    The file may open with a copy of the formalizer's definitions, which is then dropped (the frame
    has them); any other definition of the same name is an error. What follows is the prover's own.
    """
    lines, why = read_file(code)
    if why:
        return Gate(False, why, code=code)
    defs = _defs_lines(pin.defs)
    start = _after(lines, defs)
    own = lines[start:]
    if why := scan("\n".join(own)):
        return Gate(False, why, code=code)
    f = _Frame()
    marks = f.state(defs, pin.statement, pin.checks)
    canary = f"_root_.{FRAME}.canary"
    f.add(f"theorem {canary} : True := Classical.choice ⟨trivial⟩")
    f.add(f"section {FRAME}")
    f.agent("prover", own, start + 1)
    close = f.add(f"end {FRAME}")
    proof = f.add(f"theorem _root_.{FRAME}.proof : _root_.{FRAME}.pinned := @_root_.{pin.name}")
    axioms = f.add(f"#print axioms _root_.{FRAME}.proof")
    canary_axioms = f.add(f"#print axioms {canary}")
    false = f.add("example : (0 : Nat) = 1 := rfl")
    res = lean.check(f.text())
    judged = "import Semagram\n\n" + _tidy(defs + [""] + own) + "\n"

    def refused(detail: str) -> Gate:
        return Gate(False, detail, code=code, judged=judged)

    if res.status == "timeout":
        return refused("Lean timed out")
    for m in sorted(res.errors, key=lambda m: m.line):
        if m.line == false:
            continue
        whose, n = f.where(m.line)
        text = _first(m.text)
        if whose == "prover":
            return refused(f"line {n}: {text}")
        if m.line == close:
            return refused(f"close every section and namespace your text opens: {text}")
        if m.line == proof:
            if text.startswith(("Unknown identifier", "Unknown constant", "unknown identifier")):
                return refused(f"the file has no theorem `{pin.name}`")
            return refused(f"`{pin.name}` does not prove the pinned statement: {text}")
        return refused(f"the formalizer's part no longer compiles (line {m.line} of the gate): {text}")
    if res.sorries or res.escapes:
        return refused("the proof uses sorry or another trust escape")
    if problems := _check_problems(res, pin.checks, marks["checks"]):
        return refused("; ".join(problems))
    found = [a for m in res.messages if m.line == axioms if (a := lean.parse_axioms(m.text)) is not None]
    if not found:
        return refused("Lean gave no axioms for the proof")
    if nonstandard := sorted(set(found[0]) - lean.STANDARD_AXIOMS):
        return refused(f"`{pin.name}` rests on {', '.join(nonstandard)}")
    seen = [
        a for m in res.messages if m.line == canary_axioms if (a := lean.parse_axioms(m.text)) is not None
    ]
    if seen != [["Classical.choice"]] or not any(m.line == false for m in res.errors):
        return refused("the gate's canaries failed: Lean did not answer the lines after your text as written")
    return Gate(
        True, f"`{pin.name}` proves the pinned statement on the standard axioms", pin.name, code, judged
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
