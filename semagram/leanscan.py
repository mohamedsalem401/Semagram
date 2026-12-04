"""The Lean library read as text: where each declaration is, how long it is, and what it uses.

The site needs this without Lean installed, so nothing here runs Lean. A declaration starts at a
line that begins with `theorem`, `lemma`, `def` and the like, and runs until the next line that
starts in column 0 (a match arm `|` or a `termination_by` does not end it). Its size is the
lines in between that are neither blank nor comments.

What a declaration uses is read from its words: each word that names another declaration in the
library, resolved as Lean would from inside the declaration's namespace. That can count a local
variable that happens to share a lemma's name, so a size is a close measure, not an exact one.
`size` adds up a set of proofs and everything in the library they rest on.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

from . import paths

LEAN_DIR = paths.CODE / "lean"
MATHLIB_DIR = paths.CODE / "lean-mathlib"

_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^\s(:{\[]+)"
)
_CONTINUES = ("|", ")", "termination_by", "decreasing_by", "where")
_WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")


@dataclass
class Decl:
    name: str  # in full: Semagram.Greedy.fib
    namespace: str  # the namespace it is declared in: Semagram.Greedy
    path: str  # repository path: lean/Semagram/Greedy.lean
    line: int  # 1-based
    lines: int  # its lines that are neither blank nor comments
    words: frozenset[str]


def scan(lean_dir: Path = LEAN_DIR, mathlib_dir: Path | None = MATHLIB_DIR) -> dict[str, Decl]:
    """Every declaration in `lean_dir/Semagram` and `mathlib_dir/SemagramMathlib`, by full name."""
    found: dict[str, Decl] = {}
    folders = [(lean_dir, lean_dir / "Semagram")]
    if mathlib_dir is not None:
        folders.append((mathlib_dir, mathlib_dir / "SemagramMathlib"))
    for package, path in sorted((pkg, p) for pkg, lib in folders for p in lib.rglob("*.lean")):
        rel = path.relative_to(package.parent).as_posix()
        text = path.read_text(encoding="utf-8").splitlines()
        for name, namespace, start in _starts(text):
            end = start + 1
            while end < len(text) and not _ends(text[end]):
                end += 1
            body = [line.split("--")[0] for line in text[start:end]]
            body = [line for line in body if line.strip()]
            words = frozenset(_WORD.findall(" ".join(body)))
            found.setdefault(name, Decl(name, namespace, rel, start + 1, len(body), words))
    return found


def _starts(text: list[str]) -> list[tuple[str, str, int]]:
    """(full name, namespace, 0-based line) for each declaration, tracking namespace and section."""
    stack: list[tuple[str, str]] = []
    starts = []
    for number, line in enumerate(text):
        words = line.split()
        while words and (words[0].startswith("@[") or words[0] in ("public", "private", "noncomputable")):
            words = words[1:]  # `@[expose] public section` is a section
        if words[:1] == ["namespace"] and len(words) > 1:
            stack.append(("namespace", words[1]))
        elif words[:1] == ["section"]:
            stack.append(("section", ""))
        elif words[:1] == ["end"] and stack:
            stack.pop()
        elif m := _DECL.match(line):
            namespace = ".".join(name for kind, name in stack if kind == "namespace")
            starts.append((f"{namespace}.{m.group(1)}" if namespace else m.group(1), namespace, number))
    return starts


def _ends(line: str) -> bool:
    return bool(line[:1].strip()) and not line.startswith(_CONTINUES)


def _suffixes(decls: dict[str, Decl]) -> dict[str, list[str]]:
    """`fib`, `Greedy.fib` and `Semagram.Greedy.fib` all point at `Semagram.Greedy.fib`."""
    out: dict[str, list[str]] = {}
    for name in decls:
        parts = name.split(".")
        for k in range(len(parts)):
            out.setdefault(".".join(parts[k:]), []).append(name)
    return out


def _resolve(decls: dict[str, Decl], suffixes: dict[str, list[str]], word: str, namespace: str) -> str:
    """The declaration `word` names inside `namespace`, or "". As Lean does, try the namespace
    itself, then each one around it. A name brought in by `open` is found only when no other
    declaration ends the same way."""
    parts = namespace.split(".") if namespace else []
    for k in range(len(parts), -1, -1):
        name = ".".join([*parts[:k], word])
        if name in decls:
            return name
    found = suffixes.get(word, [])
    return found[0] if len(found) == 1 else ""


def uses(decls: dict[str, Decl], names: list[str]) -> set[str]:
    """`names` and every declaration in the library they rest on."""
    suffixes = _suffixes(decls)
    seen: set[str] = set()
    todo = [n for n in names if n in decls]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        for word in decls[name].words:
            if (found := _resolve(decls, suffixes, word, decls[name].namespace)) and found not in seen:
                todo.append(found)
    return seen


def size(decls: dict[str, Decl], names: list[str]) -> int:
    """The lines of Lean that `names` take, counting everything in the library they rest on."""
    return sum(decls[n].lines for n in uses(decls, names))
