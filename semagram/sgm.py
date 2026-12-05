"""The `.sgm` format: one mathematical idea as a small graph that a person and an LLM can both read.

A semagram file is plain text, one statement per line, so it diffs well, an LLM can write it
without a library, and a parser needs no dependencies. The full grammar is in
docs/semagram-format.md; the short version:

    semagram odd-squares
    title: Odd numbers build squares
    claim: The first n odd numbers add up to n squared.
    fields: number-theory, geometry
    status: proved
    lean: Semagram.Sums.sum_odd_eq_sq
    statement: ∀ n : Nat, Semagram.Sums.sumOdd n = n * n
    check odd-sum : (List.range 9).all fun n => Semagram.Sums.sumOdd n == ((List.range n).map (2 * · + 1)).sum

    node odds picture : the odd numbers 1, 3, 5, ... as L-shaped layers of dots
    node square picture : an n by n square of dots
    edge odds -> square builds : each L wraps the k by k square into a (k+1) by (k+1) one
    step odds : start from one dot, the first odd number
    match gauss-sum same-shape : both stack layers into a shape whose area is easy to count

Lines starting with `#` are comments. Everything after ` : ` on a line is free prose, except in
`check` lines, where it is a Lean expression.

`statement:` and `check` are how a proof is tied to its claim. Lean must accept every name in
`lean:` as a proof of exactly `statement:`, and every `check` must evaluate to `true`. A check
compares the library's definitions with a brute-force reading of the claim on small numbers, so
a definition cannot quietly mean something other than the words.
"""

from __future__ import annotations

import datetime
import re
import unicodedata
from dataclasses import dataclass, field
from pathlib import Path

ID = r"[a-z0-9][a-z0-9-]*"
ID_RE = re.compile(rf"^{ID}$")
LEAN_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")

NODE_KINDS = (
    "object",  # a thing being talked about: a number, a set, a function
    "picture",  # a way to see it: dots, a path, a tiling, a graph
    "claim",  # a statement that can be true or false
    "tool",  # a reusable method or library entry used here
    "operation",  # something done to an object: sum, swap, fold, project
    "quantity",  # a number that is measured or counted
    "example",  # a concrete instance, often the smallest one
    "question",  # an open end: what we do not know yet
)

STATUSES = (
    "idea",  # imagined, not tested
    "tested",  # numerically checked, no counterexample found
    "stated",  # the Lean statement compiles (proof may be `sorry`)
    "proved",  # Lean checks the proof, standard axioms only
    "explained",  # proved, and the explanation has been reviewed
)

HEADERS = (
    "title",
    "claim",
    "summary",
    "insight",
    "fields",
    "tags",
    "importance",
    "status",
    "lean",
    "statement",
    "uses",
    "source",
    "level",
    "author",
)
REQUIRED_HEADERS = ("title", "claim", "status")

LEVELS = ("fact", "tool", "method", "theory")
# What kind of thinking an idea uses, so the atlas can ask which kinds travel between fields.
TAGS = (
    "visual",  # a picture does the work: dots, tilings, staircases
    "algebraic",  # rewriting and rearranging expressions
    "combinatorial",  # counting, matching, arranging finite things
    "analytic",  # bounds, limits, inequalities, estimates
    "logical",  # the shape of the argument: induction, contradiction, cases
    "computational",  # checking by evaluation, search or decision
)
# How much a result matters, highest first. The first two are kept for really big results: they
# need a `problem` line the entry settles, and a maintainer's answer in a walkthrough.
IMPORTANCE = (
    "landmark",  # settles a famous problem, one mathematicians outside its field know by name
    "major",  # settles an open problem from the research literature that experts care about
    "notable",  # settles a conjecture its source lists as open, such as an OEIS conjecture
    "minor",  # progress without a settlement: a reduction, a partial case, a likely-known generalization
    "classical",  # known mathematics, proved and explained here
)
RESERVED_IMPORTANCE = ("landmark", "major")
# What an entry's Lean proof does to an open problem. Only the first two settle it.
OUTCOMES = ("proved", "disproved", "reduced")
SETTLED = ("proved", "disproved")
AT_SOURCE = ("open", "closed")  # what the problem's own source says now, not what anyone else posted


@dataclass
class Node:
    id: str
    kind: str
    text: str
    line: int


@dataclass
class Edge:
    src: str
    dst: str
    relation: str
    why: str
    line: int


@dataclass
class Step:
    nodes: list[str]
    text: str
    line: int


@dataclass
class Match:
    target: str
    relation: str
    why: str
    line: int


@dataclass
class Check:
    """A Lean expression of type Bool that must evaluate to `true`."""

    name: str
    expr: str
    line: int


@dataclass
class Ref:
    """One reference: a paper, an entry, a pull request. A URL in the text is its link."""

    key: str
    text: str
    line: int


@dataclass
class OpenProblem:
    """A conjecture its source lists as open, and what this entry's Lean proof does to it.

    `source`, `after` and `also` are `ref` keys: where the problem is posed; who settled it before
    this proof by the same argument, so this proof is not original; and who settled it before this
    proof by another route, so this proof is a second one in its own right ("" for none; a line
    may name both). With neither, the problem was settled here first. `at_source` is what the
    source itself says, read on `seen`."""

    outcome: str
    source: str
    at_source: str
    seen: str  # yyyy-mm-dd
    after: str
    also: str
    text: str
    line: int

    @property
    def elsewhere(self) -> list[str]:
        """The `ref` keys of the earlier proofs, of either kind."""
        return [key for key in (self.after, self.also) if key]

    @property
    def first_here(self) -> bool:
        """Settled here, and by no one before."""
        return self.settled and not self.elsewhere

    @property
    def settled(self) -> bool:
        return self.outcome in SETTLED


@dataclass
class Semagram:
    id: str
    headers: dict[str, str] = field(default_factory=dict)
    nodes: list[Node] = field(default_factory=list)
    edges: list[Edge] = field(default_factory=list)
    steps: list[Step] = field(default_factory=list)
    matches: list[Match] = field(default_factory=list)
    checks: list[Check] = field(default_factory=list)
    refs: list[Ref] = field(default_factory=list)
    open_problems: list[OpenProblem] = field(default_factory=list)
    path: str | None = None

    @property
    def title(self) -> str:
        return self.headers.get("title", self.id)

    @property
    def status(self) -> str:
        return self.headers.get("status", "idea")

    @property
    def lean(self) -> list[str]:
        """The proofs of the claim. Each must prove exactly `statement:`."""
        return _names(self.headers.get("lean", ""))

    @property
    def uses(self) -> list[str]:
        """Supporting Lean names: lemmas and applications. Checked for axioms, not against the statement."""
        return _names(self.headers.get("uses", ""))

    @property
    def statement(self) -> str:
        return self.headers.get("statement", "")

    @property
    def fields(self) -> list[str]:
        raw = self.headers.get("fields", "")
        return [f.strip() for f in raw.split(",") if f.strip()]

    @property
    def tags(self) -> list[str]:
        raw = self.headers.get("tags", "")
        return [t.strip() for t in raw.split(",") if t.strip()]

    @property
    def level(self) -> str:
        return self.headers.get("level", "")

    @property
    def importance(self) -> str:
        return self.headers.get("importance", "")

    def node(self, node_id: str) -> Node | None:
        return next((n for n in self.nodes if n.id == node_id), None)


def _names(raw: str) -> list[str]:
    return [n.strip() for n in raw.split(",") if n.strip()]


@dataclass
class Problem:
    """One thing wrong with a file. `line` is 1-based; 0 means the file as a whole."""

    path: str
    line: int
    message: str

    def __str__(self) -> str:
        return f"{self.path}:{self.line}: {self.message}" if self.line else f"{self.path}: {self.message}"


class ParseError(Exception):
    def __init__(self, problems: list[Problem]):
        super().__init__("\n".join(str(p) for p in problems))
        self.problems = problems


def _split_prose(rest: str) -> tuple[str, str | None]:
    """`head : prose` -> (head, prose). The first ` : ` splits; prose may contain more colons."""
    if " : " in rest:
        head, prose = rest.split(" : ", 1)
        return head.strip(), prose.strip()
    if rest.rstrip().endswith(" :"):
        return rest.rstrip()[:-2].strip(), ""
    return rest.strip(), None


def parse(text: str, path: str = "<text>") -> Semagram:
    """Parse one semagram. Raises ParseError listing every problem found, not only the first."""
    problems: list[Problem] = []
    sg: Semagram | None = None

    def bad(line: int, message: str) -> None:
        problems.append(Problem(path, line, message))

    for i, raw in enumerate(text.splitlines(), start=1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue

        if sg is None:
            m = re.match(rf"^semagram\s+({ID})\s*$", line)
            if not m:
                bad(i, "the first line must be `semagram <id>` (lowercase words joined by hyphens)")
                sg = Semagram(id="?", path=path)
                continue
            sg = Semagram(id=m.group(1), path=path)
            continue

        word, _, rest = line.partition(" ")

        if word.endswith(":") and word[:-1] in HEADERS:
            key = word[:-1]
            if key in sg.headers:
                bad(i, f"`{key}:` is given twice")
            sg.headers[key] = rest.strip()
            continue

        if word == "node":
            head, prose = _split_prose(rest)
            parts = head.split()
            if len(parts) != 2 or prose is None:
                bad(i, "a node is `node <id> <kind> : <text>`")
                continue
            node_id, kind = parts
            if not ID_RE.match(node_id):
                bad(i, f"node id `{node_id}` must be lowercase words joined by hyphens")
            if kind not in NODE_KINDS:
                bad(i, f"node kind `{kind}` is not one of: {', '.join(NODE_KINDS)}")
            sg.nodes.append(Node(node_id, kind, prose, i))
            continue

        if word == "edge":
            head, prose = _split_prose(rest)
            m = re.match(rf"^({ID})\s*->\s*({ID})\s+({ID})$", head)
            if not m or prose is None:
                bad(i, "an edge is `edge <from> -> <to> <relation> : <why>`")
                continue
            sg.edges.append(Edge(m.group(1), m.group(2), m.group(3), prose, i))
            continue

        if word == "step":
            head, prose = _split_prose(rest)
            ids = [s.strip() for s in head.split(",") if s.strip()]
            if not ids or prose is None or not all(ID_RE.match(s) for s in ids):
                bad(i, "a step is `step <node>[,<node>...] : <text>`")
                continue
            sg.steps.append(Step(ids, prose, i))
            continue

        if word == "check":
            head, prose = _split_prose(rest)
            if not ID_RE.match(head) or not prose:
                bad(i, "a check is `check <id> : <Lean expression of type Bool>`")
                continue
            sg.checks.append(Check(head, prose, i))
            continue

        if word == "ref":
            head, prose = _split_prose(rest)
            if not ID_RE.match(head) or not prose:
                bad(i, "a reference is `ref <key> : <citation, with its URL if it has one>`")
                continue
            sg.refs.append(Ref(head, prose, i))
            continue

        if word == "problem":
            head, prose = _split_prose(rest)
            parts = head.split()
            if (
                len(parts) not in (4, 6, 8)
                or parts[4::2] not in ([], ["after"], ["also"], ["after", "also"])
                or not prose
            ):
                bad(
                    i,
                    "a problem is `problem <proved|disproved|reduced> <ref> <open|closed> <yyyy-mm-dd> "
                    "[after <ref>] [also <ref>] : <the problem, in words>`",
                )
                continue
            outcome, source, at_source, seen = parts[:4]
            earlier = dict(zip(parts[4::2], parts[5::2], strict=True))
            after, also = earlier.get("after", ""), earlier.get("also", "")
            sg.open_problems.append(OpenProblem(outcome, source, at_source, seen, after, also, prose, i))
            continue

        if word == "match":
            head, prose = _split_prose(rest)
            parts = head.split()
            if len(parts) != 2 or prose is None or not all(ID_RE.match(p) for p in parts):
                bad(i, "a match is `match <semagram-id> <relation> : <why>`")
                continue
            sg.matches.append(Match(parts[0], parts[1], prose, i))
            continue

        bad(
            i,
            "cannot read this line; it should start with a header (`title:` ...), "
            "`node`, `edge`, `step`, `match`, `ref`, `problem` or `check`",
        )

    if sg is None:
        raise ParseError([Problem(path, 0, "the file is empty")])

    problems.extend(validate(sg))
    if problems:
        raise ParseError(problems)
    return sg


def validate(sg: Semagram) -> list[Problem]:
    """Checks that need the whole file: references, required headers, allowed values."""
    path = sg.path or "<text>"
    out: list[Problem] = []
    for key in REQUIRED_HEADERS:
        if not sg.headers.get(key):
            out.append(Problem(path, 0, f"missing `{key}:`"))
    status = sg.headers.get("status")
    if status and status not in STATUSES:
        out.append(Problem(path, 0, f"status `{status}` is not one of: {', '.join(STATUSES)}"))
    level = sg.headers.get("level")
    if level and level not in LEVELS:
        out.append(Problem(path, 0, f"level `{level}` is not one of: {', '.join(LEVELS)}"))
    for tag in sg.tags:
        if tag not in TAGS:
            out.append(Problem(path, 0, f"tag `{tag}` is not one of: {', '.join(TAGS)}"))
    for name in sg.lean + sg.uses:
        if not LEAN_NAME_RE.match(name):
            out.append(Problem(path, 0, f"`{name}` is not a Lean declaration name"))
    if status in ("stated", "proved", "explained"):
        if not sg.lean:
            out.append(Problem(path, 0, f"status `{status}` needs a `lean:` declaration to check"))
        if not sg.statement:
            out.append(Problem(path, 0, f"status `{status}` needs a `statement:`: the claim, in Lean"))
        if status != "stated" and not sg.checks:
            out.append(
                Problem(path, 0, f"status `{status}` needs a `check` that ties the definitions to the claim")
            )
    for text, line in [(sg.statement, 0)] + [(c.expr, c.line) for c in sg.checks]:
        if text and (why := unsafe_lean(text)):
            out.append(Problem(path, line, why))
    names = [c.name for c in sg.checks]
    for c in sg.checks:
        if names.count(c.name) > 1:
            out.append(Problem(path, c.line, f"check `{c.name}` is defined twice"))
    keys = [r.key for r in sg.refs]
    for r in sg.refs:
        if keys.count(r.key) > 1:
            out.append(Problem(path, r.line, f"reference `{r.key}` is given twice"))
    importance = sg.importance
    if importance and importance not in IMPORTANCE:
        out.append(Problem(path, 0, f"importance `{importance}` is not one of: {', '.join(IMPORTANCE)}"))
    if importance in RESERVED_IMPORTANCE and not any(p.settled for p in sg.open_problems):
        out.append(
            Problem(
                path,
                0,
                f"importance `{importance}` is kept for really big results: it needs a `problem` line "
                "the entry proves or disproves",
            )
        )
    out.extend(_open_problem_problems(sg, path, keys))
    if not sg.nodes:
        out.append(Problem(path, 0, "a semagram needs at least one node"))

    seen: set[str] = set()
    for n in sg.nodes:
        if n.id in seen:
            out.append(Problem(path, n.line, f"node `{n.id}` is defined twice"))
        seen.add(n.id)
    for e in sg.edges:
        for end in (e.src, e.dst):
            if end not in seen:
                out.append(Problem(path, e.line, f"edge uses `{end}`, which is not a node"))
    for s in sg.steps:
        for ref in s.nodes:
            if ref not in seen:
                out.append(Problem(path, s.line, f"step uses `{ref}`, which is not a node"))
    return out


def _open_problem_problems(sg: Semagram, path: str, ref_keys: list[str]) -> list[Problem]:
    out = []
    for p in sg.open_problems:
        if p.outcome not in OUTCOMES:
            out.append(Problem(path, p.line, f"outcome `{p.outcome}` is not one of: {', '.join(OUTCOMES)}"))
        if p.at_source not in AT_SOURCE:
            out.append(
                Problem(path, p.line, f"`{p.at_source}` must say what the source says now: open or closed")
            )
        try:
            datetime.date.fromisoformat(p.seen)
        except ValueError:
            out.append(Problem(path, p.line, f"`{p.seen}` is not a date like 2026-12-04"))
        for key in (p.source, *p.elsewhere):
            if key not in ref_keys:
                out.append(Problem(path, p.line, f"problem names `{key}`, which is not a `ref` line"))
        if sg.status not in ("proved", "explained"):
            out.append(
                Problem(
                    path, p.line, "a `problem` line needs status proved or explained: only Lean settles one"
                )
            )
    return out


# A statement or a check is pasted into a Lean file. It must stay one term: no new command, no
# way out of the parentheses around it, and nothing that makes Lean trust or run something.
_LEAN_DENY = re.compile(
    r"#|:=|\b(?:import|open|def|theorem|lemma|example|instance|axiom|set_option|attribute|macro|"
    r"macro_rules|syntax|elab|run_cmd|run_elab|run_meta|initialize|builtin_initialize|unsafe|"
    r"implemented_by|extern|sorry|admit|native_decide|IO)\b"
)


# Letters Lean takes in a name that a reader could take for ASCII ones.
LOOKALIKES = "ΑΒΕΖΗΙΚΜΝΟΡΤΥΧικνορυϲϳϹϜ\u212a\u212b"  # Greek and Coptic; the Kelvin and Ångström signs


def hidden_char(text: str) -> str:
    """Why `text` holds a character a reader cannot see as it is, or "".

    Controls, zero-width and bidi characters, spaces other than " ", and combining marks:
    `"a" ≠ "a\\u200b"` reads as `"a" ≠ "a"`.
    """
    for ch in text:
        if ch not in " \n" and unicodedata.category(ch)[0] in "CZM":
            name = unicodedata.name(ch, "a control character")
            return f"U+{ord(ch):04X} ({name}) is not allowed: a reader cannot see it as it is"
    return ""


def lookalike(text: str) -> str:
    """Why a name in `text` could pass for another, or "".

    `List.sυm`, with a Greek upsilon, is a new definition that reads as `List.sum`.
    """
    for ch in text:
        if ch in LOOKALIKES or 0x1F00 <= ord(ch) <= 0x1FFF:
            return f"`{ch}` (U+{ord(ch):04X}) is not allowed: it looks like an ASCII letter"
    for part in re.findall(r"[\w'!?]+", text):
        if any(c.isascii() and c.isalpha() for c in part) and any(
            not c.isascii() and c.isalpha() for c in part
        ):
            return f"`{part}` mixes ASCII letters with other letters: use one or the other in a name"
    return ""


def unsafe_lean(text: str) -> str | None:
    """Why `text` cannot be pasted into a Lean file as one term, or None if it can."""
    m = _LEAN_DENY.search(text)
    if m:
        return f"`{m.group(0)}` is not allowed in a statement or a check"
    if why := hidden_char(text) or lookalike(text):
        return why
    # A bracket inside a string or a character would be counted below but not by Lean, so a
    # statement could close the parentheses around it: `"(" = "(") inductive …`.
    if '"' in text:
        return "a string is not allowed in a statement or a check"
    for i, ch in enumerate(text):
        if ch == "'" and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'!?")):
            return "a character literal is not allowed in a statement or a check"
    pairs = {")": "(", "]": "[", "}": "{", "⟩": "⟨"}
    stack: list[str] = []
    for ch in text:
        if ch in "([{⟨":
            stack.append(ch)
        elif ch in pairs and (not stack or stack.pop() != pairs[ch]):
            return "the brackets do not balance"
    return "the brackets do not balance" if stack else None


def load(path: str | Path) -> Semagram:
    p = Path(path)
    return parse(p.read_text(encoding="utf-8"), str(p).replace("\\", "/"))


def load_dir(directory: str | Path) -> tuple[list[Semagram], list[Problem]]:
    """Every `.sgm` under `directory`, plus problems across files (duplicate ids, dangling matches)."""
    sgs: list[Semagram] = []
    problems: list[Problem] = []
    for p in sorted(Path(directory).rglob("*.sgm")):
        try:
            sgs.append(load(p))
        except ParseError as e:
            problems.extend(e.problems)
    ids: dict[str, str] = {}
    for sg in sgs:
        if sg.id in ids:
            problems.append(Problem(sg.path or "", 0, f"id `{sg.id}` is also used by {ids[sg.id]}"))
        ids[sg.id] = sg.path or ""
        stem = Path(sg.path or "").stem
        if stem and stem != sg.id:
            problems.append(
                Problem(sg.path or "", 0, f"file name `{stem}.sgm` should match its id `{sg.id}`")
            )
    for sg in sgs:
        for m in sg.matches:
            if m.target not in ids:
                problems.append(
                    Problem(sg.path or "", m.line, f"match points at `{m.target}`, which no semagram defines")
                )
    return sgs, problems


def dump(sg: Semagram) -> str:
    """Canonical text for a semagram: headers in a fixed order, then nodes, edges, steps, matches."""
    lines = [f"semagram {sg.id}"]
    for key in HEADERS:
        if key in sg.headers:
            lines.append(f"{key}: {sg.headers[key]}")
    if sg.nodes:
        lines.append("")
        lines += [f"node {n.id} {n.kind} : {n.text}" for n in sg.nodes]
    if sg.edges:
        lines.append("")
        lines += [f"edge {e.src} -> {e.dst} {e.relation} : {e.why}" for e in sg.edges]
    if sg.steps:
        lines.append("")
        lines += [f"step {','.join(s.nodes)} : {s.text}" for s in sg.steps]
    if sg.matches:
        lines.append("")
        lines += [f"match {m.target} {m.relation} : {m.why}" for m in sg.matches]
    if sg.refs:
        lines.append("")
        lines += [f"ref {r.key} : {r.text}" for r in sg.refs]
    if sg.open_problems:
        lines.append("")
        lines += [
            f"problem {p.outcome} {p.source} {p.at_source} {p.seen}"
            + (f" after {p.after}" if p.after else "")
            + (f" also {p.also}" if p.also else "")
            + f" : {p.text}"
            for p in sg.open_problems
        ]
    if sg.checks:
        lines.append("")
        lines += [f"check {c.name} : {c.expr}" for c in sg.checks]
    return "\n".join(lines) + "\n"


_SHAPES = {
    "object": ('["', '"]'),
    "picture": ('[/"', '"/]'),
    "claim": ('{{"', '"}}'),
    "tool": ('[["', '"]]'),
    "operation": ('(["', '"])'),
    "quantity": ('(("', '"))'),
    "example": ('>"', '"]'),
    "question": ('{"', '"}'),
}


def _mermaid_text(s: str, limit: int = 60) -> str:
    s = s.replace('"', "'").replace("\n", " ")
    return s if len(s) <= limit else s[: limit - 1] + "…"


def _mermaid_id(node_id: str) -> str:
    # A prefix keeps ids like `end` or `graph` from colliding with Mermaid's keywords.
    return "n_" + node_id.replace("-", "_")


def to_mermaid(sg: Semagram) -> str:
    """A Mermaid flowchart of the graph, for people. GitHub renders it inside ```mermaid blocks."""
    lines = ["flowchart LR"]
    for n in sg.nodes:
        open_, close = _SHAPES[n.kind]
        lines.append(f"  {_mermaid_id(n.id)}{open_}{n.id}: {_mermaid_text(n.text)}{close}")
    for e in sg.edges:
        lines.append(f"  {_mermaid_id(e.src)} -->|{e.relation}| {_mermaid_id(e.dst)}")
    return "\n".join(lines)


def shape(sg: Semagram) -> list[tuple[str, str, str]]:
    """The graph with names erased: (kind of source, relation, kind of target), sorted.

    Two semagrams from different fields with overlapping shapes are candidates for a cross-match:
    the same pattern of reasoning, in other clothes. The matcher role starts from this.
    """
    kinds = {n.id: n.kind for n in sg.nodes}
    return sorted((kinds[e.src], e.relation, kinds[e.dst]) for e in sg.edges)


def shape_overlap(a: Semagram, b: Semagram) -> float:
    """Jaccard overlap of two semagrams' shapes, as multisets. 1.0 is the same shape."""
    from collections import Counter

    ca, cb = Counter(shape(a)), Counter(shape(b))
    union = sum((ca | cb).values())
    return sum((ca & cb).values()) / union if union else 0.0
