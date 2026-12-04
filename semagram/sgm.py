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

    node odds picture : the odd numbers 1, 3, 5, ... as L-shaped layers of dots
    node square picture : an n by n square of dots
    edge odds -> square builds : each L wraps the k by k square into a (k+1) by (k+1) one
    step odds : start from one dot, the first odd number
    match gauss-sum same-shape : both stack layers into a shape whose area is easy to count

Lines starting with `#` are comments. Everything after ` : ` on a line is free prose.
"""

from __future__ import annotations

import re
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

HEADERS = ("title", "claim", "fields", "status", "lean", "source", "level", "author")
REQUIRED_HEADERS = ("title", "claim", "status")

LEVELS = ("fact", "tool", "method", "theory")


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
class Semagram:
    id: str
    headers: dict[str, str] = field(default_factory=dict)
    nodes: list[Node] = field(default_factory=list)
    edges: list[Edge] = field(default_factory=list)
    steps: list[Step] = field(default_factory=list)
    matches: list[Match] = field(default_factory=list)
    path: str | None = None

    @property
    def title(self) -> str:
        return self.headers.get("title", self.id)

    @property
    def status(self) -> str:
        return self.headers.get("status", "idea")

    @property
    def lean(self) -> list[str]:
        raw = self.headers.get("lean", "")
        return [n.strip() for n in raw.split(",") if n.strip()]

    @property
    def fields(self) -> list[str]:
        raw = self.headers.get("fields", "")
        return [f.strip() for f in raw.split(",") if f.strip()]

    def node(self, node_id: str) -> Node | None:
        return next((n for n in self.nodes if n.id == node_id), None)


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
            "`node`, `edge`, `step` or `match`",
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
    for name in sg.lean:
        if not LEAN_NAME_RE.match(name):
            out.append(Problem(path, 0, f"`{name}` is not a Lean declaration name"))
    if status in ("stated", "proved", "explained") and not sg.lean:
        out.append(Problem(path, 0, f"status `{status}` needs a `lean:` declaration to check"))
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
