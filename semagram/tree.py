"""Proof trees grown from both ends: `problems/<id>.tree`.

When a problem is hard, the loop keeps a tree of what would prove it. Nodes grow from both ends:

- **back** nodes grow from the goal: "what would give us this?" Each is a subgoal.
- **fwd** nodes grow from what we know: facts from the library or proved along the way.

Each node says which nodes it `gives:` (helps prove). Where a forward fact gives a backward
subgoal, the two ends have met. A node with `lean:` is proved: `verify-all` checks that the name
proves exactly the node's `statement:` with the standard axioms only, as it does for semagrams.
The goal is proved, and the tree closed, when the header's `lean:` proves the header's `goal:`.

A tree is also how a cycle sketches an argument in English before Lean sees it (`sketch.py`), so a
node may carry what that needs, and a problem's tree may keep it:

- `evidence:` why the step is believed, its kind first, then what was done, as in
  `evidence: numbers: simulated through stage 63`. The kinds, weakest first: `heart` (argued by
  heart), `cases` (small cases worked by hand), `numbers` (computed on a range), `library` (a fact
  the library states), `checked` (small cases Lean decided) and `lean` (proved). Only the loop
  writes the last two;
- `alt:` the node this one is an alternative to: either gives what the other gives;
- `doubt:` what a critic doubts about the step;
- `refuted:` why the step is wrong. A refuted node stays in the tree, so the branch can be read
  again, and counts for nothing;
- `from:` who proposed it, such as a sketcher's job id.

    tree sum-of-fourth-powers
    title: The sum of fourth powers
    claim: 1^4 + ... + n^4 = n(n + 1)(2n + 1)(3n^2 + 3n - 1) / 30
    goal: ∀ n : Nat, 30 * ... = ...
    lean: Semagram.Powers.thirty_mul_sum_fourth

    node gap back
      says: each step of the right-hand side grows by 30 (k + 1)^4
      gives: goal
      statement: ∀ k : Nat, ...
      lean: Semagram.Powers.fourth_gap

    node telescope fwd
      says: a sum of gaps is last minus first
      gives: goal
      lean: Semagram.Telescope.sumRange_sub
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

from . import paths, sgm

HEADERS = ("title", "claim", "goal", "lean", "fields", "source")
NODE_KEYS = (
    "says",
    "gives",
    "statement",
    "lean",
    "tactic",
    "tried",
    "evidence",
    "alt",
    "doubt",
    "refuted",
    "from",
)
EVIDENCE = ("heart", "cases", "numbers", "library", "checked", "lean")  # weakest first
LOOP_ONLY = ("checked", "lean")  # evidence only the loop may write, from what Lean said
SIDES = ("back", "fwd")
ID_RE = re.compile(r"^[a-z0-9][a-z0-9-]*$")


class TreeError(ValueError):
    def __init__(self, problems: list[str]):
        super().__init__("\n".join(problems))
        self.problems = problems


@dataclass
class Node:
    id: str
    side: str  # back, fwd, or goal for the root
    says: str = ""
    gives: list[str] = field(default_factory=list)
    statement: str = ""
    lean: str = ""
    tactic: str = ""  # a forward node can be a tactic that decides its kind of goal
    tried: str = ""
    evidence: str = ""  # its kind first (`EVIDENCE`), then what was done
    alt: str = ""  # the node this one is an alternative to
    doubt: str = ""
    refuted: str = ""
    by: str = ""  # `from:`, who proposed it
    line: int = 0

    @property
    def status(self) -> str:
        if self.lean:
            return "proved"
        if self.refuted:
            return "refuted"
        return "tool" if self.tactic else "stated" if self.statement else "idea"

    @property
    def evidence_kind(self) -> str:
        return self.evidence.partition(":")[0].strip().lower()

    @property
    def known(self) -> bool:
        return bool(self.lean or self.tactic)


@dataclass
class Tree:
    id: str
    headers: dict[str, str] = field(default_factory=dict)
    nodes: dict[str, Node] = field(default_factory=dict)
    path: str = ""

    @property
    def title(self) -> str:
        return self.headers.get("title", self.id)

    @property
    def goal(self) -> Node:
        return self.nodes["goal"]

    @property
    def status(self) -> str:
        return "closed" if self.goal.lean else "open"

    def premises(self, nid: str) -> list[Node]:
        return [n for n in self.nodes.values() if nid in n.gives]

    def alternatives(self, nid: str) -> list[Node]:
        """The node and every node that is an alternative to it, or that it is an alternative to."""
        n = self.nodes[nid]
        group = {nid, n.alt} if n.alt else {nid}
        group |= {m.id for m in self.nodes.values() if m.alt in group}
        return [self.nodes[g] for g in group if g in self.nodes]

    def met(self) -> list[str]:
        """Back nodes not yet proved whose premises all are: ready to be put together.

        A refuted premise counts for nothing, and a premise is known when it or an alternative is.
        """
        return [
            n.id
            for n in self.nodes.values()
            if n.side in ("back", "goal")
            and not n.lean
            and (ps := [p for p in self.premises(n.id) if not p.refuted])
            and all(any(a.known for a in self.alternatives(p.id)) for p in ps)
        ]


def parse(text: str, path: str = "") -> Tree:
    problems: list[str] = []
    lines = text.splitlines()
    first = next((i for i, ln in enumerate(lines) if ln.strip()), None)
    m = re.match(r"^tree\s+(\S+)\s*$", lines[first]) if first is not None else None
    if not m:
        raise TreeError([f"{path}:1: the first line must be `tree <id>`"])
    tree = Tree(m.group(1), path=path)
    current: Node | None = None
    for i, raw in enumerate(lines[first + 1 :], start=first + 2):
        if not raw.strip() or raw.lstrip().startswith("#"):
            continue
        if raw.startswith((" ", "\t")):
            key, sep, value = raw.strip().partition(":")
            if current is None or not sep or key not in NODE_KEYS:
                problems.append(f"{path}:{i}: expected `  <{'|'.join(NODE_KEYS)}>: ...` under a node")
                continue
            value = value.strip()
            if key == "gives":
                current.gives = [g.strip() for g in value.split(",") if g.strip()]
            else:
                setattr(current, "by" if key == "from" else key, value)
            continue
        if m := re.match(r"^node\s+(\S+)\s+(\S+)\s*$", raw):
            nid, side = m.groups()
            if not ID_RE.match(nid) or nid == "goal":
                problems.append(
                    f"{path}:{i}: node id `{nid}` must be lowercase words joined by hyphens, not `goal`"
                )
            if side not in SIDES:
                problems.append(f"{path}:{i}: node side `{side}` is not one of: {', '.join(SIDES)}")
            if nid in tree.nodes:
                problems.append(f"{path}:{i}: node `{nid}` is defined twice")
            current = tree.nodes[nid] = Node(nid, side, line=i)
            continue
        key, sep, value = raw.partition(":")
        if sep and key.strip() in HEADERS and current is None:
            tree.headers[key.strip()] = value.strip()
            continue
        problems.append(f"{path}:{i}: not a header, a `node` line or an indented node field")
    h = tree.headers
    tree.nodes["goal"] = Node(
        "goal", "goal", says=h.get("claim", ""), statement=h.get("goal", ""), lean=h.get("lean", "")
    )
    problems += validate(tree)
    if problems:
        raise TreeError(problems)
    return tree


def validate(tree: Tree) -> list[str]:
    out: list[str] = []
    where = tree.path or tree.id
    for key in ("title", "claim"):
        if not tree.headers.get(key):
            out.append(f"{where}: missing `{key}:`")
    for n in tree.nodes.values():
        at = f"{where}:{n.line}" if n.line else where
        if n.side != "goal" and not n.says:
            out.append(f"{at}: node `{n.id}` needs `says:`, in words")
        if n.side != "goal" and not n.gives:
            out.append(f"{at}: node `{n.id}` gives nothing: say which node it helps prove")
        for g in n.gives:
            if g not in tree.nodes:
                out.append(f"{at}: node `{n.id}` gives `{g}`, which is not a node")
            if g == n.id:
                out.append(f"{at}: node `{n.id}` gives itself")
        if n.lean and not sgm.LEAN_NAME_RE.match(n.lean):
            out.append(f"{at}: `{n.lean}` is not a Lean declaration name")
        if n.lean and not n.statement and n.side != "fwd":
            out.append(f"{at}: node `{n.id}` has `lean:` but no `statement:` for it to prove")
        if n.tactic and n.side != "fwd":
            out.append(f"{at}: node `{n.id}`: only a forward node can be a tactic")
        if n.statement and (why := sgm.unsafe_lean(n.statement)):
            out.append(f"{at}: {why}")
        if n.evidence and n.evidence_kind not in EVIDENCE:
            out.append(
                f"{at}: node `{n.id}`: evidence starts with one of {', '.join(EVIDENCE)}, then a colon"
            )
        if n.alt and (n.alt not in tree.nodes or n.alt == n.id):
            out.append(f"{at}: node `{n.id}` is an alternative to `{n.alt}`, which is not another node")
    return out


def to_text(tree: Tree) -> str:
    """The tree in its own format, headers first and nodes in their order: `parse` reads it back."""
    out = [f"tree {tree.id}"]
    out += [f"{k}: {tree.headers[k]}" for k in HEADERS if tree.headers.get(k)]
    for n in tree.nodes.values():
        if n.side == "goal":
            continue
        out += ["", f"node {n.id} {n.side}"]
        for key in NODE_KEYS:
            value = ", ".join(n.gives) if key == "gives" else getattr(n, "by" if key == "from" else key)
            if value:
                out.append(f"  {key}: {_one_line(value)}")
    return "\n".join(out) + "\n"


def _one_line(text: str) -> str:
    return " ".join(text.split())


def load(path: Path) -> Tree:
    return parse(
        path.read_text(encoding="utf-8"),
        str(path.relative_to(paths.root())) if path.is_absolute() else str(path),
    )


def folder() -> Path:
    return paths.root() / "problems"


def load_all() -> tuple[list[Tree], list[str]]:
    trees, problems = [], []
    if not folder().is_dir():
        return trees, problems
    for p in sorted(folder().glob("*.tree")):
        try:
            t = parse(p.read_text(encoding="utf-8"), f"problems/{p.name}")
        except TreeError as e:
            problems += e.problems
            continue
        if t.id != p.stem:
            problems.append(f"problems/{p.name}: the tree is called `{t.id}`; the file must be `{t.id}.tree`")
        trees.append(t)
    return trees, problems


def _label(text: str) -> str:
    text = text.replace('"', "'")
    return text if len(text) <= 90 else text[:87] + "..."


def to_mermaid(tree: Tree) -> str:
    """Forward facts at the bottom, the goal at the top: the two ends grow toward each other."""
    out = ["flowchart BT"]
    back = [n for n in tree.nodes.values() if n.side in ("back", "goal")]
    fwd = [n for n in tree.nodes.values() if n.side == "fwd"]
    for title, group in (("From the goal, backward", back), ("From what we know, forward", fwd)):
        if not group:
            continue
        out.append(f'  subgraph {"g_back" if group is back else "g_fwd"} ["{title}"]')
        for n in group:
            text = n.says if n.side != "goal" else f"GOAL: {tree.headers.get('claim', '')}"
            out.append(f'    t_{n.id.replace("-", "_")}["{_label(text)}"]:::{n.status}')
        out.append("  end")
    for n in tree.nodes.values():
        for g in n.gives:
            out.append(f"  t_{n.id.replace('-', '_')} --> t_{g.replace('-', '_')}")
    out += [
        "  classDef proved fill:#e3eee9,stroke:#2f5d50,color:#1d1c1a",
        "  classDef stated fill:#e8ecf6,stroke:#4a5f8a,color:#1d1c1a",
        "  classDef tool fill:#e3eee9,stroke:#2f5d50,color:#1d1c1a,stroke-dasharray:2 2",
        "  classDef idea fill:#f6f1e3,stroke:#9a7b2f,color:#1d1c1a,stroke-dasharray:4 3",
        "  classDef refuted fill:#f3e6e3,stroke:#8a4a3f,color:#6b6862,stroke-dasharray:1 3",
    ]
    return "\n".join(out)


def to_json(tree: Tree) -> dict:
    return {
        "id": tree.id,
        "title": tree.title,
        "claim": tree.headers.get("claim", ""),
        "goal": tree.headers.get("goal", ""),
        "lean": tree.headers.get("lean", ""),
        "fields": [f.strip() for f in tree.headers.get("fields", "").split(",") if f.strip()],
        "source": tree.headers.get("source", ""),
        "status": tree.status,
        "met": tree.met(),
        "nodes": [
            {
                "id": n.id,
                "side": n.side,
                "says": n.says,
                "gives": n.gives,
                "statement": n.statement,
                "lean": n.lean,
                "tactic": n.tactic,
                "tried": n.tried,
                "evidence": n.evidence,
                "alt": n.alt,
                "doubt": n.doubt,
                "refuted": n.refuted,
                "from": n.by,
                "status": n.status,
            }
            for n in tree.nodes.values()
        ],
        "mermaid": to_mermaid(tree),
        "file": f"problems/{tree.id}.tree",
    }
