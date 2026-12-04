"""The sketch stage: the argument in English, as a proof tree, before Lean sees it (S8).

The cycles before S8 went from the explorers' pictures straight to "pin a statement, write the
whole Lean proof", and kept only a file that passed. The argument was worked out inside each
prover, and lost when its file failed (research/lean-timing.md). So a cycle now sketches first:

1. Sketchers write the argument as a tree (`tree.py`'s format), most important step first, each
   step with its `evidence:`: by heart, small cases by hand, numbers, or a library fact.
2. A critic attacks the sketches and merges them into one tree. It keeps alternatives (`alt:`) and
   marks wrong steps `refuted:` rather than deleting them. Up to `Options.sketch_rounds` rounds,
   until it says the sketch is settled.
3. Once the statement is pinned, the steps the most rests on and that are least checked go to Lean
   first, as statements with small-case checks (`check_steps`): seconds each. A step a check
   refutes goes back to the sketchers.
4. The provers get the tree as their plan, its steps in order of `scores`.

Nothing here marks a step proved: an agent's tree may not carry `lean:`, nor the evidence only Lean
gives (`checked`, `lean`). The
tree is kept whatever the outcome, and every round is logged, so the branches can be read again
and the loop's choices measured later (H25, H26):

- `sketch/<job>.tree`: each sketcher's tree, as it wrote it, with `from:` on each node;
- `sketch.r<k>.tree`: the merged tree after round k; `sketch.tree`, the last, with the steps Lean
  checked;
- `sketch.all.tree`: every node of every sketch, each named after its sketcher: the branches no
  merge dropped;
- `sketch.jsonl`: one event a line: each sketch, each merge (what it kept, dropped, doubted and
  refuted), each round's scores beside the order written, each step Lean checked, the end.
"""

from __future__ import annotations

import json
import re
import time
from dataclasses import dataclass, field
from pathlib import Path

from . import gate, paths, tree
from .tree import Tree

TREE_RE = re.compile(r"```tree[^\n]*\n(.*?)```", re.S)
STEPS_RE = re.compile(r"```steps[^\n]*\n(.*?)```", re.S)
VERDICT_RE = re.compile(r"^[\W_]*(?:verdict[\W_]*)?(settled|revise)(?!-?\w)[\W_]*(.*)$", re.I)
# How weak each kind of evidence is: the weaker, the sooner Lean should look at the step.
WEAKNESS = {"heart": 3, "cases": 2, "numbers": 2, "library": 1, "checked": 1, "lean": 0}
DOUBTED = 2  # what a critic's doubt adds to a step's weakness
LOG = "sketch.jsonl"
FOLDER = "sketch"


def _now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%S")


def log(d: Path, event: str, key: str = "", **data) -> None:
    """One event, appended to `sketch.jsonl`: the record an analysis of the loop reads later.

    `key` names the event, so a resumed cycle, which reads its answered jobs back, logs it once.
    """
    if key and any(e["event"] == event and e.get("key") == key for e in events(d)):
        return
    line = json.dumps({"time": _now(), "event": event, "key": key, **data}, ensure_ascii=False)
    with (d / LOG).open("a", encoding="utf-8") as f:
        f.write(line + "\n")


def events(d: Path) -> list[dict]:
    p = d / LOG
    if not p.exists():
        return []
    return [json.loads(x) for x in p.read_text(encoding="utf-8").splitlines() if x.strip()]


# ---------------------------------------------------------------- reading a sketch


def _with_headers(text: str, title: str, claim: str) -> str:
    """The tree text with a title and a claim, if the agent left them out: they are ours to give."""
    lines = text.strip("\n").split("\n")
    keys = {ln.partition(":")[0].strip() for ln in lines if not ln.startswith((" ", "\t"))}
    extra = [f"{k}: {v}" for k, v in (("title", title), ("claim", claim)) if k not in keys and v]
    return "\n".join(lines[:1] + extra + lines[1:]) + "\n"


def read_tree(
    answer: str, by: str, title: str = "A sketch", claim: str = "the target"
) -> tuple[Tree | None, str]:
    """The first ```tree block of an answer as a sketch, or why not.

    Every step needs `evidence:`, and none may carry what only Lean gives: `lean:`, or evidence
    `checked` or `lean`.
    """
    blocks = TREE_RE.findall(answer)
    if not blocks:
        return None, "the answer has no ```tree block"
    try:
        t = tree.parse(_with_headers(blocks[0], title, _line(claim)), f"<{by}>")
    except tree.TreeError as e:
        return None, "its tree does not parse: " + "; ".join(e.problems[:4])
    problems = []
    if t.headers.get("lean"):
        problems.append("the tree's header has `lean:`: only Lean marks the goal proved")
    for n in steps_of(t):
        if n.lean or n.evidence_kind in tree.LOOP_ONLY:
            problems.append(
                f"step `{n.id}` claims Lean checked it: only the loop says that; cite a library fact as "
                "`evidence: library: <name>`"
            )
        elif not n.evidence:
            problems.append(f"step `{n.id}` needs `evidence:` (heart, cases, numbers or library, then what)")
    if problems:
        return None, "; ".join(problems[:4])
    for n in steps_of(t):
        n.by = n.by or by
    return t, ""


def parse_verdict(answer: str) -> tuple[str, str]:
    """The sketch critic's verdict: (`settled` | `revise` | "", what follows it)."""
    for line in [x for x in answer.splitlines() if x.strip()][:5]:
        if m := VERDICT_RE.match(line.strip()):
            return m.group(1).lower(), m.group(2).strip(" *`_").rstrip(".")
    return "", ""


def steps_of(t: Tree) -> list[tree.Node]:
    return [n for n in t.nodes.values() if n.side != "goal"]


def union(trees: dict[str, Tree], title: str, claim: str) -> Tree:
    """Every node of every sketch in one tree, each named `<job>--<node>`, so no branch is lost."""
    out = Tree("sketch-all", headers={"title": title, "claim": _line(claim)})
    for job, t in trees.items():
        for n in steps_of(t):
            nid = f"{job}--{n.id}"
            gives = [g if g == "goal" else f"{job}--{g}" for g in n.gives]
            alt = f"{job}--{n.alt}" if n.alt else ""
            out.nodes[nid] = tree.Node(
                nid,
                n.side,
                n.says,
                gives,
                n.statement,
                "",
                n.tactic,
                n.tried,
                n.evidence,
                alt,
                n.doubt,
                n.refuted,
                n.by or job,
            )
    out.nodes["goal"] = tree.Node("goal", "goal", says=_line(claim))
    return out


def credit(merged: Tree, merger: str, sources: list[Tree | None]) -> None:
    """Give a merged step the `from:` of the step it came from, where the merger left it out."""
    origin: dict[str, str] = {}
    for t in sources:
        for n in steps_of(t) if t is not None else []:
            origin.setdefault(n.id, n.by)
    for n in steps_of(merged):
        if n.by == merger and n.id in origin:
            n.by = origin[n.id]


def save(t: Tree, path: Path) -> None:
    paths.write_atomic(path, tree.to_text(t))


def saved(d: Path) -> dict[str, Tree]:
    """Every sketcher's tree the cycle has kept, by job, in every round so far."""
    out = {}
    for p in sorted((d / FOLDER).glob("*.tree")):
        try:
            out[p.stem] = tree.parse(p.read_text(encoding="utf-8"), p.name)
        except tree.TreeError:
            continue
    return out


def summary(t: Tree) -> list[dict]:
    """Each step as the log keeps it."""
    return [
        {
            "id": n.id,
            "side": n.side,
            "gives": n.gives,
            "evidence": n.evidence_kind,
            "alt": n.alt,
            "doubt": bool(n.doubt),
            "refuted": bool(n.refuted),
            "stated": bool(n.statement),
            "from": n.by,
        }
        for n in steps_of(t)
    ]


# ---------------------------------------------------------------- which step Lean looks at first


def load(t: Tree, nid: str) -> int:
    """How many nodes rest on this one: those it gives, and what they give, up to the goal."""
    seen: set[str] = set()
    todo = list(t.nodes[nid].gives)
    while todo:
        g = todo.pop()
        if g in seen or g not in t.nodes:
            continue
        seen.add(g)
        todo += t.nodes[g].gives
    return len(seen)


def scores(t: Tree) -> list[dict]:
    """The steps Lean could still check, most at stake first: (1 + load) times weakness.

    Weakness is the evidence's (by heart weakest), plus more when a critic doubts the step. A step
    that is refuted, proved, a tactic or already checked by Lean on small cases is left out. Ties keep the
    order the steps were written in.
    """
    out = []
    for written, n in enumerate(steps_of(t)):
        kind = n.evidence_kind or "heart"
        if n.refuted or n.lean or n.tactic or kind in tree.LOOP_ONLY:
            continue
        weak = WEAKNESS.get(kind, WEAKNESS["heart"]) + (DOUBTED if n.doubt else 0)
        stake = load(t, n.id)
        out.append(
            {"node": n.id, "score": (1 + stake) * weak, "load": stake, "weakness": weak, "written": written}
        )
    return sorted(out, key=lambda s: (-s["score"], s["written"]))


# ---------------------------------------------------------------- small cases in Lean


@dataclass
class Step:
    node: str
    statement: str
    checks: list[tuple[str, str]] = field(default_factory=list)


STEP_LINE = re.compile(r"^step\s+(\S+)\s*$")
CHECK_LINE = re.compile(r"^check\s+([a-z0-9][a-z0-9-]*)\s*:\s*(.+)$")


def read_steps(answer: str) -> list[Step]:
    """The steps in an answer's ```steps blocks: `step <node>`, then `statement:` and `check` lines."""
    found: list[Step] = []
    for body in STEPS_RE.findall(answer):
        current: Step | None = None
        for raw in body.splitlines():
            line = raw.strip()
            if m := STEP_LINE.match(line):
                current = Step(m.group(1), "")
                found.append(current)
            elif current is None:
                continue
            elif line.startswith("statement:"):
                current.statement = line.removeprefix("statement:").strip()
            elif m := CHECK_LINE.match(line):
                current.checks.append((m.group(1), m.group(2).strip()))
    return found


def check_steps(
    t: Tree, steps: list[Step], wanted: list[str], defs_file: str, cycle: str, work: Path
) -> list[dict]:
    """Lean's word on each wanted step: does its statement elaborate after the pinned definitions, and
    is every small-case check true? The tree is updated: a passing step gets its statement and
    `evidence: checked`, and a step whose check is false is refuted. A statement that does not
    elaborate says nothing about the argument, so its step is left as it was.
    """
    results = []
    by_node = {s.node: s for s in steps}
    for nid in wanted:
        s = by_node.get(nid)
        if s is None or nid not in t.nodes:
            results.append({"node": nid, "ok": False, "refuted": False, "detail": "no statement was given"})
            continue
        if not s.statement or not s.checks:
            detail = "a step needs a `statement:` and at least one small-case `check`"
            results.append({"node": nid, "ok": False, "refuted": False, "detail": detail})
            continue
        name = f"Semagram.Sketch.{cycle}_{nid.replace('-', '_')}"
        g = gate.statement_gate(defs_file, s.statement, s.checks, name, work / f"step-{nid}")
        refuted = not g.ok and "gives false" in g.detail
        n = t.nodes[nid]
        if g.ok:
            n.statement = s.statement
            n.evidence = f"checked: Lean decided {len(s.checks)} small-case check(s): " + ", ".join(
                c for c, _ in s.checks
            )
        elif refuted:
            n.statement = s.statement
            n.refuted = f"a small case fails in Lean: {g.detail}"
        results.append(
            {"node": nid, "ok": g.ok, "refuted": refuted, "detail": g.detail, "statement": s.statement}
        )
    return results


# ---------------------------------------------------------------- what the agents are told


def _line(text: str) -> str:
    return " ".join(text.split())


def tree_block(t: Tree) -> str:
    return "```tree\n" + tree.to_text(t).rstrip() + "\n```"


def resketch_note(merged: Tree, critic_answer: str, checked: list[dict]) -> str:
    """What a sketcher is told in a later round: the merged tree, the critic, and Lean's small cases."""
    lines = [
        "# The sketch so far",
        "",
        "The critic merged the last round's sketches into this tree. Improve it: answer the doubts, "
        "replace refuted steps with another route, and keep the alternatives that still stand.",
        "",
        tree_block(merged),
        "",
        "# The critic's answer",
        "",
        critic_answer.strip()[:6000],
    ]
    if checked:
        lines += ["", "# What Lean said about the steps it checked on small cases", ""]
        lines += [f"- `{c['node']}`: {'passed' if c['ok'] else c['detail']}" for c in checked]
    return "\n".join(lines)


def critic_note(sketches: dict[str, Tree], failed: dict[str, str], merged: Tree | None) -> str:
    lines = ["# The sketches of this round", ""]
    for job, t in sketches.items():
        lines += [f"## {job}", "", tree_block(t), ""]
    for job, why in failed.items():
        lines += [f"## {job}", "", f"(no sketch the loop could read: {why})", ""]
    if merged is not None:
        lines += ["# The merged sketch from the round before", "", tree_block(merged), ""]
    return "\n".join(lines).rstrip()


def steps_note(t: Tree, wanted: list[str], statement: str, defs: str) -> str:
    lines = [
        "# The steps to state",
        "",
        "State each of these steps of the sketch as a Lean proposition over the pinned definitions, "
        "with small-case checks. Lean will not prove them yet: it will check that each statement reads "
        "and that every check is true, so a wrong step fails in seconds.",
        "",
        *[f"- `{nid}`: {t.nodes[nid].says}" for nid in wanted],
        "",
        "# The pinned statement and its definitions",
        "",
        f"    {statement}",
        "",
        "```lean",
        defs.rstrip(),
        "```",
        "",
        "# The whole sketch",
        "",
        tree_block(t),
    ]
    return "\n".join(lines)


def plan_note(t: Tree) -> str:
    """What the provers are told: the sketch, and the order to check its steps in."""
    order = scores(t)
    stated = [n for n in steps_of(t) if n.statement and not n.refuted]
    lines = [
        "# The sketch: the argument to formalise",
        "",
        "Sketchers wrote this argument in English and a critic merged it. Use it as your plan. Steps "
        "marked `refuted:` are wrong; do not build on them. A step with `alt:` is one of two routes.",
        "",
        tree_block(t),
    ]
    if stated:
        lines += ["", "These steps are stated in Lean and true on small cases; prove them as lemmas:", ""]
        lines += [f"- `{n.id}`: `{n.statement}`" for n in stated]
    if order:
        lines += [
            "",
            "Check the rest in this order, the most at stake and least checked first, with `check_lean` "
            "as each one is done:",
            "",
            *[f"{i}. `{s['node']}`" for i, s in enumerate(order, start=1)],
        ]
    return "\n".join(lines)
