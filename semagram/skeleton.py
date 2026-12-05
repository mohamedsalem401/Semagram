"""A proof's plan, checked by Lean before its steps are proved: the pinned statement from stated holes.

A prover with an argument of several steps can ask Lean whether the steps are enough before it proves
any of them (`check_skeleton`, served by `leantool.py`). It states each step as a **hole**: one
proposition over the pinned definitions, with small-case checks, in the steps stage's format. Then it
writes the **skeleton**, a theorem that the holes imply the pinned statement:

    theorem <pinned name>_skeleton : (H₁) → (H₂) → … → (pinned statement)

That is an ordinary theorem with no `sorry`, so the gate judges it as it judges any proof, against a
statement the loop builds from the holes. Nothing in the trust model changes: there is no mode that
lets an unproved lemma through, here or anywhere. Each hole is checked as the steps stage checks a
step: it must elaborate after the pinned definitions, and a small case that gives `false` refutes it
in seconds. Once every hole is proved as `<pinned name>_hole_<id>`, the pinned theorem is one line,
`<pinned name>_skeleton <pinned name>_hole_a …`, and the final file goes through the gate as always.

The check is advisory, like `check_lean`. A skeleton is only as good as its holes: a false hole makes
any skeleton easy, and its small cases are what stand behind it. In C013, the one cycle whose provers
could run Lean, the first try of two of its three provers was a file with `sorry` stubs, which the
gate must refuse; this is the same plan, asked in a form the gate can answer.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

from . import cycle, gate, sketch

MAX_HOLES = 8  # more than this is a proof written out, not a plan: group the small steps
HOLE_ID = re.compile(r"[A-Za-z][A-Za-z0-9_-]{0,40}")


@dataclass
class Hole:
    id: str
    statement: str
    ok: bool  # it elaborates and every small-case check is true
    refuted: bool  # a small-case check gave `false`
    detail: str


@dataclass
class Result:
    problems: list[str] = field(default_factory=list)  # why nothing was asked of Lean
    holes: list[Hole] = field(default_factory=list)
    gate: gate.Gate | None = None  # the skeleton theorem's verdict; None when it was not checked

    @property
    def joined(self) -> bool:
        """Lean checked that the pinned statement follows from the holes."""
        return self.gate is not None and self.gate.ok

    @property
    def refuted(self) -> list[str]:
        return [h.id for h in self.holes if h.refuted]

    @property
    def ok(self) -> bool:
        return self.joined and not self.refuted and not self.problems


def read_holes(text: str) -> list[sketch.Step]:
    """The holes, written as the steps stage writes steps: fenced or not."""
    body = "\n".join(line for line in text.splitlines() if not line.strip().startswith("```"))
    return sketch.read_steps(f"```steps\n{body}\n```")


def hole_name(pin: gate.Pin, hole_id: str) -> str:
    return f"{pin.name}_hole_{hole_id.replace('-', '_')}"


def skeleton_name(pin: gate.Pin) -> str:
    return f"{pin.name}_skeleton"


def statement(pin: gate.Pin, holes: list[sketch.Step]) -> str:
    """What the skeleton theorem must prove: each hole, in order, implies the pinned statement."""
    return " → ".join([f"({h.statement})" for h in holes] + [f"({pin.statement})"])


def skeleton_pin(pin: gate.Pin, holes: list[sketch.Step]) -> gate.Pin:
    """The pin the skeleton is judged against: built by the loop, from statements Lean has read."""
    return gate.Pin(statement(pin, holes), [], skeleton_name(pin), "the skeleton", pin.claim, pin.defs)


def problems(holes: list[sketch.Step], pin: gate.Pin) -> list[str]:
    """Why the holes cannot be asked of Lean as they are; [] when they can."""
    if not holes:
        return ["no hole was given: write `step <id>`, then `statement:` and one or more `check` lines"]
    found = []
    if len(holes) > MAX_HOLES:
        found.append(f"{len(holes)} holes, at most {MAX_HOLES}: a skeleton is a plan; group the small steps")
    seen: set[str] = set()
    pinned = " ".join(pin.statement.split())
    for h in holes:
        if not HOLE_ID.fullmatch(h.node):
            found.append(f"`{h.node}` is not a hole id: a letter, then letters, digits, `-` or `_`")
        elif h.node.replace("-", "_") in seen:
            found.append(f"hole `{h.node}` is given twice")
        seen.add(h.node.replace("-", "_"))
        if not h.statement or not h.checks:
            found.append(f"hole `{h.node}` needs a `statement:` and at least one small-case `check`")
        elif " ".join(h.statement.split()) == pinned:
            found.append(f"hole `{h.node}` is the pinned statement itself: a skeleton must split it")
    return found


def check(code: str, holes_text: str, pin: gate.Pin, work: Path) -> Result:
    """Each hole on its small cases; then, if every hole reads and holds, the skeleton theorem in `code`."""
    holes = read_holes(holes_text)
    if found := problems(holes, pin):
        return Result(problems=found)
    defs = cycle.defs_file(pin)
    checked = []
    for h in holes:
        g = gate.statement_gate(defs, h.statement, h.checks, hole_name(pin, h.node), work / f"hole-{h.node}")
        refuted = not g.ok and "gives false" in g.detail
        checked.append(Hole(h.node, h.statement, g.ok, refuted, g.detail))
    if not all(h.ok for h in checked):
        return Result(holes=checked)
    return Result(holes=checked, gate=gate.proof_gate(code, skeleton_pin(pin, holes), work / "skeleton"))


def answer(r: Result, pin: gate.Pin, holes_text: str, tried: str) -> str:
    """What the prover reads back: each hole's standing, the skeleton's verdict, and what to do next."""
    if r.problems:
        return "\n".join(["Not checked:", "", *[f"- {p}" for p in r.problems], "", tried])
    holes = read_holes(holes_text)
    lines = ["Each hole, after the pinned definitions, on its small cases:", ""]
    for h in r.holes:
        if h.ok:
            lines.append(f"- `{h.id}`: reads, and its small-case checks are true.")
        elif h.refuted:
            lines.append(f"- `{h.id}`: refuted on a small case, so no skeleton through it closes: {h.detail}")
        else:
            lines.append(f"- `{h.id}`: does not read: {h.detail}")
    skeleton = skeleton_name(pin)
    if r.gate is None:
        lines += ["", "The skeleton was not checked: every hole must read and hold on its small cases first."]
    elif r.gate.ok:
        names = [hole_name(pin, h.node) for h in holes]
        lines += [
            "",
            f"Joined: Lean checked that the pinned statement follows from these {len(holes)} holes "
            f"(`{skeleton}`, with no `sorry`, on the standard axioms).",
            "",
            "Now prove each hole as a theorem of its own, and check each with `check_lean` as it is done "
            "(a file without the pinned theorem is refused only for that, once the rest compiles):",
            "",
            *[f"    theorem {n} : {h.statement} := ..." for n, h in zip(names, holes, strict=True)],
            "",
            "Then end the file with the pinned theorem, from the skeleton:",
            "",
            f"    theorem {pin.name} : {pin.statement} :=",
            f"      {skeleton} {' '.join(names)}",
            "",
            "A skeleton is only as good as its holes: a false hole makes any skeleton easy, so its small "
            "cases are what stand behind each one.",
        ]
    else:
        lines += ["", f"Not joined: {r.gate.detail}"]
        if len(r.gate.errors) > 1:
            lines += ["", "Lean's errors, by line of your file:", "", *r.gate.errors[:8]]
        lines += ["", f"The skeleton theorem must be `{skeleton}`, proving exactly:", ""]
        lines.append(f"    {statement(pin, holes)}")
    return "\n".join([*lines, "", tried])
