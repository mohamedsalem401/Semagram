"""Scan one target: every view against the bank, the recurrence scorer, then weigh and group the hits.

The target is the terms the caller chooses to show, by index. The scan also tries the target with
its first 2, 4 or 8 terms left off, because many patterns hold only "for n > 6".

Every hit carries several measures, never one score: how many terms it explains, from which n,
its bits of evidence, how many nodes it takes, how many rivals it was held against, and whether
it describes the whole sequence (and so foretells the next terms) or only a property of it. Hits
that foretell the same sequence are one **group**.

A group is strong when its bits pass a bar. There are two bars, and the difference matters:

- the **one bar** is the size of the whole search plus a margin. It is the bar walkthrough S6
  set. Every extra node in the bank raises it by about three bits for every hit, so a deeper
  bank asks more evidence of a short recurrence that it never competed with;
- the **bar by size** asks of each hit only the number of rivals as simple as itself or simpler:
  a three-node expression answers for the three-node bank. A plain pattern then needs less
  evidence than an elaborate one. It is reported beside the first and decides nothing yet.

Needs numpy, through the bank.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field

from . import evidence, nodes, recurrence
from .bank import SHORTEST, Bank
from .views import views

TRIMS = (0, 2, 4, 8)
MARGIN = 10.0


@dataclass
class Hit:
    kind: str  # "bank" or "recurrence"
    view: str
    family: str
    text: str  # the pattern, as a line a person or a prompt can read
    nodes: int
    start: int  # the first n of the target it holds from
    explained: int  # terms it accounts for, not counting any that fixed its own coefficients
    bits: float
    predicted: dict[int, int] | None = None  # the whole sequence it implies, past the known terms
    rivals: int = 0  # candidates as simple or simpler that the target was held against

    @property
    def generative(self) -> bool:
        return self.predicted is not None


@dataclass
class Group:
    hits: list[Hit]  # simplest first

    @property
    def best(self) -> Hit:
        """The hit to show: the plainest way of saying what the group says."""
        return self.hits[0]

    @property
    def bits(self) -> float:
        """The group's evidence is its strongest hit's: the views are not independent, so bits do not add."""
        return max(hit.bits for hit in self.hits)


@dataclass
class Scan:
    hits: list[Hit] = field(default_factory=list)
    bank_rows: list[int] = field(default_factory=list)  # rows of at most 1, 2, ... nodes held against, in all
    recurrences: int = 0  # (lag, order) pairs tried
    margin: float = MARGIN

    @property
    def compared(self) -> int:
        return (self.bank_rows[-1] if self.bank_rows else 0) + self.recurrences

    @property
    def bar(self) -> float:
        """The one bar: the size of the whole search, plus the margin."""
        return math.log2(max(self.compared, 1)) + self.margin

    def bar_at(self, deepest: int) -> float:
        """The one bar, had the bank stopped at `deepest` nodes."""
        rows = self.bank_rows[min(deepest, len(self.bank_rows)) - 1] if self.bank_rows else 0
        return math.log2(max(rows + self.recurrences, 1)) + self.margin

    def bar_for(self, hit: Hit) -> float:
        """The bar by size: this hit's own rivals, the margin, and a bit for the two scorers sharing it."""
        return math.log2(max(hit.rivals, 1)) + self.margin + 1

    def groups(self, last_known: int) -> list[Group]:
        """Hits that foretell the same sequence together, strongest group first."""
        by_key: dict[object, list[Hit]] = {}
        for hit in self.hits:
            by_key.setdefault(_same_sequence(hit, last_known), []).append(hit)
        out = [Group(sorted(hits, key=_plainest)) for hits in by_key.values()]
        return sorted(
            out, key=lambda g: (-round(g.bits, 6), not g.best.generative, g.best.nodes, g.best.text)
        )

    def is_strong(self, group: Group, by_size: bool = False, deepest: int | None = None) -> bool:
        if by_size:
            return any(hit.bits >= self.bar_for(hit) for hit in group.hits)
        return group.bits >= (self.bar if deepest is None else self.bar_at(deepest))

    def strong(self, last_known: int, by_size: bool = False) -> list[Group]:
        return [g for g in self.groups(last_known) if self.is_strong(g, by_size)]


def _plainest(hit: Hit) -> tuple:
    """The target itself before a view of it, then a recurrence or the fewest nodes."""
    return (hit.family != "whole", hit.nodes, hit.start, hit.text)


def _same_sequence(hit: Hit, last_known: int) -> object:
    """Two hits belong together when they foretell the same next terms; a property goes by its family."""
    if hit.predicted is None:
        return hit.family
    ahead = tuple(hit.predicted.get(n) for n in range(last_known - 3, last_known + 9))
    return ahead if any(v is not None for v in ahead[4:]) else (hit.text,)


def _bank_hits(sub: dict[int, int], bank: Bank, ahead: int, scan: Scan) -> None:
    first = min(sub)
    pool = evidence.pools(sub)
    for view in views(sub):
        if len(view.values) < SHORTEST:
            continue
        scan.bank_rows = [a + b for a, b in zip(scan.bank_rows, bank.compared(view.start), strict=True)]
        for row in bank.candidates(view.start, view.values):
            tree = bank.tree(row)
            exact = nodes.evaluate(tree, view.start + len(view.values) + ahead + 2)[view.start :]
            if exact[: len(view.values)] != view.values:
                continue  # equal on the window, but not on the terms after it
            scan.hits.append(
                Hit(
                    kind="bank",
                    view=view.name,
                    family=view.family,
                    text=f"{view.name} = {nodes.show(tree)}",
                    nodes=bank.nodes_in(row),
                    start=first,
                    explained=len(view.values),
                    bits=evidence.bits(view.values, pool.get(view.name, [])),
                    predicted=view.rebuild(exact) if view.rebuild else None,
                )
            )


def _recurrence_hits(sub: dict[int, int], ahead: int, scan: Scan) -> None:
    first = min(sub)
    values = [sub[n] for n in range(first, first + len(sub))]
    rules, tried = recurrence.find(values)
    scan.recurrences += tried
    pool = evidence.pools(sub).get("t(n)", [])
    for rule in rules:
        carried = recurrence.extend(values, rule, len(values) + ahead)
        scan.hits.append(
            Hit(
                kind="recurrence",
                view="t(n)",
                family="whole",
                text=str(rule),
                nodes=rule.order + 1,
                start=first + rule.since,
                explained=len(rule.predicted),
                bits=evidence.bits([values[i] for i in rule.predicted], pool),
                predicted={first + i: v for i, v in enumerate(carried)},
            )
        )


def scan(terms: dict[int, int], bank: Bank | None, ahead: int = 20, margin: float = MARGIN) -> Scan:
    """Every pattern the grid finds in the terms. `ahead` is how far past them each pattern is carried."""
    out = Scan(margin=margin, bank_rows=[0] * bank.depth if bank is not None else [])
    places = sorted(terms)
    for trim in TRIMS:
        sub = {n: terms[n] for n in places[trim:]}
        if len(sub) < SHORTEST:
            break
        if bank is not None:
            _bank_hits(sub, bank, ahead, out)
        _recurrence_hits(sub, ahead, out)
        if any(hit.generative for hit in out.hits):
            break  # the whole target is described; leaving terms off would only repeat it
    for hit in out.hits:
        hit.rivals = out.recurrences if hit.kind == "recurrence" else out.bank_rows[hit.nodes - 1]
    return out


def digest(found: Scan, last_known: int, limit: int = 5) -> list[str]:
    """The strongest groups as lines for a prompt: the pattern, then what stands behind it."""
    lines = []
    for group in found.strong(last_known)[:limit]:
        hit = group.best
        kind = "describes the whole sequence" if hit.generative else "a property"
        lines.append(
            f"{hit.text}  [{kind}; holds on {hit.explained} terms from n = {hit.start}; "
            f"{group.bits:.0f} bits against a bar of {found.bar:.0f}; {len(group.hits)} hit(s) agree]"
        )
    return lines
