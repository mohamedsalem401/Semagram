"""Scan one target: every view against the bank, the recurrence scorer, then weigh and group the hits.

The target is the terms the caller chooses to show, by index. The scan also tries the target with
its first few terms left off (`TRIMS`), because many patterns hold only "for n > 6"; where a
pattern starts is part of what it costs to say, so a late start is allowed and priced.

Every hit carries several measures, never one score: how many terms it explains, from which n,
the bits it saves in writing the target down (`evidence.py`), the bits it takes to say
(`lengths.py`), how many nodes it takes, and whether it describes the whole sequence (and so
foretells the next terms) or only a property of it. Hits that foretell the same sequence are one
**group**.

A hit is strong when it saves more than it costs by the margin: `bits - length >= margin`. Its
bar is its own length, not the size of the whole search, so a deeper bank does not raise the bar
of a short pattern. Groups are ranked by what their best hit saves beyond its length.

Needs numpy, through the bank.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from . import evidence, lengths, nodes, recurrence
from .bank import SHORTEST, Bank
from .clock import Clock
from .lengths import Pattern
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
    explained: int  # terms it saves bits on: none that fixed its own coefficients or seeded a view
    bits: float  # the bits it saves in writing those terms down
    predicted: dict[int, int] | None = None  # the whole sequence it implies, past the known terms
    offset: int = 0  # shown terms before the one it holds from
    rows: list[int] = field(
        default_factory=list
    )  # an expression's rivals: bank rows of at most 1, 2, ... nodes
    lag: int = 0
    order: int = 0
    pairs: int = 1  # the (lag, order) a recurrence could have been, for the terms it saw

    @property
    def generative(self) -> bool:
        return self.predicted is not None

    def pattern(self, deepest: int | None = None) -> Pattern:
        """What its length is computed from; `deepest` asks it of a bank that stopped at that many nodes."""
        if self.kind == "recurrence":
            return Pattern("recurrence", self.offset, lag=self.lag, order=self.order, pairs=self.pairs)
        rows = self.rows[: deepest or len(self.rows)]
        of_size = rows[self.nodes - 1] - (rows[self.nodes - 2] if self.nodes > 1 else 0)
        return Pattern("bank", self.offset, nodes=self.nodes, of_size=of_size, in_bank=rows[-1])

    def length(self, deepest: int | None = None) -> float:
        """The bits it takes to say this pattern: its bar, before the margin."""
        return lengths.length(self.pattern(deepest))

    def net(self, deepest: int | None = None) -> float:
        """What it saves beyond what it costs to say."""
        return self.bits - self.length(deepest)


@dataclass
class Group:
    hits: list[Hit]  # simplest first

    @property
    def best(self) -> Hit:
        """The hit to show: the plainest way of saying what the group says."""
        return self.hits[0]

    def net(self, deepest: int | None = None) -> float:
        """The group's strength is its strongest hit's: the views are not independent, so bits do not add."""
        return max(hit.net(deepest) for hit in self.hits)

    @property
    def strongest(self) -> Hit:
        return max(self.hits, key=lambda hit: hit.net())


@dataclass
class Scan:
    hits: list[Hit] = field(default_factory=list)
    margin: float = MARGIN

    def groups(self, last_known: int, deepest: int | None = None) -> list[Group]:
        """Hits that foretell the same sequence together, strongest group first."""
        by_key: dict[object, list[Hit]] = {}
        for hit in self.hits:
            by_key.setdefault(_same_sequence(hit, last_known), []).append(hit)
        out = [Group(sorted(hits, key=_plainest)) for hits in by_key.values()]
        return sorted(
            out, key=lambda g: (-round(g.net(deepest), 6), not g.best.generative, g.best.nodes, g.best.text)
        )

    def is_strong(self, group: Group, deepest: int | None = None) -> bool:
        return group.net(deepest) >= self.margin

    def strong(self, last_known: int, deepest: int | None = None) -> list[Group]:
        return [g for g in self.groups(last_known, deepest) if self.is_strong(g, deepest)]


def _plainest(hit: Hit) -> tuple:
    """The target itself before a view of it, then a recurrence or the fewest nodes."""
    return (hit.family != "whole", hit.nodes, hit.start, hit.text)


def _same_sequence(hit: Hit, last_known: int) -> object:
    """Two hits belong together when they foretell the same next terms; a property goes by its family."""
    if hit.predicted is None:
        return hit.family
    ahead = tuple(hit.predicted.get(n) for n in range(last_known - 3, last_known + 9))
    return ahead if any(v is not None for v in ahead[4:]) else (hit.text,)


def _saved(costs: dict[int, float], places: list[int]) -> float:
    return sum(costs[n] for n in places)


def _bank_hits(
    sub: dict[int, int],
    bank: Bank,
    ahead: int,
    out: Scan,
    clock: Clock,
    costs: dict[int, float],
    shown_first: int,
) -> None:
    first = min(sub)
    for view in views(sub):
        if len(view.values) < SHORTEST:
            continue
        rows = bank.compared(view.start)
        for row in bank.candidates(view.start, view.values):
            with clock.stage("scan: exact checks of bank candidates"):
                tree = bank.tree(row)
                exact = nodes.evaluate(tree, view.start + len(view.values) + ahead + 2)[view.start :]
            if exact[: len(view.values)] != view.values:
                continue  # equal on the window, but not on the terms after it
            predicted = view.rebuild(exact) if view.rebuild else None
            if predicted is not None:
                places = [n for n in sub if n >= first + view.seeds and predicted.get(n) == sub[n]]
                saved = _saved(costs, places)
            elif view.places:
                # A property that pins terms down (t(2n) beside t(n), one class of n) saves what
                # those terms of the target would have cost.
                places = [n for n in view.places if n is not None and n in costs]
                saved = _saved(costs, places)
            else:
                # A residue pins no term down; it saves at most what the residues themselves cost.
                places = list(range(len(view.values)))
                saved = sum(evidence.base_costs(view.values))
            out.hits.append(
                Hit(
                    kind="bank",
                    view=view.name,
                    family=view.family,
                    text=f"{view.name} = {nodes.show(tree)}",
                    nodes=bank.nodes_in(row),
                    start=first,
                    explained=len(places),
                    bits=saved,
                    predicted=predicted,
                    offset=first - shown_first,
                    rows=rows,
                )
            )


def _recurrence_hits(
    sub: dict[int, int], ahead: int, out: Scan, clock: Clock, costs: dict[int, float], shown_first: int
) -> None:
    first = min(sub)
    values = [sub[n] for n in range(first, first + len(sub))]
    with clock.stage("scan: recurrences"):
        rules, _ = recurrence.find(values)
    pairs = lengths.recurrence_pairs(len(values))
    for rule in rules:
        with clock.stage("scan: carry recurrences on"):
            carried = recurrence.extend(values, rule, len(values) + ahead)
        out.hits.append(
            Hit(
                kind="recurrence",
                view="t(n)",
                family="whole",
                text=str(rule),
                nodes=rule.order + 1,
                start=first + rule.since,
                explained=len(rule.predicted),
                bits=_saved(costs, [first + i for i in rule.predicted]),
                predicted={first + i: v for i, v in enumerate(carried)},
                offset=first + rule.since - shown_first,
                lag=rule.lag,
                order=rule.order,
                pairs=pairs,
            )
        )


def scan(
    terms: dict[int, int],
    bank: Bank | None,
    ahead: int = 20,
    margin: float = MARGIN,
    clock: Clock | None = None,
) -> Scan:
    """Every pattern the grid finds in the terms. `ahead` is how far past them each pattern is carried.

    `clock` keeps the time of each stage; the bank's look-ups are kept on the bank's own clock.
    """
    clock = clock or Clock()
    out = Scan(margin=margin)
    places = sorted(terms)
    with clock.stage("scan: base code of the shown terms"):
        costs = dict(zip(places, evidence.base_costs([terms[n] for n in places]), strict=True))
    for trim in TRIMS:
        sub = {n: terms[n] for n in places[trim:]}
        if len(sub) < SHORTEST:
            break
        if bank is not None:
            _bank_hits(sub, bank, ahead, out, clock, costs, places[0])
        _recurrence_hits(sub, ahead, out, clock, costs, places[0])
    return out


def most_saved(terms: dict[int, int]) -> float:
    """The most any pattern could save on these terms: all of them, after the first."""
    places = sorted(terms)
    return sum(evidence.base_costs([terms[n] for n in places])[1:])


def digest(found: Scan, last_known: int, limit: int = 5) -> list[str]:
    """The strongest groups as lines for a prompt: the pattern, then what stands behind it."""
    lines = []
    for group in found.strong(last_known)[:limit]:
        hit = group.best
        kind = "describes the whole sequence" if hit.generative else "a property"
        lines.append(
            f"{hit.text}  [{kind}; holds on {hit.explained} terms from n = {hit.start}; "
            f"saves {group.strongest.bits:.0f} bits and takes {group.strongest.length():.0f} to say; "
            f"{len(group.hits)} hit(s) agree]"
        )
    return lines
