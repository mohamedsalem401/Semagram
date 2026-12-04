"""What a pattern costs to say: its length in bits, which is its bar.

A hit is strong when the bits it saves (`evidence.py`) pass the bits it takes to say which pattern
it is, plus a margin. Every pattern the grid can propose has a length in one fixed code, and
together the lengths obey Kraft's inequality (the sum of 2^-length over every pattern is at most
1). So if the terms carried no pattern, the chance that *any* hit passes its own length by the
margin is at most 2^-margin, however many patterns were tried (the union bound, weighted by
length). That is the guarantee S6's bar gave, without its cost: S6 charged every hit the size of
the whole search, so a deeper bank raised the bar of a two-term recurrence it never competed with
(research/grid-g0.md). Here a deeper bank adds long patterns and leaves the short ones' bars alone.

A pattern is said in parts, each a prefix code:

- its family: an expression from the bank, or a recurrence (1 bit);
- for an expression, the view it was found in (`views.py`), one of a fixed number;
- the term it holds from, counted from the first one shown, in Elias delta (holding from the
  start costs 1 bit, from the eighth term 8 bits);
- which one it is within its family, by a **scaler**: one way of spreading the code over sizes.

There is no one right scaler, so there are several, chosen before any run, and each pattern is
said with whichever is shortest for it, paying log2 of their number to say which. That mixture is
itself a code, so the guarantee holds. The scalers:

- **by size**: the size in Elias delta, then one of the patterns of that size;
- **small first**: the size in unary (one more bit per node or order), then one of that size;
- **flat**: one of all the patterns in the family at once, as S6's bar did for the whole search.

For an expression the size is its nodes, and "one of that size" counts the bank's distinct
sequences of exactly that many nodes that can be read from the view's first term. For a
recurrence the size is its lag and its order, from 0 (a constant) up; its coefficients cost
nothing here, because the terms that fixed them earn it no evidence.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

from . import recurrence
from .evidence import delta
from .views import CLASSES, MODULI

FAMILIES = 2  # an expression from the bank, or a recurrence
VIEW_COUNT = (
    5 + len(MODULI) + sum(CLASSES) + 2
)  # whole, differences, ratios, second differences, sums; residues; classes; doubling
SCALERS = ("by size", "small first", "flat")


@dataclass(frozen=True)
class Pattern:
    """What a hit's length is computed from."""

    kind: str  # "bank" or "recurrence"
    offset: int  # how many shown terms come before the one it holds from
    nodes: int = 0  # an expression's size
    of_size: int = 1  # the bank's sequences of exactly this size readable from the view's first term
    in_bank: int = 1  # all of the bank's sequences readable from there, up to the deepest size used
    lag: int = 0
    order: int = 0
    pairs: int = 1  # (lag, order) pairs a recurrence could have been, for this many terms


def recurrence_pairs(terms: int) -> int:
    """Every (lag, order) the recurrence scorer could try on this many terms, whatever they are."""
    count = 0
    for lag in range(1, terms // 3 + 1):
        for order in range(1, recurrence.MAX_ORDER + 1):
            if order * lag + order + 1 + recurrence.MIN_PREDICTED > terms:
                break
            count += 1
    return max(count, 1)


def by_scaler(p: Pattern) -> dict[str, float]:
    """The bits of the part that says which pattern it is, under each scaler."""
    if p.kind == "bank":
        within = math.log2(max(p.of_size, 1))
        return {
            "by size": delta(p.nodes) + within,
            "small first": p.nodes + within,
            "flat": math.log2(max(p.in_bank, 1)),
        }
    return {
        "by size": delta(p.lag) + delta(p.order + 1),
        "small first": p.lag + p.order + 1,
        "flat": math.log2(p.pairs),
    }


def length(p: Pattern) -> float:
    """The pattern's length in bits: family, view, start, and the shortest scaler plus which it was."""
    view = math.log2(VIEW_COUNT) if p.kind == "bank" else 0.0
    return (
        math.log2(FAMILIES)
        + view
        + delta(p.offset + 1)
        + min(by_scaler(p).values())
        + math.log2(len(SCALERS))
    )
