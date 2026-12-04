"""How much a hit is worth: bits of evidence, measured against scrambled copies of the target.

A view that equals a bank sequence on forty terms sounds decisive, and it is not always: the
number of divisors is even at every n that is not a square, so its parity is nearly all zeros,
and a shuffled copy still "equals" a simple sequence (research/grid-probe.md).

So a hit is weighed, not counted. A **scrambled copy** keeps the target's values and shuffles
their places: the same numbers with no structure. The values a view takes on scrambled copies say
how likely each matched value was by chance, and a hit's bits are how unlikely all of them were
together. A hit is strong when its bits pass the size of the search by a margin.
"""

from __future__ import annotations

import math
import random
from collections import Counter

from .views import views

COPIES = 5


def scramble(terms: dict[int, int], seed: int) -> dict[int, int]:
    """The same values at shuffled places."""
    places = sorted(terms)
    values = [terms[n] for n in places]
    random.Random(seed).shuffle(values)
    return dict(zip(places, values, strict=True))


def pools(terms: dict[int, int]) -> dict[str, list[int]]:
    """For each view, the values it takes on scrambled copies of the target."""
    out: dict[str, list[int]] = {}
    for seed in range(COPIES):
        for view in views(scramble(terms, seed)):
            out.setdefault(view.name, []).extend(view.values)
    return out


def bits(values: list[int], pool: list[int]) -> float:
    """How unlikely these values are, in bits, if each were drawn from the pool.

    An unseen value counts as seen once, so no value is impossible and one term can never be
    worth more than the pool's size allows.
    """
    seen = Counter(pool or values)
    total = sum(seen.values()) + len(seen) + 1
    return sum(-math.log2((seen[v] + 1) / total) for v in values)
