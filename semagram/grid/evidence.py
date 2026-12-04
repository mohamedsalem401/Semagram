"""How much a hit is worth: the bits it saves in writing the target's own terms down.

Evidence is measured as compression (minimum description length). Without any pattern, the
terms are written with one fixed **base code**; a pattern that foretells a term exactly saves
what that term would have cost. A hit's evidence is the sum of what it saves on the terms it
foretold, never on the terms it used to fix itself.

The base code reads the terms in order. Each is either a value seen before, priced by how often it
has come up so far, or a new value, priced by its size: the Chinese restaurant process with
concentration 1, with new values written in the Elias delta code. So:

- a new large value costs about its length in bits, and foretelling it exactly is worth that much.
  An earlier version weighed values against shuffled copies of the target, which priced every
  correct term at about log2 of the number of terms however large it was (research/grid-g0.md);
- a constant, or a residue that is nearly always 0, costs little, so matching it is worth little.
  That keeps out the false alarm the probe found in the parity of the number of divisors
  (research/grid-probe.md);
- the code is a proper one (its probabilities sum to at most 1) and gives a sequence the same
  length in any order of the same values, so a shuffled copy is written as cheaply as the target.

Scrambled copies stay as the test of false alarms (`trial.py`), not as a measure.
"""

from __future__ import annotations

import math
import random
from collections import Counter


def delta(k: int) -> int:
    """Bits of the Elias delta code for a whole number k >= 1: about log2 k + 2 log2 log2 k."""
    if k < 1:
        raise ValueError(f"Elias delta needs k >= 1, got {k}")
    n = k.bit_length()
    return n - 1 + 2 * (n.bit_length() - 1) + 1


def integer_bits(v: int) -> int:
    """Bits to write any integer with no prior: 0, -1, 1, -2, 2, ... numbered 1, 2, 3, ... in Elias delta."""
    return delta(2 * v + 1 if v >= 0 else -2 * v)


def base_costs(values: list[int]) -> list[float]:
    """The bits each term costs in the base code, given the terms before it."""
    seen: Counter[int] = Counter()
    out = []
    for i, v in enumerate(values):
        if seen[v]:
            out.append(-math.log2(seen[v] / (i + 1)))
        else:
            out.append(-math.log2(1 / (i + 1)) + integer_bits(v))
        seen[v] += 1
    return out


def scramble(terms: dict[int, int], seed: int) -> dict[int, int]:
    """The same values at shuffled places."""
    places = sorted(terms)
    values = [terms[n] for n in places]
    random.Random(seed).shuffle(values)
    return dict(zip(places, values, strict=True))
