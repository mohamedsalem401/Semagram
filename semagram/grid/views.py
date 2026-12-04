"""Views: the ways the grid reads a target before comparing it with the bank.

A pattern is often plain in a view and hidden in the sequence: the differences of a polynomial
are a simpler polynomial, and a sequence that jumps with n mod 3 is smooth on each class. A view
is the target read one such way, as plain integers from a starting index.

Some views can be turned back: if the differences are known for every n, so is the sequence,
given its first term. Those views carry `rebuild`, and a hit in one of them describes the whole
sequence. The others (a residue of the values, one class of n) describe a property only.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

Rebuild = Callable[[list], dict[int, int]]

MODULI = (2, 3, 4, 5)
CLASSES = (2, 3)


@dataclass(frozen=True)
class View:
    name: str
    family: str
    start: int  # the index of the first value
    values: list[int]
    rebuild: Rebuild | None = None  # from this view's values, however far they go, back to the target
    seeds: int = 0  # the target's own first terms a rebuild copies rather than foretells
    # For a property: the target's index each value pins down, given the terms before it (None where
    # it pins down none). A residue of the values pins down no single term, so it has none.
    places: tuple[int | None, ...] = ()


def _until_undefined(values: list) -> list[int]:
    out = []
    for v in values:
        if v is None:
            break
        out.append(v)
    return out


def views(terms: dict[int, int]) -> list[View]:
    """Every view of a target given as consecutive terms by index."""
    if not terms:
        return []
    first = min(terms)
    t = [terms[n] for n in range(first, first + len(terms))]

    def whole(p: list) -> dict[int, int]:
        return {first + i: v for i, v in enumerate(_until_undefined(p))}

    def from_differences(p: list) -> dict[int, int]:
        out, value = {first: t[0]}, t[0]
        for i, step in enumerate(_until_undefined(p)):
            value += step
            out[first + i + 1] = value
        return out

    def from_second_differences(p: list) -> dict[int, int]:
        out = {first: t[0], first + 1: t[1]}
        for i, bend in enumerate(_until_undefined(p)):
            out[first + i + 2] = bend + 2 * out[first + i + 1] - out[first + i]
        return out

    def from_ratios(p: list) -> dict[int, int]:
        out, value = {first: t[0]}, t[0]
        for i, factor in enumerate(_until_undefined(p)):
            value *= factor
            out[first + i + 1] = value
        return out

    def from_sums(p: list) -> dict[int, int]:
        sums = _until_undefined(p)
        return {first + i: s - (sums[i - 1] if i else 0) for i, s in enumerate(sums)}

    out = [View("t(n)", "whole", first, t, whole)]
    if len(t) >= 2:
        steps = [b - a for a, b in zip(t, t[1:], strict=False)]
        out.append(View("t(n+1) - t(n)", "difference", first, steps, from_differences, 1))
        if all(a != 0 and b % a == 0 for a, b in zip(t, t[1:], strict=False)):
            ratios = [b // a for a, b in zip(t, t[1:], strict=False)]
            out.append(View("t(n+1) / t(n)", "ratio", first, ratios, from_ratios, 1))
    if len(t) >= 3:
        bends = [c - 2 * b + a for a, b, c in zip(t, t[1:], t[2:], strict=False)]
        out.append(
            View("t(n+2) - 2 t(n+1) + t(n)", "second difference", first, bends, from_second_differences, 2)
        )
    sums, total = [], 0
    for v in t:
        total += v
        sums.append(total)
    out.append(View(f"t({first}) + ... + t(n)", "sum", first, sums, from_sums))
    for m in MODULI:
        out.append(View(f"t(n) mod {m}", "mod", first, [v % m for v in t]))
    for m in CLASSES:
        for r in range(m):
            start = -((r - first) // m)  # the least i with m*i + r >= first
            at = [m * i + r for i in range(start, start + len(t)) if m * i + r in terms]
            out.append(View(f"t({m}n+{r})", "residue", start, [terms[n] for n in at], places=tuple(at)))
    # A sequence built by halving (digits in base 2, divide-and-conquer counts) is plain when its
    # value at 2n or 2n + 1 is set beside its value at n.
    for shift in (0, 1):
        both = [n for n in range(first, first + len(t)) if 2 * n + shift in terms]
        if both and both[0] == first:
            doubled = [terms[2 * n + shift] - terms[n] for n in both]
            name = "t(2n) - t(n)" if shift == 0 else "t(2n+1) - t(n)"
            pinned = tuple(2 * n + shift if 2 * n + shift > n else None for n in both)
            out.append(View(name, "doubling", first, doubled, places=pinned))
    return out
