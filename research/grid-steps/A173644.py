"""A173644: a(n) = smallest positive integer m such that n^2+7m is a square.

Conjecture: a(n) = +2*a(n-7) - a(n-14).
"""
from math import isqrt

FIRST = 1


def a(n: int) -> int:
    m = 1
    while True:
        v = n * n + 7 * m
        r = isqrt(v)
        if r * r == v:
            return m
        m += 1


def conjecture(n: int) -> tuple[int, int] | None:
    # Both a(n-7) and a(n-14) must exist: n - 14 >= FIRST.
    if n - 14 < FIRST:
        return None
    return a(n), 2 * a(n - 7) - a(n - 14)
