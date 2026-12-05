"""A084068: a(1) = 1, a(2) = 2; a(2*k) = 2*a(2*k-1) - a(2*k-2),
a(2*k+1) = 4*a(2*k) - a(2*k-1).

Conjecture: a(n) = gcd(A001108(n), A001109(n)).
A001108: the numbers N such that N(N+1)/2 is a perfect square, in order.
A001109: the root of that square.
"""
from math import gcd, isqrt

FIRST = 1


def a(n: int) -> int:
    # Run the defining recurrence from a(1), a(2) up to a(n).
    if n == 1:
        return 1
    if n == 2:
        return 2
    prev = 1   # a(m-2)
    cur = 2    # a(m-1)
    m = 3
    while m <= n:
        if m % 2 == 0:
            new = 2 * cur - prev
        else:
            new = 4 * cur - prev
        prev = cur
        cur = new
        m += 1
    return cur


def square_triangular(n: int) -> tuple[int, int]:
    """The n-th N >= 1 with N(N+1)/2 a perfect square, and that square's root.

    N = 0 (root 0) is the 0-th one, so A001108(n), A001109(n) for n >= 1.
    Searches over the root r = 1, 2, 3, ...: N(N+1) = 2 r^2 forces
    N <= sqrt(2 r^2) < N + 1, so the only candidate is N = isqrt(2 r^2).
    """
    found = 0
    r = 0
    while True:
        r += 1
        big = 2 * r * r
        N = isqrt(big)
        if N * (N + 1) == big:
            found += 1
            if found == n:
                return N, r


def A001108(n: int) -> int:
    return square_triangular(n)[0]


def A001109(n: int) -> int:
    return square_triangular(n)[1]


def conjecture(n: int) -> tuple[int, int] | None:
    if n < 1:
        return None
    N, r = square_triangular(n)
    return a(n), gcd(N, r)
