"""A249265: Sequence of distinct least nonnegative numbers such that the
average of the first n terms is a Fibonacci number.

Conjecture: a(n) = 2*a(n-2) + a(n-4) - 2*a(n-6) - a(n-8) for n > 15.
"""

FIRST = 1


def a(n: int) -> int:
    # Greedy construction up to n.  At step k, with s the sum so far, the new
    # term x must make (s + x) / k a Fibonacci number f, i.e. x = k*f - s.
    # Since x grows with f, trying f = 0, 1, 1, 2, 3, 5, ... in order finds the
    # least such x (speed: the terms grow exponentially, so testing every x
    # is out of reach).
    used = set()
    s = 0
    x = 0
    k = 1
    while k <= n:
        f = 0
        g = 1
        while True:
            x = k * f - s
            if x >= 0 and x not in used:
                break
            h = f + g
            f = g
            g = h
        used.add(x)
        s += x
        k += 1
    return x


def conjecture(n: int) -> tuple[int, int] | None:
    if n <= 15:
        return None
    return a(n), 2 * a(n - 2) + a(n - 4) - 2 * a(n - 6) - a(n - 8)
