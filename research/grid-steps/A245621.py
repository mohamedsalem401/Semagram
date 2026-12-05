"""A245621: Sequence of distinct least nonnegative numbers such that the
average of the first n terms is a cube.

Conjecture: a(2*n+1) = n^3, a(2*n) = 7*n^3 - 9*n^2 + 5*n - 1.
"""

FIRST = 1


def a(n: int) -> int:
    # Greedy construction up to n.  At step k, with s the sum so far, the new
    # term x must make (s + x) / k a cube c^3, i.e. x = k*c^3 - s.  Since x grows
    # with c, trying c = 0, 1, 2, ... finds the least such x (speed: this skips
    # the x that cannot work instead of testing each one).
    used = set()
    s = 0
    x = 0
    k = 1
    while k <= n:
        c = 0
        while True:
            x = k * c * c * c - s
            if x >= 0 and x not in used:
                break
            c += 1
        used.add(x)
        s += x
        k += 1
    return x


def conjecture(n: int) -> tuple[int, int] | None:
    if n < FIRST:
        return None
    if n % 2 == 1:
        j = (n - 1) // 2          # n = 2*j + 1
        return a(n), j ** 3
    j = n // 2                    # n = 2*j
    return a(n), 7 * j ** 3 - 9 * j ** 2 + 5 * j - 1
