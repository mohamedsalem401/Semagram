"""A249264: Sequence of distinct least nonnegative numbers such that the
average of the first n terms is a triangular number.

Conjecture: For n > 6, a(2*n-1) = A000566(n) and a(2*n) = A000217(n).
A000566: heptagonal numbers, A000566(j) = j*(5*j-3)/2.
A000217: triangular numbers, A000217(j) = j*(j+1)/2 = 0 + 1 + ... + j.
"""

FIRST = 1


def a(n: int) -> int:
    # Greedy construction up to n.  At step k, with s the sum so far, the new
    # term x must make (s + x) / k a triangular number t*(t+1)/2, i.e.
    # x = k*t*(t+1)/2 - s.  Since x grows with t, trying t = 0, 1, 2, ... finds
    # the least such x (speed: this skips the x that cannot work).
    used = set()
    s = 0
    x = 0
    k = 1
    while k <= n:
        t = 0
        while True:
            x = k * (t * (t + 1) // 2) - s
            if x >= 0 and x not in used:
                break
            t += 1
        used.add(x)
        s += x
        k += 1
    return x


def A000217(j: int) -> int:
    return j * (j + 1) // 2


def A000566(j: int) -> int:
    return j * (5 * j - 3) // 2


def conjecture(n: int) -> tuple[int, int] | None:
    # The conjecture's own index is j, with sequence indices 2*j-1 and 2*j.
    if n % 2 == 1:
        j = (n + 1) // 2          # n = 2*j - 1
        if j <= 6:
            return None
        return a(n), A000566(j)
    j = n // 2                    # n = 2*j
    if j <= 6:
        return None
    return a(n), A000217(j)
