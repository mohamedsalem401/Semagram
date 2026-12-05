"""The grid on the standard Collatz sequences, and a check of its whole-sequence claims.

Run from the repository root: `python research/grid-collatz.py [depth]` (needs numpy; a 7-node
bank takes about a minute). It computes each sequence here, scans it, prints the digest, and
tests every rule that claims to describe the whole sequence on terms the scan never saw. The
record of a run is research/grid-collatz.md.
"""

import re
import sys
from fractions import Fraction
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.setrecursionlimit(100_000)

from semagram.grid import bank, scan  # noqa: E402

SHOWN = 200  # terms of each sequence in n that the scan sees
CHECKED = 2000  # a whole-sequence rule is then tried on the terms up to this one


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


@cache
def counts(n: int) -> tuple[int, int, int]:
    """Halving steps, tripling steps and the highest point on the way to 1."""
    if n == 1:
        return (0, 0, 1)
    h, t, top = counts(step(n))
    return (h + (n % 2 == 0), t + (n % 2 == 1), max(top, n))


def dropping(n: int) -> int:
    """Steps until the trajectory first goes below n."""
    k, x = 0, n
    while True:
        x, k = step(x), k + 1
        if x < n:
            return k


def levels(deepest: int) -> list[set[int]]:
    """The numbers that take exactly k steps to reach 1, for k = 0 .. deepest."""
    level, out = {1}, [{1}]
    for _ in range(deepest):
        level = {2 * x for x in level} | {(x - 1) // 3 for x in level if x % 6 == 4 and x > 4}
        out.append(level)
    return out


def records(limit: int) -> tuple[list[int], list[int]]:
    """The starts below limit that set a record for steps, and for the highest point."""
    most, top, by_steps, by_top = -1, -1, [], []
    for n in range(1, limit):
        h, t, peak = counts(n)
        if h + t > most:
            most = h + t
            by_steps.append(n)
        if peak > top:
            top = peak
            by_top.append(n)
    return by_steps, by_top


IN_N = {  # sequences that can be computed for any n, so a whole-sequence rule can be checked
    "A006577 steps to reach 1": (1, lambda n: sum(counts(n)[:2])),
    "A006666 halving steps": (1, lambda n: counts(n)[0]),
    "A006667 tripling steps": (1, lambda n: counts(n)[1]),
    "A025586 highest point": (1, lambda n: counts(n)[2]),
    "dropping time of n": (2, dropping),
    "A060445 dropping time of 2n+1": (1, lambda n: dropping(2 * n + 1)),
}


def rule(text: str) -> tuple[dict[int, Fraction], Fraction]:
    """The lags, coefficients and constant of a rule `t(n) = c1 t(n-l1) + ... + c`."""
    rhs = text.split("=", 1)[1].replace(" ", "")
    coefficients = {}
    for sign, c, lag in re.findall(r"([+-]?)([0-9/]*)t\(n-(\d+)\)", rhs):
        value = Fraction(c) if c else Fraction(1)
        coefficients[int(lag)] = -value if sign == "-" else value
    rest = re.sub(r"[+-]?[0-9/]*t\(n-\d+\)", "", rhs)
    return coefficients, Fraction(rest) if rest else Fraction(0)


def check(name: str, text: str) -> str:
    start, f = IN_N[name]
    coefficients, constant = rule(text)
    terms = {n: f(n) for n in range(start, CHECKED + 1)}
    unseen = range(SHOWN + 1, CHECKED + 1)
    wrong = [
        n for n in unseen if sum(c * terms[n - k] for k, c in coefficients.items()) + constant != terms[n]
    ]
    first = f" (first: {', '.join(str(n) for n in wrong[:6])})" if wrong else ""
    return f"on n = {SHOWN + 1} to {CHECKED}, wrong for {len(wrong)} of {len(unseen)}{first}"


def main() -> None:
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    sequences = {name: {n: f(n) for n in range(start, SHOWN + 1)} for name, (start, f) in IN_N.items()}
    by_level = levels(48)
    sequences["A005186 how many take k steps"] = {k: len(s) for k, s in enumerate(by_level)}
    sequences["A033491 smallest that takes k steps"] = {k: min(s) for k, s in enumerate(by_level)}
    by_steps, by_top = records(3_000_000)
    sequences["A006877 starts that set a record for steps"] = dict(enumerate(by_steps, 1))
    sequences["A006884 starts that set a record for the highest point"] = dict(enumerate(by_top, 1))

    grid = bank.build(depth)
    for name, terms in sequences.items():
        found = scan.scan(terms, grid)
        last = max(terms)
        print(f"== {name}: {len(terms)} terms: {list(terms.values())[:12]} ...")
        for line in scan.digest(found, last, limit=6):
            print("    " + line)
        strong = found.strong(last)
        if not strong:
            groups = found.groups(last)
            nearest = f"; the nearest came {found.margin - groups[0].net():.1f} bits short" if groups else ""
            print(f"    nothing strong ({len(found.hits)} weaker hit(s){nearest})")
        for group in strong:
            text = group.strongest.text
            if name in IN_N and "t(n-" in text and text.startswith("t(n) ="):
                print(f"    check of `{text[:40]}...`: {check(name, text)}")


if __name__ == "__main__":
    main()
