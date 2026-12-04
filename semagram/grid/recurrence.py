"""The recurrence scorer: does a sequence follow a linear recurrence with constant coefficients?

It looks for `t(n) = c1 t(n - m) + c2 t(n - 2m) + ... + ck t(n - km) + c0`, with rational
coefficients, for every lag m and order k the terms can support. Lag 1 is the ordinary case: a
polynomial, a sum of powers, a Fibonacci-like rule. A larger lag is the same rule on each class
of n mod m, which is how a sequence that jumps with a modulus shows up.

The first k + 1 independent equations fix the coefficients. Every further equation is a
prediction the sequence could have failed, and those predictions are the evidence. The search
works modulo a large prime, where a wrong guess fails at its first prediction, and solves in
exact fractions only for a rule that passed every one.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

PRIME = 2**61 - 1
MAX_ORDER = 12
MIN_PREDICTED = 3


@dataclass(frozen=True)
class Recurrence:
    lag: int
    coeffs: tuple[Fraction, ...]  # c1 .. ck
    const: Fraction
    predicted: tuple[int, ...]  # positions in the list the rule foretold, after those that fixed it
    since: int = 0  # the earliest position any checked equation reached back to

    @property
    def order(self) -> int:
        return len(self.coeffs)

    def __str__(self) -> str:
        parts = [_term(c, f"t(n-{(j + 1) * self.lag})") for j, c in enumerate(self.coeffs) if c != 0]
        if self.const != 0:
            parts.append(_term(self.const, ""))
        text = " ".join(parts).removeprefix("+ ")
        return "t(n) = " + (text or "0")


def _term(c: Fraction, what: str) -> str:
    sign = "-" if c < 0 else "+"
    size = abs(c)
    if not what:
        return f"{sign} {size}"
    return f"{sign} {what}" if size == 1 else f"{sign} {size} {what}"


def _row(values: list[int], i: int, lag: int, order: int) -> list[int]:
    """Equation i: the coefficients of c1 .. ck and c0, then the right side."""
    return [values[i - j * lag] for j in range(1, order + 1)] + [1, values[i]]


def _fit(values: list[int], lag: int, order: int) -> Recurrence | None:
    unknowns = order + 1
    basis: list[tuple[int, list[int]]] = []  # (pivot column, row), reduced modulo the prime
    fixed, predicted = [], []
    for i in range(order * lag, len(values)):
        row = [x % PRIME for x in _row(values, i, lag, order)]
        for col, pivot_row in basis:
            if row[col]:
                factor = row[col]
                row = [(x - factor * y) % PRIME for x, y in zip(row, pivot_row, strict=True)]
        col = next((c for c in range(unknowns) if row[c]), None)
        if col is None:
            if row[-1]:
                return None  # the rule so far foretells another value here
            predicted.append(i)
            continue
        inverse = pow(row[col], -1, PRIME)
        basis.append((col, [x * inverse % PRIME for x in row]))
        fixed.append(i)
    if len(basis) < unknowns or len(predicted) < MIN_PREDICTED:
        return None
    solution = _solve([[Fraction(x) for x in _row(values, i, lag, order)] for i in fixed])
    if solution is None:
        return None
    for i in predicted:  # the prime could, once in 2^61, have hidden a miss
        row = _row(values, i, lag, order)
        if sum(c * x for c, x in zip(solution, row[:-1], strict=True)) != row[-1]:
            return None
    # A rule fitted at a high order may use only its first few terms. Then it was checked from an
    # earlier place than the order suggests, which is how "holds for n > 6" is found: the equations
    # that start late never reach back into the terms that break the rule.
    coeffs = solution[:-1]
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    return Recurrence(lag, tuple(coeffs), solution[-1], tuple(predicted), (order - len(coeffs)) * lag)


def _solve(rows: list[list[Fraction]]) -> list[Fraction] | None:
    """The one solution of a square system, by elimination in exact fractions."""
    size = len(rows)
    for col in range(size):
        pivot = next((r for r in range(col, size) if rows[r][col] != 0), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        rows[col] = [x / rows[col][col] for x in rows[col]]
        for r in range(size):
            if r != col and rows[r][col] != 0:
                factor = rows[r][col]
                rows[r] = [x - factor * y for x, y in zip(rows[r], rows[col], strict=True)]
    return [row[-1] for row in rows]


def find(values: list[int]) -> tuple[list[Recurrence], int]:
    """The lowest-order rule for each lag that has one, and how many (lag, order) pairs were tried.

    A lag that is a multiple of one already found is skipped: the same rule holds there, so it
    would be the same pattern said twice.
    """
    found: list[Recurrence] = []
    tried = 0
    for lag in range(1, len(values) // 3 + 1):
        if any(lag % r.lag == 0 for r in found):
            continue
        for order in range(1, MAX_ORDER + 1):
            if order * lag + order + 1 + MIN_PREDICTED > len(values):
                break
            tried += 1
            rule = _fit(values, lag, order)
            if rule is not None:
                found.append(rule)
                break
    return found, tried


def extend(values: list[int], rule: Recurrence, count: int) -> list[int]:
    """The sequence carried on by the rule to `count` terms; it stops early at a value that is not whole."""
    out: list[int] = list(values)
    while len(out) < count:
        i = len(out)
        value = rule.const + sum(c * out[i - (j + 1) * rule.lag] for j, c in enumerate(rule.coeffs))
        if value.denominator != 1:
            break
        out.append(int(value))
    return out
