"""Sequence tools: finite differences, polynomial interpolation, and a counterexample hunt.

These are the loop's cheapest instruments. Before an agent spends a Lean proof on a guess, the
guess meets numbers: does a closed form fit the data, and does it keep fitting past the data it
was fitted on? Everything is exact (`fractions.Fraction`), so a fit is a fact about the numbers,
not a floating-point impression.

Example: `guess([1, 4, 9, 16, 25])` finds `n^2 + 2n + 1` for n = 0, 1, 2, ... — that is,
`(n + 1)^2` — and says how many terms beyond the fit confirmed it.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction


def differences(seq: Sequence[int | Fraction]) -> list[list[Fraction]]:
    """The finite-difference table: row 0 is the sequence, row k+1 the gaps of row k."""
    rows = [[Fraction(x) for x in seq]]
    while len(rows[-1]) > 1:
        prev = rows[-1]
        rows.append([b - a for a, b in zip(prev, prev[1:], strict=False)])
    return rows


def _binomial_poly(k: int) -> list[Fraction]:
    """Coefficients (lowest degree first) of C(n, k) = n(n-1)...(n-k+1)/k! as a polynomial in n."""
    coeffs = [Fraction(1)]
    for j in range(k):
        # multiply by (n - j)
        nxt = [Fraction(0)] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            nxt[i] -= c * j
            nxt[i + 1] += c
        coeffs = nxt
    fact = 1
    for j in range(2, k + 1):
        fact *= j
    return [c / fact for c in coeffs]


@dataclass
class PolyFit:
    coeffs: list[Fraction]  # lowest degree first, in the variable n, starting at n = offset
    offset: int
    degree: int
    confirmed: int  # terms beyond the minimum needed to pin the polynomial down

    def __call__(self, n: int) -> Fraction:
        return sum((c * Fraction(n) ** i for i, c in enumerate(self.coeffs)), Fraction(0))

    def __str__(self) -> str:
        return format_poly(self.coeffs)


def guess(seq: Sequence[int | Fraction], offset: int = 0, min_confirm: int = 2) -> PolyFit | None:
    """Newton's forward-difference interpolation.

    If some row of differences is constant for at least `min_confirm` extra terms, the sequence
    agrees with a polynomial of that degree on every given term. Returns that polynomial in `n`
    (with `seq[0]` at `n = offset`), or None when the data does not pin one down.
    """
    rows = differences(seq)
    for degree, row in enumerate(rows):
        if len(row) >= 1 + min_confirm and all(x == row[0] for x in row):
            # p(offset + m) = sum_k Δ^k[0] * C(m, k); expand, then shift m = n - offset.
            coeffs_m = [Fraction(0)] * (degree + 1)
            for k in range(degree + 1):
                for i, c in enumerate(_binomial_poly(k)):
                    coeffs_m[i] += rows[k][0] * c
            coeffs = _shift(coeffs_m, -offset)
            return PolyFit(_trim(coeffs), offset, degree, confirmed=len(row) - 1)
    return None


def _shift(coeffs: list[Fraction], a: int) -> list[Fraction]:
    """Coefficients of p(n + a) given those of p(n)."""
    out = [Fraction(0)] * len(coeffs)
    for i, c in enumerate(coeffs):
        # c * (n + a)^i = c * sum_j C(i, j) a^(i-j) n^j
        binom = 1
        for j in range(i + 1):
            if j > 0:
                binom = binom * (i - j + 1) // j
            out[j] += c * binom * Fraction(a) ** (i - j)
    return out


def _trim(coeffs: list[Fraction]) -> list[Fraction]:
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs = coeffs[:-1]
    return coeffs


def format_poly(coeffs: Iterable[Fraction], var: str = "n") -> str:
    terms = []
    for i, c in reversed(list(enumerate(coeffs))):
        if c == 0:
            continue
        mag = abs(c)
        coef = "" if (mag == 1 and i > 0) else str(mag)
        power = "" if i == 0 else (var if i == 1 else f"{var}^{i}")
        sep = "*" if coef and power and "/" in coef else ""
        body = f"({coef})*{power}" if sep else f"{coef}{power}"
        terms.append(("-" if c < 0 else "+", body))
    if not terms:
        return "0"
    first_sign, first = terms[0]
    out = ("-" if first_sign == "-" else "") + first
    for sign, body in terms[1:]:
        out += f" {sign} {body}"
    return out


@dataclass
class Counterexample:
    n: int
    left: object
    right: object


def hunt(
    left: Callable[[int], object],
    right: Callable[[int], object],
    ns: Iterable[int] = range(0, 200),
) -> Counterexample | None:
    """The first `n` where `left(n) != right(n)`, or None if they agree on every `n` tried.

    Agreement on a range is evidence, never proof. It moves a semagram from `idea` to `tested`;
    only Lean moves it further.
    """
    for n in ns:
        a, b = left(n), right(n)
        if a != b:
            return Counterexample(n, a, b)
    return None
