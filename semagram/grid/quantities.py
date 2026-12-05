"""Quantities built from a problem's base quantities, and the node types that build them.

A quantity is a sequence with a name, the base quantities it is built from (its *ingredients*), and
the class of n it lives on: n = q k + r, indexed by k (the whole range is q = 1, r = 0, k = n). The
node types come from the hard steps of six proofs (research/grid-freeze-plan.md):

- `split`: the class n = q k + r of a quantity, as a sequence in k;
- `power_part`: x = c r^e with c small and free of e-th powers, so the core c and the root r;
- `place`: where x sits among the squares, cubes, triangular numbers, Fibonacci numbers or powers
  of 2: the index of the largest member at most x, and the gaps on either side;
- `combine`: gcd, and the one operations (+, -, *, //, %) the quantity scan Q already had;
- `extend`: a quantity with few terms carried on by the recurrence it was found to follow.

`catalogue` gives the named sequences that relations may use (n^j, 2^n, Fibonacci, Pell, ...).
Standard library only.
"""

from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass, field
from math import gcd, isqrt

from . import recurrence

FEWEST = 12  # terms a quantity needs to be kept
MOST_CORE = 30  # the largest core c in x = c r^e
EXTEND_BELOW = 40  # a quantity with fewer terms than this is extended, where a rule carries it


@dataclass(frozen=True, eq=False)
class Quantity:
    name: str
    values: dict[int, int]  # by k, where n = q k + r
    ingredients: frozenset[str]
    q: int = 1
    r: int = 0
    extended: bool = False
    made_by: str = "base"  # the node type that built it
    parts: tuple[str, ...] = field(default=())  # the quantities it was built from, by name

    @property
    def domain(self) -> tuple[int, int]:
        return (self.q, self.r)

    def n_of(self, k: int) -> int:
        return self.q * k + self.r


def base(name: str, values: dict[int, int]) -> Quantity:
    return Quantity(name, longest_run(values), frozenset({name}))


def longest_run(values: dict[int, int]) -> dict[int, int]:
    """The longest run of consecutive indices: the scans and the relations need terms in a row."""
    best: dict[int, int] = {}
    current: dict[int, int] = {}
    last = None
    for k in sorted(values):
        if last is not None and k != last + 1:
            current = {}
        current[k] = values[k]
        last = k
        if len(current) > len(best):
            best = dict(current)
    return best


def _keep(values: dict[int, int]) -> bool:
    return len(values) >= FEWEST and len(set(values.values())) > 1


# --- split by n mod q ---------------------------------------------------------------------------


def split(x: Quantity, q: int) -> list[Quantity]:
    """The q classes of a quantity on the whole range, each as a sequence in k with n = q k + r."""
    if x.q != 1 or q < 2:
        return []
    out = []
    for r in range(q):
        values = {(n - r) // q: v for n, v in x.values.items() if n % q == r}
        values = longest_run(values)
        if _keep(values):
            out.append(
                Quantity(f"{x.name}[{q}k+{r}]", values, x.ingredients, q, r, x.extended, "split", (x.name,))
            )
    return out


def restrict(x: Quantity, q: int, r: int) -> Quantity | None:
    """A whole-range quantity on one class, under the same name the split gives it."""
    found = [c for c in split(x, q) if c.r == r]
    return found[0] if found else None


# --- the square and cube part -------------------------------------------------------------------


def iroot(v: int, e: int) -> int:
    """The largest r >= 0 with r^e <= v, for v >= 0, exactly."""
    if v < 2:
        return v
    if e == 2:
        return isqrt(v)
    r = 1 << ((v.bit_length() + e - 1) // e)
    while True:
        s = ((e - 1) * r + v // r ** (e - 1)) // e
        if s >= r:
            break
        r = s
    while r**e > v:
        r -= 1
    while (r + 1) ** e <= v:
        r += 1
    return r


def _free_of_powers(c: int, e: int) -> bool:
    return all(c % (p**e) for p in range(2, iroot(c, e) + 1))


CORES = {e: [c for c in range(1, MOST_CORE + 1) if _free_of_powers(c, e)] for e in (2, 3)}


def power_part(x: Quantity, e: int) -> list[Quantity]:
    """x = c r^e on every term, with c at most MOST_CORE and free of e-th powers: the core and the root.

    Nothing when some term has no such form, or when the root is x itself (the core is always 1 and
    x is never a power).
    """
    cores, roots = {}, {}
    for k, v in x.values.items():
        if v <= 0:
            return []
        for c in CORES[e]:
            if v % c == 0:
                r = iroot(v // c, e)
                if r**e == v // c:
                    cores[k], roots[k] = c, r
                    break
        else:
            return []
    if all(r == x.values[k] for k, r in roots.items()):
        return []
    tag = "square" if e == 2 else "cube"
    return [
        Quantity(
            f"{tag} {kind} of {x.name}", values, x.ingredients, x.q, x.r, x.extended, f"{tag} part", (x.name,)
        )
        for kind, values in (("core", cores), ("root", roots))
    ]


# --- the place among a family -------------------------------------------------------------------


def _fibonacci_upto(limit: int) -> list[int]:
    out = [0, 1]
    while out[-1] <= limit:
        out.append(out[-1] + out[-2])
    return out


FAMILIES = ("square", "cube", "triangular", "Fibonacci", "power of 2")


def member_index(family: str, v: int, fib: list[int] | None = None) -> int:
    """The index i of the largest member f(i) <= v, for v >= 0 (Fibonacci counted from F(1) = F(2) = 1)."""
    if family == "square":
        return iroot(v, 2)
    if family == "cube":
        return iroot(v, 3)
    if family == "triangular":
        return (isqrt(8 * v + 1) - 1) // 2
    if family == "power of 2":
        return max(v.bit_length() - 1, 0)
    assert fib is not None
    return max(bisect_right(fib, v) - 1, 1)


def member(family: str, i: int, fib: list[int] | None = None) -> int:
    if family == "square":
        return i * i
    if family == "cube":
        return i**3
    if family == "triangular":
        return i * (i + 1) // 2
    if family == "power of 2":
        return 1 << i
    assert fib is not None
    return fib[i]


@dataclass(frozen=True)
class Place:
    family: str
    of: str
    index: Quantity
    gap_below: Quantity
    gap_above: Quantity
    members: int  # terms that are members
    terms: int


def place(x: Quantity, family: str) -> Place | None:
    """Where each term of x sits among a family's members; None if a term is negative."""
    if any(v < 0 for v in x.values.values()):
        return None
    fib = _fibonacci_upto(max(x.values.values()) * 2 + 2) if family == "Fibonacci" else None
    index, below, above = {}, {}, {}
    for k, v in x.values.items():
        i = member_index(family, v, fib)
        index[k] = i
        below[k] = v - member(family, i, fib)
        above[k] = member(family, i + 1, fib) - v
    made = f"place among {family} numbers" if family != "power of 2" else "place among powers of 2"

    def q(kind: str, values: dict[int, int]) -> Quantity:
        return Quantity(
            f"{family} {kind} {x.name}", values, x.ingredients, x.q, x.r, x.extended, made, (x.name,)
        )

    return Place(
        family,
        x.name,
        q("index below", index),
        q("gap below", below),
        q("gap above", above),
        sum(1 for g in below.values() if g == 0),
        len(below),
    )


# --- combinations ---------------------------------------------------------------------------------

OPS = ("gcd", "+", "-", "*", "//", "%")
COMMUTATIVE = {"gcd", "+", "*"}


def _apply(op: str, x: int, y: int) -> int | None:
    if op == "gcd":
        return gcd(x, y)
    if op == "+":
        return x + y
    if op == "-":
        return x - y
    if op == "*":
        return x * y
    if y <= 0:
        return None
    return x // y if op == "//" else x % y


def combine(op: str, x: Quantity, y: Quantity) -> Quantity | None:
    """One operation on two quantities of the same class, where both have terms."""
    if x.domain != y.domain or x is y:
        return None
    values = {}
    for k in x.values.keys() & y.values.keys():
        v = _apply(op, x.values[k], y.values[k])
        if v is not None:
            values[k] = v
    values = longest_run(values)
    if not _keep(values):
        return None
    p, q = sorted((x.name, y.name)) if op in COMMUTATIVE else (x.name, y.name)  # one name for x + y and y + x
    name = f"gcd({p}, {q})" if op == "gcd" else f"({p} {op} {q})"
    return Quantity(
        name, values, x.ingredients | y.ingredients, x.q, x.r, x.extended or y.extended, op, (x.name, y.name)
    )


# --- extension --------------------------------------------------------------------------------


def extend(x: Quantity, count: int) -> Quantity | None:
    """A quantity with few terms carried to `count` terms by the plainest recurrence it follows.

    The result is marked extended: anything built on it is a conjecture about the terms past the
    computed ones, until the rule is proved.
    """
    if len(x.values) >= EXTEND_BELOW or len(x.values) >= count:
        return None
    keys = sorted(x.values)
    values = [x.values[k] for k in keys]
    rules, _ = recurrence.find(values)
    rules = [r for r in rules if r.lag == 1]
    if not rules:
        return None
    rule = min(rules, key=lambda r: (r.order, -len(r.predicted)))
    longer = recurrence.extend(values, rule, count)
    if len(longer) <= len(values):
        return None
    return Quantity(
        x.name,
        {keys[0] + i: v for i, v in enumerate(longer)},
        x.ingredients,
        x.q,
        x.r,
        True,
        "extended",
        (x.name,),
    )


# --- the catalogue of named sequences ----------------------------------------------------------


def _backwards(values0: int, values1: int, c1: int, c2: int, upto: int) -> dict[int, int]:
    """A two-term rule s(i) = c1 s(i-1) + c2 s(i-2) with c2 = +-1, from s(0), s(1), run both ways."""
    out = {0: values0, 1: values1}
    for i in range(2, upto + 1):
        out[i] = c1 * out[i - 1] + c2 * out[i - 2]
    for i in range(-1, -6, -1):  # s(i) = (s(i + 2) - c1 s(i + 1)) / c2
        out[i] = (out[i + 2] - c1 * out[i + 1]) * c2
    return out


def named(upto: int) -> dict[str, dict[int, int]]:
    """The named sequences by n, for -5 <= n <= upto (where they are defined there)."""
    fib = _backwards(0, 1, 1, 1, upto + 4)
    pell = _backwards(0, 1, 2, 1, upto + 4)
    return {"F": fib, "P": pell}


def catalogue(q: int, r: int, ks: list[int]) -> dict[str, list[int]]:
    """The named columns a relation may use on the class n = q k + r, at the given k.

    A basis only: the Fibonacci numbers at every shift are combinations of F(n) and F(n + 1), the
    Lucas numbers too, and the Pell numbers and their companions of P(n) and P(n + 1). A relation
    found in this basis is rewritten with shifts when it is shown (relations.show).
    """
    ns = [q * k + r for k in ks]
    upto = max(ns) + 4
    seqs = named(upto)
    cols: dict[str, list[int]] = {
        "1": [1] * len(ns),
        "n": ns,
        "n^2": [n * n for n in ns],
        "n^3": [n**3 for n in ns],
        "n^4": [n**4 for n in ns],
        "(-1)^n": [(-1) ** (n % 2) for n in ns],
        "2^n": [2**n for n in ns],
        "3^n": [3**n for n in ns],
    }
    for s, seq in seqs.items():
        cols[f"{s}(n)"] = [seq[n] for n in ns]
        cols[f"{s}(n+1)"] = [seq[n + 1] for n in ns]
        cols[f"n {s}(n)"] = [n * seq[n] for n in ns]
        cols[f"n {s}(n+1)"] = [n * seq[n + 1] for n in ns]
    if q > 1:  # on a class, the proof may count by k: F(k) is no combination of F(2k), F(2k + 1)
        cols["2^k"] = [2**k for k in ks]
        cols["3^k"] = [3**k for k in ks]
        for s, seq in seqs.items():
            cols[f"{s}(k)"] = [seq[k] for k in ks]
            cols[f"{s}(k+1)"] = [seq[k + 1] for k in ks]
            cols[f"k {s}(k)"] = [k * seq[k] for k in ks]
            cols[f"k {s}(k+1)"] = [k * seq[k + 1] for k in ks]
    return cols


NAMED = frozenset(catalogue(2, 0, [1, 2, 3])) | {"k"}  # the symbols a relation may use besides quantities
