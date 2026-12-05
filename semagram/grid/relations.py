"""Exact polynomial relations among quantities, and the two tests that tell a workaround from a find.

A **relation** is an integer polynomial in quantities and named sequences that is 0 on every term:
`2 (square root of N)^2 - N = 0` on the even places, or `2 x - 5 n^2 + 3 n = 0`. The finder works
like the recurrence scorer: it eliminates modulo a large prime, where a wrong guess fails at once,
and solves in exact fractions only for what survived. The terms that fixed a relation earn nothing;
every further term it holds on saves what the base code would spend on the quantity it is solved
for (`evidence.py`), and the relation pays for its coefficients and for the choice of its columns.
It is strong when it saves more than it costs by the grid's margin.

The two tests freeze by value (research/grid-freeze-plan.md):

- `rebuilds`: a quantity whose values are a rational combination of frozen quantities made by the
  same routes, their shifts, their products, and 1, n, n^2, (-1)^n, is a workaround of them;
- `follows`: a relation that is a combination of frozen relations, each multiplied by a monomial of
  low degree or shifted, is a workaround too.

A quantity in x@j stands for x j places back, on its own class: x(k - j).

Standard library only.
"""

from __future__ import annotations

import math
import re
from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

from . import evidence
from .quantities import NAMED, Quantity, catalogue

PRIMES = (2**61 - 1, 2**31 - 1)
MARGIN = 10.0
EXTRA_ROWS = 10  # rows checked mod the prime beyond the unknowns, before solving exactly
TRIMS = (0, 2, 4, 8, 12, 16)  # a closed form may start late, as the scan's patterns may; the start is priced
SPARE_ROWS = 20  # a span test needs this many more rows than columns, so a chance fit is out of reach
MOST_DIVISORS = 6  # nonzero quantities tried as divisors in `follows`

Monomial = tuple[tuple[str, int], ...]  # sorted (symbol, power); () is the constant 1
Poly = dict[Monomial, Fraction]


# --- polynomials ---------------------------------------------------------------------------------


def mono(*symbols: str) -> Monomial:
    counts: dict[str, int] = {}
    for s in symbols:
        counts[s] = counts.get(s, 0) + 1
    return tuple(sorted(counts.items()))


def mono_mul(a: Monomial, b: Monomial) -> Monomial:
    counts = dict(a)
    for s, p in b:
        counts[s] = counts.get(s, 0) + p
    return tuple(sorted(counts.items()))


def degree(m: Monomial) -> int:
    return sum(p for _, p in m)


def poly(*terms: tuple[int | Fraction, Monomial]) -> Poly:
    out: Poly = {}
    for c, m in terms:
        out[m] = out.get(m, Fraction(0)) + Fraction(c)
    return {m: c for m, c in out.items() if c}


def poly_mul(p: Poly, m: Monomial) -> Poly:
    return {mono_mul(k, m): c for k, c in p.items()}


def symbols(p: Poly) -> set[str]:
    return {s for m in p for s, _ in m}


def quantities_in(p: Poly) -> set[str]:
    """The quantities a relation names, each without its shift."""
    return {_split_at(s)[0] for s in symbols(p) if s not in NAMED}


def poly_degree(p: Poly) -> int:
    return max((degree(m) for m in p), default=0)


def at(name: str, back: int) -> str:
    """The symbol of a quantity `back` places before the current one: x itself, or x@2 for x(k - 2)."""
    return name if back == 0 else f"{name}@{back}"


def _split_at(s: str) -> tuple[str, int]:
    if "@" in s:
        name, back = s.rsplit("@", 1)
        if back.lstrip("-").isdigit():
            return name, int(back)
    return s, 0


def shifted(p: Poly, by: int, named: frozenset[str] = NAMED) -> Poly | None:
    """The relation moved `by` places back: every x(k - j) becomes x(k - j - by).

    None when it uses a named sequence or n, which a shift would change into something the catalogue
    does not hold.
    """
    out: Poly = {}
    for m, c in p.items():
        new = []
        for s, e in m:
            if s in named:
                return None
            name, back = _split_at(s)
            new.append((at(name, back + by), e))
        out[tuple(sorted(new))] = c
    return out


def class_name(name: str, q: int, r: int) -> str:
    return f"{name}[{q}k+{r}]"


def on_class(p: Poly, q: int, r: int, have: set[str], constants: dict[str, int] | None = None) -> Poly | None:
    """A relation on the whole range, read on the class n = q k + r; None if it needs a class not made.

    x(n - j) becomes x[q k + r'](k - i), where n - j = q (k - i) + r'. On a class with q even,
    (-1)^n is the constant (-1)^r. A class that is one constant (the square core of N on the odd
    places, say) is replaced by its value.
    """
    constants = constants or {}
    out: Poly = {}
    for m, c in p.items():
        new: list[tuple[str, int]] = []
        for s, e in m:
            if s == "(-1)^n" and q % 2 == 0:
                c = c * (-1) ** (r * e)
                continue
            if s in NAMED:
                new.append((s, e))
                continue
            name, back = _split_at(s)
            r2 = (r - back) % q
            i = (back - r + r2) // q
            target = class_name(name, q, r2)
            if target in constants and i == 0:
                c = c * constants[target] ** e
                continue
            if target not in have:
                return None
            new.append((at(target, i), e))
        key = mono_mul((), tuple(sorted(new)))
        out[key] = out.get(key, Fraction(0)) + c
    return {m: c for m, c in out.items() if c}


def from_recurrence(name: str, text: str) -> Poly | None:
    """A recurrence line of the scan, `t(n) = 6 t(n-2) - t(n-4) + 2`, as a relation in x, x@2, x@4."""
    if not text.startswith("t(n) = "):
        return None
    rhs = text[len("t(n) = ") :]
    out: Poly = {mono(name): Fraction(1)}
    for sign, coef, lag in re.findall(r"([+-]?)\s*(\d+(?:/\d+)?)?\s*t\(n-(\d+)\)", rhs):
        c = Fraction(coef or "1") * (-1 if sign == "-" else 1)
        out[mono(at(name, int(lag)))] = -c
    rest = re.sub(r"[+-]?\s*(\d+(?:/\d+)?)?\s*t\(n-\d+\)", "", rhs).replace(" ", "")
    if rest:
        try:
            out[()] = -Fraction(rest)
        except ValueError:
            return None
    return out


# --- linear algebra modulo a prime ---------------------------------------------------------------


def _rank_mod(rows: list[list[int]], prime: int) -> int:
    basis: list[tuple[int, list[int]]] = []
    for row in rows:
        row = [x % prime for x in row]
        for col, pivot in basis:
            if row[col]:
                f = row[col]
                row = [(x - f * y) % prime for x, y in zip(row, pivot, strict=True)]
        col = next((c for c, x in enumerate(row) if x), None)
        if col is not None:
            inv = pow(row[col], -1, prime)
            basis.append((col, [x * inv % prime for x in row]))
    return len(basis)


def in_span(target: list[int], columns: list[list[int]]) -> bool:
    """Is the target column a rational combination of the columns, on these rows? Checked modulo two primes.

    Membership over the rationals implies it modulo every prime that divides no denominator, so a
    true combination is never missed; a false one survives only if both primes divide a minor.
    """
    if not columns:
        return all(v == 0 for v in target)
    rows = [list(r) for r in zip(*columns, strict=True)]
    with_target = [r + [t] for r, t in zip(rows, target, strict=True)]
    return all(_rank_mod(rows, p) == _rank_mod(with_target, p) for p in PRIMES)


def _nullspace_exact(rows: list[list[int]]) -> list[list[Fraction]]:
    """A basis of the vectors v with row . v = 0 for every row, in exact fractions (reduced row echelon)."""
    width = len(rows[0])
    m = [[Fraction(x) for x in r] for r in rows]
    pivots: list[int] = []
    r = 0
    for c in range(width):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        inv = 1 / m[r][c]
        m[r] = [x * inv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r], strict=True)]
        pivots.append(c)
        r += 1
        if r == len(m):
            break
    free = [c for c in range(width) if c not in pivots]
    out = []
    for f in free:
        v = [Fraction(0)] * width
        v[f] = Fraction(1)
        for i, c in enumerate(pivots):
            v[c] = -m[i][f]
        out.append(v)
    return out


def _integer(v: list[Fraction]) -> list[int]:
    lcm = 1
    for x in v:
        lcm = lcm * x.denominator // math.gcd(lcm, x.denominator)
    ints = [int(x * lcm) for x in v]
    g = 0
    for x in ints:
        g = math.gcd(g, x)
    ints = [x // g for x in ints] if g else ints
    first = next((x for x in ints if x), 1)
    return [-x for x in ints] if first < 0 else ints


# --- relations -----------------------------------------------------------------------------------


@dataclass(frozen=True)
class Relation:
    poly: Poly  # over quantity names and catalogue names
    domain: tuple[int, int]
    target: str  # the quantity it is solved for when shown
    held: int  # terms it holds on beyond those that fixed it
    bits: float
    length: float
    text: str
    start: int = 0  # the first k it holds from
    cost: float = 0.0  # what the quantity it is solved for costs in the base code, on these rows

    @property
    def net(self) -> float:
        return self.bits - self.length

    @property
    def strong(self) -> bool:
        return self.net >= MARGIN


def _columns_for(quantities: list[Quantity], deg: int, ks: list[int]) -> dict[Monomial, list[int]]:
    """Every monomial of degree 1 .. deg in the quantities, as a column on the rows ks."""
    cols: dict[Monomial, list[int]] = {}
    names = [q.name for q in quantities]
    vals = {q.name: q.values for q in quantities}
    for d in range(1, deg + 1):
        for combo in combinations_with_replacement(names, d):
            m = mono(*combo)
            col = []
            for k in ks:
                v = 1
                for s in combo:
                    v *= vals[s][k]
                col.append(v)
            cols[m] = col
    return cols


def independent(cols: dict[str, list[int]]) -> dict[str, list[int]]:
    """The columns that are not combinations of those before them, in order."""
    kept: dict[str, list[int]] = {}
    for name, col in cols.items():
        if not in_span(col, list(kept.values())):
            kept[name] = col
    return kept


def _solve(cols: dict[Monomial, list[int]], ks: list[int]) -> list[tuple[list[int], int]]:
    """Integer kernel vectors of the columns that hold on every row, each with the rows that fixed it."""
    names = list(cols)
    width = len(names)
    rows_all = [[cols[m][i] for m in names] for i in range(len(ks))]
    head = rows_all[: width + EXTRA_ROWS]
    if len(head) < width + 2:
        return []
    fixed = _rank_mod(head, PRIMES[0])
    if fixed == width:
        return []
    out = []
    for v in _nullspace_exact(head):
        ints = _integer(v)
        if all(sum(c * x for c, x in zip(ints, row, strict=True)) == 0 for row in rows_all):
            out.append((ints, fixed))
    return out


def _shown(poly: Poly, target: Monomial) -> str:
    """The relation solved for the target monomial, as a line a person reads."""
    c_t = poly[target]
    terms = []
    for m, c in sorted(poly.items(), key=lambda mc: (-degree(mc[0]), str(mc[0]))):
        if m == target:
            continue
        terms.append((-c / c_t, _mono_text(m)))
    rhs = " ".join(_term(c, t) for c, t in terms).removeprefix("+ ") or "0"
    return f"{_mono_text(target)} = {rhs}"


def _mono_text(m: Monomial) -> str:
    if not m:
        return "1"
    parts = []
    for s, p in m:
        plain = s in NAMED or (" " not in s and not s.startswith("("))
        name = s if plain else f"[{s}]"
        parts.append(name if p == 1 else f"{name}^{p}")
    return " * ".join(parts)


def _term(c: Fraction, text: str) -> str:
    sign = "-" if c < 0 else "+"
    size = abs(c)
    if text == "1":
        return f"{sign} {size}"
    return f"{sign} {text}" if size == 1 else f"{sign} {size} {text}"


def _length(poly: Poly, choices: int) -> float:
    """The bits to say a relation, as the grid prices a recurrence: which kind of relation it is.

    Its coefficients are fitted on the first rows, which earn nothing (`fixed`), so they are not
    said again. Naming the quantities it is about is the caller's to price (freeze.py).
    """
    return math.log2(max(2, choices))


def _target(poly: Poly, values: dict[str, list[int]]) -> tuple[Monomial, str] | None:
    """The quantity the relation is solved for: the costliest one it determines from the others.

    A relation determines a quantity when every monomial holding it is a power of it alone: then
    the others leave it at most `e` choices a term, for its highest power e. None if it determines
    none (x y = 2 y, with y mostly 0, determines neither).
    """
    best: tuple[float, Monomial, str] | None = None
    for name, col in values.items():
        holding = [m for m in poly if any(s == name for s, _ in m)]
        if not holding or any(len(m) > 1 for m in holding):
            continue
        top = max(holding, key=degree)
        costs = sum(evidence.base_costs(col))
        if best is None or costs > best[0]:
            best = (costs, top, name)
    return None if best is None else (best[1], best[2])


def _relation(
    poly: Poly,
    domain: tuple[int, int],
    values: dict[str, list[int]],
    fixed: int,
    choices: int,
    extra: float = 0.0,
    start: int = 0,
    cols: dict[Monomial, list[int]] | None = None,
) -> Relation:
    """A found relation, weighed: what it saves on its quantity's terms past those that fixed it.

    Two codes are open to it, and it takes the better. Dense: the coefficients of every column the
    search tried (`cols`) are fitted on the first `fixed` rows. Sparse: say which of those columns
    it uses (log2 of width choose support bits), then fit just their coefficients, on the first
    rows that fix them. A closed form in three of twenty named sequences pays a few bits to say
    which three, not twenty rows of terms.
    """
    rows = len(next(iter(values.values())))
    found = _target(poly, values)
    length = _length(poly, choices) + extra
    if found is None:
        target = max(poly, key=degree)
        return Relation(poly, domain, "", rows - fixed, 0.0, length, _shown(poly, target), start)
    target, name = found
    costs = evidence.base_costs(values[name])

    def saved(f: int) -> float:
        return sum(costs[f:]) - math.log2(degree(target)) * (rows - f)

    bits = saved(fixed)
    if cols is not None and len(cols) > len(poly):
        few = _fixed_by(poly, cols)
        if few is not None and few < fixed:
            sparse = length + math.log2(math.comb(len(cols), len(poly)))
            if saved(few) - sparse > bits - length:
                bits, length, fixed = saved(few), sparse, few
    return Relation(
        poly,
        domain,
        name,
        rows - fixed,
        bits,
        length,
        _shown(poly, target),
        start,
        sum(costs),
    )


def _fixed_by(poly: Poly, cols: dict[Monomial, list[int]]) -> int | None:
    """The fewest first rows on which the relation's own columns leave just its one kernel vector."""
    used = [cols[m] for m in poly if m in cols]
    if len(used) != len(poly):
        return None
    need = len(used) - 1
    rows = [list(r) for r in zip(*used, strict=True)]
    for f in range(need, min(len(rows), need + EXTRA_ROWS) + 1):
        if _rank_mod(rows[:f], PRIMES[0]) == need:
            return f
    return None


def common_keys(quantities: list[Quantity]) -> list[int]:
    """The longest run of consecutive k that every quantity has a term at."""
    keys = set(quantities[0].values)
    for q in quantities[1:]:
        keys &= set(q.values)
    best: list[int] = []
    cur: list[int] = []
    for k in sorted(keys):
        if cur and k != cur[-1] + 1:
            cur = []
        cur.append(k)
        if len(cur) > len(best):
            best = list(cur)
    return best


@lru_cache(maxsize=512)
def _named_columns(q: int, r: int, ks: tuple[int, ...]) -> dict[str, list[int]]:
    return independent(catalogue(q, r, list(ks)))


def named_relations(x: Quantity, min_rows: int = 20) -> list[Relation]:
    """x as a combination of the named sequences: polynomials in n, powers, Fibonacci and Pell numbers.

    It may hold from a later term only (TRIMS); the first trim it holds from is taken, and saying
    which costs log2 of the number of trims.
    """
    keys = sorted(x.values)
    for trim in TRIMS:
        ks = keys[trim:]
        if len(ks) < min_rows:
            break
        cat = _named_columns(x.q, x.r, tuple(ks))
        room = len(ks) - 3  # the solver wants two rows more than its columns, the target's among them
        if len(cat) > room:  # a short class: the simplest named sequences only, polynomials first
            cat = dict(list(cat.items())[:room])
        target = mono(x.name)
        cols: dict[Monomial, list[int]] = {target: [x.values[k] for k in ks]}
        for name, col in cat.items():
            cols[mono(name) if name != "1" else ()] = col
        names = list(cols)
        out = []
        for ints, fixed in _solve(cols, ks):
            if ints[0] == 0:
                continue
            p = {names[i]: Fraction(c) for i, c in enumerate(ints) if c}
            if len(p) < 2:
                continue
            out.append(
                _relation(p, x.domain, {x.name: cols[target]}, fixed, 2, math.log2(len(TRIMS)), ks[0], cols)
            )
        if out:
            return out
    return []


def among(quantities: list[Quantity], deg: int = 2, min_rows: int = 20, choices: int = 2) -> list[Relation]:
    """Relations of degree at most `deg` among these quantities (all on one class), with 1 and (-1)^n.

    Every relation must use every quantity given; smaller sets are searched on their own.
    """
    ks = common_keys(quantities)
    if len(ks) < min_rows:
        return []
    q0 = quantities[0]
    cols: dict[Monomial, list[int]] = dict(
        sorted(_columns_for(quantities, deg, ks).items(), key=lambda mc: (-degree(mc[0]), mc[0]))
    )
    cols[()] = [1] * len(ks)
    if q0.q % 2 == 1:
        cols[mono("(-1)^n")] = [(-1) ** (q0.n_of(k) % 2) for k in ks]
    out = []
    names = list(cols)
    used = {q.name for q in quantities}
    values = {q.name: [q.values[k] for k in ks] for q in quantities}
    for ints, fixed in _solve(cols, ks):
        p = {names[i]: Fraction(c) for i, c in enumerate(ints) if c}
        if symbols(p) & used != used or len(p) < 2:
            continue
        out.append(_relation(p, q0.domain, values, fixed, choices, cols=cols))
    return out


def _trivial(x: Quantity, ks: list[int]) -> list[list[int]]:
    ns = [x.n_of(k) for k in ks]
    return [[1] * len(ks), ns, [n * n for n in ns], [(-1) ** (n % 2) for n in ns]]


def express(x: Quantity, pool: list[Quantity], shifts: int = 3, choices: int = 2) -> Relation | None:
    """x as a combination of the pool's quantities, their shifts, and 1, n, n^2, (-1)^n, if it is one."""
    pool = [f for f in pool if f.domain == x.domain and f is not x]
    ks = [k for k in sorted(x.values) if all(k - s in f.values for f in pool for s in range(shifts + 1))]
    if not pool or len(ks) < 15:
        return None
    cols: dict[Monomial, list[int]] = {mono(x.name): [x.values[k] for k in ks]}
    for f in pool:
        for s in range(shifts + 1):
            cols[mono(at(f.name, s))] = [f.values[k - s] for k in ks]
    for name, col in zip(("1", "n", "n^2", "(-1)^n"), _trivial(x, ks), strict=True):
        cols[mono(name) if name != "1" else ()] = col
    names = list(cols)
    for ints, fixed in _solve(cols, ks):
        if ints[0]:
            p = {names[i]: Fraction(c) for i, c in enumerate(ints) if c}
            return _relation(p, x.domain, {x.name: cols[names[0]]}, fixed, choices, cols=cols)
    return None


# --- workarounds ---------------------------------------------------------------------------------


def rebuilds(
    x: Quantity,
    frozen: list[Quantity],
    shifts: int = 3,
    within: frozenset[str] | None = None,
) -> Quantity | None:
    """The frozen quantity x is a workaround of, or None.

    x is a workaround when its values are, besides 1, n, n^2 and (-1)^n: a multiple of one frozen
    quantity made by routes among its own (`within`, by default its ingredients), or of one shift of
    it by up to `shifts` places; or a combination of such frozen quantities at the same place, or
    of their products two at a time. Not when it is a combination of 1, n, n^2, (-1)^n alone: then
    it is a closed form.

    Never several shifts of one quantity at once: two sequences that follow the same recurrence of
    order p are combinations of p shifts of each other (Pell numbers and their companions), and
    freezing one must not ban the other (research/grid-freeze-plan.md, "two traps").
    """
    within = x.ingredients if within is None else within
    pool = [f for f in frozen if f.domain == x.domain and f.ingredients <= within and f is not x]
    if not pool:
        return None
    keys = [k for k in sorted(x.values) if all(k - s in f.values for f in pool for s in range(shifts + 1))]
    if len(keys) < 15:
        return None
    target = [x.values[k] for k in keys]

    def test(columns: list[list[int]]) -> bool:
        """In the span, on just enough rows that a chance fit is out of reach (SPARE_ROWS)."""
        n = len(columns) + 1 + SPARE_ROWS
        if n > len(keys):
            return False
        return in_span(target[:n], [c[:n] for c in columns])

    trivial = _trivial(x, keys)
    if test(trivial):
        return None
    for f in pool:
        for s in range(shifts + 1):
            if test(trivial + [[f.values[k - s] for k in keys]]):
                return f
    cols = trivial + [[f.values[k] for k in keys] for f in pool]
    if len(pool) > 1 and test(cols):
        return pool[0]
    few = pool[:8]
    products = [[f.values[k] * g.values[k] for k in keys] for f, g in combinations_with_replacement(few, 2)]
    if test(cols + products):
        return pool[0]
    return None


def _multipliers(syms: Iterable[str], most: int) -> list[Monomial]:
    out: list[Monomial] = [()]
    names = sorted(syms)
    for d in range(1, most + 1):
        out += [mono(*c) for c in combinations_with_replacement(names, d)]
    return out


def follows(
    candidate: Poly, frozen: list[Poly], shifts: int = 3, nonzero: frozenset[str] = frozenset()
) -> bool:
    """Is the relation a combination of frozen relations times monomials of low degree, or their shifts?

    A quantity known to be nonzero on every term may also be divided out: the candidate follows if
    the candidate times that quantity does (N (q - N - 1) = 0 gives q = N + 1). The quantity may be
    the candidate's own, or one a frozen relation ties to it: q = n follows from s = n f and the
    definition q f = s, once f is divided out.
    """
    own = quantities_in(candidate)
    near = set(own)
    for g in frozen:
        names = quantities_in(g)
        if names & own:
            near |= names
    tries = [candidate] + [poly_mul(candidate, mono(s)) for s in sorted(nonzero & near)[:MOST_DIVISORS]]
    return any(_in_ideal(c, frozen, shifts) for c in tries)


def alias(x: Quantity, y: Quantity) -> bool:
    """Has x the values of a y times a constant plus a constant, wherever both have a term?"""
    keys = [k for k in sorted(x.values) if k in y.values]
    if x.domain != y.domain or len(keys) < 15:
        return False
    return in_span([x.values[k] for k in keys], [[y.values[k] for k in keys], [1] * len(keys)])


def _in_ideal(candidate: Poly, frozen: list[Poly], shifts: int) -> bool:
    syms = symbols(candidate)
    gens: list[Poly] = []
    for g in frozen:
        moved = [g]
        for s in range(1, shifts + 1):
            for by in (s, -s):
                m = shifted(g, by)
                if m is not None:
                    moved.append(m)
        for h in moved:
            hs = symbols(h)
            if not hs & syms:
                continue
            most = min(2, max(0, poly_degree(candidate) - poly_degree(h)) + 1)
            for m in _multipliers((hs | syms) - NAMED, most):
                gens.append(poly_mul(h, m))
    if not gens:
        return False
    monos = sorted({m for p in gens + [candidate] for m in p})
    index = {m: i for i, m in enumerate(monos)}

    def vec(p: Poly) -> list[int]:
        lcm = 1
        for c in p.values():
            lcm = lcm * c.denominator // math.gcd(lcm, c.denominator)
        v = [0] * len(monos)
        for m, c in p.items():
            v[index[m]] = int(c * lcm)
        return v

    # The generators are rows here; the candidate is in their row space iff adding it keeps the rank.
    rows = [vec(g) for g in gens]
    return all(_rank_mod(rows, p) == _rank_mod(rows + [vec(candidate)], p) for p in PRIMES)


def subsets(quantities: list[Quantity], size: int, must: set[str]) -> list[list[Quantity]]:
    """Every set of `size` quantities on one class that includes at least one of `must`."""
    out = []
    for combo in combinations(quantities, size):
        if len({q.domain for q in combo}) == 1 and any(q.name in must for q in combo):
            out.append(list(combo))
    return out
