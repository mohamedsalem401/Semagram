"""The freeze loop: shelve what the grid finds, freeze it by value, and drop the workarounds.

The plan is research/grid-freeze-plan.md. A run starts from a problem's base quantities (the integer
locals of its blind program), with the definition of a(n) and the conjecture frozen. Each round:

1. builds new quantities from the builders (the base quantities in round 1, then what was shelved
   in the round before) with the node types of quantities.py: classes of n mod q, square and cube
   parts, places among families, and one operation on a builder and an anchor (a base or shelved
   quantity);
2. describes each new quantity by its plainest strong line: a closed form in the named sequences
   if it has one, which implies any recurrence, else the strongest line of the grid's own scan;
3. finds the exact relations among new quantities and anchors, the memberships ("x is always a
   cube"), the coprime pairs, and, for a family the problem uses, the questions ("x is never a
   cube on the terms seen");
4. takes the strong items in order of what they save beyond their length, drops each that is a
   workaround of what is frozen (`relations.rebuilds`, `relations.follows`), and shelves up to five.
   A shelved item is frozen: its quantity's values, or its relation, or its fact.

Questions and Pell transforms are shelved beside the lines: they save no bits, so they have no bar,
and they do not count toward the cap. With freezing off (test F2) nothing is frozen and nothing is
dropped but exact repeats.

Two quantities with the same values made by different **routes** (the routines of the blind
program they come from) are not a workaround of each other: the relation between them is the find.
Once it is shelved, the two routes count as one.
"""

from __future__ import annotations

import math
import re
import time
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

from . import evidence, recurrence, scan
from . import quantities as qs
from . import relations as rel
from .quantities import FAMILIES, Quantity
from .relations import MARGIN, Poly, mono

PER_ROUND = 5
MOST_LINES = 40
SECONDS = 1800.0
MOST_MODULUS = 12
MOST_LAG = 12  # the longest lag of a recurrence the closure rule reads
LATE = 8  # first terms a copy may differ on (c % a is c once a > c), and a "never" question may skip
TAIL = 24  # the last terms that index the pool, so a copy is found without comparing every pair
PELL_UPTO = 2_000_000
BAR_KINDS = ("closed form", "line", "relation", "member", "coprime")
COPRIME_BITS = -math.log2(6 / math.pi**2)  # what a term saves when two numbers are known to be coprime
SEARCHED_OPS = {"gcd", "//", "%"}  # combinations by + - * are relations of their parts already
DEGREE_TWO = {"square", "triangular"}  # families a quadratic can be tested against by a Pell equation


@dataclass
class Item:
    kind: str  # one of BAR_KINDS, or "question" or "pell"
    text: str
    names: tuple[str, ...]  # the quantities it is about
    domain: tuple[int, int]
    bits: float = 0.0
    length: float = 0.0
    poly: Poly | None = None
    family: str = ""
    extended: bool = False
    round: int = 0
    builds: tuple[str, ...] = ()  # the quantities the next round builds on, if it is shelved
    cost: float = 0.0  # what the quantity it explains costs in the base code

    @property
    def net(self) -> float:
        return self.bits - self.length

    @property
    def share(self) -> float:
        """The part of its quantity's cost it saves: raw bits grow with the size of the numbers."""
        return self.bits / self.cost if self.cost > 0 else 0.0

    def rank(self) -> tuple:
        """Strongest first: the larger share (to a tenth), then the shorter, then the larger saving."""
        return (-round(self.share * 10), round(self.length, 3), -self.net, self.text)

    @property
    def strong(self) -> bool:
        return self.net >= MARGIN

    def record(self) -> dict:
        out = {
            "round": self.round,
            "kind": self.kind,
            "text": self.text,
            "domain": f"n = {self.domain[0]}k+{self.domain[1]}" if self.domain[0] > 1 else "all n",
        }
        if self.kind in BAR_KINDS:
            out |= {
                "saves": round(self.bits, 1),
                "takes": round(self.length, 1),
                "share": round(self.share, 3),
            }
        if self.extended:
            out["extended"] = True
        out["about"] = list(self.names)
        return out


@dataclass
class Start:
    """A problem ready to run: its base quantities and what is frozen before anything is found."""

    base: list[Quantity]
    frozen: list[str] = field(default_factory=list)  # quantities whose values are frozen
    relations: list[Poly] = field(default_factory=list)  # on the whole range: definition, conjecture
    facts: list[tuple[str, str]] = field(default_factory=list)  # (quantity, family) the definition states
    families: set[str] = field(default_factory=set)  # families the definition uses
    left_out: list[dict] = field(default_factory=list)


def prepare(
    columns: dict[str, dict[int, int]],
    frozen: list[str],
    relations: list[Poly],
    facts: list[tuple[str, str]],
    families: set[str],
    skip: tuple[str, ...] = ("conjecture",),
) -> Start:
    """The base quantities from a blind program's locals, named `local` or `routine.local`.

    A local's route is its routine (`a` for the program's own). Left out, each with its reason: the
    locals of the routines in `skip` (the conjecture's own index), loop counters (n plus a
    constant), and constants. A quantity with fewer than qs.EXTEND_BELOW terms is carried on by
    its recurrence to the longest base's length and marked extended.
    """
    longest = max(len(v) for v in columns.values())
    base: list[Quantity] = []
    left: list[dict] = []
    for full, values in columns.items():
        route, _, local = full.rpartition(".")
        route = route or "a"
        if route in skip:
            left.append({"quantity": full, "why": "a local of the conjecture's own routine"})
            continue
        name = local if local not in qs.NAMED and all(b.name != local for b in base) else full
        x = Quantity(name, qs.longest_run(values), frozenset({route}))
        ks = sorted(x.values)
        if len(set(x.values.values())) < 2:
            left.append({"quantity": full, "why": "constant"})
            continue
        if rel.in_span([x.values[k] for k in ks], [[1] * len(ks), ks]):
            left.append({"quantity": full, "why": "a loop counter: n plus a constant"})
            continue
        if len(x.values) < qs.EXTEND_BELOW:
            longer = qs.extend(x, longest)
            if longer is not None:
                x = longer
            elif len(x.values) < qs.FEWEST:
                left.append(
                    {"quantity": full, "why": f"{len(x.values)} terms and no recurrence to extend it"}
                )
                continue
        base.append(x)
    base.sort(key=lambda b: b.name not in frozen)
    return Start(base, frozen, relations, facts, families, left)


class Run:
    def __init__(
        self,
        start: Start,
        grid,
        freezing: bool = True,
        most: int = MOST_LINES,
        per_round: int = PER_ROUND,
        seconds: float = SECONDS,
        log: Callable[[str], None] | None = None,
    ) -> None:
        self.start = start
        self.grid = grid
        self.freezing = freezing
        self.most = most
        self.per_round = per_round
        self.seconds = seconds
        self.log = log or (lambda _: None)
        self.pool: dict[str, Quantity] = {}
        self.seen: dict[tuple, list[str]] = {}
        self.frozen_q: dict[str, Quantity] = {}
        self.frozen_r: list[tuple[tuple[int, int], Poly]] = []
        self.facts: set[tuple[tuple, str]] = set()
        self.coprime: set[frozenset] = set()
        self.routes: dict[str, str] = {}
        self.active: set[str] = set(start.families)
        self.moduli: set[int] = {2}
        self.anchors: list[str] = []
        self.combos: set[str] = set()  # quantities made by + - * on two others
        self.split_by: dict[str, set[int]] = {}
        self.built: set[str] = set()
        self.queue: list[Item] = []
        self.shelf: list[Item] = []
        self.side: list[Item] = []
        self.dropped: list[dict] = []
        self.asked: set[tuple] = set()
        self.pelled: set[tuple] = set()
        self.texts: set[str] = set()
        self.rounds: list[dict] = []
        self.counts: Counter[str] = Counter()
        self.orders: dict[str, int | None] = {}
        self.naming: dict[str, float] = {}
        self.constants: dict[str, int] = {}  # quantities made that are one constant: kept out, but known
        self.described: set[str] = set()
        self.pending: dict[tuple[str, str], Quantity] = {}  # a membership's index, made when it is shelved
        self.fresh: list[Quantity] = []
        self.began = time.monotonic()

    # --- routes ---------------------------------------------------------------------------

    def _route(self, r: str) -> str:
        while self.routes.get(r, r) != r:
            r = self.routes[r]
        return r

    def _join(self, names: set[str]) -> None:
        roots = {self._route(r) for n in names if n in self.pool for r in self.pool[n].ingredients}
        if len(roots) > 1:
            first, *rest = sorted(roots)
            for r in rest:
                self.routes[r] = first
            self.log(f"   routes joined: {sorted(roots)}")

    def _closure(self, ingredients: frozenset[str]) -> frozenset[str]:
        roots = {self._route(r) for r in ingredients}
        every = {r for q in self.pool.values() for r in q.ingredients}
        return frozenset(r for r in every if self._route(r) in roots)

    # --- the pool -------------------------------------------------------------------------

    def _add(self, x: Quantity) -> Quantity | None:
        """A new quantity, unless it copies one made by the same route on the same class.

        A copy has the same values wherever both have a term, past the first LATE terms: c % s is
        c, and c % a is c once a passes c. Two quantities with the same values by routes with
        nothing in common are kept: that they agree is a find (`express`).
        """
        if x.name in self.pool:
            return None
        if len(set(x.values.values())) == 1:
            self.constants[x.name] = next(iter(x.values.values()))
            return None
        if degenerate(x):
            return None
        keys = sorted(x.values)
        tail = (x.domain, tuple((k, x.values[k]) for k in keys[-TAIL:]))
        near = self._closure(x.ingredients)
        for other in self.seen.get(tail, []):
            o = self.pool[other]
            if o.ingredients <= near and copy(x, o):
                self.counts["copies not made"] += 1
                return None
        self.seen.setdefault(tail, []).append(x.name)
        self.pool[x.name] = x
        return x

    def _define(self, p: Poly) -> None:
        """A derived quantity's own definition, frozen as soon as it is made."""
        if self.freezing and rel.quantities_in(p) <= set(self.pool):
            self.frozen_r.append((self._domain_of(p), p))

    def _domain_of(self, p: Poly) -> tuple[int, int]:
        names = rel.quantities_in(p)
        return self.pool[min(names)].domain if names else (1, 0)

    def _gens(self, domain: tuple[int, int]) -> list[Poly]:
        out = [p for d, p in self.frozen_r if d == domain]
        if domain[0] > 1:
            have = set(self.pool)
            for d, p in self.frozen_r:
                if d == (1, 0):
                    moved = rel.on_class(p, domain[0], domain[1], have, self.constants)
                    if moved:
                        out.append(moved)
        return out

    # --- building -------------------------------------------------------------------------

    def _base(self) -> list[Quantity]:
        out = []
        for x in self.start.base:
            twin = next(
                (
                    y
                    for y in out
                    if y.ingredients & x.ingredients and x.name not in self.start.frozen and rel.alias(x, y)
                ),
                None,
            )
            if twin is not None:  # g = h: two locals of one routine that keep the same number, rescaled
                self.start.left_out.append({"quantity": x.name, "why": f"a rescaled copy of {twin.name}"})
                continue
            if self.freezing:
                f = rel.rebuilds(x, list(self.frozen_q.values()))
                if f is not None:
                    self.start.left_out.append(
                        {"quantity": x.name, "why": f"the program's own copy of {f.name}"}
                    )
                    continue
            if self._add(x) is None:
                self.start.left_out.append({"quantity": x.name, "why": "the same values as another local"})
                continue
            out.append(x)
            self.anchors.append(x.name)
            if self.freezing and x.name in self.start.frozen:
                self.frozen_q[x.name] = x
        if self.freezing:
            for p in self.start.relations:
                self.frozen_r.append(((1, 0), p))
            for name, family in self.start.facts:
                if name in self.pool:
                    self.facts.add((self._key(self.pool[name]), family))
        return out

    @staticmethod
    def _key(x: Quantity) -> tuple:
        return (x.domain, tuple(sorted(x.values.items())))

    def _splits(self, x: Quantity, new: list[Quantity]) -> list[Quantity]:
        """x's classes by every modulus found so far, made once each."""
        out = []
        if x.q != 1:
            return out
        done = self.split_by.setdefault(x.name, set())
        for q in sorted(self.moduli - done):
            done.add(q)
            for c in qs.split(x, q):
                y = self._add(c)
                if y is not None:
                    new.append(y)
                    out.append(y)
                elif c.name in self.pool:
                    out.append(self.pool[c.name])
        return out

    def _build(self, builders: list[Quantity], first: bool) -> list[Quantity]:
        new: list[Quantity] = list(builders) if first else []
        targets: list[Quantity] = []
        for b in builders:
            self.built.add(b.name)
            targets.append(b)
            targets += [c for c in self._splits(b, new) if c.name in self.pool]
        for name in list(self.anchors):
            for c in self._splits(self.pool[name], new):
                if c.name not in self.anchors:
                    self.anchors.append(c.name)
        for t in targets:
            if t.name not in self.anchors:
                self.anchors.append(t.name)
        combos: list[Quantity] = []
        done: set[tuple] = set()
        for t in targets:
            for name in self.anchors:
                c = self.pool[name]
                if c is t or c.domain != t.domain or (t.made_by == "split" and c.made_by == "split"):
                    continue  # two classes of whole-range quantities: the class of their combination
                for op in qs.OPS:
                    pairs = [(t, c)] if op in qs.COMMUTATIVE else [(t, c), (c, t)]
                    for x, y in pairs:
                        key = (
                            (op, x.name, y.name)
                            if op not in qs.COMMUTATIVE
                            else (op, *sorted((x.name, y.name)))
                        )
                        if key in done:
                            continue
                        done.add(key)
                        z = qs.combine(op, x, y)
                        if z is None or self._add(z) is None:
                            continue
                        new.append(z)
                        combos.append(z)
                        self._define_combination(op, z, x, y)
        for x in targets + combos:
            self._unary(x, new)
        self.counts["quantities"] = len(self.pool)
        return new

    def _define_combination(self, op: str, z: Quantity, x: Quantity, y: Quantity) -> None:
        zx, xx, yx = mono(z.name), mono(x.name), mono(y.name)
        if op in ("+", "-", "*"):
            self.combos.add(z.name)
        if op == "+":
            self._define(rel.poly((1, zx), (-1, xx), (-1, yx)))
        elif op == "-":
            self._define(rel.poly((1, zx), (-1, xx), (1, yx)))
        elif op == "*":
            self._define(rel.poly((1, zx), (-1, mono(x.name, y.name))))
        elif op == "//" and all(x.values[k] % y.values[k] == 0 for k in z.values):
            self._define(rel.poly((1, mono(z.name, y.name)), (-1, xx)))

    def _unary(self, x: Quantity, new: list[Quantity]) -> None:
        """The square and cube parts, and the places among the families, of one quantity."""
        for e in (2, 3):
            parts = qs.power_part(x, e)
            if not parts:
                continue
            made = [self._add(p) or self.pool.get(p.name) for p in parts]
            for p, m in zip(parts, made, strict=True):
                if m is not None and m.name == p.name and m not in new:
                    new.append(m)
            core, root = (p.name for p in parts)
            if root not in self.pool:
                continue
            if core in self.constants:
                self._define(rel.poly((1, mono(x.name)), (-self.constants[core], mono(*([root] * e)))))
            elif core in self.pool:
                self._define(rel.poly((1, mono(x.name)), (-1, mono(core, *([root] * e)))))

    # --- describing -----------------------------------------------------------------------

    def _pure(self, x: Quantity) -> bool:
        """Made with no operation on two quantities anywhere: questions are asked only of these."""
        if x.made_by in qs.OPS:
            return False
        return all(self._pure(self.pool[p]) for p in x.parts if p in self.pool and p != x.name)

    def _late(self) -> bool:
        return time.monotonic() - self.began > self.seconds

    def _hint(self, text: str) -> None:
        lags = [int(m) for m in re.findall(r"t\(n-(\d+)\)", text)]
        found = set()
        if len(lags) > 0:
            g = 0
            for lag in lags:
                g = gcd(g, lag)
            found.add(g)
        found |= {int(m) for m in re.findall(r"t\((\d+)n", text)}
        found |= {int(m) for m in re.findall(r"\(n % (\d+)\)", text)}
        for q in found:
            if 2 <= q <= MOST_MODULUS and q not in self.moduli:
                self.moduli.add(q)
                self.log(f"   modulus {q} from: {text[:90]}")

    def _describe(self, x: Quantity, rnd: int) -> None:
        closed = [r for r in rel.named_relations(x) if r.strong]
        frozen = x.name in self.frozen_q
        if closed and not frozen:
            r = max(closed, key=lambda r: (r.net, -len(r.poly)))
            start = f" (from n = {x.n_of(r.start)})" if r.start != min(x.values) else ""
            self._queue(
                Item(
                    "closed form",
                    f"{r.text}{start}",
                    (x.name,),
                    x.domain,
                    r.bits,
                    r.length,
                    r.poly,
                    extended=x.extended,
                    round=rnd,
                    builds=(x.name,),
                    cost=r.cost,
                )
            )
            return
        bank = self.grid if (x.name not in self.combos) else None
        found = scan.scan(x.values, bank)
        groups = found.strong(max(x.values))
        if x.made_by in ("base", "extended"):  # moduli come from the base quantities' own lines
            for g in groups[:3]:
                self._hint(g.best.text)
        if not groups or frozen:
            return
        g = groups[0]
        hit = g.best
        p = rel.from_recurrence(x.name, hit.text) if hit.kind == "recurrence" and hit.view == "t(n)" else None
        strongest = g.strongest
        where = (
            f"t(k) is {x.name} at n = {x.q}k+{x.r}; from k = {hit.start}"
            if x.q > 1
            else f"from n = {hit.start}"
        )
        self._queue(
            Item(
                "line",
                f"{x.name}: {hit.text}  ({where})",
                (x.name,),
                x.domain,
                strongest.bits,
                strongest.length(),
                p,
                extended=x.extended,
                round=rnd,
                builds=(x.name,),
                cost=cost(x),
            )
        )

    def _places(self, x: Quantity, rnd: int, new: list[Quantity]) -> None:
        if x.name in self.combos or max(x.values.values()) < 2:
            return
        for family in FAMILIES:
            pl = qs.place(x, family)
            if pl is None:
                continue
            if pl.members == pl.terms:
                idx = pl.index
                if len(set(idx.values.values())) < 2:
                    continue
                costs = evidence.base_costs([x.values[k] for k in sorted(x.values)])
                icosts = evidence.base_costs([idx.values[k] for k in sorted(idx.values)])
                self._queue(
                    Item(
                        "member",
                        f"{x.name} is always a {family} number: {x.name} = {family}({idx.name})",
                        (x.name, idx.name),
                        x.domain,
                        sum(costs) - sum(icosts),
                        math.log2(len(FAMILIES)) + 1,
                        family=family,
                        extended=x.extended,
                        round=rnd,
                        builds=(idx.name,),
                        cost=sum(costs),
                    )
                )
                self.pending[(x.name, family)] = idx
            elif family in self.active and self._pure(x) and self._never(x, pl) is not None:
                key = (self._key(x), family)
                if key in self.asked or x.name in self.frozen_q:
                    continue
                self.asked.add(key)
                for q in (pl.index, pl.gap_below, pl.gap_above):
                    y = self._add(q)
                    if y is not None:
                        new.append(y)
                self._define_place(x, pl)
                where = self._never(x, pl)
                self._side(
                    Item(
                        "question",
                        f"{x.name} is never a {family} number {where}: "
                        "it lies strictly between "
                        f"{family}(i) and {family}(i + 1), with i = [{pl.index.name}]",
                        (x.name, pl.index.name),
                        x.domain,
                        family=family,
                        extended=x.extended,
                        round=rnd,
                    )
                )

    @staticmethod
    def _never(x: Quantity, pl: qs.Place) -> str | None:
        """Where x is never a member: on all its terms, or past its first LATE (a small term may be a
        Fibonacci number by chance); None if a later term is one."""
        if pl.members == 0:
            return f"on its {pl.terms} terms"
        keys = sorted(x.values)
        last = max(k for k in keys if pl.gap_below.values[k] == 0)
        return f"past k = {last}, on its {pl.terms} terms" if last in keys[:LATE] else None

    def _define_place(self, x: Quantity, pl: qs.Place) -> None:
        """A place's own definition, for the families whose members are polynomials in the index:
        x = member(i) + gap below, and the two gaps add up to member(i + 1) - member(i)."""
        if pl.family not in ("square", "cube", "triangular"):
            return
        xm, i = mono(x.name), pl.index.name
        below, above = mono(pl.gap_below.name), mono(pl.gap_above.name)
        ii, iii = mono(i, i), mono(i, i, i)
        if pl.family == "square":
            self._define(rel.poly((1, xm), (-1, ii), (-1, below)))
            self._define(rel.poly((1, below), (1, above), (-2, mono(i)), (-1, ())))
        elif pl.family == "cube":
            self._define(rel.poly((1, xm), (-1, iii), (-1, below)))
            self._define(rel.poly((1, below), (1, above), (-3, ii), (-3, mono(i)), (-1, ())))
        else:
            self._define(rel.poly((2, xm), (-1, ii), (-1, mono(i)), (-2, below)))
            self._define(rel.poly((1, below), (1, above), (-1, mono(i)), (-1, ())))

    # --- relations and coprime pairs -----------------------------------------------------

    def _relations(self, new: list[Quantity], rnd: int) -> None:
        searchable = [x for x in new if x.name not in self.combos]
        plain = [x for x in searchable if x.made_by not in SEARCHED_OPS]
        anchors = [self.pool[n] for n in self.anchors]
        for domain in sorted({x.domain for x in searchable}):
            news = [x for x in searchable if x.domain == domain]
            base = [x for x in anchors if x.domain == domain and x.name not in self.combos]
            structural = [x for x in plain if x.domain == domain]
            partners = list({x.name: x for x in base + structural}.values())
            related: set[frozenset] = set()
            count = len({x.name for x in partners + news})
            for x in news:
                if self._late():
                    return
                for y in partners + news:
                    if y is x or frozenset((x.name, y.name)) in related:
                        continue
                    found = [r for r in rel.among([x, y]) if r.strong]
                    if found:
                        related.add(frozenset((x.name, y.name)))
                        for r in found:
                            self._queue_relation(r, rnd)
            for x in [x for x in news if x.made_by not in SEARCHED_OPS]:
                for y, z in combinations([p for p in partners if p is not x], 2):
                    names = {x.name, y.name, z.name}
                    if any(frozenset(pair) in related for pair in combinations(names, 2)):
                        continue
                    for r in rel.among([x, y, z]):
                        if r.strong:
                            self._queue_relation(r, rnd)
            self._coprimes(news, partners, rnd, count)

    def _queue_relation(self, r: rel.Relation, rnd: int) -> None:
        names = tuple(sorted(rel.quantities_in(r.poly)))
        ext = any(self.pool[n].extended for n in names if n in self.pool)
        self._queue(
            Item(
                "relation",
                r.text,
                names,
                r.domain,
                r.bits,
                r.length,
                r.poly,
                extended=ext,
                round=rnd,
                builds=names,
                cost=r.cost,
            )
        )

    def _coprimes(self, news: list[Quantity], partners: list[Quantity], rnd: int, count: int) -> None:
        pool = [x for x in news + partners if x.made_by not in SEARCHED_OPS and x.name not in self.combos]
        for x, y in combinations(list({q.name: q for q in pool}.values()), 2):
            if not any(q in news for q in (x, y)):
                continue
            ks = [k for k in x.values if k in y.values and x.values[k] >= 2 and y.values[k] >= 2]
            if len(ks) < 0.9 * min(len(x.values), len(y.values)) or len(ks) < qs.FEWEST:
                continue
            if all(gcd(x.values[k], y.values[k]) == 1 for k in ks):
                self._queue(
                    Item(
                        "coprime",
                        f"{x.name} and {y.name} are coprime on every term",
                        (x.name, y.name),
                        x.domain,
                        COPRIME_BITS * len(ks),
                        2 * math.log2(max(2, count)) + 1,
                        extended=x.extended or y.extended,
                        round=rnd,
                        cost=min(cost(x), cost(y)),
                    )
                )

    # --- the queue, workarounds, and the shelf --------------------------------------------

    def _queue(self, it: Item) -> None:
        """A candidate, priced also for naming the quantities it is about: how each was built."""
        it.length += sum(self._naming(n) for n in it.names if n in self.pool)
        if it.strong:
            self.queue.append(it)

    def _naming(self, name: str) -> float:
        """The bits to say how a quantity was built: each node type, and its choices, down to the base."""
        if name in self.naming:
            return self.naming[name]
        x = self.pool[name]
        parts = sum(self._naming(p) for p in x.parts if p in self.pool and p != name)
        if x.made_by in ("base", "extended"):
            own = math.log2(max(2, len(self.start.base)))
        elif x.made_by == "split":
            own = math.log2(MOST_MODULUS) + math.log2(x.q)
        elif x.made_by in qs.OPS:
            own = math.log2(len(qs.OPS))
        elif x.made_by.endswith("part"):
            own = 2.0  # square or cube; core or root
        else:  # a place among a family: which family, and index or gap
            own = math.log2(len(FAMILIES)) + math.log2(3)
        self.naming[name] = own + parts
        return self.naming[name]

    def _side(self, it: Item) -> None:
        if it.text not in self.texts:
            self.texts.add(it.text)
            self.side.append(it)

    def _workaround(self, it: Item) -> tuple[str | None, Item | None]:
        """Why the item rebuilds what is frozen; and the relation to state instead, for a cross-route find."""
        nonzero = self._nonzero(it)
        if it.kind in ("closed form", "line", "member"):
            x = self.pool[it.names[0]]
            if x.name in self.frozen_q:
                return f"{x.name} is frozen", None
            if it.kind == "member" and (self._key(x), it.family) in self.facts:
                return "the same membership is frozen", None
            frozen = list(self.frozen_q.values())
            if x.made_by in qs.OPS:
                for p in (self.pool[p] for p in x.parts if p in self.pool):
                    if rel.rebuilds(x, [p], shifts=0, within=p.ingredients | x.ingredients) is not None:
                        return f"{x.name} is a rewrite of its part {p.name} alone", None
            f = rel.rebuilds(x, frozen, within=self._closure(x.ingredients))
            if f is not None:
                return f"{x.name} rebuilds the frozen {f.name}", None
            if it.poly is not None and rel.follows(it.poly, self._gens(x.domain), nonzero=nonzero):
                return "follows from frozen relations", None
            if it.kind == "line" and it.poly is not None:
                why = self._closure_rule(x)
                if why:
                    return why, None
            g = rel.rebuilds(
                x, frozen, within=frozenset(r for q in self.pool.values() for r in q.ingredients)
            )
            if g is not None:
                others = [
                    q
                    for q in frozen
                    if q.domain == x.domain and not q.ingredients <= self._closure(x.ingredients)
                ]
                r = rel.express(x, others)
                found = None
                if r is not None:
                    names = tuple(sorted(rel.quantities_in(r.poly)))
                    found = Item(
                        "relation",
                        r.text,
                        names,
                        x.domain,
                        r.bits,
                        r.length,
                        r.poly,
                        x.extended,
                        it.round,
                        builds=names,
                        cost=r.cost,
                    )
                return f"{x.name} has the values of the frozen {g.name}, by another route", found
            return None, None
        if it.kind == "relation":
            names = sorted(rel.quantities_in(it.poly)) if it.poly is not None else []
            if len(names) == 2 and rel.poly_degree(it.poly) == 1 and all(n in self.pool for n in names):
                x, y = (self.pool[n] for n in names)
                if x.name in y.parts or y.name in x.parts:
                    return "a rewrite of a part: one is the other rescaled, plus 1, n, n^2 or (-1)^n", None
            if it.poly is not None and rel.follows(it.poly, self._gens(it.domain), nonzero=nonzero):
                return "follows from frozen relations", None
            return None, None
        if it.kind == "coprime":
            x, y = (self.pool[n] for n in it.names)
            key = frozenset((self._key(x), self._key(y)))
            if key in self.coprime:
                return "the same pair is frozen as coprime", None
            if self._unit(x.name, y.name, it.domain):
                return "a frozen relation in the two has a unit constant (Bezout)", None
            return None, None
        return None, None

    def _nonzero(self, it: Item) -> frozenset[str]:
        """The quantities in the frozen relations on the item's class that are never 0 where it holds.

        Judged on the item's own terms: f is 0 at n = 1, but s // f lives only where f is not.
        """
        names = [n for n in it.names if n in self.pool]
        if not names:
            return frozenset()
        keys = set.intersection(*(set(self.pool[n].values) for n in names))
        near = set(names)
        for _, g in self.frozen_r:
            found = rel.quantities_in(g)
            if found & set(names):
                near |= found
        out = set()
        for name in near:
            q = self.pool.get(name)
            if q is not None and q.domain == it.domain and all(q.values.get(k, 0) != 0 for k in keys):
                out.add(name)
        return frozenset(out)

    def _order(self, x: Quantity) -> int | None:
        """The order of x's shortest recurrence with constant coefficients (a constant term counts one).

        A rule at lag m and order p is one at lag 1 and order m p, with the other coefficients 0.
        """
        if x.name not in self.orders:
            values = [x.values[k] for k in sorted(x.values)]
            rules = [r for r in recurrence.find(values)[0] if r.lag <= MOST_LAG]
            self.orders[x.name] = min((r.order * r.lag + (r.const != 0) for r in rules), default=None)
        return self.orders[x.name]

    def _closure_rule(self, x: Quantity) -> str | None:
        """A recurrence that a sum, product or class of recurrence sequences has anyway.

        Sequences with linear recurrences are closed under sums, differences and products (orders at
        most p + q and p q) and under taking a class of n mod q (order at most p), and the
        coefficients follow from the parts'. So such a line says nothing its parts' lines do not.
        """
        if x.made_by not in ("+", "-", "*", "split") or not all(n in self.pool for n in x.parts):
            return None
        orders = [self._order(self.pool[n]) for n in x.parts]
        if any(o is None for o in orders) or self._order(x) is None:
            return None
        kind = {"+": "a sum", "-": "a difference", "*": "a product", "split": "a class"}[x.made_by]
        return f"{kind} of recurrence sequences (orders {orders}) has a recurrence anyway"

    def _unit(self, x: str, y: str, domain: tuple[int, int]) -> bool:
        """A frozen P(x, y) = 0 whose terms all hold x or y but a constant +-1: so gcd(x, y) = 1."""
        for p in self._gens(domain):
            if rel.quantities_in(p) - {x, y} or any("@" in s for s in rel.symbols(p)):
                continue
            if not rel.quantities_in(p):
                continue
            lcm = 1
            for c in p.values():
                lcm = lcm * c.denominator // gcd(lcm, c.denominator)
            ints = {m: int(c * lcm) for m, c in p.items()}
            g = 0
            for c in ints.values():
                g = gcd(g, c)
            ints = {m: c // g for m, c in ints.items()}
            const = [ints.get((), 0) + s * ints.get(mono("(-1)^n"), 0) for s in (1, -1)]
            others = [m for m in ints if m and m != mono("(-1)^n")]
            if all(any(s in (x, y) for s, _ in m) for m in others) and all(abs(c) == 1 for c in const):
                return True
        return False

    def _freeze(self, it: Item) -> None:
        if not self.freezing:
            return
        if it.kind in ("closed form", "line", "member"):
            x = self.pool[it.names[0]]
            self.frozen_q[x.name] = x
            if it.poly is not None:
                self.frozen_r.append((x.domain, it.poly))
            if it.kind == "member":
                self.facts.add((self._key(x), it.family))
        elif it.kind == "relation" and it.poly is not None:
            self.frozen_r.append((it.domain, it.poly))
            self._join(set(it.names))
        elif it.kind == "coprime":
            x, y = (self.pool[n] for n in it.names)
            self.coprime.add(frozenset((self._key(x), self._key(y))))

    def _shelve(self, rnd: int) -> list[Item]:
        shelved: list[Item] = []
        while self.queue and len(shelved) < self.per_round and len(self.shelf) < self.most:
            self.queue.sort(key=Item.rank)
            it = self.queue.pop(0)
            if it.text in self.texts:
                self.counts["repeated lines"] += 1
                continue
            if self.freezing:
                why, instead = self._workaround(it)
                if why:
                    self.dropped.append(it.record() | {"why": why, "dropped in round": rnd})
                    if instead is not None:
                        instead.round = rnd
                        self._queue(instead)
                    continue
            self.texts.add(it.text)
            self.shelf.append(it)
            shelved.append(it)
            self._freeze(it)
            if it.kind == "member":
                self.active.add(it.family)
                idx = self.pending.get((it.names[0], it.family))
                if idx is None:
                    continue
                if self._add(idx) is not None:
                    self.fresh.append(idx)
                if it.family in ("square", "cube", "triangular"):
                    i, x = mono(idx.name), mono(it.names[0])
                    if it.family == "square":
                        self._define(rel.poly((1, x), (-1, mono(idx.name, idx.name))))
                    elif it.family == "cube":
                        self._define(rel.poly((1, x), (-1, mono(idx.name, idx.name, idx.name))))
                    else:
                        self._define(rel.poly((2, x), (-1, mono(idx.name, idx.name)), (-1, i)))
            self.log(f"   shelved [{it.kind}, {it.net:.0f}] {it.text[:150]}")
        return shelved

    # --- the Pell transform ---------------------------------------------------------------

    def _pell(self, rnd: int) -> None:
        for it in self.shelf:
            if it.kind != "closed form" or it.poly is None:
                continue
            x = self.pool[it.names[0]]
            syms = rel.symbols(it.poly) - {x.name}
            if not syms <= {"n", "n^2"} or "n^2" not in syms:
                continue
            for family in sorted(self.active & DEGREE_TWO):
                if (x.name, family) in self.pelled:
                    continue
                self.pelled.add((x.name, family))
                found = pell(it.poly, x, family)
                if found is not None:
                    self._side(Item("pell", found, (x.name,), x.domain, family=family, round=rnd))

    # --- the loop -------------------------------------------------------------------------

    def go(self) -> dict:
        builders = self._base()
        for x in builders:
            if x.name in self.frozen_q:
                self._describe(x, 0)  # for the moduli its lines show; nothing of it is queued
        rnd = 0
        stop = ""
        while True:
            rnd += 1
            t0 = time.monotonic()
            new = self._build(builders, rnd == 1) + self.fresh
            t_build = time.monotonic()
            self.fresh = []
            for x in [x for x in new if x.name not in self.described]:
                self._places(x, rnd, new)
            fresh = [x for x in new if x.name not in self.described]
            for x in fresh:
                self.described.add(x.name)
                if x.name not in self.frozen_q and not self._late():
                    self._describe(x, rnd)
            t_describe = time.monotonic()
            if not self._late():
                self._relations(fresh, rnd)
            t_relations = time.monotonic()
            shelved = self._shelve(rnd)
            self._pell(rnd)
            builders = []
            for it in shelved:
                for name in it.builds:
                    q = self.pool.get(name)
                    if q is not None and name not in self.built and q not in builders:
                        builders.append(q)
            elapsed = time.monotonic() - self.began
            self.rounds.append(
                {
                    "round": rnd,
                    "new quantities": len(new),
                    "queued": len(self.queue),
                    "shelved": len(shelved),
                    "seconds": round(time.monotonic() - t0, 1),
                    "build, describe, relations": [
                        round(t_build - t0, 1),
                        round(t_describe - t_build, 1),
                        round(t_relations - t_describe, 1),
                    ],
                }
            )
            self.log(
                f"round {rnd}: {len(new)} new quantities, {len(shelved)} shelved, {len(self.queue)} waiting, "
                f"{time.monotonic() - t0:.0f} s (build {t_build - t0:.0f}, "
                f"describe {t_describe - t_build:.0f}, "
                f"relations {t_relations - t_describe:.0f})"
            )
            if len(self.shelf) >= self.most:
                stop = f"{self.most} lines shelved"
                break
            if elapsed > self.seconds:
                stop = f"{self.seconds:.0f} seconds"
                break
            if not shelved and not builders and not self.fresh:
                stop = "no line left clears the bar"
                break
        return {
            "stopped": stop,
            "seconds": round(time.monotonic() - self.began, 1),
            "moduli": sorted(self.moduli),
            "families": sorted(self.active),
            "left out": self.start.left_out,
            "rounds": self.rounds,
            "shelf": [it.record() for it in self.shelf],
            "side": [it.record() for it in self.side],
            "dropped": self.dropped,
            "quantities": len(self.pool),
            "counts": dict(self.counts),
        }


def pell(p: Poly, x: Quantity, family: str, upto: int = PELL_UPTO) -> str | None:
    """Where a quadratic x = (A n^2 + B n + C) / E meets a family of degree 2: a Pell equation, and its hits.

    E Y^2 = a n^2 + b n + c (with Y the root for squares, Y = 2 i + 1 for triangular numbers i(i+1)/2)
    becomes X^2 - D Y^2 = m with X = 2 a n + b, D = 4 a E, m = b^2 - 4 a c. Its solutions are found
    by trying every n of x's class up to `upto`: the hits are listed, and the first past the terms
    seen is named, even beyond them.
    """
    ce = -p[mono(x.name)]
    coefs = [p.get(m, Fraction(0)) / ce for m in (mono("n^2"), mono("n"), ())]
    lcm = 1
    for v in coefs:
        lcm = lcm * v.denominator // gcd(lcm, v.denominator)
    a_, b_, c_ = (int(v * lcm) for v in coefs)
    e_ = lcm
    if family == "triangular":  # 8 x + 1 = Y^2
        a, b, c = 8 * a_, 8 * b_, 8 * c_ + e_
    else:
        a, b, c = a_, b_, c_
    seen_last = x.n_of(max(x.values))
    hits: list[int] = []
    n = x.r if x.q > 1 else 1
    every = True
    while n <= upto:
        top = a * n * n + b * n + c
        if top % e_ == 0 and top >= 0:
            v = top // e_
            r = isqrt(v)
            if r * r == v:
                hits.append(n)
            else:
                every = False
        else:
            every = False
        n += x.q
    if not hits or every:
        return None
    past = [h for h in hits if h > seen_last]
    shown = ", ".join(str(h) for h in hits[:8]) + (", ..." if len(hits) > 8 else "")
    big_x, d, m = f"{2 * a}n + {b}", 4 * a * e_, b * b - 4 * a * c
    what = f"{x.name} = ({a_} n^2 + {b_} n + {c_}) / {e_}"
    test = "8 x + 1 is a square" if family == "triangular" else "x is a square"
    tail = f"; the first past the terms seen (n <= {seen_last}) is n = {past[0]}" if past else ""
    return (
        f"{what} is a {family} number ({test}) exactly when X^2 - {d} Y^2 = {m}, X = {big_x}: "
        f"on its class up to n = {upto}, at n = {shown}{tail}"
    )


def cost(x: Quantity) -> float:
    """What a quantity's terms cost in the base code."""
    return sum(evidence.base_costs([x.values[k] for k in sorted(x.values)]))


def copy(x: Quantity, y: Quantity) -> bool:
    """Has x the values of y wherever both have a term, past the first LATE of them (and 20 at least)?"""
    common = sorted(set(x.values) & set(y.values))
    if x.domain != y.domain or len(common) < 20:
        return False
    return all(x.values[k] == y.values[k] for k in common[LATE:])


def degenerate(x: Quantity) -> bool:
    """A constant, or a quantity that is one value on nine terms in ten: nothing to describe."""
    most = Counter(x.values.values()).most_common(1)[0][1]
    return most >= 0.9 * len(x.values)
