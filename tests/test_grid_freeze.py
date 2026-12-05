"""The node types, the relation finder and the workaround tests behind the grid's freeze loop.

Quantities and relations need only the standard library. The loop itself scans with the grid, so its
test is marked `needs_numpy`; it skips where numpy is not installed, and the `grid` CI job runs it.
"""

from __future__ import annotations

import importlib.util
import unittest

from semagram.grid import quantities as qs
from semagram.grid import relations as rel
from semagram.grid.quantities import Quantity
from semagram.grid.relations import mono, poly

needs_numpy = unittest.skipUnless(importlib.util.find_spec("numpy"), "numpy is not installed")

TERMS = range(1, 81)


def seq(rule, start: int = 0, stop: int = 80) -> list[int]:
    out = [0, 1]
    while len(out) < stop + 2:
        out.append(rule(out[-1], out[-2]))
    return out


PELL = seq(lambda p1, p2: 2 * p1 + p2)  # P(0) = 0, P(1) = 1, P(2) = 2, 5, 12, ...
FIB = seq(lambda f1, f2: f1 + f2)


def q(name: str, values: dict[int, int], route: str = "a", **kw) -> Quantity:
    return Quantity(name, values, frozenset({route}), **kw)


class NodeTypeTests(unittest.TestCase):
    def test_a_split_is_a_sequence_in_k(self):
        x = q("x", {n: n * n for n in TERMS})
        odd = next(c for c in qs.split(x, 2) if c.r == 1)
        self.assertEqual(odd.name, "x[2k+1]")
        self.assertEqual(odd.values[3], 49)  # n = 2 * 3 + 1
        self.assertEqual(odd.n_of(3), 7)

    def test_the_square_part_gives_core_and_root(self):
        # 1, 8, 49, 288: the N with N (N + 1) / 2 square, alternately a square and twice one.
        n_values = {1: 1, 2: 8, 3: 49, 4: 288, 5: 1681, 6: 9800, 7: 57121, 8: 332928}
        values = dict(n_values)
        for k in range(9, 21):
            values[k] = 6 * values[k - 1] - values[k - 2] + 2
        core, root = qs.power_part(q("N", values), 2)
        self.assertEqual([core.values[k] for k in range(1, 7)], [1, 2, 1, 2, 1, 2])
        self.assertEqual([root.values[k] for k in range(1, 7)], [1, 2, 7, 12, 41, 70])

    def test_no_power_part_when_a_term_has_none(self):
        self.assertEqual(qs.power_part(q("x", {n: 31 * n * n + 1 for n in TERMS}), 2), [])

    def test_the_place_among_cubes(self):
        x = q("x", {n: n**3 + 1 for n in range(2, 20)})
        place = qs.place(x, "cube")
        self.assertEqual(place.members, 0)
        self.assertEqual(place.index.values[5], 5)
        self.assertEqual(place.gap_below.values[5], 1)

    def test_one_name_for_a_commutative_combination(self):
        x, y = q("r", {n: 2 * n for n in TERMS}), q("N", {n: 6 * n for n in TERMS})
        self.assertEqual(qs.combine("gcd", x, y).name, "gcd(N, r)")
        self.assertEqual(qs.combine("gcd", y, x).name, "gcd(N, r)")

    def test_extension_by_recurrence_is_marked(self):
        x = q("x", {n: PELL[n] for n in range(1, 13)})
        longer = qs.extend(x, 60)
        self.assertTrue(longer.extended)
        self.assertEqual(longer.values[40], PELL[40])


class RelationFinderTests(unittest.TestCase):
    def test_a_quadratic_closed_form(self):
        x = q("x", {n: n * (5 * n - 3) // 2 for n in TERMS})
        found = rel.named_relations(x)
        self.assertTrue(found and found[0].strong)
        self.assertEqual(found[0].poly, poly((2, mono("x")), (-5, mono("n^2")), (3, mono("n"))))

    def test_a_closed_form_may_start_late(self):
        x = q("x", {n: (n * n if n > 6 else 1000 + n) for n in TERMS})
        found = rel.named_relations(x)
        self.assertTrue(found)
        self.assertGreater(found[0].start, 6)

    def test_a_fibonacci_closed_form_counted_by_k(self):
        # On the even places n = 2k: F(k + 1) + 2 k F(k), the shape of A249265's even terms.
        x = q("x", {k: FIB[k + 1] + 2 * k * FIB[k] for k in range(1, 61)}, q=2, r=0)
        found = rel.named_relations(x)
        self.assertTrue(found and found[0].strong)
        self.assertIn("k F(k)", rel.symbols(found[0].poly))

    def test_the_unit_relation_of_the_pell_numbers(self):
        # H(n)^2 - 2 P(n)^2 = (-1)^n with H(n) = P(n) + P(n - 1).
        h = q("H", {n: PELL[n] + PELL[n - 1] for n in TERMS})
        p = q("P", {n: PELL[n] for n in TERMS})
        found = [r for r in rel.among([h, p]) if r.strong]
        self.assertEqual(len(found), 1)
        self.assertEqual(rel.symbols(found[0].poly), {"H", "P", "(-1)^n"})

    def test_a_relation_counts_only_for_a_quantity_it_determines(self):
        # x y = 2 y holds wherever y is 0, which is nearly everywhere: it determines neither.
        y = q("y", {n: (1 if n == 1 else 0) for n in TERMS})
        x = q("x", {n: n * n for n in TERMS})
        self.assertFalse([r for r in rel.among([x, y]) if r.strong])

    def test_a_sparse_closed_form_on_a_short_class_is_strong(self):
        # 24 terms on n = 7k + 1, a straight line: two of the catalogue's columns, not all of them.
        x = q("x", {k: 10 * k + 5 for k in range(1, 25)}, q=7, r=1)
        found = rel.named_relations(x)
        self.assertTrue(found and found[0].strong)
        self.assertGreater(found[0].bits / found[0].cost, 0.9)

    def test_a_recurrence_line_becomes_a_relation(self):
        p = rel.from_recurrence("x", "t(n) = 6 t(n-2) - t(n-4) + 2")
        self.assertEqual(p, poly((1, mono("x")), (-6, mono("x@2")), (1, mono("x@4")), (-2, ())))


class WorkaroundTests(unittest.TestCase):
    def setUp(self):
        self.s = {n: n**3 + 2 * n for n in TERMS}
        self.frozen = q("s - n", {n: self.s[n] - n for n in TERMS})

    def test_a_rebuild_through_other_nodes_is_caught(self):
        # (s - 1) - (n - 1) has the values of the frozen s - n.
        x = q("(s - 1) - (n - 1)", {n: (self.s[n] - 1) - (n - 1) for n in TERMS})
        self.assertIs(rel.rebuilds(x, [self.frozen]), self.frozen)

    def test_a_lag_and_a_rescaling_are_caught(self):
        x = q("lagged", {n: 3 * (self.s[n - 2] - (n - 2)) + n for n in range(3, 81)})
        self.assertIs(rel.rebuilds(x, [self.frozen]), self.frozen)

    def test_a_mix_of_frozen_quantities_is_caught(self):
        other = q("t", {n: 2**n for n in TERMS})
        x = q("mix", {n: 2 * self.frozen.values[n] - 3 * other.values[n] for n in TERMS})
        self.assertIsNotNone(rel.rebuilds(x, [self.frozen, other]))

    def test_a_closed_form_is_not_a_workaround(self):
        x = q("x", {n: n * n + 1 for n in TERMS})
        self.assertIsNone(rel.rebuilds(x, [self.frozen]))

    def test_freezing_one_pell_sequence_does_not_ban_its_companion(self):
        # H = P + P(n - 1) follows P's recurrence, so it is a combination of two shifts of P.
        p = q("P", {n: PELL[n] for n in TERMS})
        h = q("H", {n: PELL[n] + PELL[n - 1] for n in TERMS})
        self.assertIsNone(rel.rebuilds(h, [p]))

    def test_the_same_values_by_another_route_survive(self):
        # The root of N's square part is a(n), found by another routine: a find, not a workaround.
        a = q("a", {n: PELL[n] for n in TERMS}, route="a")
        root = q("root of N", {n: PELL[n] for n in TERMS}, route="square_triangular")
        self.assertIsNone(rel.rebuilds(root, [a]))
        self.assertIsNotNone(rel.express(root, [a]))

    def test_a_relation_times_a_quantity_follows(self):
        frozen = [poly((1, mono("x")), (-1, mono("y")))]
        self.assertTrue(rel.follows(poly((1, mono("x", "z")), (-1, mono("y", "z"))), frozen))
        self.assertFalse(rel.follows(poly((1, mono("x")), (-1, mono("z"))), frozen))

    def test_dividing_out_a_quantity_a_frozen_relation_ties_in(self):
        # q = s // f with s = n f: q f = s gives q = n once f is divided out, though f is not in q - n.
        frozen = [
            poly((1, mono("s")), (-1, mono("n", "f"))),
            poly((1, mono("q", "f")), (-1, mono("s"))),
        ]
        candidate = poly((1, mono("q")), (-1, mono("n")))
        self.assertFalse(rel.follows(candidate, frozen))
        self.assertTrue(rel.follows(candidate, frozen, nonzero=frozenset({"f"})))

    def test_a_rescaled_copy_is_an_alias_and_a_shifted_one_is_not(self):
        g = q("g", {n: FIB[n] for n in TERMS})
        self.assertTrue(rel.alias(q("h", {n: 3 * FIB[n] - 1 for n in TERMS}), g))
        self.assertFalse(rel.alias(q("h", {n: FIB[n] + n * n for n in TERMS}), g))
        self.assertFalse(rel.alias(q("h", {n: FIB[n + 1] for n in TERMS}), g))

    def test_a_shifted_relation_follows(self):
        frozen = [poly((1, mono("x")), (-2, mono("x@1")))]
        self.assertTrue(rel.follows(poly((1, mono("x@1")), (-2, mono("x@2"))), frozen))

    def test_dividing_out_a_nonzero_quantity(self):
        # q = big // N with big = N^2 + N: N q = N^2 + N, so q = N + 1 where N is never 0.
        frozen = [
            poly((1, mono("q", "N")), (-1, mono("big"))),
            poly((1, mono("N", "N")), (1, mono("N")), (-1, mono("big"))),
        ]
        candidate = poly((1, mono("q")), (-1, mono("N")), (-1, ()))
        self.assertFalse(rel.follows(candidate, frozen))
        self.assertTrue(rel.follows(candidate, frozen, nonzero=frozenset({"N"})))

    def test_a_whole_range_relation_read_on_a_class(self):
        # a(n) - (3 - (-1)^n) a(n - 1) + a(n - 2) = 0 on n = 2k: a[2k] - 2 a[2k+1](k-1) + a[2k](k-1) = 0.
        p = poly((1, mono("a")), (-3, mono("a@1")), (1, mono("(-1)^n", "a@1")), (1, mono("a@2")))
        moved = rel.on_class(p, 2, 0, {"a[2k+0]", "a[2k+1]"})
        self.assertEqual(moved, poly((1, mono("a[2k+0]")), (-2, mono("a[2k+1]@1")), (1, mono("a[2k+0]@1"))))


@needs_numpy
class LoopTests(unittest.TestCase):
    def test_a_cross_route_relation_is_shelved_and_the_rebuild_dropped(self):
        from semagram.grid import freeze

        start = freeze.Start(
            [
                q("a", {n: PELL[n] for n in range(1, 61)}),
                q("N", {n: 2 * PELL[n] ** 2 for n in range(1, 61)}, route="other"),
            ],
            frozen=["a"],
        )
        run = freeze.Run(start, None, most=6, seconds=120)
        out = run.go()
        texts = [s["text"] for s in out["shelf"]]
        self.assertIn("N = 2 a^2", texts)
        self.assertTrue(all(not t.startswith("a:") for t in texts))  # a's own lines are frozen

    def test_a_copy_is_not_made_but_an_affine_rewrite_is(self):
        from semagram.grid import freeze

        c = q("c", {n: PELL[n] for n in TERMS})
        s = q("s", {n: PELL[n] ** 2 + 5 for n in TERMS})
        run = freeze.Run(freeze.Start([c, s]), None)
        run._base()
        self.assertIsNone(run._add(qs.combine("%", c, s)))  # c % s = c
        # big // N = N + 1 is N again, shifted: made, for its square part is not N's.
        n_ = q("N", {n: 2 * PELL[n] ** 2 for n in TERMS})
        big = q("big", {n: n_.values[n] * (n_.values[n] + 1) for n in TERMS})
        run2 = freeze.Run(freeze.Start([n_, big]), None)
        run2._base()
        self.assertIsNotNone(run2._add(qs.combine("//", big, n_)))

    def test_a_copy_past_its_first_terms_is_a_copy(self):
        from semagram.grid import freeze

        c = q("c", {n: n // 2 for n in TERMS})
        late = q("late", {n: (c.values[n] if n > 3 else 99) for n in TERMS})
        self.assertTrue(freeze.copy(late, c))
        self.assertFalse(freeze.copy(q("x", {n: c.values[n] + (n > 50) for n in TERMS}), c))

    def test_a_place_is_frozen_with_its_definition(self):
        from semagram.grid import freeze

        x = q("x", {n: n * n + n % 3 + 1 for n in TERMS})
        run = freeze.Run(freeze.Start([x]), None)
        run._base()
        pl = qs.place(x, "square")
        for y in (pl.index, pl.gap_below, pl.gap_above):
            run._add(y)
        run._define_place(x, pl)
        frozen = [p for _, p in run.frozen_r]
        i, below = pl.index.name, pl.gap_below.name
        candidate = poly((1, mono("x")), (-1, mono(i, i)), (-1, mono(below)))
        self.assertTrue(rel.follows(candidate, frozen))

    def test_a_base_alias_is_left_out_but_not_a_frozen_quantity(self):
        from semagram.grid import freeze

        start = freeze.Start(
            [
                q("a", {n: PELL[n] for n in range(1, 61)}),
                q("g", {n: FIB[n] for n in range(1, 61)}),
                q("h", {n: 2 * FIB[n] for n in range(1, 61)}),
            ],
            frozen=["a"],
        )
        run = freeze.Run(start, None)
        kept = [x.name for x in run._base()]
        self.assertEqual(kept, ["a", "g"])
        self.assertIn("a rescaled copy of g", start.left_out[-1]["why"])

    def test_the_closure_rule_reads_a_recurrence_at_any_lag(self):
        from semagram.grid import freeze

        # a(n) = 2 a(n - 7) - a(n - 14): each class mod 7 is a line, and the class's recurrence is no news.
        a = q("a", {n: (n % 7 + 1) * n + n % 7 for n in range(1, 120)})
        run = freeze.Run(freeze.Start([a], frozen=["a"]), None)
        run._base()
        cls = next(c for c in freeze.qs.split(a, 7) if c.r == 3)
        run._add(cls)
        self.assertEqual(run._order(a), 14)
        self.assertIn("a class", run._closure_rule(cls))

    def test_pell_hits_past_the_terms_seen(self):
        from semagram.grid import freeze

        # A249264's odd places past the start: x = (n + 1)(5 n - 1) / 8 on n = 2k + 1, a heptagonal number.
        x = Quantity("x", {k: (2 * k + 2) * (10 * k + 4) // 8 for k in range(6, 100)}, frozenset({"a"}), 2, 1)
        p = poly((8, mono("x")), (-5, mono("n^2")), (-4, mono("n")), (1, ()))
        text = freeze.pell(p, x, "triangular", upto=10_000)
        self.assertIn("n = 1, 9, 441", text)
        self.assertIn("first past the terms seen (n <= 199) is n = 441", text)


if __name__ == "__main__":
    unittest.main()
