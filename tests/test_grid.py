"""The search grid: node-functions, views, the recurrence scorer, evidence, the bank and the blind test.

The first classes need only the standard library. The ones marked `needs_numpy` build a small
bank; they skip where numpy is not installed, and the `grid` CI job runs them.
"""

from __future__ import annotations

import contextlib
import importlib.util
import io
import math
import os
import tempfile
import unittest
from fractions import Fraction
from unittest import mock

from semagram import oeis
from semagram.__main__ import main
from semagram.grid import evidence, key, nodes, recurrence
from semagram.grid.views import views

needs_numpy = unittest.skipUnless(importlib.util.find_spec("numpy"), "numpy is not installed")

CUBES = {n: (n * (n + 1) // 2) ** 2 for n in range(1, 31)}


def collatz_steps(n: int) -> int:
    steps = 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
        steps += 1
    return steps


class NodeTests(unittest.TestCase):
    def test_an_expression_is_computed_exactly(self):
        tree = ("sq", ("tri", ("n",)))
        self.assertEqual(nodes.evaluate(tree, 5), [0, 1, 9, 36, 100])
        self.assertEqual(nodes.show(tree), "sq(tri(n))")
        self.assertEqual(nodes.size(tree), 3)

    def test_undefined_values_are_none_and_stay_none(self):
        self.assertEqual(nodes.evaluate(("//", ("7",), ("n",)), 3), [None, 7, 3])
        self.assertEqual(nodes.evaluate(("cumsum", ("//", ("7",), ("-", ("n",), ("1",)))), 4), [None] * 4)
        self.assertIsNone(nodes.evaluate(("fact", ("-", ("n",), ("1",))), 1)[0])

    def test_a_tower_of_powers_ends(self):
        tower = ("pow2", ("pow2", ("pow2", ("n",))))
        self.assertIsNone(nodes.evaluate(tower, 6)[5])

    def test_no_value_overflows(self):
        self.assertEqual(nodes.evaluate(("pow", ("7",), ("n",)), 40)[39], 7**39)

    def test_a_run_may_take_a_subset_and_always_has_n(self):
        self.assertEqual([node.name for node in nodes.pick(["+", "2"])], ["n", "2", "+"])
        with self.assertRaises(nodes.UnknownNodeError):
            nodes.pick(["sine"])


class ViewTests(unittest.TestCase):
    def test_views_that_can_be_turned_back_give_the_target_back(self):
        terms = {n: n**3 + 2 for n in range(1, 15)}
        for view in views(terms):
            if view.rebuild is not None:
                self.assertEqual(view.rebuild(view.values), terms, view.name)

    def test_a_ratio_view_needs_whole_ratios(self):
        names = [v.name for v in views({n: n * n + 1 for n in range(10)})]
        self.assertNotIn("t(n+1) / t(n)", names)
        factorials = {n: math.factorial(n) for n in range(10)}
        ratio = next(v for v in views(factorials) if v.family == "ratio")
        self.assertEqual(ratio.values, list(range(1, 10)))

    def test_a_residue_view_starts_at_the_first_n_in_its_class(self):
        by_name = {v.name: v for v in views({n: 10 * n for n in range(1, 13)})}
        self.assertEqual((by_name["t(3n+0)"].start, by_name["t(3n+0)"].values), (1, [30, 60, 90, 120]))
        self.assertEqual((by_name["t(3n+1)"].start, by_name["t(3n+1)"].values), (0, [10, 40, 70, 100]))

    def test_doubling_sets_t_of_2n_beside_t_of_n(self):
        terms = {n: collatz_steps(n) for n in range(1, 41)}
        doubling = next(v for v in views(terms) if v.name == "t(2n) - t(n)")
        self.assertEqual(set(doubling.values), {1})
        self.assertEqual(len(doubling.values), 20)


class RecurrenceTests(unittest.TestCase):
    def test_fibonacci(self):
        fib = [0, 1]
        while len(fib) < 18:
            fib.append(fib[-1] + fib[-2])
        rules, tried = recurrence.find(fib)
        self.assertEqual(str(rules[0]), "t(n) = t(n-1) + t(n-2)")
        self.assertGreater(tried, 0)
        self.assertEqual(recurrence.extend(fib, rules[0], 20)[-2:], [2584, 4181])

    def test_a_rule_that_holds_only_from_some_n_says_from_where(self):
        values = [5, 1, 4, 1, 5, 9, 2] + [n * n - 3 for n in range(7, 30)]
        rule = recurrence.find(values)[0][0]
        self.assertEqual(str(rule), "t(n) = 2 t(n-1) - t(n-2) + 2")
        self.assertEqual(rule.since, 7)

    def test_a_rule_on_each_class_of_n_mod_7(self):
        # OEIS A173644, proved in the library: a straight line on each class mod 7.
        def a173644(n: int) -> int:
            d = 1
            while (d * (2 * n + d)) % 7:
                d += 1
            return d * (2 * n + d) // 7

        rules, _ = recurrence.find([a173644(n) for n in range(1, 61)])
        self.assertEqual(str(rules[0]), "t(n) = 2 t(n-7) - t(n-14)")

    def test_coefficients_may_be_fractions(self):
        values = [Fraction(3) ** n for n in range(12)]
        halves = [int(v) for v in values]
        rule = recurrence.find(halves)[0][0]
        self.assertEqual(rule.coeffs, (Fraction(3),))

    def test_shuffled_values_follow_no_rule(self):
        mixed = evidence.scramble(CUBES, 3)
        self.assertEqual(recurrence.find([mixed[n] for n in sorted(mixed)])[0], [])


class EvidenceTests(unittest.TestCase):
    def test_a_scrambled_copy_keeps_the_values_and_is_repeatable(self):
        copy = evidence.scramble(CUBES, 5)
        self.assertEqual(sorted(copy.values()), sorted(CUBES.values()))
        self.assertNotEqual(copy, CUBES)
        self.assertEqual(copy, evidence.scramble(CUBES, 5))

    def test_matching_what_is_nearly_always_there_is_worth_little(self):
        mostly_zero = [0] * 39 + [1]
        distinct = list(range(40))
        self.assertLess(evidence.bits([0] * 40, mostly_zero * 5), 5)
        self.assertGreater(evidence.bits(distinct, distinct * 5), 100)

    def test_every_view_has_a_pool(self):
        pool = evidence.pools(CUBES)
        self.assertEqual(len(pool["t(n)"]), evidence.COPIES * len(CUBES))
        self.assertIn("t(n) mod 2", pool)


class KeyTests(unittest.TestCase):
    ENTRY = "\n".join(
        [
            "%S A000001 0,1,4,9,16,25,36,49,64,81,100,121,144,169,196,",
            "%N A000001 A sequence made for this test.",
            "%F A000001 Conjecture: a(n) = n^2 for n > 2.",
            "%F A000001 Conjecture: a(n) = n^3.",
            "%O A000001 0,3",
        ]
    )

    def test_the_key_keeps_only_formulas_that_hold_with_their_terms(self):
        items = key.items([oeis.parse_entry(self.ENTRY)])
        self.assertEqual(len(items), 1)
        item = items[0]
        self.assertEqual((item["a"], item["formula"], item["from"], item["first"]), ("A000001", "n^2", 3, 0))
        self.assertEqual(item["terms"][:4], [0, 1, 4, 9])

    def test_reading_a_missing_key_says_how_to_write_it(self):
        with tempfile.TemporaryDirectory() as root, mock.patch.dict(os.environ, {"SEMAGRAM_ROOT": root}):
            with self.assertRaises(key.NoKeyError) as raised:
                key.read()
            self.assertIn("python -m semagram grid key", str(raised.exception))


@needs_numpy
class BankTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from semagram.grid import bank

        cls.bank_module = bank
        cls.bank = bank.build(4)

    def test_the_same_sequence_is_kept_once_under_its_smallest_expression(self):
        squares = [n * n for n in range(self.bank_module.SHORTEST)]
        rows = self.bank.candidates(0, squares)
        self.assertEqual(len(rows), 1)
        self.assertEqual(self.bank.tree(rows[0]), ("sq", ("n",)))

    def test_the_fast_values_are_the_exact_values(self):
        length = self.bank_module.LENGTH
        for level, base in zip(self.bank.levels, self.bank.starts, strict=False):
            for i in range(0, len(level.values), max(1, len(level.values) // 60)):
                good = self.bank_module.CUTS[int(level.cut[i])]
                exact = nodes.evaluate(self.bank.tree(int(base) + i), length)
                self.assertEqual(level.values[i, :good].tolist(), exact[:good], self.bank.tree(int(base) + i))

    def test_a_row_that_outgrows_64_bits_is_kept_for_its_first_stretch(self):
        # 2^(n^2) passes 2^62 at n = 8, so it is good for exactly the shortest stretch.
        rows = self.bank.candidates(0, [2 ** (n * n) for n in range(8)])
        self.assertEqual([self.bank.tree(r) for r in rows], [("pow2", ("sq", ("n",)))])

    def test_a_run_may_use_a_subset_of_the_node_functions(self):
        small = self.bank_module.build(3, ["1", "+"])
        self.assertEqual({node.name for node in small.nodes}, {"n", "1", "+"})
        self.assertEqual(small.candidates(0, [n * n for n in range(8)]), [])

    def test_agreement_is_the_share_the_nearest_row_gets_right(self):
        squares_but_one = [n * n for n in range(10)]
        squares_but_one[4] = 99
        self.assertAlmostEqual(self.bank.agreement(0, squares_but_one), 0.9)


@needs_numpy
class ScanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from semagram.grid import bank, scan

        cls.scan = scan
        cls.bank = bank.build(4)

    def test_the_cubes_come_back_as_a_squared_triangular_number(self):
        found = self.scan.scan(CUBES, self.bank)
        group = found.strong(30)[0]
        self.assertEqual(group.best.text, "t(n) = sq(tri(n))")
        self.assertEqual(group.best.predicted[31], (31 * 32 // 2) ** 2)
        self.assertGreater(len(group.hits), 1)  # other views say the same sequence

    def test_a_scrambled_copy_has_no_strong_hit(self):
        for seed in range(5):
            found = self.scan.scan(evidence.scramble(CUBES, seed), self.bank)
            self.assertEqual(found.strong(30), [])

    def test_a_property_is_reported_as_a_property(self):
        found = self.scan.scan({n: collatz_steps(n) for n in range(1, 41)}, self.bank)
        best = found.strong(40)[0].best
        self.assertEqual((best.text, best.generative), ("t(2n) - t(n) = 1", False))

    def test_the_recurrence_scorer_works_without_a_bank(self):
        found = self.scan.scan({n: 4 * 4**n - 6 * 2**n for n in range(20)}, None)
        self.assertEqual(found.strong(19)[0].best.text, "t(n) = 6 t(n-1) - 8 t(n-2)")

    def test_the_digest_is_lines_a_prompt_can_carry(self):
        lines = self.scan.digest(self.scan.scan(CUBES, self.bank), 30)
        self.assertIn("t(n) = sq(tri(n))", lines[0])
        self.assertIn("describes the whole sequence", lines[0])

    def test_the_command_line_prints_the_digest(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = main(["grid", "scan", "--depth", "3", "--offset", "1", *[str(v) for v in CUBES.values()]])
        self.assertEqual(code, 0)
        self.assertIn("t(n) = sq(tri(n))", out.getvalue())


@needs_numpy
class TrialTests(unittest.TestCase):
    @staticmethod
    def _item(a: str, kind: str, formula: str, start: int | None, terms: list[int]) -> dict:
        return {
            "a": a,
            "kind": kind,
            "text": f"a(n) = {formula}",
            "formula": formula,
            "from": start,
            "first": 0,
            "terms": terms,
        }

    FIBONACCI = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597]
    KEY = {
        "source": "a test",
        "items": [
            _item("A000001", "closed form", "n^2", 3, [7, 7, 7] + [n * n for n in range(3, 30)]),
            _item("A000002", "recurrence", "a(n-1) + a(n-2)", None, FIBONACCI),
            _item("A000003", "closed form", "n", None, list(range(8))),  # too short to count
        ],
    }

    def test_the_trial_finds_what_is_findable_and_reports_it(self):
        from semagram.grid import bank, report, trial

        results = trial.run(self.KEY, bank.build(3), copies_wanted=10)
        self.assertEqual((results["key"]["items"], results["key"]["included"]), (3, 2))
        self.assertEqual(results["found"], 2)
        self.assertEqual(results["scrambled"]["strong"], 0)
        self.assertEqual(trial.verdict(results), "supported")
        self.assertEqual(results["first_guess"], {"made": 2, "right": 2})
        with tempfile.TemporaryDirectory() as root, mock.patch.dict(os.environ, {"SEMAGRAM_ROOT": root}):
            report.write(results)
            with open(os.path.join(root, "research", "grid-g0.md"), encoding="utf-8") as f:
                self.assertIn("**Result:**", f.read())

    def test_a_formula_is_judged_on_terms_the_grid_never_saw(self):
        from semagram.grid import trial
        from semagram.grid.scan import Hit

        item = self.KEY["items"][0]
        known, train = trial.split(item)
        truth = trial.carried_on(item, known, 5)
        self.assertEqual((min(truth), truth[34]), (3, 34 * 34))
        right = Hit("bank", "t(n)", "whole", "t(n) = sq(n)", 2, 3, 17, 80.0, {n: n * n for n in range(3, 40)})
        wrong = Hit("bank", "t(n)", "whole", "t(n) = ?", 2, 3, 17, 80.0, {**right.predicted, 29: 0})
        short = Hit("bank", "t(n)", "whole", "t(n) = ?", 2, 3, 17, 80.0, {n: n * n for n in train})
        self.assertTrue(trial.says(right, truth, max(train), max(known)))
        self.assertFalse(trial.says(wrong, truth, max(train), max(known)))
        self.assertFalse(trial.says(short, truth, max(train), max(known)))


if __name__ == "__main__":
    unittest.main()
