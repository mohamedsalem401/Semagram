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

    def test_elias_delta_lengths(self):
        self.assertEqual([evidence.delta(k) for k in (1, 2, 3, 4, 7, 8, 15, 16)], [1, 4, 4, 5, 5, 8, 8, 9])
        with self.assertRaises(ValueError):
            evidence.delta(0)

    def test_the_integer_code_is_a_proper_code(self):
        # Kraft: the lengths of a prefix code satisfy sum 2^-length <= 1.
        self.assertLessEqual(sum(2.0 ** -evidence.integer_bits(v) for v in range(-5000, 5001)), 1.0)

    def test_what_is_nearly_always_there_costs_little(self):
        self.assertLess(sum(evidence.base_costs([2] * 40)), 12)  # its first value, then about log2 40
        self.assertLess(sum(evidence.base_costs([0] * 39 + [1])), 16)

    def test_a_large_new_value_costs_about_its_size(self):
        costs = evidence.base_costs([1, 10**12])
        self.assertGreater(costs[1], 40)
        self.assertLess(costs[1], 55)

    def test_the_base_code_does_not_care_about_order(self):
        values = [CUBES[n] % 97 for n in sorted(CUBES)]
        mixed = [evidence.scramble(CUBES, 1)[n] % 97 for n in sorted(CUBES)]
        self.assertAlmostEqual(sum(evidence.base_costs(values)), sum(evidence.base_costs(mixed)))


class LengthTests(unittest.TestCase):
    def test_a_deeper_bank_leaves_a_short_pattern_its_bar(self):
        from semagram.grid.lengths import Pattern, length

        shallow = Pattern("bank", 0, nodes=3, of_size=151, in_bank=1_302)
        deep = Pattern("bank", 0, nodes=3, of_size=151, in_bank=51_508_059)
        self.assertEqual(length(shallow), length(deep))

    def test_a_later_start_and_a_larger_pattern_cost_more(self):
        from semagram.grid.lengths import Pattern, length

        base = Pattern("recurrence", 0, lag=1, order=2, pairs=40)
        self.assertLess(length(base), length(Pattern("recurrence", 8, lag=1, order=2, pairs=40)))
        self.assertLess(length(base), length(Pattern("recurrence", 0, lag=3, order=5, pairs=40)))

    def test_each_scaler_is_a_proper_code(self):
        from semagram.grid.evidence import delta

        # by size and small first, over every (lag, order); flat is uniform by construction
        pairs = [(lag, order) for lag in range(1, 400) for order in range(400)]
        by_size = sum(2.0 ** -(delta(lag) + delta(order + 1)) for lag, order in pairs)
        small_first = sum(2.0 ** -(lag + order + 1) for lag in range(1, 60) for order in range(60))
        self.assertLessEqual(by_size, 1.0)
        self.assertLessEqual(small_first, 1.0)

    def test_the_recurrence_pairs_do_not_depend_on_the_values(self):
        from semagram.grid.lengths import recurrence_pairs

        self.assertEqual(recurrence_pairs(11), recurrence_pairs(11))
        self.assertLess(recurrence_pairs(11), recurrence_pairs(30))


class ClockTests(unittest.TestCase):
    def test_a_stage_keeps_its_seconds_and_calls(self):
        from semagram.grid.clock import Clock

        clock = Clock()
        for _ in range(3):
            with clock.stage("work"):
                sum(range(1000))
        with self.assertRaises(ValueError), clock.stage("fails"):
            raise ValueError
        table = clock.table()
        self.assertEqual((table["work"]["calls"], table["fails"]["calls"]), (3, 1))
        self.assertGreaterEqual(table["work"]["seconds"], 0)

    def test_peak_memory_is_a_size_or_unknown(self):
        from semagram.grid.clock import peak_memory

        peak = peak_memory()
        self.assertTrue(peak is None or peak > 1_000_000)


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

    KNOWN = "\n".join(
        [
            "%S A000002 0,1,8,27,64,125,216,343,512,729,1000,1331,1728,2197,2744,3375,4096,4913,5832,",
            "%N A000002 Another sequence made for this test.",
            "%F A000002 a(n) = n^3. - _A. Contributor_, Jan 01 2020",
            "%F A000002 Conjecture: a(n) = n^4.",
            "%O A000002 0,3",
        ]
    )

    def test_a_formula_the_entry_states_as_known_is_read_like_a_conjecture(self):
        found = oeis.formulas(oeis.parse_entry(self.KNOWN))
        self.assertEqual([(f["formula"], f["test"]["result"]) for f in found], [("n^3", "tested")])

    def test_an_item_counts_only_if_its_formula_holds_on_twelve_shown_terms(self):
        item = key.items([oeis.parse_entry(self.ENTRY)])[0]  # 15 terms: 10 shown, from n = 3 on: 7
        self.assertEqual(key.holds_on_shown(item), 7)
        self.assertFalse(key.eligible(item))
        longer = {**item, "terms": [n * n for n in range(30)]}  # 20 shown, 17 from n = 3
        self.assertTrue(key.eligible(longer))

    def test_g1_draws_g0s_mix_of_kinds(self):
        first = (
            [{"kind": "recurrence"}] * 150
            + [{"kind": "closed form"}] * 125
            + [{"kind": "generating function"}] * 18
        )
        quotas = key.quotas(first, 600)
        self.assertEqual(sum(quotas.values()), 600)
        self.assertEqual(quotas, {"closed form": 256, "recurrence": 307, "generating function": 37})

    def test_g1_leaves_out_g0s_entries_and_those_defined_by_a_formula(self):
        entries = [oeis.parse_entry(self.KNOWN), oeis.parse_entry(self.KNOWN.replace("A000002", "A000003"))]
        first = [{"a": "A000003", "kind": "closed form"}]
        drawn = key.second_items(entries, first)
        self.assertEqual([item["a"] for item in drawn], ["A000002"])
        named = self.KNOWN.replace("Another sequence made for this test.", "a(n) = n^3.")
        self.assertEqual(key.second_items([oeis.parse_entry(named)], first), [])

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
        self.assertEqual(
            (results["key"]["items"], results["key"]["included"], results["key"]["counted"]), (3, 2, 2)
        )
        self.assertEqual(results["found"], 2)
        self.assertEqual(results["scrambled"]["strong"], 0)
        self.assertEqual(trial.verdict(results), "supported")
        self.assertEqual(results["first_guess"], {"made": 2, "right": 2})
        timing = results["timing"]
        self.assertEqual(len(timing["bank_seconds_by_size"]), 3)
        self.assertIn("scan the key", timing["phases"])
        self.assertIn("scan: recurrences", timing["stages"])
        self.assertIn("bank: look-ups", timing["stages"])
        self.assertTrue(all(row["seconds"] >= 0 for row in results["items"]))
        with tempfile.TemporaryDirectory() as root, mock.patch.dict(os.environ, {"SEMAGRAM_ROOT": root}):
            report.write(results)
            with open(os.path.join(root, "research", "grid-g1.md"), encoding="utf-8") as f:
                page = f.read()
            self.assertIn("**Result:**", page)
            self.assertIn("## How long it took", page)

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
