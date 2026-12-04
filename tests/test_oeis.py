import tempfile
import unittest
from pathlib import Path

from semagram import oeis


def entry(number, name, data, formula=(), comment=(), offset="0,1", keyword="nonn,easy"):
    return {
        "number": number,
        "name": name,
        "data": ",".join(str(x) for x in data),
        "offset": offset,
        "formula": list(formula),
        "comment": list(comment),
        "keyword": keyword,
    }


SQUARES = entry(
    290,
    "The squares: a(n) = n^2.",
    [n * n for n in range(30)],
    formula=["Conjecture: a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n > 2. - _Some One_, Jan 01 2020"],
)


class ParserTests(unittest.TestCase):
    def test_arithmetic_and_earlier_terms(self):
        known = {n: n * (n + 1) // 2 for n in range(40)}
        self.assertEqual(oeis.test_formula("n(n + 1)/2", known)["result"], "tested")
        self.assertEqual(oeis.test_formula("a(n-1) + n", known)["result"], "tested")
        self.assertEqual(oeis.test_formula("2*a(n-1) - a(n-2) + 1", known)["result"], "tested")
        self.assertEqual(oeis.test_formula("(n^2 + n)/2", known)["result"], "tested")

    def test_a_wrong_formula_is_caught_with_the_term(self):
        t = oeis.test_formula("n^2", {n: n * (n + 1) // 2 for n in range(10)})
        # 0 = 0 holds; at n = 1 the term is 1 and n^2 = 1 holds; at n = 2 the term is 3, not 4.
        self.assertEqual((t["result"], t["n"], t["expected"], t["got"]), ("refuted", 2, 3, "4"))

    def test_what_it_cannot_read_stays_untested(self):
        for rhs in ("binomial(n, 2)", "A000217(n)", "floor(n/2)", "n!", "n^(1/2)"):
            self.assertEqual(oeis.test_formula(rhs, {n: n for n in range(10)})["result"], "unparsed", rhs)

    def test_start_index(self):
        # a(n) = 2 a(n-1) holds only from n = 2 on here.
        known = {0: 5, 1: 1, 2: 2, 3: 4, 4: 8, 5: 16, 6: 32, 7: 64}
        self.assertEqual(oeis.test_formula("2*a(n-1)", known)["result"], "refuted")
        self.assertEqual(oeis.test_formula("2*a(n-1)", known, start=2)["result"], "tested")

    def test_a_fitted_recurrence_needs_terms_beyond_its_coefficients(self):
        # Ten earlier terms, checked on ten: as many as a fit would use, so no evidence.
        known = {n: 1 for n in range(20)}
        rhs = " + ".join(f"a(n-{i})" for i in range(1, 11)) + " - 9"
        self.assertEqual(oeis.test_formula(rhs, known)["result"], "too few terms")
        self.assertEqual(oeis.test_formula(rhs, {n: 1 for n in range(25)})["result"], "tested")

    def test_powers_past_64_and_below_zero(self):
        known = {n: (3 - (-1) ** n) * n // 2 for n in range(1, 80)}
        self.assertEqual(oeis.test_formula("(3 - (-1)^n)*n/2", known)["result"], "tested")
        self.assertEqual(oeis.test_formula("2^(n-3)", {1: 0, 2: 0})["result"], "refuted")
        self.assertEqual(oeis.test_formula("10^(10^9)", {1: 0})["result"], "unparsed")

    def test_terms_respect_the_offset(self):
        self.assertEqual(oeis.terms({"data": "1,4,9", "offset": "1,2"}), {1: 1, 2: 4, 3: 9})


class ConjectureTests(unittest.TestCase):
    def test_finds_tests_and_cites(self):
        [c] = oeis.conjectures(SQUARES)
        self.assertEqual(c["a"], "A000290")
        self.assertEqual(c["kind"], "recurrence")
        self.assertEqual(c["definition"], "formula")
        self.assertEqual(c["formula"], "3*a(n-1) - 3*a(n-2) + a(n-3)")
        self.assertEqual(c["test"]["result"], "tested")
        self.assertNotIn("Some One", c["text"])  # the contributor's signature is dropped; the A-number cites

    def test_settled_conjectures_rank_below_open_ones(self):
        settled = dict(SQUARES, number=291, formula=SQUARES["formula"] + ["The conjecture was proved by X."])
        ranked = oeis.rank([settled, SQUARES])
        self.assertEqual([c["a"] for c in ranked], ["A000290", "A000291"])
        self.assertTrue(ranked[1]["settled_in_entry"])

    def test_what_settles_a_conjecture(self):
        for line in (
            "The conjecture was proved by X.",
            "[Conjecture verified by X.]",
            "Michael Chu's conjecture above is true.",
            "The conjectural recurrence above is an easy consequence of the formula.",
        ):
            self.assertTrue(oeis.settles(line), line)
        for line in (
            "Conjecture: a(n) = n. No proof of this has been found.",
            "Conjecture verified for n <= 1000.",
            "Conjecture: a(n) = n, confirmed up to 10^6.",
            "Conjecture: no counterexample below 10^9.",
        ):
            self.assertFalse(oeis.settles(line), line)

    def test_what_the_formula_is_tested_against(self):
        def result(line, data):
            return oeis.conjectures(entry(1, "x", data, formula=[line]))[0]["test"]["result"]

        fib = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89]
        # a(n) is not alone on the left, so a(n) = 0 is not the claim.
        self.assertEqual(result("Conjecture: a(n+2) - a(n+1) - a(n) = 0.", fib), "no formula")
        # A starting index in a later sentence does not belong to the formula.
        data = [0] * 6 + [n * n + 1 for n in range(6, 30)]
        self.assertEqual(result("Conjecture: a(n) = n^2 + 1. Also a(n) < 2^n for n > 5.", data), "refuted")
        self.assertEqual(result("Conjecture: a(n) = n^2 + 1 for n > 5.", data), "tested")
        # Conditions: "n even", one before the word "conjecture", and words that only contain one.
        self.assertEqual(result("Conjecture: a(n) = n for n even.", fib), "conditional")
        self.assertEqual(result("For odd n, it is conjectured that a(n) = n.", fib), "conditional")
        squares = [n * n for n in range(30)]
        self.assertEqual(result("Conjecture (seven terms are coprime): a(n) = n^2.", squares), "tested")

    def test_hard_words_rank_lower(self):
        primes = entry(
            40, "The primes.", [2, 3, 5, 7, 11], comment=["Conjecture: there are infinitely many."]
        )
        self.assertLess(oeis.score(oeis.conjectures(primes)[0]), oeis.score(oeis.conjectures(SQUARES)[0]))


SEQ = """%I A000290 M3356 N1350 #400 Dec 01 2026 00:00:00
%S A000290 0,1,4,9,16,25,36,49,64,81,100,121,144,169,196,225,256,289,324,361,400,441,
%T A000290 484,529,576,625
%N A000290 The squares: a(n) = n^2.
%C A000290 Also the sum of the first n odd numbers.
%F A000290 Conjecture: a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n > 2. - _Some One_, Jan 01 2020
%O A000290 0,3
%K A000290 nonn,easy,core
"""


class DatabaseTests(unittest.TestCase):
    def test_internal_format(self):
        e = oeis.parse_entry(SEQ)
        self.assertEqual(e["number"], 290)
        self.assertEqual(oeis.terms(e)[25], 625)
        self.assertEqual(e["offset"], "0,3")
        self.assertEqual(len(e["formula"]), 1)
        self.assertEqual(oeis.conjectures(e)[0]["test"]["result"], "tested")

    def test_signed_terms_win(self):
        e = oeis.parse_entry("%S A000001 1,2,3\n%V A000001 1,-2,3\n%N A000001 x\n")
        self.assertEqual(oeis.terms(e), {0: 1, 1: -2, 2: 3})

    def test_reads_a_checkout_and_keeps_only_conjectures(self):
        with tempfile.TemporaryDirectory() as tmp:
            seq = Path(tmp) / "seq" / "A000"
            seq.mkdir(parents=True)
            (seq / "A000290.seq").write_text(SEQ, encoding="utf-8")
            (seq / "A000001.seq").write_text("%N A000001 Nothing to see.\n", encoding="utf-8")
            self.assertEqual([e["number"] for e in oeis.load(Path(tmp))], [290])
            self.assertEqual(len(oeis.load(Path(tmp), only_conjectures=False)), 2)


class DigestTests(unittest.TestCase):
    def test_markdown_cites_every_row(self):
        ranked = oeis.rank([SQUARES])
        text = oeis.markdown(ranked, oeis.summarize(ranked, 1, "q"))
        self.assertIn("[A000290](https://oeis.org/A000290)", text)
        self.assertIn("CC BY-SA", text)
        self.assertIn("holds on", text)


if __name__ == "__main__":
    unittest.main()
