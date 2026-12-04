import re
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from semagram import agents, atlas, oeis, paths
from tests.test_atlas import ALGEBRA, NUMBER

PROOF = """import Mathlib

/-- A doc comment that mentions omega and sorry is not code. -/
namespace OMA.S_oeis_a000001

theorem helper (n : ℕ) : n + 0 = n := by
  simp

theorem main : ∀ n : ℕ, n < n + 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih => omega

end OMA.S_oeis_a000001
"""


class IdTests(unittest.TestCase):
    def test_sources_names_and_steps(self):
        self.assertEqual(agents.parse_id("oeis-a249264"), ("oeis", "a249264", False))
        self.assertEqual(agents.parse_id("oeis-a245621.R1.H2.R1.H1"), ("oeis", "a245621", True))
        self.assertEqual(agents.parse_id("mo-12345"), ("mo", "12345", False))
        self.assertEqual(
            agents.parse_id("Erdos1052.variants.upper.R1.H1"),
            ("formal-conjectures", "Erdos1052.variants.upper", True),
        )

    def test_a_lone_reduction_and_an_unknown_prefix_are_part_of_the_name(self):
        self.assertEqual(
            agents.parse_id("Erdos503.erdos_503.variants.R2"),
            ("formal-conjectures", "Erdos503.erdos_503.variants.R2", False),
        )
        self.assertEqual(
            agents.parse_id("tarski-finite-basis-semigroups"),
            ("other", "tarski-finite-basis-semigroups", False),
        )
        self.assertEqual(
            agents.parse_id("riemannZeta.distinct.R1.H1"),
            ("formal-conjectures", "riemannZeta.distinct", True),
        )


class ReadTests(unittest.TestCase):
    def test_tactics_per_theorem_and_no_comments(self):
        p = agents.read_proof("oeis-a000001", PROOF)
        self.assertEqual(p["source"], "oeis")
        self.assertEqual(p["tactics"], [["simp"], ["decide", "induction", "intro", "omega"]])
        self.assertIn(["induction"], p["methods"])
        self.assertEqual(p["escapes"], [])

    def test_escapes_in_code_are_counted(self):
        p = agents.read_proof("mo-1", "theorem t : False := by\n  sorry\n")
        self.assertEqual(p["escapes"], ["sorry"])

    def test_only_whole_oeis_proofs_count_as_settled(self):
        with tempfile.TemporaryDirectory() as tmp:
            proofs = Path(tmp) / "proofs"
            proofs.mkdir()
            (proofs / "oeis-a000001.lean").write_text(PROOF, encoding="utf-8")
            (proofs / "oeis-a000002.R1.H1.lean").write_text(PROOF, encoding="utf-8")
            (proofs / "mo-7.lean").write_text(PROOF, encoding="utf-8")
            read = agents.read_all(Path(tmp))
        self.assertEqual(len(read), 3)
        self.assertEqual(agents.settled_oeis(read), {"A000001": "proved"})

    def test_the_flag_reads_only_whole_oeis_files_and_the_disproof_token(self):
        with tempfile.TemporaryDirectory() as tmp:
            proofs = Path(tmp) / "proofs"
            proofs.mkdir()
            solution = "theorem OMA.solution : True := trivial\n"
            files = {
                "oeis-a000001": PROOF,
                "oeis-a000002": "theorem OMA.disproof : ¬ (1 = 1) := by\n  simp\n",
                "oeis-a000003": "-- not an OMA.disproof\n" + solution,
                "oeis-a000004": "theorem OMA.disproof_aux : True := trivial\n" + solution,
                "oeis-a000005.R1.H1": "theorem OMA.disproof : False := sorry\n",
            }
            for name, text in files.items():
                (proofs / f"{name}.lean").write_text(text, encoding="utf-8")
            settled = agents.settled_oeis_in(Path(tmp))
            # One entry at a time, as `cycle` asks before it starts, reads the same files the same way.
            one_by_one = {
                a: agents.settled_oeis_entry(Path(tmp), a) for a in [f"A00000{k}" for k in range(1, 7)]
            }
        self.assertEqual(
            settled, {"A000001": "proved", "A000002": "disproved", "A000003": "proved", "A000004": "proved"}
        )
        self.assertEqual(one_by_one, {**settled, "A000005": "", "A000006": ""})

    def test_a_disproof_is_told_apart(self):
        p = agents.read_proof("oeis-a000003", "theorem OMA.disproof : ¬ (1 = 1) := by\n  simp\n")
        self.assertTrue(p["disproof"])
        self.assertEqual(agents.settled_oeis([p]), {"A000003": "disproved"})


class ProfileTests(unittest.TestCase):
    def test_shares_tags_and_the_eighty_percent_count(self):
        prof = agents.profile([["simp", "omega"], ["simp"], ["rw"], []], [["induction"], [], [], []])
        self.assertEqual(prof["theorems"], 4)
        self.assertEqual(prof["tactics"]["simp"], 50.0)
        self.assertEqual(prof["methods"], {"induction": 25.0})
        self.assertEqual(prof["tags"]["computational"], 75.0)
        self.assertEqual(prof["tags"]["algebraic"], 25.0)
        self.assertEqual(prof["tactics_for_80_percent"], 3)

    def test_report_compares_with_mathlib(self):
        proofs = [agents.read_proof("oeis-a000001", PROOF), agents.read_proof("mo-2", PROOF)]
        mathlib = agents.profile([["rw"], ["exact"], ["simp"]], [[], [], []])
        r = agents.build(proofs, mathlib)
        self.assertEqual((r["files"], r["problems"], r["oeis_settled"]), (2, 2, 1))
        self.assertIn(("omega", 50.0, 0.0), r["leaned_on"])
        text = agents.markdown(r, "a test")
        self.assertIn("Apache-2.0", text)
        self.assertIn("| `omega` | computational | 50.0% | 0.0% |", text)

    def test_formal_conjectures_proofs_by_subject(self):
        proofs = [
            agents.read_proof(pid, PROOF)
            for pid in ("Erdos1.erdos_1", "Erdos1.erdos_1.R1.H1", "oeis-a000001")
        ]
        with mock.patch.object(agents, "MIN_SUBJECT", 1):
            rows = agents.by_subject(proofs, {"Erdos1.erdos_1": [5, 11]})
        self.assertEqual(
            [(s["code"], s["problems"], s["files"], s["theorems"]) for s in rows],
            [(5, 1, 2, 4), (11, 1, 2, 4)],
        )
        self.assertEqual(rows[0]["subject"], "Combinatorics (05)")
        self.assertEqual(
            rows[0]["automation"], 60.0
        )  # simp, decide, omega of simp, decide, omega, induction, intro
        r = agents.build(proofs, agents.profile([], []))
        self.assertEqual(r["by_subject"], [])  # without subjects, no table
        self.assertNotIn("By subject", agents.markdown(r, "a test"))

    def test_sources_with_one_name_share_a_row(self):
        proofs = [agents.read_proof(pid, PROOF) for pid in ("wp-x", "wpc-y", "oeis-a000001")]
        r = agents.build(proofs, agents.profile([], []))
        self.assertEqual([(s["source"], s["files"]) for s in r["sources"]], [("Wikipedia", 2), ("OEIS", 1)])


def conj(a, score, result="tested"):
    return {
        "a": a,
        "score": score,
        "test": {"result": result, "checked": 13},
        "settled_in_entry": [],
        "kind": "k",
        "name": "n",
        "text": "t",
    }


def source(about: str, **entries: str) -> dict:
    return {"about": about, "entries": entries}


class ElsewhereTests(unittest.TestCase):
    def test_proved_entries_go_last_and_refuted_ones_keep_their_place(self):
        ranked = [conj("A1", 9), conj("A2", 8), conj("A2", 7), conj("A3", 6, "untested")]
        sources = {oeis.LEFTTOSOLVE: source("lefttosolve at abc", A1="proved", A2="disproved")}
        ordered = oeis.mark_elsewhere(ranked, sources)
        self.assertEqual([c["a"] for c in ordered], ["A2", "A2", "A3", "A1"])
        s = oeis.summarize(ordered, 3, "q", sources, top=2)
        self.assertEqual((s["proved_elsewhere"], s["proved_elsewhere_in_top"]), (1, 1))
        self.assertEqual((s["refuted_elsewhere"], s["refuted_elsewhere_entries"]), (2, 1))
        text = oeis.markdown(ordered, s, top=2)
        self.assertIn("Settled elsewhere", text)
        self.assertIn("holds on 13 terms; entry refuted in part on lefttosolve.com", text)

    def test_a_listed_source_settles_entries_too_and_is_named(self):
        ranked = [conj("A1", 9), conj("A2", 8), conj("A3", 7)]
        sources = {
            oeis.LEFTTOSOLVE: source("lefttosolve at abc", A2="disproved"),
            "congress-lean": source("a preprint; read 2026-12-04", A2="proved", A3="proved"),
        }
        ordered = oeis.mark_elsewhere(ranked, sources)
        self.assertEqual([c["a"] for c in ordered], ["A1", "A2", "A3"])  # proved in one source: last
        s = oeis.summarize(ordered, 3, "q", sources, top=3)
        self.assertEqual((s["proved_elsewhere_entries"], s["refuted_elsewhere"]), (2, 0))
        self.assertEqual([(e["name"], e["proved_entries"]) for e in s["elsewhere"]][1], ("congress-lean", 2))
        text = oeis.markdown(ordered, s, top=3)
        self.assertIn("congress-lean proves 2 of them (a preprint; read 2026-12-04)", text)
        self.assertIn("; entry refuted in part on lefttosolve.com; proved in congress-lean", text)

    def test_without_proofs_elsewhere_nothing_moves_or_is_said(self):
        ranked = [conj("A1", 9), conj("A2", 8)]
        s = oeis.summarize(oeis.mark_elsewhere(ranked, {}), 2, "q")
        self.assertEqual((s["proved_elsewhere"], s["refuted_elsewhere"], s["elsewhere"]), (0, 0, []))
        self.assertNotIn("Settled elsewhere", oeis.markdown(ranked, s, top=2))

    def test_the_list_names_its_source_and_every_entry_it_settles(self):
        lists = oeis.settled_lists(paths.CODE)  # the tracked file, wherever SEMAGRAM_ROOT points
        about, entries = lists["congress-lean"]["about"], lists["congress-lean"]["entries"]
        self.assertEqual(len(entries), 51)
        self.assertTrue(all(re.fullmatch(r"A\d{6}", a) and how == "proved" for a, how in entries.items()))
        for where in ("OtherMindset/congress-lean at tag jar-artifact-v1", "doi 10.5281/zenodo.24384895"):
            self.assertIn(where, about)
        self.assertIn("read 2026-12-04", about)

    def test_a_text_names_entries_as_numbers_or_ids(self):
        text = "Rule 35: A271061 (see a271061-rule35, and A0123456, which is no A-number)"
        self.assertEqual(oeis.a_numbers(text), ["A271061"])
        sources = {"congress-lean": source("a preprint", A271061="proved")}
        self.assertEqual(
            oeis.settled_mentions(text, sources),
            [{"a": "A271061", "by": "congress-lean", "how": "proved", "about": "a preprint"}],
        )
        self.assertEqual(oeis.settled_mentions("the sum of the first n cubes", sources), [])


class MathlibTests(unittest.TestCase):
    def test_the_mathlib_side_counts_as_the_atlas_does(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "Mathlib"
            (root / "Algebra").mkdir(parents=True)
            (root / "NumberTheory").mkdir()
            (root / "Algebra" / "Swap.lean").write_text(ALGEBRA, encoding="utf-8")
            (root / "NumberTheory" / "Far.lean").write_text(NUMBER, encoding="utf-8")
            a, prof = atlas.build(root), agents.mathlib_profile(root)
        self.assertEqual(prof["theorems"], a["theorems"])
        self.assertEqual({t: s for t, s in a["top_tactics"]}, prof["tactics"])


if __name__ == "__main__":
    unittest.main()
