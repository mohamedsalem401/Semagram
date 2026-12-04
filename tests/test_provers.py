import tempfile
import unittest
from pathlib import Path

from semagram import provers

ROCQ = """(* A comment (* nested *) with Lemma fake : True. *)
Lemma addn0 n : n + 0 = n.
Proof. by elim: n => //= n ->. Qed.

Theorem two_steps (x : nat) : x = x.
Proof.
move=> {x}; case: x => [|y].
- exact: erefl.
- rewrite /= addn0; lia.
Qed.

Lemma skipped : False.
Proof. Admitted.

Definition notes := "Lemma inside a string. Qed.".
"""

HOL = """(* let COMMENTED = prove (`F`, MESON_TAC[]);; *)
let ADD_0 = prove
 (`!n. n + 0 = n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN ARITH_TAC);;

let REAL_STEP = prove
 (`!x. x <= x + &1`,
  GEN_TAC THEN REAL_ARITH_TAC);;
"""


class RocqTests(unittest.TestCase):
    def test_theorems_tactics_and_switches(self):
        ths = provers.rocq_theorems(ROCQ)
        self.assertEqual([t["name"] for t in ths], ["addn0", "two_steps", "skipped"])
        self.assertEqual(sorted(ths[0]["tactics"]), ["done", "elim", "simpl"])  # `//=` is done and simpl
        self.assertEqual(sorted(ths[1]["tactics"]), ["case", "exact", "lia", "move", "rewrite", "simpl"])
        self.assertEqual([t["admitted"] for t in ths], [False, False, True])

    def test_comments_and_strings_are_not_code(self):
        self.assertNotIn("fake", provers.strip_rocq(ROCQ))
        self.assertNotIn("inside a string", provers.strip_rocq(ROCQ))


class HolTests(unittest.TestCase):
    def test_each_prove_with_its_tactics(self):
        ths = provers.hol_theorems(HOL)
        self.assertEqual([t["name"] for t in ths], ["ADD_0", "REAL_STEP"])
        self.assertEqual(ths[0]["tactics"], ["INDUCT_TAC", "ASM_REWRITE_TAC", "ARITH_TAC"])
        p = provers.profile(ths, provers.HOL_TAGS, provers.HOL_SEARCH)
        self.assertEqual(
            p["tags"], {"logical": 40.0, "algebraic": 20.0, "computational": 20.0, "analytic": 20.0}
        )
        self.assertEqual(p["automation"], 40.0)

    def test_fields_and_ai_written_files(self):
        self.assertEqual(provers.field_of("Library/prime.ml", provers.HOL_FIELDS), "Number theory")
        self.assertEqual(provers.field_of("Multivariate/topology.ml", provers.HOL_FIELDS), "Topology")
        self.assertEqual(provers.field_of("sets.ml", provers.HOL_FIELDS), "Set theory")
        self.assertEqual(
            provers.field_of("rocq/math-comp/solvable/sylow.v", provers.ROCQ_FIELDS), "Group theory"
        )
        self.assertTrue(provers.HOL_AI.search("Autoformalization/carleson.ml"))
        self.assertTrue(provers.HOL_AI.search("100/green.ml"))
        self.assertFalse(provers.HOL_AI.search("100/fourier.ml"))


class WriteTests(unittest.TestCase):
    def test_both_systems_on_one_page(self):
        with tempfile.TemporaryDirectory() as tmp:
            base, root = Path(tmp) / "corpus", Path(tmp) / "root"
            (base / "rocq" / "math-comp" / "boot").mkdir(parents=True)
            (base / "rocq" / "math-comp" / "boot" / "prime.v").write_text(ROCQ, encoding="utf-8")
            hol = base / "hol-light" / "hol-light"
            (hol / "Autoformalization").mkdir(parents=True)
            (hol / "Library").mkdir()
            (hol / "Library" / "prime.ml").write_text(HOL, encoding="utf-8")
            (hol / "Autoformalization" / "three_squares.ml").write_text(HOL, encoding="utf-8")
            r = provers.write(base, root)
            text = (root / "atlas" / "provers.md").read_text(encoding="utf-8")
        self.assertEqual([s["system"] for s in r["systems"]], ["Rocq", "HOL Light"])
        self.assertEqual(r["systems"][1]["libraries"], {"human-written": 2, "AI-written": 2})
        self.assertIn("## HOL Light: AI-written against human-written", text)
        self.assertIn("| Number theory | 3 |", text)


if __name__ == "__main__":
    unittest.main()
