import tempfile
import unittest
from pathlib import Path

from semagram import gate, skeleton
from tests.test_cycle import DEFS, HAVE_LEAN, NAME, STATEMENT, file, in_namespace, pin

D = "Semagram.CycleTest.double"
SUCC = (
    "step succ\n"
    f"  statement: ∀ n : Nat, {D} (n + 1) = {D} n + 2\n"
    f"  check small : (List.range 10).all fun n => {D} (n + 1) == {D} n + 2\n"
)
ZERO = f"step zero\n  statement: {D} 0 = 0\n  check it : {D} 0 == 0\n"
FALSE_HOLE = (
    "step thrice\n"
    f"  statement: ∀ n : Nat, {D} n = 3 * n\n"
    f"  check small : (List.range 5).all fun n => {D} n == 3 * n\n"
)
SKELETON = """theorem double_eq_skeleton :
    (∀ n : Nat, double (n + 1) = double n + 2) → double 0 = 0 → ∀ n : Nat, double n = 2 * n := by
  intro hs hz n
  induction n with
  | zero => omega
  | succ k ih => have := hs k; omega"""
HOLES = """theorem double_eq_hole_succ : ∀ n : Nat, double (n + 1) = double n + 2 := fun _ => rfl

theorem double_eq_hole_zero : double 0 = 0 := rfl"""
JOINED = (
    "theorem double_eq : ∀ n : Nat, double n = 2 * n :=\n"
    "  double_eq_skeleton double_eq_hole_succ double_eq_hole_zero"
)


class TextTests(unittest.TestCase):
    def test_holes_are_read_fenced_or_not(self):
        for text in (SUCC + ZERO, f"```steps\n{SUCC}{ZERO}```", f"```holes\n{SUCC}{ZERO}```"):
            holes = skeleton.read_holes(text)
            self.assertEqual([h.node for h in holes], ["succ", "zero"])
            self.assertEqual(holes[1].checks, [("it", f"{D} 0 == 0")])

    def test_the_skeleton_states_that_the_holes_imply_the_pin(self):
        holes = skeleton.read_holes(SUCC + ZERO)
        p = skeleton.skeleton_pin(pin(), holes)
        self.assertEqual(p.name, f"{NAME}_skeleton")
        self.assertEqual(p.statement, f"(∀ n : Nat, {D} (n + 1) = {D} n + 2) → ({D} 0 = 0) → ({STATEMENT})")
        self.assertEqual((p.checks, p.defs), ([], pin().defs))
        self.assertEqual(skeleton.hole_name(pin(), "base-case"), f"{NAME}_hole_base_case")

    def test_what_is_not_asked_of_lean(self):
        def why(text: str) -> str:
            return "; ".join(skeleton.problems(skeleton.read_holes(text), pin()))

        self.assertIn("no hole was given", why("no steps here"))
        self.assertIn("at most 8", why("".join(SUCC.replace("succ", f"s{i}") for i in range(9))))
        self.assertIn("is not a hole id", why(SUCC.replace("step succ", "step 1st")))
        self.assertIn("given twice", why(SUCC + SUCC.replace("succ", "succ", 1)))
        self.assertIn("given twice", why(SUCC.replace("succ", "a-b") + SUCC.replace("succ", "a_b")))
        self.assertIn("needs a `statement:`", why("step bare\n  statement: True\n"))
        self.assertIn(
            "pinned statement itself", why(f"step all\n  statement: {STATEMENT}\n  check c : true\n")
        )
        self.assertEqual(why(SUCC + ZERO), "")
        with tempfile.TemporaryDirectory() as work:  # nothing reaches Lean
            r = skeleton.check("", "nothing", pin(), Path(work))
        self.assertFalse(r.ok or r.joined)
        self.assertIn("Not checked", skeleton.answer(r, pin(), "nothing", "Try 1 of 30."))


@unittest.skipUnless(HAVE_LEAN, "needs Lean (lake) on PATH")
class LeanSkeletonTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def test_a_skeleton_that_joins_then_closes_through_the_gate(self):
        code = file(DEFS, in_namespace(SKELETON))
        r = skeleton.check(code, SUCC + ZERO, pin(), self.work)
        self.assertTrue(r.ok, r)
        self.assertEqual([(h.id, h.ok) for h in r.holes], [("succ", True), ("zero", True)])
        text = skeleton.answer(r, pin(), SUCC + ZERO, "Try 1 of 30.")
        self.assertIn("Joined", text)
        self.assertIn(f"{NAME}_skeleton {NAME}_hole_succ {NAME}_hole_zero", text)
        # The final file, as the answer tells the prover to write it, is a proof the stage's gate accepts.
        final = file(DEFS, in_namespace("\n\n".join([SKELETON, HOLES, JOINED])))
        self.assertTrue(gate.proof_gate(final, pin(), self.work / "final").ok)

    def test_a_false_hole_is_refuted_on_its_small_cases_and_the_skeleton_waits(self):
        r = skeleton.check(file(DEFS), SUCC + FALSE_HOLE, pin(), self.work)
        self.assertEqual(r.refuted, ["thrice"])
        self.assertIsNone(r.gate)
        self.assertFalse(r.ok)
        self.assertIn("refuted on a small case", skeleton.answer(r, pin(), SUCC + FALSE_HOLE, ""))

    def test_a_skeleton_that_does_not_follow_is_not_joined(self):
        wrong = SKELETON.replace("have := hs k; omega", "omega")  # without the step, omega cannot close it
        r = skeleton.check(file(DEFS, in_namespace(wrong)), SUCC + ZERO, pin(), self.work)
        self.assertTrue(all(h.ok for h in r.holes))
        self.assertFalse(r.joined)
        text = skeleton.answer(r, pin(), SUCC + ZERO, "")
        self.assertIn("Not joined", text)
        self.assertIn(f"(∀ n : Nat, {D} (n + 1) = {D} n + 2) → ({D} 0 = 0) → ({STATEMENT})", text)


if __name__ == "__main__":
    unittest.main()
