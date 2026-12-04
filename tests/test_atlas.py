import tempfile
import unittest
from pathlib import Path

from semagram import atlas

ALGEBRA = """\
/-! The module doc mentions simp and ring, which are not uses. -/
namespace Foo

/-- `mul_swap` swaps; the docstring says linarith, which is not a use. -/
@[simp, trans]
theorem mul_swap (a b : Nat) : a * b = b * a := by
  rw [Nat.mul_comm]

theorem uses_swap (a b : Nat) : a * b = b * a := by
  have h₁ := mul_swap a b
  exact h₁.trans rfl

end Foo

theorem term_mode : True := trivial
"""

NUMBER = """\
open Foo

theorem far (a b : Nat) : a * b = b * a := by
  by_contra h
  exact h (mul_swap a b)

structure S where
  left : Nat

def s : S := { left := 1 }
"""


class AtlasTests(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        root = Path(self.dir.name) / "Mathlib"
        (root / "Algebra").mkdir(parents=True)
        (root / "NumberTheory").mkdir()
        (root / "Tactic").mkdir()
        (root / "Algebra" / "Swap.lean").write_text(ALGEBRA, encoding="utf-8")
        (root / "NumberTheory" / "Far.lean").write_text(NUMBER, encoding="utf-8")
        (root / "Tactic" / "Ring.lean").write_text(
            "theorem not_a_field : True := trivial\n", encoding="utf-8"
        )
        self.root = root

    def tearDown(self):
        self.dir.cleanup()

    def test_declarations_get_their_namespace_and_skip_comments(self):
        decls = atlas.declarations(ALGEBRA)
        self.assertEqual([d.name for d in decls], ["Foo.mul_swap", "Foo.uses_swap", "term_mode"])
        self.assertNotIn("linarith", decls[0].body)
        self.assertEqual(decls[1].opens, ("Foo",))

    def test_attribute_commands_are_not_uses_and_new_automation_is_tagged(self):
        text = "theorem a : 1 = 1 := by\n  lia\n\nattribute [simp, grind] a\n\ntheorem b : True := trivial\n"
        decls = atlas.declarations(text)
        self.assertEqual(set(atlas.TOKEN_RE.findall(decls[0].body)) & set(atlas.TACTIC_TAGS), {"lia"})
        self.assertEqual((atlas.TACTIC_TAGS["lia"], atlas.TACTIC_TAGS["grind"]), ("computational",) * 2)

    def test_counts_tactics_methods_and_citations_by_field(self):
        stats_fields = atlas.fields_of(self.root)
        self.assertEqual(sorted(stats_fields), ["Algebra", "NumberTheory"])
        a = atlas.build(self.root)
        # Fields under 50 theorems are left out of the summary, so read the raw pieces instead.
        self.assertEqual(a["theorems"], 4)
        self.assertEqual(dict(a["top_tactics"])["rw"], 25.0)  # one proof of four
        self.assertNotIn("simp", dict(a["top_tactics"]))  # only in a comment and an attribute
        self.assertNotIn("left", dict(a["top_tactics"]))  # a structure field, not the tactic
        self.assertEqual(a["methods"].get("contradiction"), 25.0)
        travel = {t["lemma"]: t for t in a["travellers"]}
        self.assertEqual(travel["Foo.mul_swap"]["fields"], 1)  # cited from NumberTheory, through `open Foo`
        self.assertNotIn("trans", travel)  # `h₁.trans` is dot notation, not the lemma `trans`
