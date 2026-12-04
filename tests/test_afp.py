import tempfile
import unittest
from pathlib import Path

from semagram import afp

THY = r"""theory Small
  imports Main
begin

section \<open>A lemma proved \<open>by auto\<close> in prose is not code\<close>

(* by blast (* nested *) apply metis *)

lemma one: "x by y \<Longrightarrow> True"
  by (induct n arbitrary: m) auto

private lemma two: "True"
proof (cases "a = b")
  case True
  then show ?thesis by (rule ccontr, simp add: foo)
next
  case False
  then show ?thesis using bar by (metis baz qux)
qed

text \<open>apply smt\<close>

definition f where "f = 1"

theorem three: "f = 1"
  apply (simp add: f_def)
  done

lemma four: "True" \<comment> \<open>by presburger\<close>
  by simp
    then show bogus
end
"""


class ReadTests(unittest.TestCase):
    def test_comments_text_and_strings_are_not_code(self):
        code = afp.code_of(THY)
        self.assertNotIn("blast", code)
        self.assertNotIn("smt", code)
        self.assertNotIn("presburger", code)
        self.assertNotIn("by auto", code)
        self.assertNotIn("x by y", code)
        self.assertIn("by (induct n arbitrary: m) auto", code)

    def test_methods_per_theorem(self):
        got = afp.theorems_in(afp.code_of(THY))
        self.assertEqual(
            got,
            [
                ["auto", "induct"],
                ["cases", "metis", "rule", "simp"],
                ["simp"],  # the definition ends `two`, and `f_def` is an argument, not a method
                ["simp"],  # `then` after `by simp` is not a second method
            ],
        )

    def test_profile_tags_like_the_atlas(self):
        p = afp.profile([["auto", "induct"], ["blast"], ["simp"], ["metis", "rule"]])
        self.assertEqual(p["theorems"], 4)
        self.assertEqual(p["tags"], {"logical": 66.7, "computational": 33.3})
        self.assertEqual(p["automation"], 33.3)
        self.assertEqual(p["automation_with_search"], 66.7)
        self.assertEqual(p["hammer"], 25.0)
        self.assertEqual(p["proof_methods"]["induction"], 25.0)
        self.assertEqual(p["one_method"], 50.0)


class BuildTests(unittest.TestCase):
    def test_topics_entries_and_mathlib(self):
        with tempfile.TemporaryDirectory() as tmp:
            entry = Path(tmp) / "Small"
            entry.mkdir()
            (entry / "Small.thy").write_text(THY, encoding="utf-8")
            entries = [afp.read_entry(entry)]
        topics = {"Small": ["Mathematics/Algebra", "Mathematics/Algebra/Groups", "Logic/Set theory"]}
        atlas = {"Algebra": {"tags": {"computational": 20.0, "analytic": 5.0}}}
        r = afp.build(entries, topics, atlas)
        fields = {f["field"]: f for f in r["fields"]}
        self.assertEqual(set(fields), {"Algebra", "Set theory"})
        self.assertEqual(fields["Algebra"]["entries"], 1)
        self.assertEqual(fields["Algebra"]["theorems"], 4)
        self.assertEqual(
            r["against_mathlib"]["rows"], [["Algebra", "Algebra", fields["Algebra"]["automation"], 25.0]]
        )
        self.assertIn("# How Isabelle proves", afp.markdown(r, "a test"))


if __name__ == "__main__":
    unittest.main()
