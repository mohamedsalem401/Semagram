import unittest

from semagram import metamath

BAR = "#" * 20
# Two foundation parts, two fields. `th3` uses a theorem of the first field; `th4` rests on choice.
MM = f"""$( A small database. $)
$c ( ) -> wff |- $.
$v ph ps $.
$(
{BAR}
  CLASSICAL FIRST-ORDER LOGIC WITH EQUALITY
{BAR}
$)
wph $f wff ph $.
wps $f wff ps $.
wi $a wff ( ph -> ps ) $.
${{
  mp.1 $e |- ph $.
  mp.2 $e |- ( ph -> ps ) $.
  ax-mp $a |- ps $.
$}}
ax-1 $a |- ( ph -> ( ps -> ph ) ) $.
$(
{BAR}
  ZFC (ZERMELO-FRAENKEL WITH CHOICE) SET THEORY
{BAR}
$)
ax-ac $a |- ( ph -> ph ) $.
$(
{BAR}
  BASIC ALGEBRAIC STRUCTURES
{BAR}
$)
${{
  th1.1 $e |- ph $.
  th1 $p |- ( ps -> ph ) $= wph wps wph wi th1.1 wph wps ax-1 ax-mp $.
$}}
th2 $p |- ( ph -> ph ) $= ( ax-ac ) ABC $.
$(
{BAR}
  ELEMENTARY GEOMETRY
{BAR}
$)
${{
  th3.1 $e |- ph $.
  th3 $p |- ( ps -> ph ) $= ( th1 ax-mp ) ABZC? $.
$}}
th4 $p |- ( ph -> ph ) $= ( th2 th1 ) AB $.
"""


class ReadTests(unittest.TestCase):
    def setUp(self):
        self.db = metamath.read(MM)

    def test_parts_assertions_and_uses(self):
        self.assertEqual(len(self.db["parts"]), 4)
        self.assertNotIn("wi", self.db["assertions"])  # syntax is not an assertion
        self.assertNotIn("mp.1", self.db["assertions"])  # nor is a hypothesis
        uses = {p["label"]: p["uses"] for p in self.db["proofs"]}
        self.assertEqual(
            uses, {"th1": ["ax-1", "ax-mp"], "th2": ["ax-ac"], "th3": ["ax-mp", "th1"], "th4": ["th1", "th2"]}
        )

    def test_steps_in_both_formats(self):
        steps = {p["label"]: p["steps"] for p in self.db["proofs"]}
        self.assertEqual(steps["th1"], 9)  # a normal proof: one step per label
        self.assertEqual(steps["th3"], 4)  # compressed: A, B, C and an unknown ?; Z saves, not a step
        self.assertEqual(steps["th2"], 3)

    def test_axioms_are_reached_through_uses(self):
        dep = metamath.dependencies(self.db)
        ac = dep["bits"]["ax-ac"]
        self.assertTrue(dep["deps"]["th4"] & ac)
        self.assertFalse(dep["deps"]["th3"] & ac)


class BuildTests(unittest.TestCase):
    def test_borrowing_leaves_out_the_foundations(self):
        r = metamath.build(metamath.read(MM))
        fields = {f["field"]: f for f in r["fields"]}
        self.assertEqual(list(fields), ["Algebra", "Geometry"])  # parts without theorems get no row
        geometry = fields["Geometry"]
        # th3 uses th1 (Algebra) and ax-mp (Logic); th4 uses th1 and th2 (Algebra): all borrowed.
        self.assertEqual((geometry["uses_beyond_foundations"], geometry["borrowed"]), (3, 100.0))
        self.assertEqual(geometry["lenders"], [["Algebra", 100.0]])
        self.assertEqual(geometry["reach"]["choice"], 50.0)
        self.assertEqual(fields["Algebra"]["exported"], 3)
        self.assertEqual(r["reach"]["choice"], 50.0)
        self.assertEqual(r["flows"], [["Geometry", "Algebra", 3, 100.0]])

    def test_borrowing_beside_mathlib(self):
        r = metamath.build(metamath.read(MM))
        atlas = {"Algebra": {"cites_own_field": 80.0}, "Geometry": {"cites_own_field": 40.0}}
        both = metamath.against_mathlib(r, atlas)
        self.assertEqual(
            both["rows"], [["Algebra", "Algebra", 0.0, 20.0], ["Geometry", "Geometry", 100.0, 60.0]]
        )
        self.assertIsNone(both["spearman"])  # two fields are too few to rank
        self.assertIn("Beside Mathlib", metamath.markdown({**r, "against_mathlib": both}, "a test"))

    def test_field_names(self):
        self.assertFalse(metamath.foundational("COMPLEX TOPOLOGICAL VECTOR SPACES (DEPRECATED)"))
        self.assertTrue(metamath.foundational("TG (TARSKI-GROTHENDIECK) SET THEORY"))
        self.assertEqual(metamath.field_name("BASIC TOPOLOGY"), "Topology")
        self.assertEqual(metamath.field_name("NEW PART"), "New part")


if __name__ == "__main__":
    unittest.main()
