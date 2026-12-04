import shutil
import tempfile
import unittest
from pathlib import Path

from semagram import leanscan, sgm

REPO = Path(__file__).resolve().parent.parent

DEMO = """\
namespace Demo

/-- Twice `n`. -/
def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double
  -- the arithmetic
  omega

namespace Inner

def double (n : Nat) : Nat := n * 2

theorem inner_eq (n : Nat) : double n = n * 2 := rfl

end Inner

def half : Nat → Nat
| 0 => 0
| n + 1 => n / 2

theorem top (n : Nat) : double n = 2 * n :=
  double_eq n

end Demo
"""


class ScanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(tempfile.mkdtemp(prefix="semagram-leanscan-"))
        (cls.root / "Semagram").mkdir()
        (cls.root / "Semagram" / "Demo.lean").write_text(DEMO, encoding="utf-8")
        cls.decls = leanscan.scan(cls.root)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.root, ignore_errors=True)

    def test_declarations_have_their_full_names_places_and_sizes(self):
        self.assertEqual(
            sorted(self.decls),
            [
                "Demo.Inner.double",
                "Demo.Inner.inner_eq",
                "Demo.double",
                "Demo.double_eq",
                "Demo.half",
                "Demo.top",
            ],
        )
        d = self.decls["Demo.double_eq"]
        self.assertEqual((d.path, d.line, d.lines), (f"{self.root.name}/Semagram/Demo.lean", 6, 3))
        self.assertEqual(self.decls["Demo.half"].lines, 3)  # match arms belong to their def

    def test_names_resolve_from_the_nearest_namespace_out(self):
        self.assertEqual(
            leanscan.uses(self.decls, ["Demo.top"]), {"Demo.top", "Demo.double_eq", "Demo.double"}
        )
        self.assertEqual(
            leanscan.uses(self.decls, ["Demo.Inner.inner_eq"]), {"Demo.Inner.inner_eq", "Demo.Inner.double"}
        )

    def test_size_counts_a_proof_with_everything_it_rests_on(self):
        self.assertEqual(leanscan.size(self.decls, ["Demo.top"]), 2 + 3 + 1)
        self.assertEqual(leanscan.size(self.decls, ["Missing.name"]), 0)


class LibraryTests(unittest.TestCase):
    def test_every_proof_in_the_library_is_found_where_it_is(self):
        decls = leanscan.scan()
        d = decls["Semagram.Greedy.A249264.refuted"]
        self.assertEqual(d.path, "lean/Semagram/Greedy.lean")
        self.assertIn("refuted", (REPO / d.path).read_text(encoding="utf-8").splitlines()[d.line - 1])
        sgs, _ = sgm.load_dir(REPO / "semagrams")
        self.assertEqual([n for s in sgs for n in s.lean if n not in decls], [])

    def test_a_long_proof_counts_its_lemmas(self):
        decls = leanscan.scan()
        name = "Semagram.Greedy.A248982.conjectures"
        self.assertGreater(leanscan.size(decls, [name]), 10 * decls[name].lines)


if __name__ == "__main__":
    unittest.main()
