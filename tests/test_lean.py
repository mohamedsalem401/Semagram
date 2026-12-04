import unittest

from semagram import lean

try:
    lean.find_tool("lake")
    HAVE_LEAN = True
except lean.LeanNotFoundError:
    HAVE_LEAN = False


class PureTests(unittest.TestCase):
    def test_parse_axioms(self):
        self.assertEqual(
            lean.parse_axioms("'A.b' depends on axioms: [propext, Quot.sound]"), ["propext", "Quot.sound"]
        )
        self.assertEqual(lean.parse_axioms("'A.b'' depends on axioms: [sorryAx]"), ["sorryAx"])
        self.assertEqual(lean.parse_axioms("'A.b' does not depend on any axioms"), [])
        self.assertIsNone(lean.parse_axioms("Unknown constant `A.b`"))

    def test_parse_messages_keeps_non_json(self):
        out = lean.parse_messages(
            '{"severity":"error","pos":{"line":3,"column":2},"data":"boom"}\nplain text\n'
        )
        self.assertEqual((out[0].severity, out[0].line, out[0].text), ("error", 3, "boom"))
        self.assertEqual((out[1].severity, out[1].text), ("error", "plain text"))

    def test_heartbeats_go_after_imports(self):
        body, (after, by) = lean._with_heartbeats(
            "import Semagram\nimport Foo\n\ntheorem x : True := trivial", 7
        )
        lines = body.split("\n")
        self.assertEqual(lines[:4], ["import Semagram", "import Foo", "", "set_option maxHeartbeats 7"])
        self.assertEqual((after, by), (4, 1))

    def test_the_cache_goes_stale_when_the_root_imports_change(self):
        import tempfile
        from pathlib import Path
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Semagram").mkdir()
            (root / "Semagram" / "A.lean").write_text("def a := 1", encoding="utf-8")
            (root / "Semagram.lean").write_text("import Semagram.A", encoding="utf-8")
            with mock.patch.object(lean, "LEAN_PROJECT", root):
                before = lean._library_digest()
                (root / "Semagram.lean").write_text("import Semagram.A\nimport Semagram.B", encoding="utf-8")
                self.assertNotEqual(before, lean._library_digest())

    def test_a_header_comment_may_come_before_the_imports(self):
        body, _ = lean._with_heartbeats(
            "/-\nA file.\n-/\nimport Semagram\n\n/-- doc -/\ntheorem x : True := trivial", 7
        )
        lines = body.split("\n")
        self.assertEqual(lines[3:6], ["import Semagram", "", "set_option maxHeartbeats 7"])
        # A doc comment belongs to what follows it, so the header ends before it.
        body, _ = lean._with_heartbeats("/-- doc -/\ntheorem x : True := trivial", 7)
        self.assertEqual(body.split("\n")[0], "set_option maxHeartbeats 7")

    def test_comments_on_the_import_lines_and_nested_ones(self):
        option = "set_option maxHeartbeats 7"
        # A comment and an import on one line: the option goes after the import, not before it.
        body, shift = lean._with_heartbeats("/- h -/ import Semagram\ntheorem x : True := trivial", 7)
        self.assertEqual(body.split("\n"), ["/- h -/ import Semagram", option, "theorem x : True := trivial"])
        self.assertEqual(shift, (2, 1))
        # Block comments nest: the header ends after the outer `-/`.
        body, _ = lean._with_heartbeats("/-\nouter /- inner -/\nstill\n-/\nimport Semagram\ntheorem x", 7)
        self.assertEqual(body.split("\n")[4:6], ["import Semagram", option])
        # A comment opened on an import line: the option goes after it closes, not inside it.
        body, _ = lean._with_heartbeats("import Semagram /- a\nb -/\ntheorem x", 7)
        self.assertEqual(body.split("\n")[2], option)
        # The header ends mid-line: the option gets its own line and the rest moves below it.
        body, shift = lean._with_heartbeats("import Semagram\n/- c -/ theorem x", 7)
        self.assertEqual(body.split("\n")[1:4], ["/- c -/ ", option, "theorem x"])
        self.assertEqual(shift, (3, 2))

    def test_escapes_ignore_comments(self):
        self.assertEqual(lean.find_escapes("-- sorry\n/- native_decide -/\ntheorem t : 1 = 1 := rfl"), [])
        self.assertEqual(lean.find_escapes("theorem t : 1 = 1 := by sorry"), ["sorry"])


@unittest.skipUnless(HAVE_LEAN, "Lean is not installed")
class LeanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        r = lean.build()
        assert r.ok, r.messages

    def test_library_fact_is_verified(self):
        r = lean.verify("Semagram.Sums.two_mul_sumTo", use_cache=False)
        self.assertTrue(r.verified, r.to_json())

    def test_sorry_is_caught_by_axioms(self):
        code = "theorem bogus : 2 + 2 = 4 := by sorry\n#print axioms bogus\n"
        r = lean.check(code, use_cache=False)
        self.assertTrue(r.ok)
        self.assertEqual(r.sorries, 1)
        self.assertEqual(r.escapes, ["sorry"])
        self.assertTrue(any("sorryAx" in m.text for m in r.messages))

    def test_false_statement_fails_with_its_line(self):
        r = lean.check("\n\ntheorem t : 2 + 2 = 5 := by decide\n", use_cache=False)
        self.assertFalse(r.ok)
        self.assertEqual(r.errors[0].line, 3)

    def test_missing_name_is_not_found(self):
        r = lean.verify("Semagram.DoesNotExist", use_cache=False)
        self.assertFalse(r.found)
        self.assertFalse(r.verified)

    def test_fidelity_holds_a_proof_to_its_statement(self):
        items = lean.fidelity(
            "∀ n : Nat, Semagram.Sums.sumOdd n = n * n",
            ["Semagram.Sums.sum_odd_eq_sq", "Semagram.Sums.sumOdd_add_self"],
            [
                ("odd-sum", "(List.range 20).all fun n => Semagram.Sums.sumOdd n == n * n"),
                ("wrong", "(List.range 20).all fun n => Semagram.Sums.sumOdd n == n + n"),
                ("not-bool", "3 + 4"),
            ],
            use_cache=False,
        )
        got = {(i.kind, i.name): i for i in items}
        self.assertTrue(got["statement", "Semagram.Sums.sum_odd_eq_sq"].ok)
        mismatch = got["statement", "Semagram.Sums.sumOdd_add_self"]
        self.assertFalse(mismatch.ok)
        self.assertIn("mismatch", mismatch.detail)
        self.assertTrue(got["check", "odd-sum"].ok)
        self.assertEqual(got["check", "wrong"].detail, "evaluates to false")
        self.assertFalse(got["check", "not-bool"].ok)

    def test_answers_are_cached(self):
        code = "example : 3 * 3 = 9 := by decide\n"
        lean.check(code)
        self.assertTrue(lean.check(code).cached)


if __name__ == "__main__":
    unittest.main()
