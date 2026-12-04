import json
import tempfile
import unittest
from pathlib import Path

from semagram import isabelle

NAT = """theory Nat imports Main begin
lemma add_0: "n + 0 = n" by simp
lemma add_comm: "m + n = n + m" by (induct m) auto
end
"""

PRIMES = """theory Primes imports Main begin
text \\<open>lemma fake: "False" by simp\\<close>
lemma two_prime: "prime (2::nat)" by eval
lemma p_dvd: "prime p \\<Longrightarrow> p dvd a * b \\<Longrightarrow> p dvd a \\<or> p dvd b"
  by (metis prime_dvd_mult_iff)
lemma open_one: "x = x" sorry
end
"""

AFP = {
    "all": {"automation": 50.0, "hammer": 20.0},
    "fields": [{"field": "Number theory", "theorems": 900, "automation": 40.0}],
}


def make(tmp: Path) -> Path:
    hol = tmp / "mirror-isabelle" / "src" / "HOL"
    for rel, text in {
        "Nat.thy": NAT,
        "Number_Theory/Primes.thy": PRIMES,
        "ex/Demo.thy": NAT,
        "Quickcheck_Examples/Q.thy": NAT,
    }.items():
        (hol / rel).parent.mkdir(parents=True, exist_ok=True)
        (hol / rel).write_text(text, encoding="utf-8")
    return hol


class ReadTests(unittest.TestCase):
    def test_sessions_and_what_is_left_out(self):
        self.assertEqual(isabelle.session_of("Nat.thy"), "Main")
        self.assertEqual(isabelle.session_of("Number_Theory/Primes.thy"), "Number_Theory")
        self.assertIsNone(isabelle.session_of("ex/Demo.thy"))
        self.assertIsNone(isabelle.session_of("Quickcheck_Examples/Q.thy"))
        self.assertIsNone(isabelle.session_of("Codegenerator_Test/T.thy"))

    def test_read_counts_theorems_by_session(self):
        with tempfile.TemporaryDirectory() as tmp:
            s = isabelle.read(make(Path(tmp)))
        self.assertEqual(sorted(s), ["Main", "Number_Theory"])
        self.assertEqual(s["Main"]["theorems"], [["simp"], ["auto", "induct"]])
        self.assertEqual(len(s["Number_Theory"]["theorems"]), 3)  # the lemma in `text` is not code
        self.assertEqual(s["Number_Theory"]["escapes"], 1)


class BuildTests(unittest.TestCase):
    def test_fields_against_the_afp_and_h12(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "root"
            (root / "atlas").mkdir(parents=True)
            (root / "atlas" / "afp.json").write_text(json.dumps(AFP), encoding="utf-8")
            make(Path(tmp))
            old = isabelle.MIN_THEOREMS
            isabelle.MIN_THEOREMS = 1
            try:
                r = isabelle.write(Path(tmp) / "mirror-isabelle", root)
            finally:
                isabelle.MIN_THEOREMS = old
            text = (root / "atlas" / "isabelle.md").read_text(encoding="utf-8")
        nt = r["fields"][0]
        self.assertEqual((nt["field"], nt["automation"], nt["afp_automation"]), ("Number theory", 50.0, 40.0))
        self.assertEqual(nt["gap"], -10.0)
        self.assertEqual(r["h12"], {"fields": 1, "off": ["Number theory"], "within": 0, "verdict": "refuted"})
        self.assertIn("| Main |  | 2 |", text)
        self.assertIn("H12 is refuted", text)


if __name__ == "__main__":
    unittest.main()
