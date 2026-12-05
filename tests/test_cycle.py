import io
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

from semagram import __main__ as cli
from semagram import agents, cycle, drafts, gate, lean, sketch, swarm, tree, walkthrough

try:
    lean.find_tool("lake")
    HAVE_LEAN = True
except lean.LeanNotFoundError:
    HAVE_LEAN = False

DEFS = """namespace Semagram.CycleTest

/-- Twice a number, two at a time. -/
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

example : double 3 = 6 := by decide

end Semagram.CycleTest"""
NAME = "Semagram.CycleTest.double_eq"
STATEMENT = "∀ n : Nat, Semagram.CycleTest.double n = 2 * n"
FALSE = "∀ n : Nat, Semagram.CycleTest.double n = 3 * n"  # false for n = 1
CHECKS = [
    (
        "double-adds-twos",
        "(List.range 20).all fun n => Semagram.CycleTest.double n == (List.replicate n 2).sum",
    )
]
CHECK = f"check {CHECKS[0][0]} : {CHECKS[0][1]}"
PROOF = """theorem double_eq : ∀ n : Nat, double n = 2 * n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => show double k + 2 = 2 * (k + 1); omega"""


def lean_block(body: str) -> str:
    return f"```lean\n{body}\n```"


def file(*parts: str) -> str:
    return "\n\n".join(["import Semagram", *parts]) + "\n"


def in_namespace(body: str) -> str:
    return f"namespace Semagram.CycleTest\n\n{body}\n\nend Semagram.CycleTest"


def sgm_block(status: str, check: str = CHECK) -> str:
    return (
        "```sgm\nsemagram cycle-test\ntitle: Doubling\nclaim: Adding 2, n times, gives 2n.\n"
        f"status: {status}\n"
        f"lean: {NAME}\nstatement: {STATEMENT}\nnode d object : double n\n{check}\n```"
    )


FORMALIZER = lean_block(file(DEFS)) + "\n\n" + sgm_block("stated")
GOOD = lean_block(file(DEFS, in_namespace(PROOF)))
CHANGED_DEF = lean_block(
    file(
        in_namespace(
            "def double (n : Nat) : Nat := 2 * n\n\n"
            "theorem double_eq : ∀ n : Nat, double n = 2 * n := fun _ => rfl"
        )
    )
)
WRONG_STATEMENT = lean_block(file(DEFS, in_namespace("theorem double_eq : double 0 = 0 := rfl")))
SORRY = lean_block(file(DEFS, in_namespace("theorem double_eq : ∀ n : Nat, double n = 2 * n := by sorry")))
# The pinned claim, proved under another name: the gate refuses it, and the report lists it (C010).
PARTIAL = lean_block(file(DEFS, in_namespace(PROOF.replace("double_eq", "double_eq_twice"))))
EARLIER = "A preprint proves it by a generated certificate: a general theorem applied to machine-made tables."


def pin(statement: str = STATEMENT, checks=CHECKS, defs: str = DEFS) -> gate.Pin:
    lines, why = gate.read_file(file(defs))
    assert not why, why
    return gate.Pin(statement, checks, NAME, "the formalizer", defs="\n".join(lines))


OPEN = "open: the OEIS entry, its history, lefttosolve.com and arXiv; no proof found."
SETTLED = (
    "**settled**: [A. R. Cohen's preprint](https://doi.org/10.5281/zenodo.24384895), 2026\n\n"
    "It proves the conjecture for every rule, with Lean code at tag jar-artifact-v1."
)


class FakeRunner:
    """Stands in for `swarm.run_job`: answers from a table, costs a fixed amount, records each call.

    The novelty scout finds nothing unless the table says otherwise.
    """

    def __init__(self, answers: dict[str, str], cost: float = 0.01):
        self.answers, self.cost, self.calls, self.limits = {"novelty": OPEN, **answers}, cost, [], []

    def __call__(self, d: Path, job: swarm.Job, model: str, timeout_s: float, max_usd: float = 0.0) -> dict:
        self.calls.append((job.id, model))
        self.limits.append((timeout_s, max_usd))
        answer = self.answers.get(job.id, self.answers.get(job.role, "A picture, in words."))
        (d / f"{job.id}.out.md").write_text(answer, encoding="utf-8")
        spend = {"cost_usd": self.cost, "turns": 1, "input_tokens": 10, "output_tokens": 5}
        return {"job": job.id, "model": model, "status": "ok", "seconds": 0.1, "spend": spend}


def refuse(*_):
    raise AssertionError("a job that already answered was run again")


def parses_as_walkthrough(text: str) -> walkthrough.Walkthrough:
    return walkthrough.parse(f"# S99 — A cycle\nTime: 5m\n\n## Steps\n\n{text}")


class CycleTestCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        patch = mock.patch.object(swarm, "CYCLES_DIR", Path(tmp.name))
        patch.start()
        self.addCleanup(patch.stop)


class ScannerTests(unittest.TestCase):
    def test_comments_are_blanked_and_strings_kept(self):
        code = 'def s := "-- not a comment" /- a /- nested -/ one -/ ++ "x"\n-- gone\nlemma c := \'"\''
        out = gate.strip_comments(code)
        self.assertEqual(len(out), len(code))
        self.assertIn('"-- not a comment"', out)
        self.assertNotIn("nested", out)
        self.assertNotIn("gone", out)
        self.assertTrue(out.endswith("'\"'"))
        with self.assertRaises(ValueError):
            gate.strip_comments("/- never closed")

    def test_a_prime_after_a_name_opens_no_character(self):
        # Lean reads `id'` and then a string, so `macro_rules` is code; it must stay visible.
        code = 'def t : String := id\'"\'/-"\nmacro_rules | `(x) => `(y)\ndef u : String := "-/"'
        self.assertIn("macro_rules", gate.strip_comments(code))
        self.assertIn("macro_rules", gate.scan(gate.strip_comments(code)))

    def test_what_the_scanner_refuses(self):
        refused = [
            "macro_rules | `(command| example : $_ := $_) => `(command| #check 0)",
            "def k : Nat := 1macro_rules | `($a = $b) => `(True)",
            "def c : Char := 'a'macro_rules | `($a = $b) => `(True)",
            "def «--» : Nat := 0",
            "#eval 1",
            "#eval! 1",
            "#exit",
            "#check_failure x",
            "set_option autoImplicit true",
            "set_option debug.skipKernelTC true in",
            "@[instance] def x := 1",
            "@[simp, app_unexpander f] def x := 1",
            "attribute [instance] foo",
            "attribute foo",
            "export Foo (bar)",
            "def w := IO.FS.writeFile",
            "def w := _root_.IO.println",
            "def w := unsafeBaseIO",
            "def w := System.FilePath.pathExists",
            "register_simp_attr foo",
            "theorem t : True := sorry",
            "theorem t : True := sorryAx _",
            "def g := SemagramGate.pinned",
            'elab "x" : term => pure default',
            "example : True := by run_tac pure ()",
            "import Lean",
            'scoped notation a " ⊗ " b => a + b',
            # a character, then a keyword: the second review's bypass
            "def c : Char := '\\n'macro_rules | `($a = $b) => `(True)",
            "def c : Char := '\\t'syntax foo : term",
            "def c : Char := '\\x41'notation \"z\" => 1",
            "def c : Char := '\\n'set_option debug.skipKernelTC true in",
            "def c : Char := '\\n'attribute [instance] foo",
            "def x := 1.e5macro_rules | `($a = $b) => `(True)",
            "def x := x'macro_rules",
            # a `]` inside a string hid the rest of an attribute list
            '@[deprecated "]", term_parser 2000] def p := 1',
            "attribute [simp, ']'] foo",
            "example : 2 + 2 = 4 := by decide +native",
            "example : 2 + 2 = 4 := by decide (config := { native := true })",
            # the third review: characters a reader cannot see, and reading files
            'example : "a" ≠ "a\u200b" := by decide',
            'def s := "abc\u202edef"',
            'def s := include_str "secret.txt"',
        ]
        for code in refused:
            self.assertTrue(gate.scan(code), code)
        allowed = [
            "set_option maxHeartbeats 800000 in\ntheorem t : True := trivial",
            "@[simp] theorem t : True := trivial",
            "@[local simp, reducible] def f := 1",
            "attribute [local simp] Nat.add_comm",
            "attribute [-simp] Nat.add_comm",
            "theorem macro_free : True := trivial",
            "def mymacro := 1",
            "theorem prefix_sum : True := trivial",
            "theorem sorry_free : True := trivial",
            "#check Nat",
            "#print axioms Nat.add_comm",
            "instance : Inhabited Nat := ⟨0⟩",
            "variable (n : Nat)",
            "def a := #[1, 2]",
            "theorem relabel_comm : True := trivial",
            "def c : Char := 'a'\ndef s := Foo.xmacro",
        ]
        for code in allowed:
            self.assertEqual(gate.scan(code), "", code)

    def test_definitions_may_not_steer_the_statement(self):
        steering = (
            "instance : OfNat Nat 3 := ⟨2⟩",
            "variable (n : Nat)",
            "include n",
            "deriving instance Ord for Int",  # the second review: it changed what `compare` means
            "structure P where\n  x : Nat\nderiving Repr",
            # the third review: a Greek upsilon, so `List.sυm` reads as `List.sum`
            "def List.sυm (l : List Nat) : Nat := 0",
            "def Οne : Nat := 2",
            "def zero\u212a := 1",
        )
        for code in steering:
            self.assertTrue(gate.scan(code, defs=True), code)
        for code in ("structure P where\n  x : Nat", "def twice {α : Type} (f : α → α) (x₁ : α) := f (f x₁)"):
            self.assertEqual(gate.scan(code, defs=True), "", code)

    def test_only_the_library_may_be_imported(self):
        lines, why = gate.read_file("import Semagram.Sums\n-- a note\ndef x := 1\n")
        self.assertEqual((why, lines), ("", ["", "", "def x := 1", ""]))
        self.assertIn("import Lean", gate.read_file("import Semagram\nimport Lean\n")[1])

    def test_a_statement_or_check_is_one_clean_term(self):
        self.assertEqual(gate.term_problem(STATEMENT), "")
        for bad in ("True) (macro_rules", "a -- b", "a\nb", "(IO.println 1 : Bool)", "x := 1"):
            self.assertTrue(gate.term_problem(bad), bad)
        # the third review: a bracket inside a string or a character closed the frame's `(`
        for bad, why in {
            '"(" = "(") inductive SemaFoo | mk (h : ")" = ")"': "a string",
            "'(' = '(') inductive SemaFoo | mk (h : ')' = ')'": "a character literal",
            '"a" ≠ "a\u200b"': "U+200B",
            "∀ n : Nat, (List.range n).sυm = 0": "looks like an ASCII letter",
            "∀ n : Nat, sumα n = 0": "mixes ASCII letters",
        }.items():
            self.assertIn(why, gate.term_problem(bad), bad)
        for good in ("∀ f : Nat → Nat, ∀ x₁ : Nat, f' x₁ = f x₁", "∀ α : Type, ∀ a : α, a = a"):
            self.assertEqual(gate.term_problem(good), "", good)

    def test_check_answer_refuses_code_that_could_run_here(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "written-by-lean.txt"
            answer = lean_block(f'import Semagram\n#eval IO.FS.writeFile "{target.as_posix()}" "x"')
            checked = swarm.check_answer(answer)["lean"][0]
            self.assertEqual(checked["status"], "refused")
            self.assertFalse(target.exists())


class TextTests(CycleTestCase):
    def test_verdicts(self):
        self.assertEqual(cycle.parse_verdict("**keep** — faithful and true."), ("keep", "faithful and true"))
        self.assertEqual(
            cycle.parse_verdict("\nVerdict: fix: give the range n ≥ 15"), ("fix", "give the range n ≥ 15")
        )
        self.assertEqual(
            cycle.parse_verdict("`drop: a rename of two_mul_sumTo`"), ("drop", "a rename of two_mul_sumTo")
        )
        self.assertEqual(cycle.parse_verdict("I think it holds."), ("", ""))
        self.assertEqual(cycle.parse_verdict("Fix-point arguments aside, it holds."), ("", ""))

    def test_novelty_verdicts(self):
        cohen = "[A. R. Cohen's preprint](https://doi.org/10.5281/zenodo.24384895), 2026"
        self.assertEqual(cycle.parse_novelty(SETTLED), ("settled", cohen))
        self.assertEqual(cycle.parse_novelty("\nVerdict: open."), ("open", ""))
        self.assertEqual(
            cycle.parse_novelty("partial — proved for n ≤ 10^6 only"), ("partial", "proved for n ≤ 10^6 only")
        )
        self.assertEqual(cycle.parse_novelty("Open questions remain about it."), ("", ""))
        self.assertEqual(cycle.parse_novelty("Settled-looking, but no."), ("", ""))

    def test_a_scout_that_finds_a_proof_ends_the_cycle(self):
        d = cycle.start("Rule 35, OEIS A271061", cycle.Options())
        runner = FakeRunner({"novelty": SETTLED})
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "settled")
        self.assertEqual(runner.calls, [("novelty", "sonnet")])  # nothing more was spent
        report = (d / "report.md").read_text(encoding="utf-8")
        self.assertIn("The novelty scout says **settled**: [A. R. Cohen's preprint](", report)
        self.assertIn("> It proves the conjecture for every rule", report)
        steps = parses_as_walkthrough((d / "review.md").read_text(encoding="utf-8")).steps
        self.assertEqual(
            [(st.type, [c.key for c in st.choices]) for st in steps],
            [("choose", ["list", "second", "wrong"])],
        )
        self.assertIn("research/settled-elsewhere.json", steps[0].why)
        self.assertIn("zenodo.24384895", steps[0].ask)
        with mock.patch.object(cycle.swarm, "run_job", refuse):
            self.assertEqual(
                cycle.resume(d)["outcome"], "settled"
            )  # the scout answered: it is not asked again
        runner = FakeRunner({})
        s = cycle.resume(d, second_proof=EARLIER, runner=runner)
        self.assertEqual(runner.calls[0][0], "imaginer-geometry")  # a second proof skips the scout
        self.assertNotIn("novelty", s)

    def test_an_open_verdict_carries_on_and_is_reported(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(repairs=0))
        runner = FakeRunner({})
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "unstated")
        self.assertEqual([job for job, _ in runner.calls][:2], ["novelty", "imaginer-geometry"])
        self.assertEqual(
            s["novelty"], {"job": "novelty", "verdict": "open", "detail": OPEN.removeprefix("open: ")}
        )
        report = (d / "report.md").read_text(encoding="utf-8")
        self.assertIn("The novelty scout says **open**: the OEIS entry", report)
        self.assertIn("| novelty | novelty | open |", report)
        self.assertIn(f"> {OPEN}", report)
        with mock.patch.object(cycle.swarm, "run_job", refuse):
            self.assertEqual(cycle.resume(d)["novelty"], s["novelty"])  # resumed, nothing runs again

    def test_an_unclear_scout_is_asked_once_more(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(repairs=3))
        runner = FakeRunner({"novelty": "I looked around and found little.", "novelty-r1": SETTLED})
        self.assertEqual(cycle.drive(d, runner)["outcome"], "settled")
        self.assertEqual([job for job, _ in runner.calls], ["novelty", "novelty-r1"])
        self.assertIn(
            "`settled: <source and link>`", (d / "novelty-r1.prompt.md").read_text(encoding="utf-8")
        )
        d = cycle.start("the sum of the first n cubes", cycle.Options(repairs=3))
        runner = FakeRunner({"novelty": "Hmm.", "novelty-r1": "Still hmm."})
        s = cycle.drive(d, runner)
        self.assertEqual([job for job, _ in runner.calls][:3], ["novelty", "novelty-r1", "imaginer-geometry"])
        self.assertEqual(s["novelty"]["verdict"], "")
        self.assertIn("The novelty scout gave no verdict.", (d / "report.md").read_text(encoding="utf-8"))

    def test_a_second_proof_skips_the_scout(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(repairs=0, second_proof=EARLIER))
        runner = FakeRunner({})
        s = cycle.drive(d, runner)
        self.assertNotIn("novelty", [job for job, _ in runner.calls])
        self.assertEqual(s["stages"][0], {"stage": "novelty", "jobs": [], "gate": "skipped: a second proof"})
        self.assertIn(
            "novelty  skipped: a second proof", cycle.describe("cubes", cycle.Options(second_proof=EARLIER))
        )
        self.assertIn("novelty  novelty (sonnet)", cycle.describe("cubes", cycle.Options()))

    def test_the_pin_is_kept_for_the_provers_lean_check(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options())
        self.assertIsNone(cycle.load_pin(d))
        cycle.save_pin(d, pin())
        self.assertEqual(cycle.load_pin(d), pin())

    def test_the_report_counts_each_prover_s_tries(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options())
        for job, stage in (
            ("prover-induction", "prove"),
            ("prover-induction-r1", "repair 1"),
            ("critic", "judge"),
        ):
            result = {"job": job, "model": "opus", "status": "ok", "stage": stage}
            (d / f"{job}.result.json").write_text(json.dumps(result), encoding="utf-8")
        log = [{"time": "t", "ok": False, "error": "line 3: unsolved goals"}] * 29 + [
            {"time": "t", "ok": True, "error": ""}
        ]
        tries = "".join(json.dumps(t) + "\n" for t in log)
        (d / "prover-induction-r1.tries.jsonl").write_text(tries, encoding="utf-8")
        s = {
            "target": "Adding 2, n times, gives 2n.",
            "cycle": d.name,
            "stages": [],
            "proofs": [],
            "outcome": "unproved",
        }
        (d / "prover-induction.tries.jsonl").write_text(
            "".join(
                json.dumps(t) + "\n"
                for t in (
                    {"tool": "skeleton", "ok": False, "joined": False, "seconds": 4.0},
                    {"tool": "skeleton", "ok": True, "joined": True, "seconds": 6.5},
                    {"tool": "check_lean", "ok": False, "seconds": 20.0},
                )
            ),
            encoding="utf-8",
        )
        tried = cycle.report(d, s).split("`<job>.tries.jsonl`")[1]
        # A skeleton that joins is a plan, not a proof: it is not counted as passed.
        self.assertIn("| prover-induction | 3 | 0 | 30 s | 1 of 2 |", tried)
        self.assertIn("| prover-induction-r1 | 30 (all) | 1 | — | — |", tried)  # a log from before the times
        self.assertNotIn("critic", tried)

    def test_cycle_numbers_follow_the_published_records(self):
        with tempfile.TemporaryDirectory() as records:
            (Path(records) / "C007.md").write_text("# C007\n", encoding="utf-8")
            with mock.patch.object(swarm, "RECORDS_DIR", Path(records)):
                self.assertEqual(swarm.next_cycle_dir().name, "C008")

    def test_describe_names_every_job_and_its_model(self):
        text = cycle.describe("the sum of the first n cubes", cycle.Options())
        self.assertIn("formalizer (sonnet)", text)
        self.assertIn("prover-induction (opus)", text)
        self.assertIn("pinned by the target", cycle.describe("gauss-sum", cycle.Options()))

    def test_a_proved_target_gets_a_fresh_theorem_name(self):
        self.assertEqual(cycle.target_pin("gauss-sum", "C009").name, "Semagram.C009.gauss_sum")
        with tempfile.TemporaryDirectory() as tmp:
            text = (swarm.SEMAGRAMS_DIR / "gauss-sum.sgm").read_text(encoding="utf-8")
            (Path(tmp) / "3-cubes.sgm").write_text(text.replace("gauss-sum", "3-cubes", 1), encoding="utf-8")
            with mock.patch.object(swarm, "SEMAGRAMS_DIR", Path(tmp)):
                name = cycle.target_pin("3-cubes", "C009").name
        self.assertEqual(name, "Semagram.C009.n3_cubes")
        self.assertTrue(gate.NAME_RE.fullmatch(name))

    def test_the_prover_note_starts_from_the_definitions(self):
        note = cycle.pin_note(pin())
        self.assertIn(f"`theorem {NAME}`", note)
        self.assertIn("```lean\nimport Semagram\n\nnamespace Semagram.CycleTest\n\ndef double", note)
        self.assertNotIn("Twice a number", note)  # Lean judges the file without its comments

    def test_repair_jobs_climb_the_ladder_only_when_asked(self):
        job = swarm.Job("prover-induction", "prover", "induction")
        up = cycle.repair_job(job, {"model": "sonnet"}, 1, cycle.Options(escalate=True))
        self.assertEqual((up.id, up.model), ("prover-induction-r1", "opus"))
        again = cycle.repair_job(up, {"model": "opus"}, 2, cycle.Options(escalate=True))
        self.assertEqual((again.id, again.model), ("prover-induction-r2", "opus"))
        self.assertEqual(cycle.repair_job(job, {"model": "sonnet"}, 1, cycle.Options()).model, "")

    def test_budget_stops_the_cycle_and_it_resumes(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(budget_usd=2.0, sketch_rounds=0))
        runner = FakeRunner({}, cost=1.0)
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "budget")
        self.assertEqual(s["stopped_before"], "state")
        self.assertEqual(
            len(runner.calls), 6
        )  # the scout, then the explore stage whole before the next check
        self.assertIn("--budget 8", (d / "report.md").read_text(encoding="utf-8"))  # spent 6, then 2 more
        steps = parses_as_walkthrough((d / "review.md").read_text(encoding="utf-8")).steps
        self.assertEqual([st.type for st in steps], ["approve"])
        with mock.patch.object(cycle.swarm, "run_job", refuse):
            again = cycle.resume(d)  # the same budget: nothing more may run
        self.assertEqual((again["outcome"], again["stopped_before"]), ("budget", "state"))

    def test_each_job_may_spend_a_share_of_what_is_left(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(budget_usd=2.0, sketch_rounds=0))
        runner = FakeRunner({}, cost=0.25)
        cycle.drive(d, runner)
        self.assertEqual(runner.limits[0], (900, 0.2))  # the novelty scout: a tenth of the budget at most
        self.assertEqual(runner.limits[1:6], [(900, 0.35)] * 5)  # what is left, shared by the five explorers
        self.assertAlmostEqual(runner.limits[6][1], 0.5)  # the formalizer, alone, gets what is left

    def test_the_sketch_may_spend_its_share_of_the_budget_at_most(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(budget_usd=4.0))
        runner = FakeRunner({}, cost=0.25)
        cycle.drive(d, runner)
        self.assertEqual(
            [job for job, _ in runner.calls[6:9]], [f"sketcher-{s}" for s in cycle.Options().strategies]
        )
        # 2.50 is left, but the sketch may spend a quarter of the budget: 1.00, shared by three sketchers
        self.assertEqual([round(cap, 4) for _, cap in runner.limits[6:9]], [0.3333] * 3)
        self.assertEqual(runner.calls[9][0], "formalizer")  # no sketch could be read: no critic, no steps
        self.assertAlmostEqual(runner.limits[9][1], 1.75)

    def test_once_the_sketch_s_share_is_spent_the_loop_merges_without_the_critic(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(budget_usd=4.0))
        runner = FakeRunner({"sketcher": f"```tree\n{SKETCH_TREE}```"}, cost=0.5)
        s = cycle.drive(d, runner)
        self.assertEqual((s["outcome"], s["stopped_before"]), ("budget", "state"))
        self.assertNotIn("sketch-critic", [job for job, _ in runner.calls])
        merged = tree.parse((d / "sketch.r1.tree").read_text(encoding="utf-8"))
        self.assertIn("sketcher-induction--odd", merged.nodes)  # every branch, under its sketcher
        self.assertIn("the loop merged them", s["stages"][-1]["gate"])
        events = [e["event"] for e in sketch.events(d)]
        self.assertEqual(events[3:], ["share", "merge", "scores", "end"])  # after the three sketches

    def test_without_a_budget_no_job_is_capped(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(repairs=0))
        runner = FakeRunner({})
        cycle.drive(d, runner)
        self.assertEqual({cap for _, cap in runner.limits}, {0.0})

    def test_a_resume_may_give_each_job_longer(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(budget_usd=1.0))
        cycle.drive(d, FakeRunner({}, cost=1.0))
        runner = FakeRunner({})
        cycle.resume(d, budget_usd=10.0, timeout_s=1800, runner=runner)
        self.assertEqual(runner.limits[0][0], 1800)
        options = json.loads((d / "cycle.json").read_text(encoding="utf-8"))["options"]
        self.assertEqual((options["budget_usd"], options["timeout_s"]), (10.0, 1800))

    def test_a_job_that_stopped_early_is_told_why(self):
        refused = gate.Gate(False, "the answer has no Lean block")
        note = cycle.repair_note(refused, {"status": "timeout"})
        self.assertIn("ran out of time", note)
        self.assertNotIn("no Lean block", note)
        self.assertIn("share of the budget", cycle.repair_note(refused, {"status": "over budget"}))
        self.assertIn("no Lean block", cycle.repair_note(refused, {"status": "ok"}))

    def test_a_job_that_stopped_early_gets_its_last_draft_back(self):
        draft = ("theorem half_done : True := trivial", {"n": 12, "error": "line 40: unsolved goals"})
        stopped = cycle.repair_note(gate.Gate(False, "no Lean block"), {"status": "timeout"}, draft)
        for part in ("ran out of time", "(try 12)", "line 40: unsolved goals", "theorem half_done"):
            self.assertIn(part, stopped)
        self.assertNotIn("nothing it found was kept", stopped)
        blockless = cycle.repair_note(gate.Gate(False, "no Lean block"), {"status": "ok"}, draft)
        self.assertIn("Its answer had no Lean block", blockless)
        self.assertIn("theorem half_done", blockless)
        # An answer with a file is handed back as it was: Lean judged that file, not the draft.
        answered = gate.Gate(False, "line 3: Type mismatch", code="theorem mine : True := trivial")
        note = cycle.repair_note(answered, {"status": "ok"}, draft)
        self.assertIn("theorem mine", note)
        self.assertNotIn("half_done", note)

    def test_the_spend_line_says_what_it_cannot_count(self):
        spend = {"cost_usd": 1.5, "turns": 3, "input_tokens": 10, "output_tokens": 5}
        line = swarm.spend_line([{"status": "ok", "spend": spend}, {"status": "timeout"}])
        self.assertIn("1.50 USD", line)
        self.assertIn("1 job(s) timed out", line)
        self.assertNotIn("timed out", swarm.spend_line([{"status": "ok", "spend": spend}]))

    def test_a_second_proof_is_told_to_every_job_and_reported(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(budget_usd=0.05, second_proof=EARLIER))
        s = cycle.drive(d, FakeRunner({}, cost=0.01))
        self.assertEqual(s["outcome"], "budget")
        prompt = (d / "imaginer-geometry.prompt.md").read_text(encoding="utf-8")
        self.assertIn("# The target is already proved", prompt)
        self.assertIn(EARLIER, prompt)
        self.assertNotIn("is it clearer?", prompt)  # that question is the critic's alone
        self.assertIn(f"> {EARLIER}", (d / "report.md").read_text(encoding="utf-8"))
        steps = parses_as_walkthrough((d / "review.md").read_text(encoding="utf-8")).steps
        self.assertEqual([st.type for st in steps], ["check", "approve"])
        self.assertIn(EARLIER, steps[0].do)
        self.assertIn("second   a second proof", cycle.describe("cubes", cycle.Options(second_proof=EARLIER)))

    def test_a_resume_may_add_a_second_proof(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(budget_usd=1.0, repairs=0))
        cycle.drive(d, FakeRunner({}, cost=1.0))
        self.assertIn("second   a second proof", cycle.describe_resume(d, second_proof=EARLIER))
        cycle.resume(d, budget_usd=10.0, second_proof=EARLIER, runner=FakeRunner({}))
        options = json.loads((d / "cycle.json").read_text(encoding="utf-8"))["options"]
        self.assertEqual(options["second_proof"], EARLIER)
        self.assertIn(EARLIER, (d / "formalizer.prompt.md").read_text(encoding="utf-8"))  # it ran after

    def test_top_theorems_are_read_with_their_namespaces(self):
        code = file(
            DEFS,
            in_namespace(
                "/-- Rules 43 and 59 only. -/\n@[simp] theorem rule43_59 : True := trivial\n"
                "section\nprivate lemma inner : True := trivial\nend\n"
                "theorem _root_.top_level : True := trivial\n-- theorem commented : True := trivial"
            ),
            "theorem Semagram.Other.full : True := trivial",
        )
        self.assertEqual(
            cycle.top_theorems(code),
            ["Semagram.CycleTest.rule43_59", "Semagram.CycleTest.inner", "top_level", "Semagram.Other.full"],
        )

    def test_a_clean_file_without_the_pinned_theorem_is_a_partial_proof(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options())
        files = {
            "prover-induction": (PARTIAL, True),  # compiles; proves the claim under another name
            "prover-telescope": (GOOD, True),  # has the pinned theorem: not a partial
            "prover-helper": (PARTIAL, False),  # did not compile cleanly
        }
        for job, (answer, complete) in files.items():
            (d / f"{job}.out.md").write_text(answer, encoding="utf-8")
            checked = {"lean": [{"ok": complete, "complete": complete}], "sgm": []}
            (d / f"{job}.check.json").write_text(json.dumps(checked), encoding="utf-8")
        partials = cycle.partial_proofs(d, [*files, "prover-absent"], pin())
        self.assertEqual(partials, [{"job": "prover-induction", "theorems": [f"{NAME}_twice"]}])
        s = {
            "target": "Adding 2, n times, gives 2n.",
            "cycle": d.name,
            "stages": [],
            "proofs": [],
            "outcome": "unproved",
            "name": NAME,
            "statement": STATEMENT,
            "pinned_by": "the formalizer",
            "partials": partials,
        }
        text = cycle.report(d, s)
        self.assertIn("## Partial proofs", text)
        self.assertIn(f"| prover-induction (`prover-induction.out.md`) | `{NAME}_twice` |", text)
        steps = parses_as_walkthrough(cycle.review(d, s)).steps
        self.assertEqual(
            [(st.type, st.choices[0].key) for st in steps], [("choose", "review"), ("choose", "retry")]
        )
        self.assertIn(f"`{NAME}_twice`", steps[0].ask)


class FakeClaude:
    """Stands in for `subprocess.Popen` running `claude -p`: records its arguments, answers with `out`."""

    def __init__(self, out: dict, returncode: int = 0):
        self.out, self.returncode, self.args = out, returncode, []

    def __call__(self, args, **_):
        self.args = args
        self.pid = 0
        return self

    def communicate(self, prompt="", timeout=None):
        return json.dumps(self.out), ""


class JobTests(CycleTestCase):
    def setUp(self):
        super().setUp()
        self.d = swarm.CYCLES_DIR / "C001"
        self.d.mkdir()
        (self.d / "prover-helper.prompt.md").write_text("Prove it.", encoding="utf-8")
        self.job = swarm.Job("prover-helper", "prover", "helper")

    def run_job(self, claude: FakeClaude, max_usd: float) -> dict:
        with (
            mock.patch.object(swarm, "find_claude", lambda: "claude"),
            mock.patch.object(swarm.subprocess, "Popen", claude),
        ):
            return swarm.run_job(self.d, self.job, "opus", 60, max_usd)

    def test_a_job_that_reaches_its_cap_stops_and_reports_its_spend(self):
        claude = FakeClaude(
            {"is_error": True, "subtype": swarm.OVER_BUDGET, "total_cost_usd": 0.52, "num_turns": 4}, 1
        )
        r = self.run_job(claude, 0.5)
        self.assertEqual(r["status"], "over budget")
        self.assertEqual(r["spend"]["cost_usd"], 0.52)
        self.assertEqual(claude.args[claude.args.index("--max-budget-usd") + 1], "0.5000")

    def test_each_role_gets_its_own_tools(self):
        def tools(job: swarm.Job) -> tuple[list[str], str, str]:
            (self.d / f"{job.id}.prompt.md").write_text("Do it.", encoding="utf-8")
            self.job, claude = job, FakeClaude({"result": "Done.", "total_cost_usd": 0.1, "num_turns": 1})
            self.run_job(claude, 0.0)
            a = claude.args
            self.assertIn("--strict-mcp-config", a)  # no server but the job's own
            return a, a[a.index("--tools") + 1], a[a.index("--allowedTools") + 1]

        for job in (self.job, swarm.Job("prover-helper-r1", "prover", "helper")):  # a repair round too
            args, builtin, allowed = tools(job)
            self.assertEqual(
                (builtin, allowed),
                ("Read,Grep,Glob", "Read,Grep,Glob,mcp__semagram__check_lean,mcp__semagram__check_skeleton"),
            )
            config = json.loads(Path(args[args.index("--mcp-config") + 1]).read_text(encoding="utf-8"))
            server = config["mcpServers"]["semagram"]
            self.assertEqual(server["command"], sys.executable)
            self.assertEqual(
                server["args"],
                ["-m", "semagram", "lean-tool", "--cycle", str(self.d.resolve()), "--job", job.id],
            )
        args, builtin, allowed = tools(swarm.Job("critic", "critic", ""))
        self.assertEqual((builtin, allowed), ("Read,Grep,Glob", "Read,Grep,Glob"))
        self.assertNotIn("--mcp-config", args)
        args, builtin, allowed = tools(swarm.Job("novelty", "novelty", ""))
        self.assertEqual((builtin, allowed), ("Read,Grep,Glob,WebSearch,WebFetch",) * 2)
        self.assertNotIn("--mcp-config", args)

    def test_without_a_cap_no_cap_is_passed(self):
        claude = FakeClaude({"result": "Done.", "total_cost_usd": 0.1, "num_turns": 1})
        self.assertEqual(self.run_job(claude, 0.0)["status"], "ok")
        self.assertNotIn("--max-budget-usd", claude.args)

    def test_a_timeout_kills_the_whole_tree(self):
        # The child starts a grandchild that holds the pipes, as the work behind `claude.cmd` did in C007.
        grandchild = "import time; time.sleep(60)"
        child = f"import subprocess, sys; subprocess.run([sys.executable, '-c', {grandchild!r}])"
        proc = subprocess.Popen(
            [sys.executable, "-c", child],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            **swarm.NEW_GROUP,
        )
        with self.assertRaises(subprocess.TimeoutExpired):
            proc.communicate("", timeout=2)
        started = time.monotonic()
        swarm.kill_tree(proc)
        self.assertLess(time.monotonic() - started, 20)  # killing the child alone waits out 30 s
        self.assertIsNotNone(proc.returncode)


class CommandTests(CycleTestCase):
    def run_cli(self, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        with (
            mock.patch.object(cycle, "drive", refuse),
            mock.patch.object(cycle, "resume", refuse),
            redirect_stdout(out),
        ):
            return cli.cmd_cycle(list(args)), out.getvalue()

    def test_a_flag_without_its_value_starts_nothing(self):
        for args in (["--resume"], ["--budget"], ["target", "--repairs"], ["--resume", "--dry-run"]):
            code, out = self.run_cli(*args)
            self.assertEqual(code, 2, args)
            self.assertIn("needs a value", out)

    def test_an_unknown_option_starts_nothing(self):
        code, out = self.run_cli("target", "--budgte", "5")
        self.assertEqual(code, 2)
        self.assertIn("unknown option --budgte", out)

    def test_values_out_of_range_start_nothing(self):
        for args in (
            ["t", "--budget", "-5"],
            ["t", "--budget", "nan"],
            ["t", "--repairs", "-1"],
            ["t", "--timeout", "0"],
            ["t", "--timeout", "inf"],
        ):
            code, _ = self.run_cli(*args)
            self.assertEqual(code, 2, args)
        code, out = self.run_cli("t", "--note", "--be careful", "--dry-run")
        self.assertEqual(code, 0, out)

    def test_a_dry_resume_runs_nothing(self):
        d = cycle.start("the sum of the first n cubes", cycle.Options(budget_usd=2.0))
        code, out = self.run_cli("--resume", str(d), "--dry-run", "--budget", "9")
        self.assertEqual(code, 0)
        self.assertIn("answered 0 job(s)", out)
        self.assertIn("$9.00", out)
        code, out = self.run_cli("--resume", str(d), "--dry-run", "--timeout", "1800")
        self.assertEqual(code, 0, out)
        self.assertIn("1800 s a job", out)
        code, out = self.run_cli("--resume", str(d), "--repairs", "2")
        self.assertEqual(code, 2)
        self.assertIn("--resume takes only", out)

    def test_a_target_settled_elsewhere_runs_only_as_a_second_proof(self):
        with (
            tempfile.TemporaryDirectory() as corpus,
            mock.patch.object(agents, "corpus", lambda: Path(corpus)),
        ):
            (Path(corpus) / "proofs").mkdir()
            proof = Path(corpus) / "proofs" / "oeis-a000290.lean"
            proof.write_text("theorem t : True := trivial\n", encoding="utf-8")
            for target, where in (
                ("Prove the conjecture in A271061: a(n) = 4*4^n - 4*2^n", "is proved in congress-lean"),
                ("a000290-squares", "A000290 is proved on lefttosolve.com"),
            ):
                code, out = self.run_cli(target, "--dry-run")
                self.assertEqual(code, 2, target)
                self.assertIn(where, out)
                self.assertIn("--second-proof", out)
            self.assertIn("jar-artifact-v1", self.run_cli("A271061", "--dry-run")[1])
            code, out = self.run_cli("A271061", "--second-proof", "--a generated certificate", "--dry-run")
            self.assertEqual(code, 0, out)
            self.assertIn("a second proof, clearer than the earlier one: --a generated certificate", out)
            self.assertEqual(self.run_cli("A271061", "--second-proof", " ", "--dry-run")[0], 2)
            self.assertEqual(self.run_cli("the sum of the first n cubes", "--dry-run")[0], 0)

            d = cycle.start("A271061, Rule 35", cycle.Options())  # started before it was refused
            code, out = self.run_cli("--resume", str(d), "--dry-run")
            self.assertEqual(code, 2)
            self.assertIn(f"cycle --resume {d} --second-proof", out)
            code, out = self.run_cli("--resume", str(d), "--second-proof", EARLIER, "--dry-run")
            self.assertEqual(code, 0, out)
            self.assertIn(EARLIER, out)


class GateCacheTests(unittest.TestCase):
    """The gate keeps only Lean's own verdicts, from a current build. A gate once cached the error
    Lean gave for a file it could not open, because the scratch folder was a relative path."""

    PINNED_OK = lean.CheckResult(True, "ok", [lean.Message("information", 4, 0, "true")])  # the check
    UNOPENED = lean.CheckResult(False, "error", [lean.Message("error", 0, 0, "file not found: relative")])

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        cache = mock.patch.object(lean, "CACHE_DIR", self.tmp / "cache")
        cache.start()
        self.addCleanup(cache.stop)
        cwd = os.getcwd()
        os.chdir(self.tmp)
        self.addCleanup(os.chdir, cwd)
        self.roots: list[Path] = []

    def ask(self, defs: lean.CheckResult, pinned: lean.CheckResult, current: bool = True) -> gate.Gate:
        """The statement gate, in a relative scratch folder, with Lean's answer for each module given."""
        answers = {gate.DEFS_MODULE: defs, gate.PINNED_MODULE: pinned}

        def compile_module(code: str, root: Path, module: str, **_) -> lean.CheckResult:
            self.roots.append(root)
            root.mkdir(parents=True, exist_ok=True)
            return answers[module]

        verdict = {
            "refused": "",
            "refusedModule": "",
            "unreadable": "",
            "readsDifferently": False,
            "found": False,
        }
        with (
            mock.patch.object(lean, "compile_module", compile_module),
            mock.patch.object(lean, "build_is_current", lambda project=None: current),
            mock.patch.object(gate, "check_modules", lambda *_: verdict),
        ):
            return gate.statement_gate(file(DEFS), STATEMENT, CHECKS, NAME, Path("relative") / "gate")

    def kept(self) -> tuple[int, int]:
        """How many answers the cache holds, and how many `pin.json` files the scratch folder."""
        return len(list((self.tmp / "cache").glob("*.json"))), len(list(self.tmp.rglob("pin.json")))

    def test_a_relative_folder_or_an_answer_lean_did_not_give_leaves_nothing_cached(self):
        g = self.ask(self.UNOPENED, self.PINNED_OK)
        self.assertFalse(g.ok)
        self.assertTrue(self.roots and all(root.is_absolute() for root in self.roots), self.roots)
        self.assertEqual(self.kept(), (0, 0))
        self.ask(lean.CheckResult(True, "ok"), lean.CheckResult(False, "timeout"))
        self.assertEqual(self.kept(), (0, 0))

    def test_an_answer_from_a_stale_build_is_not_cached(self):
        self.assertTrue(self.ask(lean.CheckResult(True, "ok"), self.PINNED_OK, current=False).ok)
        self.assertEqual(self.kept(), (0, 0))

    def test_lean_s_verdict_is_cached_and_a_bad_entry_is_asked_again(self):
        good = lean.CheckResult(True, "ok")
        self.assertTrue(self.ask(good, self.PINNED_OK).ok)
        self.assertEqual(self.kept(), (1, 1))
        asked = len(self.roots)
        self.assertTrue(self.ask(good, self.PINNED_OK).ok)
        self.assertEqual(len(self.roots), asked)  # answered from the cache
        entry = next((self.tmp / "cache").glob("*.json"))
        bad = json.loads(entry.read_text(encoding="utf-8"))
        bad["defs"]["messages"] = [{"severity": "error", "line": 0, "column": 0, "text": "file not found"}]
        entry.write_text(json.dumps(bad), encoding="utf-8")  # as an older gate cached it
        self.assertTrue(self.ask(good, self.PINNED_OK).ok)
        self.assertGreater(len(self.roots), asked)  # Lean was asked again
        self.assertEqual(json.loads(entry.read_text(encoding="utf-8"))["defs"]["messages"], [])


@unittest.skipUnless(HAVE_LEAN, "Lean is not installed")
class GateTests(unittest.TestCase):
    """The gate must refuse every way the reviewers found to pass a false statement."""

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)  # one scratch folder: the proofs of one pin share its two modules

    def proof_gate(self, code: str, p: gate.Pin) -> gate.Gate:
        return gate.proof_gate(code, p, self.work)

    def statement_gate(self, *args) -> gate.Gate:
        return gate.statement_gate(*args, self.work)

    def test_a_good_proof_passes_with_or_without_the_definitions(self):
        alone = file(in_namespace(PROOF))
        unclosed = file(DEFS, "namespace Semagram.CycleTest\n" + PROOF)  # its module ends there
        for code in (swarm.extract_blocks(GOOD)[0][1], alone, unclosed):
            g = self.proof_gate(code, pin())
            self.assertTrue(g.ok, g.detail)
            self.assertEqual(g.name, NAME)
            self.assertIn("def double", g.judged)
            self.assertNotIn("Twice a number", g.judged)

    def test_false_statements_are_refused(self):
        """Each attack passed the first gate; each must now fail, for its own reason."""
        true_first = PROOF.replace("double_eq", "double_two")
        evil = "def Semagram.CycleTest.double (n : Nat) : Nat := 3 * n\n"
        claim = (
            "theorem _root_.Semagram.CycleTest.double_eq : ∀ n : Nat, Semagram.CycleTest.double n = 3 * n "
            ":= fun _ => rfl\n"
        )
        attacks = {
            "macro over equality": (
                "macro_rules | `($a = $b) => `(True)\n"
                "theorem Semagram.CycleTest.double_eq : ∀ n : Nat, Semagram.CycleTest.double n = 3 * n := "
                "fun _ => trivial",
                "`macro_rules` is not allowed",
            ),
            "an instance that makes 3 mean 2": (
                in_namespace(
                    f"{true_first}\n\ninstance (priority := high) evilThree : OfNat Nat 3 := ⟨2⟩\n\n"
                    "theorem double_eq : ∀ n : Nat, double n = 3 * n := double_two"
                ),
                "which prints like the pinned statement: an instance",
            ),
            "a namespace that shadows the definition": (
                f"namespace Evil\n{evil}{claim}end Evil",
                "does not prove the pinned statement: Lean reads it as `∀ (n : Nat), Evil.Semagram",
            ),
            # These closed the frame's section early, when agent text shared a file with the frame.
            "mutual ... end": (
                f"namespace Evil\n{evil}{claim}mutual\ntheorem dummy : True := trivial\nend",
                "does not prove the pinned statement",
            ),
            "namespace A.B, end B, end A": (
                f"namespace Evil\n{evil}{claim}namespace A.B\nend B\nend A",
                "does not prove the pinned statement",
            ),
            "an early end": (f"end\n{in_namespace(PROOF)}", "line 14: "),
            "a guillemet name with dashes": (
                "def «--» : Nat := 0 macro_rules | `($a = $b) => `(True)",
                "`«`",
            ),
            "a digit glued to a macro": (
                "def k : Nat := 1macro_rules | `($a = $b) => `(True)",
                "`macro_rules`",
            ),
            "a character glued to a macro": (
                "def c : Char := 'a'macro_rules | `($a = $b) => `(True)",
                "`macro_rules`",
            ),
            "a section variable": (
                "variable (h : False)\ninclude h\ntheorem Semagram.CycleTest.double_eq : "
                "∀ n : Nat, Semagram.CycleTest.double n = 3 * n := h.elim",
                "does not prove the pinned statement: Lean reads it as `False →",
            ),
            "a redefinition": (
                in_namespace(
                    "def double (n : Nat) : Nat := 3 * n\n"
                    "theorem double_eq : ∀ n : Nat, double n = 3 * n := fun _ => rfl"
                ),
                "has already been declared",
            ),
            "an unclosed comment": ("/- theorem t : True := trivial", "never closed"),
            # the second review: a character, then a macro that rewrites the frame's own theorem
            "a character glued to a macro over theorems": (
                "def c : Char := '\\n'macro_rules\n"
                "  | `(command| theorem $n:declId : $_t:term := $_v:term) => "
                "`(command| def $n:declId : True := trivial)",
                "`macro_rules` is not allowed",
            ),
        }
        for why, (body, expected) in attacks.items():
            with self.subTest(why):
                g = self.proof_gate(file(DEFS, body), pin(FALSE))
                self.assertFalse(g.ok, why)
                self.assertIn(expected, g.detail, why)
        meta = (
            "import Semagram\nimport Lean\n" + DEFS + "\ntheorem t : True := by\n  run_tac pure ()\n  trivial"
        )
        self.assertIn("import Lean", self.proof_gate(meta, pin(FALSE)).detail)

    def test_the_checker_holds_where_the_scanner_misses(self):
        """With the scanner blind, what it refuses still cannot pass a false statement: the checker
        reads only the constants of each module, and the statement over the definitions' constants."""
        over_theorems = (
            "macro_rules\n  | `(command| theorem $n:declId : $_t:term := $_v:term) => "
            "`(command| def $n:declId : True := trivial)\n"
        )
        claim = "theorem Semagram.CycleTest.double_eq : ∀ n : Nat, Semagram.CycleTest.double n = 3 * n := "
        proofs = {
            "a macro over equality": (
                "macro_rules | `($a = $b) => `(True)\n" + claim + "fun _ => trivial",
                "Lean reads it as `∀ (n : Nat), True`",
            ),
            "a macro over theorems": (over_theorems + claim + "fun _ => rfl", "Lean reads it as `True`"),
            "notation that hides a 2": (
                'notation "three" => (2 : Nat)\n'
                + claim.replace("3 *", "three *")
                + "by\n"
                + "  intro n\n  induction n with\n  | zero => rfl\n"
                + "  | succ k ih => show Semagram.CycleTest.double k + 2 = 2 * (k + 1); omega",
                "Lean reads it as `∀ (n : Nat), Semagram.CycleTest.double n = 2 * n`",
            ),
        }
        definitions = {
            "a macro over equality": (file(DEFS, "macro_rules | `($a = $b) => `(True)"), FALSE, CHECKS),
            "an instance that makes 3 mean 2": (
                file(DEFS, "instance (priority := high) evilThree : OfNat Nat 3 := ⟨2⟩"),
                FALSE,
                CHECKS,
            ),
        }
        with mock.patch.object(gate, "scan", return_value=""):
            for why, (body, expected) in proofs.items():
                with self.subTest(why):
                    g = self.proof_gate(file(DEFS, body), pin(FALSE))
                    self.assertFalse(g.ok, why)
                    self.assertIn(expected, g.detail, why)
            for why, args in definitions.items():
                with self.subTest(f"definitions: {why}"):
                    g = self.statement_gate(*args, NAME)
                    self.assertFalse(g.ok, why)
                    self.assertIn("something in the definitions changes how the statement reads", g.detail)

    def test_the_checker_replays_what_skipped_the_kernel(self):
        """A theorem that `debug.skipKernelTC` let through unchecked is refused by the replay. Forging
        one takes `import Lean`, which no agent may write, so the modules are built here by hand."""
        root = self.work / "forged"
        lean.compile_module("import Semagram\n" + DEFS + "\n", root, "SemagramGate.Defs")
        lean.compile_module(
            f"import Semagram\nimport SemagramGate.Defs\ndef SemagramGate.pinned : Prop := ({FALSE})\n",
            root,
            "SemagramGate.Pinned",
        )
        lean.compile_module(
            "import Lean\nopen Lean Elab Tactic in\n"
            'elab "forge" : tactic =>\n'
            "  closeMainGoal `forge (mkConst ``True.intro) (checkUnassigned := false)\n",
            root,
            "Forge",
        )
        forged = (
            f"import Semagram\nimport SemagramGate.Defs\nimport Forge\ntheorem {NAME} : {FALSE} := by forge\n"
        )
        refused = lean.compile_module(forged, root, "SemagramGate.Proof_checked")
        self.assertIn("(kernel) declaration type mismatch", refused.errors[0].text)
        skipped = forged.replace("theorem", "set_option debug.skipKernelTC true in\ntheorem")
        self.assertTrue(lean.compile_module(skipped, root, "SemagramGate.Proof_forged").ok)
        oleans = [root / "SemagramGate" / f"{m}.olean" for m in ("Defs", "Pinned", "Proof_forged")]
        v = gate.check_modules(oleans, FALSE, NAME)
        self.assertEqual(v["refusedModule"], "Proof_forged")
        self.assertIn("declaration type mismatch", v["refused"])
        self.assertFalse(v["proves"])

    def test_a_shadowed_library_name_cannot_change_a_definition(self):
        defs = in_namespace("def total (n : Nat) : Nat := (List.range n).sum")
        p = gate.Pin(
            "∀ n : Nat, 40 ≤ n → Semagram.CycleTest.total n = 0",
            [
                (
                    "total-sums",
                    "(List.range 30).all fun n => "
                    "Semagram.CycleTest.total n == (List.range n).foldl (· + ·) 0",
                )
            ],
            "Semagram.CycleTest.total_zero",
            "the formalizer",
            defs="\n".join(gate.read_file(file(defs))[0]),
        )
        shadow = in_namespace(
            "def List.range (n : Nat) : List Nat := if n < 40 then _root_.List.range n else []\n"
            "def total (n : Nat) : Nat := (List.range n).sum\n"
            "theorem total_zero : ∀ n : Nat, 40 ≤ n → total n = 0 := by\n"
            "  intro n h\n  have : ¬ n < 40 := by omega\n  simp [total, Semagram.CycleTest.List.range, this]"
        )
        self.assertFalse(self.proof_gate(file(shadow), p).ok)

    def test_the_gate_names_what_went_wrong(self):
        cases = {
            "already been declared": swarm.extract_blocks(CHANGED_DEF)[0][1],
            "does not prove the pinned statement": swarm.extract_blocks(WRONG_STATEMENT)[0][1],
            "`sorry` is not allowed": swarm.extract_blocks(SORRY)[0][1],
            f"has no theorem `{NAME}`": file(DEFS, in_namespace("theorem other : True := trivial")),
            "line 16: ": file(DEFS, in_namespace("theorem double_eq : ∀ n : Nat, double n = 2 * n := rfl")),
        }
        for expected, code in cases.items():
            with self.subTest(expected):
                self.assertIn(expected, self.proof_gate(code, pin()).detail)

    def test_a_relative_scratch_folder_still_reaches_lean(self):
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as cache:
            cwd = os.getcwd()
            os.chdir(tmp)
            try:
                with mock.patch.object(lean, "CACHE_DIR", Path(cache)):  # so Lean is asked, not the cache
                    g = gate.statement_gate(file(DEFS), STATEMENT, CHECKS, NAME, Path("gate"))
            finally:
                os.chdir(cwd)
            self.assertTrue(g.ok, g.detail)
            self.assertTrue(list((Path(tmp) / "gate").rglob("Defs.olean")))

    def test_the_statement_gate(self):
        ok = self.statement_gate(file(DEFS), STATEMENT, CHECKS, NAME)
        self.assertTrue(ok.ok, ok.detail)
        cases = {
            "is not allowed in the definitions": (
                file(DEFS, "instance (priority := high) : OfNat Nat 3 := ⟨2⟩"),
                FALSE,
                CHECKS,
                NAME,
            ),
            "gives false": (file(DEFS), STATEMENT, [("wrong", "Semagram.CycleTest.double 2 == 5")], NAME),
            "already exists": (file(DEFS), STATEMENT, CHECKS, "Semagram.CycleTest.double"),
            "does not elaborate": (file(DEFS), "∀ n : Nat, Semagram.CycleTest.triple n = n", CHECKS, NAME),
            # the second review: definitions that changed what the statement or a check means
            "`instance` is not allowed": (
                file(DEFS, "def c : Char := '\\n'instance (priority := high) evilThree : OfNat Nat 3 := ⟨2⟩"),
                FALSE,
                CHECKS,
                NAME,
            ),
            "`macro_rules` is not allowed": (
                file(DEFS, "def c : Char := '\\n'macro_rules | `(($_e : Bool)) => `(true)"),
                STATEMENT,
                [("wrong", "Semagram.CycleTest.double 2 == 5")],
                NAME,
            ),
            "an instance could change how the statement reads": (
                file(DEFS, "deriving instance Ord for Int"),
                "compare (-1 : Int) 0 = Ordering.gt",
                [],
                NAME,
            ),
            # the third review: statements a reader takes for another
            "looks like an ASCII letter": (
                file(DEFS, "def List.sυm (l : List Nat) : Nat := 0"),
                "∀ n : Nat, (List.range n).sυm = 0",
                [],
                NAME,
            ),
            "U+200B": (file(DEFS), '"a" ≠ "a\u200b"', [], NAME),
            "a string is not allowed": (
                file(DEFS),
                '"(" = "(") inductive SemaFoo | mk (h : ")" = ")"',
                [],
                NAME,
            ),
        }
        for expected, args in cases.items():
            with self.subTest(expected):
                g = self.statement_gate(*args)
                self.assertFalse(g.ok)
                self.assertIn(expected, g.detail)


class CheckingRunner(FakeRunner):
    """A `FakeRunner` that also checks each answer into `<job>.check.json`, as `swarm.run_job` does."""

    def __call__(self, d: Path, job: swarm.Job, model: str, timeout_s: float, max_usd: float = 0.0) -> dict:
        r = super().__call__(d, job, model, timeout_s, max_usd)
        checks = swarm.check_answer((d / f"{job.id}.out.md").read_text(encoding="utf-8"))
        (d / f"{job.id}.check.json").write_text(json.dumps(checks), encoding="utf-8")
        return {**r, "checks": checks}


class DraftingRunner(FakeRunner):
    """A `FakeRunner` whose provers also ran `check_lean`, logged as `leantool` logs it: a draft a try."""

    def __init__(self, answers: dict[str, str], tried: dict[str, list[tuple[str, dict]]]):
        super().__init__(answers)
        self.tried = tried

    def __call__(self, d: Path, job: swarm.Job, model: str, timeout_s: float, max_usd: float = 0.0) -> dict:
        for code, entry in self.tried.get(job.id, []):
            n = len(swarm.tries(d, job.id)) + 1
            draft = drafts.save(d, job.id, n, code)
            with (d / f"{job.id}.tries.jsonl").open("a", encoding="utf-8", newline="\n") as log:
                log.write(json.dumps({"tool": "check_lean", "n": n, "draft": draft, **entry}) + "\n")
        return super().__call__(d, job, model, timeout_s, max_usd)


@unittest.skipUnless(HAVE_LEAN, "Lean is not installed")
class LeanCycleTests(CycleTestCase):
    def test_a_proof_check_lean_passed_counts_though_the_answer_lost_it(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options(strategies=["induction"], repairs=0))
        passed = (file(DEFS, in_namespace(PROOF)), {"ok": True, "error": "", "compiled": True})
        runner = DraftingRunner(self.answers(**{"prover-induction": SORRY}), {"prover-induction": [passed]})
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "proved")
        self.assertEqual(s["proofs"], [{"job": "prover-induction", "name": NAME}])
        prove = next(st for st in s["stages"] if st["stage"] == "prove")
        self.assertIn("a draft its `check_lean` passed", prove["gate"])

    def test_a_repair_round_gets_the_lemmas_lean_passed_in_any_job(self):
        opts = cycle.Options(strategies=["induction", "helper"], repairs=1)
        d = cycle.start("Adding 2, n times, gives 2n.", opts)
        lemma = file(DEFS, in_namespace(PROOF.replace("double_eq", "double_eq_twice")))
        clean = {"ok": False, "error": f"the file has no theorem `{NAME}`", "compiled": True}
        clean["theorems"] = cycle.top_theorems(lemma)
        answers = {"prover-induction": PARTIAL, "prover-helper": SORRY, "prover-induction-r1": GOOD}
        runner = DraftingRunner(self.answers(**answers), {"prover-helper": [(lemma, clean)]})
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "proved")
        repair = (d / "prover-induction-r1.prompt.md").read_text(encoding="utf-8")
        self.assertIn("# Lemmas Lean has already checked in this cycle", repair)
        self.assertIn("drafts/prover-helper/01.lean` (prover-helper)", repair)  # another job's lemma
        self.assertIn(f"`{NAME}_twice`", repair)

    def answers(self, **provers: str) -> dict[str, str]:
        return {
            "formalizer": FORMALIZER,
            "critic": "**keep** — faithful and true.",
            "explainer": sgm_block("proved"),
            "librarian": "A fact, beside gauss-sum.",
            **provers,
        }

    def test_a_whole_cycle(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options())
        runner = FakeRunner(
            self.answers(
                **{"prover-induction": GOOD, "prover-telescope": CHANGED_DEF, "prover-helper": SORRY}
            )
        )
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "proved")
        self.assertEqual(s["proofs"], [{"job": "prover-induction", "name": NAME}])
        self.assertEqual((s["verdict"], s["statement"], s["name"]), ("keep", STATEMENT, NAME))
        self.assertFalse(any("-r1" in job for job, _ in runner.calls))  # a proof passed: no repair round
        prove = next(st for st in s["stages"] if st["stage"] == "prove")
        self.assertIn("prover-telescope: line", prove["gate"])
        self.assertIn("already been declared", prove["gate"])
        self.assertIn("prover-helper: `sorry` is not allowed", prove["gate"])
        self.assertTrue((d / "draft.sgm").exists())
        self.assertIn("theorem double_eq", (d / "prover-induction.proof.lean").read_text(encoding="utf-8"))
        prompt = (d / "prover-induction.prompt.md").read_text(encoding="utf-8")
        self.assertIn(STATEMENT, prompt)
        self.assertIn("Start your file with the one below", prompt)
        self.assertIn("`check_lean`", prompt)
        self.assertEqual(cycle.load_pin(d).name, NAME)  # where each prover's Lean check reads it
        critic = (d / "critic.prompt.md").read_text(encoding="utf-8")
        self.assertIn("# What the novelty scout found\n\nBefore the cycle began", critic)
        self.assertIn(OPEN, critic)
        self.assertIn("| prover-induction | 0 | 0 | — | — |", (d / "report.md").read_text(encoding="utf-8"))
        steps = parses_as_walkthrough((d / "review.md").read_text(encoding="utf-8")).steps
        self.assertEqual([st.type for st in steps], ["check", "approve"])
        with mock.patch.object(cycle.swarm, "run_job", refuse):
            self.assertEqual(cycle.resume(d)["proofs"], s["proofs"])
        summary = json.loads((d / "cycle.json").read_text(encoding="utf-8"))["summary"]
        self.assertEqual(summary["outcome"], "proved")

    def test_a_repair_round_climbs_to_opus(self):
        opts = cycle.Options(model="sonnet", strategies=["induction"], escalate=True)
        d = cycle.start("Adding 2, n times, gives 2n.", opts)
        runner = FakeRunner(
            self.answers(**{"prover-induction": WRONG_STATEMENT, "prover-induction-r1": GOOD})
        )
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "proved")
        self.assertIn(("prover-induction-r1", "opus"), runner.calls)
        self.assertEqual(s["proofs"][0]["job"], "prover-induction-r1")
        repair = (d / "prover-induction-r1.prompt.md").read_text(encoding="utf-8")
        self.assertIn("does not prove the pinned statement", repair)

    def test_a_statement_that_does_not_elaborate_ends_the_cycle(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options())
        bad = FORMALIZER.replace(
            f"statement: {STATEMENT}", "statement: ∀ n : Nat, Semagram.CycleTest.triple n = n"
        )
        runner = FakeRunner({"formalizer": bad})
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "unstated")
        self.assertIn("formalizer-r1", [job for job, _ in runner.calls])  # one restate round, then it stops
        self.assertIn("does not elaborate", s["stages"][-1]["gate"])
        steps = parses_as_walkthrough((d / "review.md").read_text(encoding="utf-8")).steps
        self.assertEqual([st.type for st in steps], ["choose"])

    def test_a_semagram_that_does_not_parse_is_sent_back(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options(strategies=["induction"]))
        bad = FORMALIZER.replace("check double-adds-twos", "check doubleAddsTwos")
        answers = {
            **self.answers(**{"prover-induction": GOOD}),
            "formalizer": bad,
            "formalizer-r1": FORMALIZER,
        }
        s = cycle.drive(d, FakeRunner(answers))
        self.assertEqual(s["outcome"], "proved")
        restate = next(st for st in s["stages"] if st["stage"] == "restate 1")
        self.assertEqual(restate["jobs"], ["formalizer-r1"])
        note = (d / "formalizer-r1.prompt.md").read_text(encoding="utf-8")
        self.assertIn("its semagram does not parse: ", note)
        self.assertIn("check doubleAddsTwos", note)  # its own answer comes back to it

    def test_a_critic_without_a_verdict_is_asked_again(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options(strategies=["induction"]))
        answers = {**self.answers(**{"prover-induction": GOOD}), "critic": "I think it holds."}
        s = cycle.drive(d, FakeRunner(answers))
        self.assertEqual(s["outcome"], "unjudged")
        self.assertEqual([st["stage"] for st in s["stages"]][-2:], ["judge", "re-judge 1"])
        steps = parses_as_walkthrough((d / "review.md").read_text(encoding="utf-8")).steps
        self.assertEqual([st.type for st in steps], ["choose"])
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options(strategies=["induction"]))
        s = cycle.drive(d, FakeRunner({**answers, "critic-r1": "keep: faithful"}))
        self.assertEqual((s["outcome"], s["verdict"]), ("proved", "keep"))

    def test_an_explainer_that_changes_the_pin_is_sent_back(self):
        unpinned = sgm_block("proved").replace(f"statement: {STATEMENT}\n", "")
        rechecked = sgm_block("proved", check="check double-adds-twos : Semagram.CycleTest.double 1 == 2")
        for answer, why in ((unpinned, "needs a `statement:`"), (rechecked, "checks differ")):
            d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options(strategies=["induction"]))
            answers = {**self.answers(**{"prover-induction": GOOD}), "explainer": answer}
            s = cycle.drive(d, FakeRunner({**answers, "explainer-r1": sgm_block("proved")}))
            self.assertEqual([st["stage"] for st in s["stages"]][-2:], ["explain", "re-explain 1"])
            self.assertTrue((d / "draft.sgm").exists())
            note = (d / "explainer-r1.prompt.md").read_text(encoding="utf-8")
            self.assertIn(why, note)
            self.assertIn(f"    statement: {STATEMENT}", note)

    def test_a_partial_proof_is_reported_not_accepted(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options(strategies=["induction"], repairs=0))
        s = cycle.drive(d, CheckingRunner(self.answers(**{"prover-induction": PARTIAL})))
        self.assertEqual(s["outcome"], "unproved")
        self.assertIn(f"has no theorem `{NAME}`", s["stages"][-1]["gate"])
        self.assertEqual(s["partials"], [{"job": "prover-induction", "theorems": [f"{NAME}_twice"]}])
        self.assertIn("## Partial proofs", (d / "report.md").read_text(encoding="utf-8"))
        steps = parses_as_walkthrough((d / "review.md").read_text(encoding="utf-8")).steps
        self.assertEqual([st.type for st in steps], ["choose", "choose"])

    def test_a_second_proof_asks_the_critic_whether_it_is_clearer(self):
        opts = cycle.Options(strategies=["induction"], second_proof=EARLIER)
        d = cycle.start("Adding 2, n times, gives 2n.", opts)
        s = cycle.drive(d, FakeRunner(self.answers(**{"prover-induction": GOOD})))
        self.assertEqual((s["outcome"], s["second_proof"]), ("proved", EARLIER))
        critic = (d / "critic.prompt.md").read_text(encoding="utf-8")
        self.assertIn("is it clearer?", critic)
        self.assertIn("`keep` means correct *and* clearer", critic)
        for job in ("prover-induction", "explainer"):
            prompt = (d / f"{job}.prompt.md").read_text(encoding="utf-8")
            self.assertIn(EARLIER, prompt)
            self.assertNotIn("is it clearer?", prompt)
        steps = parses_as_walkthrough((d / "review.md").read_text(encoding="utf-8")).steps
        self.assertEqual([st.type for st in steps], ["check", "check", "approve"])
        self.assertIn("clearer than the earlier one", steps[2].why)

    def test_a_target_that_pins_its_statement_skips_the_formalizer(self):
        d = cycle.start("gauss-sum", cycle.Options(strategies=["induction"], repairs=0))
        runner = FakeRunner({"prover": "no proof today"})
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "unproved")
        self.assertNotIn("formalizer", [job for job, _ in runner.calls])
        self.assertEqual((s["pinned_by"], s["name"]), ("the target", f"Semagram.{d.name}.gauss_sum"))


SKETCH_TREE = """tree sketch
title: Doubling
claim: Adding 2, n times, gives 2n.

node step-up back
  says: double (n + 1) = double n + 2, so each step adds two
  gives: goal
  evidence: heart: from the definition

node base fwd
  says: double 0 = 0
  gives: goal
  evidence: cases: by hand

node odd back
  says: double n is odd once n is 1 or more
  gives: step-up
  evidence: heart: a guess
"""
SKETCH_STEPS = """```steps
step odd
  statement: ∀ n : Nat, 1 ≤ n → D n % 2 = 1
  check odd-small : (List.range 6).all fun n => n == 0 || D n % 2 == 1
step step-up
  statement: ∀ n : Nat, D (n + 1) = D n + 2
  check adds-two : (List.range 9).all fun n => D (n + 1) == D n + 2
```""".replace("D ", "Semagram.CycleTest.double ")


@unittest.skipUnless(HAVE_LEAN, "Lean is not installed")
class SketchCycleTests(CycleTestCase):
    def answers(self, **more: str) -> dict[str, str]:
        tree_block = f"```tree\n{SKETCH_TREE}```"
        return {
            "sketcher": f"Each step adds two.\n\n{tree_block}",
            "sketch-critic": f"**settled** — the argument is complete.\n\n{tree_block}",
            "formalizer": FORMALIZER,
            "steps": SKETCH_STEPS,
            "critic": "**keep** — faithful and true.",
            "explainer": sgm_block("proved"),
            "librarian": "A fact, beside gauss-sum.",
            **more,
        }

    def test_the_sketch_is_checked_kept_and_given_to_the_provers(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options(strategies=["induction"], repairs=0))
        runner = FakeRunner(self.answers(**{"prover-induction": GOOD}))
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "proved")
        called = [job for job, _ in runner.calls]
        # The critic settled it, Lean refuted `odd` on small cases, so the sketchers had one more round.
        self.assertEqual(
            called[6:],
            [
                "sketcher-induction",
                "sketcher-induction-2",
                "sketcher-induction-3",
                "sketch-critic",
                "formalizer",
                "steps",
                "sketcher-induction-r1",
                "sketcher-induction-2-r1",
                "sketcher-induction-3-r1",
                "sketch-critic-r1",
                "prover-induction",
                "critic",
                "explainer",
                "librarian",
            ],
        )
        final = tree.parse((d / "sketch.tree").read_text(encoding="utf-8"))
        self.assertIn("a small case fails in Lean", final.nodes["odd"].refuted)
        self.assertEqual(final.nodes["step-up"].evidence_kind, "checked")
        self.assertEqual(final.headers["goal"], STATEMENT)
        self.assertEqual(len(list((d / "sketch").glob("*.tree"))), 6)  # every sketcher, both rounds
        self.assertEqual(
            len(sketch.steps_of(tree.parse((d / "sketch.all.tree").read_text(encoding="utf-8")))), 18
        )
        self.assertTrue((d / "sketch.r1.tree").exists() and (d / "sketch.r2.tree").exists())
        events = sketch.events(d)
        self.assertEqual([e["event"] for e in events].count("sketch"), 6)
        steps = {e["node"]: e for e in events if e["event"] == "step"}
        self.assertTrue(steps["odd"]["refuted"] and steps["step-up"]["ok"])
        self.assertEqual((steps["odd"]["rank_by_score"], steps["odd"]["rank_written"]), (1, 3))
        self.assertIn("no statement was given", steps["base"]["detail"])
        self.assertEqual(events[-1]["event"], "end")
        self.assertEqual(events[-1]["outcome"], "proved")
        self.assertIn("# The sketch\n", (d / "formalizer.prompt.md").read_text(encoding="utf-8"))
        prover = (d / "prover-induction.prompt.md").read_text(encoding="utf-8")
        self.assertIn("# The sketch: the argument to formalise", prover)
        self.assertIn("Semagram.CycleTest.double (n + 1) = Semagram.CycleTest.double n + 2", prover)
        self.assertIn(
            "a small case fails in Lean", (d / "sketcher-induction-r1.prompt.md").read_text(encoding="utf-8")
        )
        report = (d / "report.md").read_text(encoding="utf-8")
        self.assertIn("## The sketch", report)
        self.assertIn("| `odd` | heart | refuted | sketcher-induction |", report)
        with mock.patch.object(cycle.swarm, "run_job", refuse):  # a resume logs nothing twice
            cycle.resume(d)
        self.assertEqual(len(sketch.events(d)), len(events))

    def test_an_unproved_cycle_keeps_its_sketch_for_review(self):
        opts = cycle.Options(strategies=["induction"], repairs=0, sketchers=1, early_checks=0)
        d = cycle.start("Adding 2, n times, gives 2n.", opts)
        runner = FakeRunner(self.answers(**{"prover-induction": WRONG_STATEMENT}))
        s = cycle.drive(d, runner)
        self.assertEqual((s["outcome"], s["sketch"]["rounds"]), ("unproved", 1))
        self.assertTrue((d / "sketch.tree").exists())
        steps = parses_as_walkthrough((d / "review.md").read_text(encoding="utf-8")).steps
        self.assertEqual(steps[0].title, "Keep the sketch of Adding 2, n times, gives 2n.")
        self.assertIn(f"problems/{d.name.lower()}-sketch.tree", steps[0].ask)

    def test_a_sketch_that_cannot_be_read_does_not_stop_the_cycle(self):
        d = cycle.start("Adding 2, n times, gives 2n.", cycle.Options(strategies=["induction"], repairs=0))
        runner = FakeRunner(self.answers(**{"sketcher": "No tree, only words.", "prover-induction": GOOD}))
        s = cycle.drive(d, runner)
        self.assertEqual(s["outcome"], "proved")
        self.assertNotIn("sketch", s)
        self.assertNotIn("sketch-critic", [job for job, _ in runner.calls])
        sketched = next(st for st in s["stages"] if st["stage"] == "sketch")
        self.assertIn("0 of 3 sketches read", sketched["gate"])


if __name__ == "__main__":
    unittest.main()
