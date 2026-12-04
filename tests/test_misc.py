import unittest

from semagram import privacy, swarm, workspace


class PrivacyTests(unittest.TestCase):
    def test_catches_the_usual_leaks(self):
        # Built from pieces, so this file does not trip the very scan it tests.
        at, plus, key = "@", "+", "sk-" + "ant-abcdefghijklmnop"
        text = (
            f"write to someone{at}gmail.com\ncall {plus}20 100 123 4567\nC:\\Users\\alice\\notes\n"
            f"key {key}\nfine: 1+someone{at}users.noreply.github.com\n"
        )
        kinds = [h.kind for h in privacy.scan_text(text, "x.md")]
        self.assertEqual(kinds, ["email address", "phone number", "home folder path", "API key or token"])

    def test_personal_patterns(self):
        import re

        hits = privacy.scan_text("I live in Springfield", "x.md", [re.compile("springfield", re.I)])
        self.assertEqual(len(hits), 1)
        self.assertNotIn("Springfield", str(hits[0]))  # the hit itself is redacted

    def test_maths_is_not_a_phone_number(self):
        self.assertEqual(privacy.scan_text("1 + 3 + 5 + 7 + 9 = 25, 2^10 = 1024", "x.md"), [])


class SwarmTests(unittest.TestCase):
    def test_job_spec(self):
        jobs = swarm.parse_job_spec(
            "imaginer:geometry, imaginer:physics, matcher, prover:induction, prover:induction"
        )
        self.assertEqual(
            [j.id for j in jobs],
            ["imaginer-geometry", "imaginer-physics", "matcher", "prover-induction", "prover-induction-2"],
        )
        with self.assertRaises(ValueError):
            swarm.parse_job_spec("wizard")

    def test_models_per_job(self):
        jobs = swarm.parse_job_spec("scout, prover:induction@sonnet, critic@haiku, explainer")
        self.assertEqual([j.id for j in jobs], ["scout", "prover-induction", "critic", "explainer"])
        self.assertEqual(jobs[1].angle, "induction")
        # The funnel puts each role on its tier; a job's own @model wins over everything.
        self.assertEqual([swarm.model_for(j, "funnel") for j in jobs], ["haiku", "sonnet", "haiku", "sonnet"])
        # One model for the whole plan replaces the funnel, but not a job's own choice.
        self.assertEqual([swarm.model_for(j, "opus") for j in jobs], ["opus", "sonnet", "haiku", "opus"])
        self.assertEqual(swarm.model_for(swarm.Job("prover", "prover", ""), "funnel"), "opus")

    def test_compose_includes_rules_role_target_and_library(self):
        text = swarm.compose(swarm.Job("imaginer-physics", "imaginer", "physics"), "cubes-from-triangles")
        for part in (
            "Lean is the only judge",
            "Role: imaginer",
            "lens: **physics**",
            "semagram cubes-from-triangles",
            "| odd-squares |",
        ):
            self.assertIn(part, text)

    def test_extract_blocks(self):
        text = "x\n```lean\ntheorem a : True := trivial\n```\ny\n```sgm\nsemagram q\n```\n```python\nno\n```"
        self.assertEqual([k for k, _ in swarm.extract_blocks(text)], ["lean", "sgm"])

    def test_report_totals_what_the_cycle_spent(self):
        answer = {"total_cost_usd": 0.25, "num_turns": 3, "usage": {"input_tokens": 5, "output_tokens": 7}}
        job = {"job": "a", "status": "ok", "seconds": 1, "checks": {"lean": [], "sgm": []}}
        text = swarm.report({"target": "t"}, [{**job, "spend": swarm.spend(answer)}] * 2)
        self.assertIn("Spend: 0.50 USD at API prices; 10 input and 14 output tokens.", text)
        self.assertEqual(
            swarm.spend({}), {"cost_usd": 0.0, "turns": 0, "input_tokens": 0, "output_tokens": 0}
        )


class WorkspaceTests(unittest.TestCase):
    def test_profile_is_valid_and_opens_the_viewer_first(self):
        urls = workspace.urls()
        self.assertEqual(urls[0], "http://127.0.0.1:47940/")
        self.assertEqual(len(urls), 4)

    def test_validate_rejects_bad_sizes(self):
        with self.assertRaises(ValueError):
            workspace.validate(
                {
                    "kind": "split",
                    "dir": "row",
                    "sizes": [0.5, 0.6],
                    "children": [
                        {"kind": "leaf", "id": "a", "url": "https://a"},
                        {"kind": "leaf", "id": "b", "url": "https://b"},
                    ],
                }
            )


if __name__ == "__main__":
    unittest.main()
