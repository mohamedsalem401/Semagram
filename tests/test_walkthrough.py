import json
import os
import shutil
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from pathlib import Path

from semagram import paths, serve, walkthrough

REPO = Path(__file__).resolve().parent.parent

SMALL = """\
# S9 — A small one
Time: 3m

Two lines of intro.

## Steps

### 1. Read it · check
Open: docs/vision.md
Do: Read the note.
Expect: It says what you meant.
Time: 1m

### 2. Pick one · choose
Ask: Which **one**?
Why: A is cheaper.
Choice: a | Alpha | cheap
Choice: b | Beta | slow
Concepts: alpha; beta

### 3. Numbers · form
Field: size | Jobs per cycle | 12

### 4. Anything else · feedback
Ask: What else?
"""


class ScratchRoot(unittest.TestCase):
    """Every test here runs against a throwaway copy, never the maintainer's answers."""

    def setUp(self):
        self.root = Path(tempfile.mkdtemp(prefix="semagram-test-"))
        (self.root / "walkthroughs").mkdir()
        (self.root / "walkthroughs" / "S9.md").write_text(SMALL, encoding="utf-8")
        shutil.copytree(REPO / "docs", self.root / "docs")
        self._old = os.environ.get("SEMAGRAM_ROOT")
        os.environ["SEMAGRAM_ROOT"] = str(self.root)

    def tearDown(self):
        if self._old is None:
            os.environ.pop("SEMAGRAM_ROOT", None)
        else:
            os.environ["SEMAGRAM_ROOT"] = self._old
        shutil.rmtree(self.root, ignore_errors=True)


class ParseTests(unittest.TestCase):
    def test_parses_steps_fields_and_choices(self):
        w = walkthrough.parse(SMALL)
        self.assertEqual((w.id, w.title, w.time), ("S9", "A small one", "3m"))
        self.assertEqual(w.intro, "Two lines of intro.")
        self.assertEqual([s.type for s in w.steps], ["check", "choose", "form", "feedback"])
        self.assertEqual(w.steps[0].open, "docs/vision.md")
        self.assertEqual([c.recommended for c in w.steps[1].choices], [True, False])
        self.assertEqual(w.steps[1].concepts, ["alpha", "beta"])
        self.assertEqual(w.steps[2].fields[0].default, "12")

    def test_reports_every_problem(self):
        bad = SMALL.replace("### 2. Pick one · choose", "### 3. Pick one · chose").replace(
            "Expect: It says what you meant.\n", ""
        )
        bad += "Colour: blue\n"
        with self.assertRaises(walkthrough.ParseError) as cm:
            walkthrough.parse(bad, "S9.md")
        text = str(cm.exception)
        for part in (
            "step type `chose`",
            "should be step 2",
            "needs `Do:` and `Expect:`",
            "unknown field `Colour:`",
        ):
            self.assertIn(part, text)

    def test_the_repository_walkthroughs_parse(self):
        os.environ.pop("SEMAGRAM_ROOT", None)
        self.assertEqual([str(p) for p in walkthrough.check_all()], [])


class AnswerTests(ScratchRoot):
    def test_draft_keeps_only_what_a_step_can_hold(self):
        state = walkthrough.save_draft(
            "S9",
            {
                "steps": {
                    "1": {"status": "done", "note": "fine", "evil": "x"},
                    "2": {"status": "answered", "choice": "zzz"},
                    "7": {"status": "done"},
                    "3": {"status": "bogus"},
                }
            },
        )
        self.assertEqual(
            state["steps"], {"1": {"status": "done", "note": "fine"}, "2": {"status": "answered"}}
        )
        self.assertEqual(walkthrough.read_state("S9")["steps"]["1"]["note"], "fine")

    def test_finish_publishes_public_and_private_parts(self):
        res = walkthrough.finish(
            "S9",
            {
                "steps": {
                    "1": {
                        "status": "flagged",
                        "note": "step 3 is unclear",
                        "private": "my phone is in the drawer",
                    },
                    "2": {"status": "answered", "choice": "a"},
                    "3": {"status": "answered", "fields": {"size": "24"}},
                    "4": {"status": "skipped"},
                }
            },
        )
        self.assertEqual(res["written"], ["answers/S9.md", "answers/S9.json", "private/answers/S9.md"])
        public = (self.root / "answers" / "S9.md").read_text(encoding="utf-8")
        self.assertIn("**Something is off.**", public)
        self.assertIn("> step 3 is unclear", public)
        self.assertIn("**a**: Alpha *(the recommendation)*", public)
        self.assertIn("Jobs per cycle: **24**", public)
        self.assertIn("*Skipped.*", public)
        self.assertNotIn("drawer", public)
        self.assertNotIn("drawer", (self.root / "answers" / "S9.json").read_text(encoding="utf-8"))
        self.assertIn("drawer", (self.root / "private" / "answers" / "S9.md").read_text(encoding="utf-8"))

    def test_free_text_is_quoted_so_it_cannot_break_the_outline(self):
        walkthrough.finish("S9", {"steps": {"4": {"status": "answered", "text": "# Big idea\n- one\n\nend"}}})
        public = (self.root / "answers" / "S9.md").read_text(encoding="utf-8")
        self.assertIn("> # Big idea\n> - one\n>\n> end", public)
        self.assertNotIn("\n# Big idea", public)

    def test_finish_refuses_a_private_detail_in_public(self):
        at = "@"
        with self.assertRaises(walkthrough.PrivacyRefusedError):
            walkthrough.finish(
                "S9", {"steps": {"4": {"status": "answered", "text": f"mail me: me{at}gmail.com"}}}
            )
        self.assertFalse((self.root / "answers" / "S9.md").exists())


class ServerTests(ScratchRoot):
    def setUp(self):
        super().setUp()
        self.server = serve.make_server(0)
        self.port = self.server.server_address[1]
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def tearDown(self):
        self.server.shutdown()
        self.server.server_close()
        super().tearDown()

    def call(self, method, path, body=None, headers=None):
        req = urllib.request.Request(
            f"http://127.0.0.1:{self.port}{path}",
            method=method,
            data=None if body is None else json.dumps(body).encode(),
            headers={"Content-Type": "application/json", **(headers or {})},
        )
        try:
            with urllib.request.urlopen(req) as r:
                return r.status, json.loads(r.read())
        except urllib.error.HTTPError as e:
            with e:
                return e.code, json.loads(e.read())

    def test_read_routes(self):
        self.assertEqual(
            self.call("GET", "/api/health"), (200, {"app": "semagram", "root": str(self.root.resolve())})
        )
        code, data = self.call("GET", "/api/walkthroughs/S9")
        self.assertEqual(code, 200)
        self.assertEqual(len(data["walkthrough"]["steps"]), 4)
        self.assertEqual(self.call("GET", "/api/doc?path=private/patterns.txt")[0], 403)
        self.assertEqual(self.call("GET", "/api/doc?path=docs/vision.md")[0], 200)
        self.assertEqual(self.call("GET", "/api/walkthroughs/S1x")[0], 404)

    def test_writes_from_own_pages_only(self):
        ok = self.call(
            "PUT",
            "/api/walkthroughs/S9/state",
            {"steps": {"1": {"status": "done"}}},
            {"Origin": f"http://127.0.0.1:{self.port}"},
        )
        self.assertEqual(ok[0], 200)
        evil = self.call(
            "PUT", "/api/walkthroughs/S9/state", {"steps": {}}, {"Origin": "https://example.org"}
        )
        self.assertEqual(evil[0], 403)
        rebound = self.call("PUT", "/api/walkthroughs/S9/state", {"steps": {}}, {"Host": "evil.example:80"})
        self.assertEqual(rebound[0], 403)
        self.assertEqual(
            walkthrough.read_state("S9")["steps"], {"1": {"status": "done"}}
        )  # the refused writes changed nothing

    def test_finish_and_privacy_refusal(self):
        at = "@"
        code, data = self.call(
            "POST",
            "/api/walkthroughs/S9/finish",
            {"steps": {"4": {"status": "answered", "text": f"x{at}gmail.com"}}},
        )
        self.assertEqual(code, 409)
        self.assertEqual(data["hits"][0]["kind"], "email address")
        code, data = self.call("POST", "/api/walkthroughs/S9/finish", {"steps": {"1": {"status": "done"}}})
        self.assertEqual(code, 200)
        self.assertTrue((paths.answers() / "S9.md").exists())


if __name__ == "__main__":
    unittest.main()
