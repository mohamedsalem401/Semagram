import json
import threading
import urllib.error
import urllib.request

from semagram import notes, paths, privacy, serve
from tests.test_walkthrough import ScratchRoot


class NoteTests(ScratchRoot):
    def test_slug_takes_the_first_real_line(self):
        self.assertEqual(
            notes.slug("# Semagram\nwe should also create a page about it"), "we-should-also-create-a-page"
        )
        self.assertEqual(notes.slug("   \n## heading only\n"), "note")
        self.assertEqual(notes.slug("Trees, from BOTH ends!"), "trees-from-both-ends")

    def test_park_publishes_and_clears_the_draft(self):
        notes.save_draft("half a thought")
        self.assertEqual(notes.read_draft(), "half a thought")
        res = notes.park("# Trees\nBranch from both ends.\n")
        self.assertRegex(res["file"], r"^notes/\d{4}-\d{2}-\d{2}-branch-from-both-ends\.md$")
        self.assertEqual(
            (self.root / res["file"]).read_text(encoding="utf-8"), "# Trees\nBranch from both ends.\n"
        )
        self.assertEqual(notes.read_draft(), "")
        again = notes.park("Branch from both ends.")
        self.assertTrue(again["file"].endswith("-2.md"))
        self.assertEqual(len(notes.list_notes()), 2)

    def test_park_refuses_empty_and_private_text(self):
        with self.assertRaises(ValueError):
            notes.park("  \n ")
        at = "@"
        with self.assertRaises(privacy.PrivacyRefusedError) as cm:
            notes.park(f"write to someone{at}gmail.com")
        self.assertEqual(cm.exception.hits[0].kind, "email address")
        self.assertFalse(paths.notes().exists() and any(paths.notes().iterdir()))

    def test_describe_reads_title_excerpt_and_outcome(self):
        text = (
            "# Tools by field\nTag each tool with fields.\n\n"
            "## What came of it\nThe atlas, in atlas/README.md.\n"
        )
        d = notes.describe("2026-12-04-tools.md", text)
        self.assertEqual(d["date"], "2026-12-04")
        self.assertEqual(d["title"], "Tools by field")
        self.assertEqual(d["excerpt"], "Tag each tool with fields.")
        self.assertEqual(d["outcome"], "The atlas, in atlas/README.md.")
        bare = notes.describe("x.md", "first line\nsecond line")
        self.assertEqual((bare["title"], bare["excerpt"], bare["outcome"]), ("first line", "second line", ""))

    def test_title_ignores_the_outcome_and_hash_words(self):
        d = notes.describe("x.md", "first line\n\n## What came of it\nDone")
        self.assertEqual((d["title"], d["outcome"]), ("first line", "Done"))
        d = notes.describe("x.md", "#2 matters more\nbecause it is cheaper")
        self.assertEqual((d["title"], d["excerpt"]), ("#2 matters more", "because it is cheaper"))
        self.assertEqual(notes.describe("x.md", "\ufeff# Title\nbody")["title"], "Title")

    def test_parks_at_once_never_overwrite(self):
        results = []

        def park():
            results.append(notes.park("Same first line."))

        threads = [threading.Thread(target=park) for _ in range(8)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        files = {r["file"] for r in results}
        self.assertEqual(len(files), 8)
        self.assertEqual(len(list(paths.notes().glob("*.md"))), 8)

    def test_unreadable_bytes_do_not_break_the_list(self):
        paths.notes().mkdir()
        (paths.notes() / "2026-12-01-ansi.md").write_bytes(b"caf\xe9 au lait\n")
        self.assertEqual(len(notes.list_notes()), 1)

    def test_an_over_long_draft_is_refused_not_cut(self):
        with self.assertRaises(ValueError):
            notes.save_draft("x" * (notes.MAX_CHARS + 1))

    def test_atomic_writes_leave_no_temporary_files(self):
        notes.save_draft("one")
        notes.save_draft("two")
        self.assertEqual(notes.read_draft(), "two")
        self.assertEqual(list(paths.state().glob("*.tmp")), [])

    def test_list_skips_the_readme_and_is_newest_first(self):
        paths.notes().mkdir()
        (paths.notes() / "README.md").write_text("# Notes\n", encoding="utf-8")
        (paths.notes() / "2026-12-01-a.md").write_text("a\n", encoding="utf-8")
        (paths.notes() / "2026-12-03-b.md").write_text("b\n", encoding="utf-8")
        self.assertEqual(
            [n["file"] for n in notes.list_notes()], ["notes/2026-12-03-b.md", "notes/2026-12-01-a.md"]
        )


class NoteRouteTests(ScratchRoot):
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

    def test_draft_park_and_refusals(self):
        self.assertEqual(self.call("PUT", "/api/notes/draft", {"text": "draft"})[0], 200)
        self.assertEqual(self.call("GET", "/api/notes")[1]["draft"], "draft")
        code, data = self.call("POST", "/api/notes", {"text": "A note for the loop."})
        self.assertEqual(code, 200)
        self.assertEqual(data["notes"][0]["file"], data["file"])
        self.assertEqual(self.call("GET", "/api/notes")[1]["draft"], "")
        at = "@"
        code, data = self.call("POST", "/api/notes", {"text": f"x{at}gmail.com"})
        self.assertEqual(code, 409)
        self.assertEqual(data["hits"][0]["kind"], "email address")
        self.assertEqual(self.call("POST", "/api/notes", {"text": ""})[0], 400)
        evil = self.call("POST", "/api/notes", {"text": "hi"}, {"Origin": "https://example.org"})
        self.assertEqual(evil[0], 403)
        self.assertEqual(len(self.call("GET", "/api/notes")[1]["notes"]), 1)

    def test_reads_refuse_a_foreign_host(self):
        self.assertEqual(self.call("GET", "/api/notes", headers={"Host": "rebound.example:47940"})[0], 403)
        self.assertEqual(self.call("GET", "/api/notes")[0], 200)
