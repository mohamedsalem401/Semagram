import contextlib
import io
import json
import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from semagram import cycle, gate, leantool, skeleton, swarm
from tests.test_cycle import DEFS, HAVE_LEAN, NAME, PROOF, file, in_namespace, pin

JOB = "prover-induction"


def call(rid: int, code: object, name: str = "check_lean") -> dict:
    return {
        "jsonrpc": "2.0",
        "id": rid,
        "method": "tools/call",
        "params": {"name": name, "arguments": {"code": code}},
    }


def call_skeleton(rid: int, holes: str, code: str = "import Semagram") -> dict:
    return {
        "jsonrpc": "2.0",
        "id": rid,
        "method": "tools/call",
        "params": {"name": "check_skeleton", "arguments": {"holes": holes, "code": code}},
    }


class ServerTestCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name) / "C001"
        self.d.mkdir()

    def talk(self, *messages: object) -> list[dict]:
        """Send each message on a line of its own; the replies, in order."""
        lines = [m if isinstance(m, str) else json.dumps(m) for m in messages]
        out = io.BytesIO()
        code = leantool.serve(self.d, JOB, io.BytesIO(("\n".join(lines) + "\n").encode("utf-8")), out)
        self.assertEqual(code, 0)
        return [json.loads(line) for line in out.getvalue().decode("utf-8").splitlines()]

    def tries(self) -> list[dict]:
        return swarm.tries(self.d, JOB)


class ProtocolTests(ServerTestCase):
    def test_the_handshake_and_the_tool_list(self):
        replies = self.talk(
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-03-26"}},
            {"jsonrpc": "2.0", "method": "notifications/initialized"},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list"},
            {"jsonrpc": "2.0", "id": 3, "method": "ping"},
        )
        self.assertEqual([r["id"] for r in replies], [1, 2, 3])  # a notification gets no reply
        init = replies[0]["result"]
        self.assertEqual(init["protocolVersion"], "2025-03-26")
        self.assertIn("tools", init["capabilities"])
        check, plan = replies[1]["result"]["tools"]
        self.assertEqual((check["name"], check["inputSchema"]["required"]), ("check_lean", ["code"]))
        self.assertEqual(plan["name"], "check_skeleton")
        self.assertEqual(plan["inputSchema"]["required"], ["holes", "code"])
        self.assertEqual(replies[2]["result"], {})

    def test_what_it_cannot_answer_gets_an_error(self):
        replies = self.talk(
            "not json",
            {"jsonrpc": "2.0", "id": 1, "method": "resources/list"},
            call(2, "theorem x : True := trivial", name="run_shell"),
            call(3, 42),
            [1, 2],
            call(4, "import Semagram", name="check_skeleton"),  # no holes
        )
        codes = [r["error"]["code"] for r in replies]
        self.assertEqual(codes, [-32700, -32601, -32602, -32602, -32600, -32602])
        self.assertIn("`holes`", replies[-1]["error"]["message"])
        self.assertEqual(self.tries(), [])

    def test_a_bad_job_or_folder_serves_nothing(self):
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(leantool.serve(self.d, "../prover", io.BytesIO(b""), io.BytesIO()), 2)
            self.assertEqual(leantool.serve(self.d / "missing", JOB, io.BytesIO(b""), io.BytesIO()), 2)


class TryTests(ServerTestCase):
    def setUp(self):
        super().setUp()
        cycle.save_pin(self.d, pin())
        self.seen: list[tuple[str, Path]] = []

    def gate_says(self, *verdicts: gate.Gate):
        answers = iter(verdicts)

        def fake(code: str, p: gate.Pin, work: Path) -> gate.Gate:
            self.assertEqual(p, pin())  # the cycle's own pin, read back from the folder
            self.seen.append((code, work))
            return next(answers)

        return mock.patch.object(leantool.gate, "proof_gate", fake)

    def test_a_try_runs_the_gate_on_the_pin_and_is_logged(self):
        errors = [
            "line 9: unknown identifier 'twice'",
            "line 12: unsolved goals\nk : Nat\n⊢ double k = 2 * k",
        ]
        refused = gate.Gate(False, "line 9: unknown identifier 'twice'", errors=errors)
        passed = gate.Gate(True, f"`{NAME}` proves the pinned statement on the standard axioms", NAME)
        with self.gate_says(refused, passed):
            first, second = self.talk(call(1, "import Semagram\n-- a draft"), call(2, "import Semagram"))
        text = first["result"]["content"][0]["text"]
        self.assertFalse(first["result"]["isError"])
        for part in ("Refused: line 9", "line 12: unsolved goals", "⊢ double k = 2 * k", "Try 1 of 30"):
            self.assertIn(part, text)
        self.assertIn("Passed", second["result"]["content"][0]["text"])
        self.assertEqual(self.seen[0][0], "import Semagram\n-- a draft")
        work = self.seen[0][1]
        self.assertTrue(work.is_absolute())
        self.assertEqual(work, cycle.gate_dir(self.d) / "tries" / JOB)  # never the stage gate's own folder
        logged = self.tries()
        self.assertEqual([(t["ok"], t["error"]) for t in logged], [(False, errors[0]), (True, "")])
        self.assertTrue(all(t["time"] for t in logged))
        self.assertEqual([(t["tool"], t["n"]) for t in logged], [("check_lean", 1), ("check_lean", 2)])
        self.assertTrue(all(isinstance(t["seconds"], float) for t in logged))  # Lean's share of the job
        self.assertEqual([t["compiled"] for t in logged], [False, True])
        # Every file a prover checks is kept, so a job that stops early leaves its work behind.
        self.assertEqual(logged[0]["draft"], f"drafts/{JOB}/01.lean")
        kept = (self.d / logged[0]["draft"]).read_text(encoding="utf-8")
        self.assertEqual(kept, "import Semagram\n-- a draft")

    def test_a_clean_file_logs_its_theorems_for_the_pool(self):
        lemma = gate.Gate(False, f"the file has no theorem `{NAME}`", compiled=True)
        with self.gate_says(lemma):
            self.talk(call(1, file(DEFS, in_namespace(PROOF.replace("double_eq", "double_eq_twice")))))
        (entry,) = self.tries()
        self.assertTrue(entry["compiled"])
        self.assertIn(f"{NAME}_twice", entry["theorems"])

    def test_a_skeleton_try_is_logged_with_its_holes(self):
        joined = skeleton.Result(
            holes=[skeleton.Hole("succ", "True", True, False, "ok")],
            gate=gate.Gate(True, "joins", f"{NAME}_skeleton", compiled=True),
        )
        refuted = skeleton.Result(holes=[skeleton.Hole("odd", "False", False, True, "check `c` gives false")])
        with mock.patch.object(leantool.skeleton, "check", side_effect=[refuted, joined]):
            first, second = self.talk(
                call_skeleton(1, "step odd\n  statement: False\n  check c : false"),
                call_skeleton(2, "step succ\n  statement: True\n  check c : true"),
            )
        self.assertIn("refuted on a small case", first["result"]["content"][0]["text"])
        self.assertIn("Joined", second["result"]["content"][0]["text"])
        self.assertIn("Try 2 of 30", second["result"]["content"][0]["text"])
        a, b = self.tries()
        self.assertEqual((a["tool"], a["ok"], a["refuted"], a["joined"]), ("skeleton", False, ["odd"], False))
        self.assertEqual((b["ok"], b["holes"], b["joined"], b["compiled"]), (True, 1, True, True))
        self.assertIn("hole `odd`", a["error"])
        self.assertIn("step odd", (self.d / "drafts" / JOB / "01.holes").read_text(encoding="utf-8"))

    def test_a_skeleton_needs_a_pinned_statement(self):
        (self.d / cycle.PINNED).unlink()
        (reply,) = self.talk(call_skeleton(1, "step a\n  statement: True\n  check c : true"))
        self.assertTrue(reply["result"]["isError"])
        self.assertIn("No statement is pinned", reply["result"]["content"][0]["text"])
        self.assertEqual(self.tries(), [])

    def test_a_fenced_answer_is_read_like_the_gate_reads_one(self):
        with self.gate_says(gate.Gate(True, "ok", NAME)):
            self.talk(call(1, "Here it is:\n```lean\nimport Semagram\n```\nDone."))
        self.assertEqual(self.seen[0][0], "import Semagram\n")

    def test_tries_are_capped(self):
        refused = gate.Gate(False, "the file has no theorem")
        with mock.patch.object(swarm, "LEAN_TRIES", 2), self.gate_says(refused, refused):
            replies = self.talk(*[call(n, "import Semagram") for n in (1, 2, 3)])
        self.assertEqual([r["result"]["isError"] for r in replies], [False, False, True])
        self.assertIn("all 2 of its tries", replies[2]["result"]["content"][0]["text"])
        self.assertEqual(len(self.seen), 2)  # the third try never reached the gate
        self.assertEqual(len(self.tries()), 2)

    def test_a_try_that_breaks_is_reported_and_the_tool_stays(self):
        def broken(*_):
            raise RuntimeError("the scratch folder is gone")

        with (
            mock.patch.object(leantool.gate, "proof_gate", broken),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            replies = self.talk(
                call(1, "import Semagram"), {"jsonrpc": "2.0", "id": 2, "method": "tools/list"}
            )
        self.assertEqual(replies[0]["error"]["code"], -32603)
        self.assertIn("scratch folder", replies[0]["error"]["message"])
        self.assertEqual(replies[1]["id"], 2)
        self.assertEqual(self.tries(), [])


@unittest.skipUnless(HAVE_LEAN, "needs Lean (lake) on PATH")
class LeanTryTests(ServerTestCase):
    def test_the_real_gate_on_a_tiny_pin(self):
        cycle.save_pin(self.d, pin())
        broken = file(DEFS, in_namespace(PROOF.replace("omega", "rfl")))
        good = file(DEFS, in_namespace(PROOF))
        refused, passed = self.talk(call(1, broken), call(2, good))
        text = refused["result"]["content"][0]["text"]
        self.assertTrue(text.startswith("Refused: line "), text)
        self.assertIn("Passed", passed["result"]["content"][0]["text"])
        self.assertEqual([t["ok"] for t in self.tries()], [False, True])

    def test_without_a_pin_it_says_whether_the_file_compiles(self):
        replies = self.talk(
            call(1, "import Semagram\n\ntheorem t : 1 + 1 = 2 := rfl"), call(2, "theorem t : 1 = 2 := rfl")
        )
        self.assertIn("No statement is pinned here", replies[0]["result"]["content"][0]["text"])
        self.assertTrue(replies[1]["result"]["content"][0]["text"].startswith("Refused"))


def gone(pid: int, wait_s: float = 10.0) -> bool:
    """Whether the process `pid` has ended, waiting up to `wait_s` seconds for it."""
    if os.name == "nt":
        import ctypes

        kernel32 = ctypes.windll.kernel32
        handle = kernel32.OpenProcess(0x00100000, False, pid)  # SYNCHRONIZE
        if not handle:
            return True
        try:
            return kernel32.WaitForSingleObject(handle, int(wait_s * 1000)) == 0
        finally:
            kernel32.CloseHandle(handle)
    deadline = time.monotonic() + wait_s
    while time.monotonic() < deadline:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return True
        time.sleep(0.1)
    return False


class TreeTests(ServerTestCase):
    def test_killing_a_job_ends_its_lean_tool(self):
        # A stand-in for `claude` starts the server as Claude Code does, on its own standard input.
        # This test keeps that input open, so only the tree kill can end the server.
        start = (
            "import subprocess, sys; "
            "p = subprocess.Popen([sys.executable, '-m', 'semagram', 'lean-tool', '--cycle', sys.argv[1], "
            f"'--job', '{JOB}'], stdout=subprocess.DEVNULL); print(p.pid, flush=True); p.wait()"
        )
        read, write = os.pipe()
        self.addCleanup(os.close, write)
        job = subprocess.Popen(
            [sys.executable, "-c", start, str(self.d)],
            stdin=read,
            stdout=subprocess.PIPE,
            text=True,
            cwd=swarm.REPO,
            **swarm.NEW_GROUP,
        )
        os.close(read)  # the job holds its own copy
        server = int(job.stdout.readline())
        self.addCleanup(self._end, server)
        self.assertFalse(gone(server, 1.5))  # it is up, and waiting on its input
        swarm.kill_tree(job)
        self.assertTrue(gone(server))

    @staticmethod
    def _end(pid: int) -> None:
        with contextlib.suppress(OSError):
            os.kill(pid, signal.SIGTERM)


if __name__ == "__main__":
    unittest.main()
