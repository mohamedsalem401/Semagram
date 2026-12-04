"""The Lean check a prover runs while it works: the cycle's proof gate, served to one job over MCP.

`swarm.run_job` gives each prover job a config (`<job>.mcp.json`) under which Claude Code starts
`python -m semagram lean-tool --cycle <dir> --job <id>` as a child of its own. The server speaks
newline-delimited JSON-RPC on stdin and stdout (MCP's stdio transport) and offers one tool,
`check_lean(code)`. It reads the file the way the gate at the end of the stage will (`gate.proof_gate`),
against the statement the cycle pinned (`pinned.json`): comments removed, the scanner first, and only
then Lean, in the cycle's scratch folder. It answers whether the pinned theorem passed, with Lean's
errors by line of the file.

So the check gives a prover no power it lacked: no shell, no file it can write, and no text that
reaches Lean past the scanner. Each job gets `swarm.LEAN_TRIES` tries, logged to `<job>.tries.jsonl`
(time, ok, Lean's first error), and the server dies with its job: a timeout's `kill_tree` ends the
whole tree, and a job that answers closes the server's input.
"""

from __future__ import annotations

import json
import re
import sys
import time
import traceback
from collections.abc import Callable
from pathlib import Path
from typing import BinaryIO

from . import cycle, gate, lean, swarm

PROTOCOL = "2025-06-18"  # the MCP version offered when the client names none
ERRORS_SHOWN = 8  # Lean's errors sent back, each cut to ERROR_CHARS: enough to act on, not a wall
ERROR_CHARS = 800
LOGGED_CHARS = 300
JOB_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*")

TOOL = {
    "name": "check_lean",
    "description": (
        "Run the loop's own gate on a Lean file, as it will judge your final answer: comments removed, "
        "the scanner, then Lean against the pinned statement. Returns whether the pinned theorem passed "
        f"and, if not, Lean's errors by line of your file. You have {swarm.LEAN_TRIES} tries."
    ),
    "inputSchema": {
        "type": "object",
        "properties": {
            "code": {
                "type": "string",
                "description": "The whole Lean file, from `import Semagram`, as you would answer it.",
            }
        },
        "required": ["code"],
    },
}


def check(d: Path, job_id: str, code: str) -> tuple[str, bool]:
    """One try of `check_lean`: the text to send back, and whether the tool itself failed."""
    used = len(swarm.tries(d, job_id))
    if used >= swarm.LEAN_TRIES:
        return (
            f"This job has used all {swarm.LEAN_TRIES} of its tries. Answer now with your best file, whole, "
            "in one ```lean block; the gate judges it at the end of the stage.",
            True,
        )
    pin = cycle.load_pin(d)
    # A folder of its own, so provers running at once never compile over each other's modules,
    # nor over the folder the stage's own gate reads after them.
    work = cycle.gate_dir(d) / "tries" / job_id
    try:
        g = _judge(code, pin, work)
    except lean.LeanNotFoundError as e:
        return f"Lean is not available here: {e}", True
    with (d / f"{job_id}.tries.jsonl").open("a", encoding="utf-8", newline="\n") as log:
        first = "" if g.ok else _first_line(g.detail)[:LOGGED_CHARS]
        entry = {"time": time.strftime("%Y-%m-%dT%H:%M:%S"), "ok": g.ok, "error": first}
        log.write(json.dumps(entry, ensure_ascii=False) + "\n")
    return _verdict(g, pin, used + 1), False


def _judge(code: str, pin: gate.Pin | None, work: Path) -> gate.Gate:
    """The proof gate on the code, or, where no statement is pinned yet, whether it compiles at all."""
    if pin is not None:
        return cycle.gate_answer(code, pin, work) if "```" in code else gate.proof_gate(code, pin, work)
    block = (swarm.check_answer(code if "```" in code else f"```lean\n{code}\n```")["lean"] or [{}])[0]
    if block.get("complete"):
        return gate.Gate(True, "it compiles, with no `sorry`")
    errors = block.get("errors") or ["the answer has no ```lean block"]
    return gate.Gate(False, errors[0], errors=list(errors))


def _verdict(g: gate.Gate, pin: gate.Pin | None, tried: int) -> str:
    left = f"Try {tried} of {swarm.LEAN_TRIES}."
    if g.ok and pin is None:
        return f"Passed: {g.detail}. No statement is pinned here, so nothing more was checked. {left}"
    if g.ok:
        return (
            f"Passed: {g.detail}. The gate accepts this file as it stands: answer with it, whole, in one "
            f"```lean block. {left}"
        )
    lines = [f"Refused: {_cut(g.detail)}", "", left]
    if len(g.errors) > 1 or (g.errors and _cut(g.errors[0]) != _cut(g.detail)):
        lines += ["", "Lean's errors, by line of your file:"]
        for e in g.errors[:ERRORS_SHOWN]:
            lines += ["", _cut(e)]  # an error may run over several lines: a goal state
        if len(g.errors) > ERRORS_SHOWN:
            lines += ["", f"... and {len(g.errors) - ERRORS_SHOWN} more."]
    return "\n".join(lines)


def _first_line(text: str) -> str:
    return text.strip().split("\n", 1)[0]


def _cut(text: str) -> str:
    text = text.strip()
    return text if len(text) <= ERROR_CHARS else text[:ERROR_CHARS] + " [cut]"


# ---------------------------------------------------------------- the protocol


def respond(message: object, run: Callable[[str], tuple[str, bool]]) -> dict | None:
    """The reply to one JSON-RPC message, or None for a notification (`notifications/initialized`)."""
    if not isinstance(message, dict):
        return _error(None, -32600, "a message is one JSON object")
    if "method" not in message or "id" not in message:
        return None  # a notification, or a reply to a request this server never sends
    mid, method = message["id"], message["method"]
    params = message.get("params") or {}
    if method == "initialize":
        result: dict = {
            "protocolVersion": params.get("protocolVersion") or PROTOCOL,
            "capabilities": {"tools": {}},
            "serverInfo": {"name": "semagram-lean", "version": "1"},
        }
    elif method == "ping":
        result = {}
    elif method == "tools/list":
        result = {"tools": [TOOL]}
    elif method == "tools/call":
        if params.get("name") != TOOL["name"]:
            return _error(mid, -32602, f"unknown tool: {params.get('name')}")
        code = (params.get("arguments") or {}).get("code")
        if not isinstance(code, str):
            return _error(mid, -32602, "check_lean needs `code`: the whole Lean file, as a string")
        text, failed = run(code)
        result = {"content": [{"type": "text", "text": text}], "isError": failed}
    else:
        return _error(mid, -32601, f"unknown method: {method}")
    return {"jsonrpc": "2.0", "id": mid, "result": result}


def _error(mid: object, code: int, message: str) -> dict:
    return {"jsonrpc": "2.0", "id": mid, "error": {"code": code, "message": message}}


def serve(d: Path, job_id: str, inp: BinaryIO | None = None, out: BinaryIO | None = None) -> int:
    """Answer one message per line until the input closes, which is when the job ends."""
    if not JOB_RE.fullmatch(job_id) or not d.is_dir():
        print(f"lean-tool: no cycle folder {d}, or a bad job id {job_id!r}", file=sys.stderr)
        return 2
    inp = inp or sys.stdin.buffer
    out = out or sys.stdout.buffer
    for raw in inp:
        if not raw.strip():
            continue
        try:
            message = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            reply: dict | None = _error(None, -32700, "not JSON")
        else:
            try:
                reply = respond(message, lambda code: check(d, job_id, code))
            except Exception as e:  # one bad try must not take the tool away for the rest of the job
                traceback.print_exc()  # Claude Code keeps a server's stderr in its log
                reply = _error(message.get("id") if isinstance(message, dict) else None, -32603, repr(e))
        if reply is not None:
            out.write((json.dumps(reply, ensure_ascii=False) + "\n").encode("utf-8"))
            out.flush()
    return 0
