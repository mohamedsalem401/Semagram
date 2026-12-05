"""The Lean check a prover runs while it works: the cycle's proof gate, served to one job over MCP.

`swarm.run_job` gives each prover job a config (`<job>.mcp.json`) under which Claude Code starts
`python -m semagram lean-tool --cycle <dir> --job <id>` as a child of its own. The server speaks
newline-delimited JSON-RPC on stdin and stdout (MCP's stdio transport) and offers two tools:

- `check_lean(code)` reads the file the way the gate at the end of the stage will (`gate.proof_gate`),
  against the statement the cycle pinned (`pinned.json`): comments removed, the scanner first, and
  only then Lean, in the cycle's scratch folder. It answers whether the pinned theorem passed, with
  Lean's errors by line of the file.
- `check_skeleton(holes, code)` asks whether the argument's steps are enough before they are proved:
  each hole on its small cases, then a theorem that the holes imply the pinned statement, judged by
  the same gate (`skeleton.py`).

So the tools give a prover no power it lacked: no shell, no file it can write, and no text that
reaches Lean past the scanner. Each job gets `swarm.LEAN_TRIES` tries between the two. Every try is
logged to `<job>.tries.jsonl` (time, which tool, ok, Lean's first error, Lean's seconds, whether the
file compiled cleanly and its theorems), and the file is kept in `drafts/<job>/` (`drafts.py`), so a
job that stops early leaves its work behind. The server dies with its job: a timeout's `kill_tree`
ends the whole tree, and a job that answers closes the server's input.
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

from . import cycle, drafts, gate, lean, skeleton, swarm

PROTOCOL = "2025-06-18"  # the MCP version offered when the client names none
ERRORS_SHOWN = 8  # Lean's errors sent back, each cut to ERROR_CHARS: enough to act on, not a wall
ERROR_CHARS = 800
LOGGED_CHARS = 300
JOB_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*")

CHECK_TOOL = {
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

SKELETON_TOOL = {
    "name": "check_skeleton",
    "description": (
        "Ask Lean whether your argument's steps are enough, before you prove them. State each step as a "
        "hole: one Lean proposition over the pinned definitions, with small-case checks. Write a file "
        "whose theorem `<pinned name>_skeleton` proves `(hole 1) → (hole 2) → … → (pinned statement)` "
        "from them, with no sorry. Lean checks each hole on its small cases, then the skeleton as a "
        "proof. Each call is one of your tries."
    ),
    "inputSchema": {
        "type": "object",
        "properties": {
            "holes": {
                "type": "string",
                "description": (
                    "One entry per hole, as the steps format: `step <id>`, then `statement: <one-line Lean "
                    "proposition>` and one or more `check <id> : <Bool expression>` lines."
                ),
            },
            "code": {
                "type": "string",
                "description": "The whole Lean file with the skeleton theorem, from `import Semagram`.",
            },
        },
        "required": ["holes", "code"],
    },
}
TOOLS = {t["name"]: t for t in (CHECK_TOOL, SKELETON_TOOL)}


Judge = Callable[[Path, int], tuple[str, dict]]


def _try(d: Path, job_id: str, tool: str, code: str, judge: Judge) -> tuple[str, bool]:
    """One try of either tool: the text to send back, and whether the tool itself failed.

    The file is kept before Lean sees it, so a try that never returns (the job's timeout) leaves it.
    `judge` gets the scratch folder and the try's number, and gives the answer and what to log.
    """
    used = len(swarm.tries(d, job_id))
    if used >= swarm.LEAN_TRIES:
        return (
            f"This job has used all {swarm.LEAN_TRIES} of its tries. Answer now with your best file, whole, "
            "in one ```lean block; the gate judges it at the end of the stage.",
            True,
        )
    n = used + 1
    draft = drafts.save(d, job_id, n, code)
    # A folder of its own, so provers running at once never compile over each other's modules,
    # nor over the folder the stage's own gate reads after them.
    work = cycle.gate_dir(d) / "tries" / job_id
    started = time.monotonic()
    try:
        text, logged = judge(work, n)
    except lean.LeanNotFoundError as e:
        return f"Lean is not available here: {e}", True
    entry = {
        "time": time.strftime("%Y-%m-%dT%H:%M:%S"),
        "tool": tool,
        "n": n,
        **logged,
        "seconds": round(time.monotonic() - started, 1),  # Lean's share of a job's time (P5)
        "draft": draft,
    }
    with (d / f"{job_id}.tries.jsonl").open("a", encoding="utf-8", newline="\n") as log:
        log.write(json.dumps(entry, ensure_ascii=False) + "\n")
    return text, False


def _left(n: int) -> str:
    return f"Try {n} of {swarm.LEAN_TRIES}."


def _logged(g: gate.Gate, code: str) -> dict:
    compiled = g.compiled or g.ok
    return {
        "ok": g.ok,
        "error": "" if g.ok else _first_line(g.detail)[:LOGGED_CHARS],
        "compiled": compiled,
        "theorems": cycle.top_theorems(g.code or code) if compiled else [],
    }


def check(d: Path, job_id: str, code: str) -> tuple[str, bool]:
    """One try of `check_lean`."""
    pin = cycle.load_pin(d)

    def judge(work: Path, n: int) -> tuple[str, dict]:
        g = _judge(code, pin, work)
        return _verdict(g, pin, _left(n)), _logged(g, code)

    return _try(d, job_id, "check_lean", code, judge)


def check_skeleton(d: Path, job_id: str, holes: str, code: str) -> tuple[str, bool]:
    """One try of `check_skeleton`; the holes are kept beside the file."""
    pin = cycle.load_pin(d)
    if pin is None:
        return "No statement is pinned here, so there is nothing for a skeleton to reach.", True

    def judge(work: Path, n: int) -> tuple[str, dict]:
        drafts.save(d, job_id, n, holes, suffix=".holes")
        r = skeleton.check(code, holes, pin, work)
        first = next(
            iter([*r.problems, *[f"hole `{h.id}`: {h.detail}" for h in r.holes if not h.ok]]),
            "" if r.gate is None or r.gate.ok else r.gate.detail,
        )
        logged = _logged(r.gate, code) if r.gate is not None else {"compiled": False, "theorems": []}
        logged |= {
            "ok": r.ok,
            "error": _first_line(first)[:LOGGED_CHARS] if first else "",
            "holes": len(r.holes) or len(skeleton.read_holes(holes)),
            "refuted": r.refuted,
            "joined": r.joined,
        }
        return skeleton.answer(r, pin, holes, _left(n)), logged

    return _try(d, job_id, "skeleton", code, judge)


def _judge(code: str, pin: gate.Pin | None, work: Path) -> gate.Gate:
    """The proof gate on the code, or, where no statement is pinned yet, whether it compiles at all."""
    if pin is not None:
        return cycle.judge_file(code, pin, work)
    block = (swarm.check_answer(code if "```" in code else f"```lean\n{code}\n```")["lean"] or [{}])[0]
    if block.get("complete"):
        return gate.Gate(True, "it compiles, with no `sorry`")
    errors = block.get("errors") or ["the answer has no ```lean block"]
    return gate.Gate(False, errors[0], errors=list(errors))


def _verdict(g: gate.Gate, pin: gate.Pin | None, left: str) -> str:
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


def respond(message: object, run: Callable[[str, dict], tuple[str, bool]]) -> dict | None:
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
        result = {"tools": list(TOOLS.values())}
    elif method == "tools/call":
        tool = TOOLS.get(params.get("name"))
        if tool is None:
            return _error(mid, -32602, f"unknown tool: {params.get('name')}")
        args = params.get("arguments") or {}
        if missing := [k for k in tool["inputSchema"]["required"] if not isinstance(args.get(k), str)]:
            needs = ", ".join(f"`{k}`" for k in missing)
            return _error(mid, -32602, f"{tool['name']} needs {needs}, each a string")
        text, failed = run(tool["name"], args)
        result = {"content": [{"type": "text", "text": text}], "isError": failed}
    else:
        return _error(mid, -32601, f"unknown method: {method}")
    return {"jsonrpc": "2.0", "id": mid, "result": result}


def _call(d: Path, job_id: str, name: str, args: dict) -> tuple[str, bool]:
    if name == SKELETON_TOOL["name"]:
        return check_skeleton(d, job_id, args["holes"], args["code"])
    return check(d, job_id, args["code"])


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
                reply = respond(message, lambda name, args: _call(d, job_id, name, args))
            except Exception as e:  # one bad try must not take the tool away for the rest of the job
                traceback.print_exc()  # Claude Code keeps a server's stderr in its log
                reply = _error(message.get("id") if isinstance(message, dict) else None, -32603, repr(e))
        if reply is not None:
            out.write((json.dumps(reply, ensure_ascii=False) + "\n").encode("utf-8"))
            out.flush()
    return 0
