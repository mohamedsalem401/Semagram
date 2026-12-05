"""The swarm: many small agents on one target, each with one role and one angle, all judged by Lean.

A cycle has a folder, `.semagram/cycles/C<n>/` (git-ignored while it runs; what is worth keeping
is copied into `semagrams/`, `lean/` and `cycles/` by a reviewed step):

    plan.json            the target, the jobs, the settings
    <job>.prompt.md      exactly what the agent was given
    <job>.out.md         what it answered
    <job>.check.json     what the loop's deterministic checks made of the answer
    <job>.mcp.json       a prover's Lean check, as Claude Code starts it (`leantool.py`)
    <job>.tries.jsonl    each time a prover ran that check: when, whether it passed, Lean's first error
    report.md            one page for a person: what was tried, what Lean accepted

Agents are Claude Code runs (`claude -p`) that may read the repository and must answer in text.
None can write a file or run a shell. Each role gets its tools from `ROLE_TOOLS`: a prover may also
run the loop's own gate on a file, and the novelty scout may search the web. The loop extracts
```lean and ```sgm blocks from each answer and checks them itself, so an agent cannot mark its own
homework.
"""

from __future__ import annotations

import concurrent.futures as cf
import contextlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
from dataclasses import dataclass
from pathlib import Path

from . import gate, lean, sgm

REPO = Path(__file__).resolve().parent.parent
ROLES_DIR = REPO / "loop" / "roles"
CYCLES_DIR = REPO / ".semagram" / "cycles"
RECORDS_DIR = REPO / "cycles"  # the published cycle records, C<n>.md
SEMAGRAMS_DIR = REPO / "semagrams"

ROLES = (
    "novelty",
    "scout",
    "imaginer",
    "matcher",
    "interpolator",
    "sketcher",
    "sketch-critic",
    "formalizer",
    "steps",
    "prover",
    "critic",
    "explainer",
    "librarian",
)

DEFAULT_MODEL = (
    "funnel"  # each role on its tier below; or one Claude Code alias (opus, sonnet, haiku) for all
)
# The funnel (S2): cheap models filter and draft, the large one proves and judges. Lean checks every
# stage, so a weaker model costs attempts, not correctness.
ROLE_MODELS = {
    "novelty": "sonnet",
    "scout": "haiku",
    "librarian": "haiku",
    "imaginer": "sonnet",
    "interpolator": "sonnet",
    "matcher": "sonnet",
    "formalizer": "sonnet",
    "explainer": "sonnet",
    "steps": "sonnet",
    "prover": "opus",
    "critic": "opus",
    # The sketch is the argument itself (S8), so it gets the model that proves and judges.
    "sketcher": "opus",
    "sketch-critic": "opus",
}
READ_ONLY_TOOLS = ("Read", "Grep", "Glob")
WEB_TOOLS = ("WebSearch", "WebFetch")
LEAN_SERVER = "semagram"  # the MCP server that serves the Lean check, `python -m semagram lean-tool`
LEAN_CHECK = f"mcp__{LEAN_SERVER}__check_lean"
LEAN_SKELETON = f"mcp__{LEAN_SERVER}__check_skeleton"  # the same server's second tool (`skeleton.py`)
LEAN_TRIES = 30  # how many times one job may run the Lean tools, both counted
# What a role may use beyond reading the repository. No role may write a file or run a shell (S5).
ROLE_TOOLS = {
    "prover": (*READ_ONLY_TOOLS, LEAN_CHECK, LEAN_SKELETON),
    "novelty": (*READ_ONLY_TOOLS, *WEB_TOOLS),
}


def tools_for(role: str) -> tuple[str, ...]:
    return ROLE_TOOLS.get(role, READ_ONLY_TOOLS)


@dataclass
class Job:
    id: str
    role: str
    angle: str  # a lens for the imaginer, a strategy for the prover; "" for the rest
    model: str = ""  # this job's model, from `role:angle@model`; "" means the plan's choice


def parse_job_spec(spec: str) -> list[Job]:
    """`imaginer:geometry,matcher@haiku,prover:induction` -> jobs with unique ids and optional models."""
    jobs: list[Job] = []
    counts: dict[str, int] = {}
    for part in [p.strip() for p in spec.split(",") if p.strip()]:
        part, _, job_model = part.partition("@")
        role, _, angle = part.partition(":")
        if role not in ROLES:
            raise ValueError(f"unknown role `{role}`; roles are: {', '.join(ROLES)}")
        counts[role] = counts.get(role, 0) + 1
        jid = f"{role}-{angle}" if angle else role
        if any(j.id == jid for j in jobs):
            jid = f"{jid}-{counts[role]}"
        jobs.append(Job(jid, role, angle, job_model.strip()))
    return jobs


def model_for(job: Job, plan_model: str) -> str:
    """A job's own `@model` wins; then one model for the whole plan; under the funnel, its role's tier."""
    if job.model:
        return job.model
    return ROLE_MODELS.get(job.role, "opus") if plan_model == "funnel" else plan_model


def library_digest(target_id: str | None = None) -> str:
    """What every agent is told about the library: each semagram's header, shape and overlap."""
    sgs, _ = sgm.load_dir(SEMAGRAMS_DIR)
    target = next((s for s in sgs if s.id == target_id), None)
    lines = [
        "| id | level | status | claim | Lean statement | lean | overlap with target |",
        "|---|---|---|---|---|---|---|",
    ]
    for s in sgs:
        overlap = f"{sgm.shape_overlap(target, s):.2f}" if target and s.id != target.id else ""
        lines.append(
            f"| {s.id} | {s.headers.get('level', '')} | {s.status} | {s.headers.get('claim', '')} "
            f"| {f'`{s.statement}`' if s.statement else ''} | {', '.join(s.lean)} | {overlap} |"
        )
    lines.append("")
    lines.append("Shapes (edges with names erased: source kind, relation, target kind):")
    for s in sgs:
        lines.append(f"- {s.id}: " + "; ".join(f"{a} -{r}-> {b}" for a, r, b in sgm.shape(s)))
    return "\n".join(lines)


def target_text(target: str) -> tuple[str | None, str]:
    """A target is a semagram id (its file is given in full) or free text."""
    path = SEMAGRAMS_DIR / f"{target}.sgm"
    if sgm.ID_RE.match(target) and path.exists():
        return (
            target,
            f"The target is the semagram `{target}`:\n\n```sgm\n{path.read_text(encoding='utf-8')}```",
        )
    return None, f"The target, in the user's words:\n\n> {target}"


def compose(job: Job, target: str, note: str = "") -> str:
    target_id, ttext = target_text(target)
    common = (ROLES_DIR / "_common.md").read_text(encoding="utf-8")
    role = (ROLES_DIR / f"{job.role}.md").read_text(encoding="utf-8")
    angle = ""
    if job.angle:
        word = {"imaginer": "lens", "prover": "strategy", "sketcher": "strategy"}.get(job.role, "angle")
        angle = f"\n\nYour {word}: **{job.angle}**."
    parts = [
        common.strip(),
        role.strip() + angle,
        "# The target\n\n" + ttext,
        "# The library now\n\n" + library_digest(target_id),
        "# The format\n\nSemagrams follow docs/semagram-format.md; read it before writing one. "
        "Lean declarations live in lean/Semagram/.",
    ]
    if note:
        parts.append("# A note from the loop\n\n" + note)
    return "\n\n".join(parts) + "\n"


def next_cycle_dir() -> Path:
    """The next free cycle number. The published records count too, so a fresh clone does not reuse C001."""
    CYCLES_DIR.mkdir(parents=True, exist_ok=True)
    nums = [int(m.group(1)) for p in CYCLES_DIR.iterdir() if (m := re.match(r"C(\d+)$", p.name))]
    if RECORDS_DIR.is_dir():
        nums += [int(m.group(1)) for p in RECORDS_DIR.iterdir() if (m := re.match(r"C(\d+)\.md$", p.name))]
    return CYCLES_DIR / f"C{(max(nums) + 1 if nums else 1):03d}"


def plan(target: str, spec: str, note: str = "", model: str = DEFAULT_MODEL) -> Path:
    jobs = parse_job_spec(spec)
    d = next_cycle_dir()
    d.mkdir(parents=True)
    for j in jobs:
        (d / f"{j.id}.prompt.md").write_text(compose(j, target, note), encoding="utf-8", newline="\n")
    (d / "plan.json").write_text(
        json.dumps(
            {
                "target": target,
                "note": note,
                "model": model,
                "jobs": [j.__dict__ for j in jobs],
                "planned": time.strftime("%Y-%m-%dT%H:%M:%S"),
            },
            indent=1,
        ),
        encoding="utf-8",
    )
    return d


BLOCK_RE = re.compile(r"```(lean|sgm)[^\n]*\n(.*?)```", re.S)


def extract_blocks(text: str) -> list[tuple[str, str]]:
    return [(m.group(1), m.group(2)) for m in BLOCK_RE.finditer(text)]


def check_answer(text: str) -> dict:
    """The deterministic half of a job: what Lean and the format parser make of an answer."""
    out: dict = {"lean": [], "sgm": []}
    for kind, body in extract_blocks(text):
        if kind == "sgm":
            try:
                s = sgm.parse(body, "<answer>")
                out["sgm"].append({"ok": True, "id": s.id, "status": s.status})
            except sgm.ParseError as e:
                out["sgm"].append({"ok": False, "problems": [str(p) for p in e.problems]})
        else:
            # An agent's Lean is judged the way the gates judge it: comments removed, and nothing
            # that could run code on this machine (`#eval`, `IO`) or trust what Lean did not check.
            lines, why = gate.read_file(body)
            if why := why or gate.scan("\n".join(lines)):
                out["lean"].append({"ok": False, "status": "refused", "complete": False, "errors": [why]})
                continue
            try:
                r = lean.check("import Semagram\n" + "\n".join(lines))
                out["lean"].append(
                    {
                        "ok": r.ok,
                        "status": r.status,
                        "sorries": r.sorries,
                        "escapes": r.escapes,
                        "complete": r.ok and r.sorries == 0 and not r.escapes,
                        "errors": [f"{m.line}:{m.column} {m.text}" for m in r.errors][:10],
                        "seconds": r.seconds,
                    }
                )
            except lean.LeanNotFoundError as e:
                out["lean"].append({"ok": False, "status": "no-lean", "errors": [str(e)]})
    return out


def find_claude() -> str:
    found = shutil.which("claude")
    if not found:
        raise RuntimeError(
            "the `claude` CLI (Claude Code) is not on PATH; see https://claude.com/claude-code"
        )
    return found


# What `claude -p` reports when a run reaches its `--max-budget-usd`.
OVER_BUDGET = "error_max_budget_usd"
# On POSIX a job gets a session of its own, so a timeout can kill its whole process group.
# Windows needs no flag: `taskkill /T` follows the process tree, and Ctrl+C still reaches the job.
NEW_GROUP: dict = {} if os.name == "nt" else {"start_new_session": True}

_live: set[subprocess.Popen] = set()
_live_lock = threading.Lock()


def run_job(d: Path, job: Job, model: str, timeout_s: float, max_usd: float = 0.0) -> dict:
    """One read-only `claude -p` run, stopped after `timeout_s` seconds or, if set, `max_usd` of spend.

    Claude Code checks the cap after each turn, so a run may pass it by one turn; it then stops
    cleanly and reports what it spent. A timeout kills the run's whole process tree, and what that
    run spent is not known.
    """
    prompt = (d / f"{job.id}.prompt.md").read_text(encoding="utf-8")
    args = [
        find_claude(),
        "-p",
        "--output-format",
        "json",
        "--model",
        model,
        *tool_args(d, job),
        "--setting-sources",
        "project",
        "--strict-mcp-config",
    ]
    if max_usd > 0:
        args += ["--max-budget-usd", f"{max_usd:.4f}"]
    started = time.monotonic()
    proc = subprocess.Popen(
        args,
        cwd=REPO,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        **NEW_GROUP,
    )
    with _live_lock:
        _live.add(proc)
    try:
        out, err = proc.communicate(prompt, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        kill_tree(proc)
        seconds = round(time.monotonic() - started, 1)
        return {"job": job.id, "model": model, "status": "timeout", "seconds": seconds}
    finally:
        with _live_lock:
            _live.discard(proc)
    try:
        data = json.loads(out)
        answer = str(data.get("result", ""))
        failed = bool(data.get("is_error"))
    except json.JSONDecodeError:
        data, answer, failed = {}, out, True
    (d / f"{job.id}.out.md").write_text(answer, encoding="utf-8", newline="\n")
    checks = check_answer(answer)
    (d / f"{job.id}.check.json").write_text(json.dumps(checks, indent=1), encoding="utf-8")
    status = "failed" if failed or proc.returncode else "ok"
    if data.get("subtype") == OVER_BUDGET:
        status = "over budget"
    return {
        "job": job.id,
        "model": model,
        "status": status,
        "seconds": round(time.monotonic() - started, 1),
        "checks": checks,
        "spend": spend(data),
        "stderr": err.strip()[-500:] if proc.returncode else "",
    }


def tool_args(d: Path, job: Job) -> list[str]:
    """The job's tools as `claude` flags: its role's built-in tools, and the servers of the rest.

    `--tools` takes Claude Code's own tools; an MCP tool comes from its server's config, written to
    `<job>.mcp.json`, and only `--allowedTools` names it. With `--strict-mcp-config`, a job sees no
    other server.
    """
    tools = tools_for(job.role)
    builtin = [t for t in tools if not t.startswith("mcp__")]
    args = ["--tools", ",".join(builtin), "--allowedTools", ",".join(tools)]
    if LEAN_CHECK in tools:
        config = d / f"{job.id}.mcp.json"
        config.write_text(json.dumps(lean_server(d, job), indent=1), encoding="utf-8", newline="\n")
        args += ["--mcp-config", str(config.resolve())]
    return args


def lean_server(d: Path, job: Job) -> dict:
    """The MCP config that starts the job's Lean check. Claude Code starts it in the repository, as a
    child of its own, so a timeout's `kill_tree` ends it with the job."""
    command = ["-m", "semagram", "lean-tool", "--cycle", str(d.resolve()), "--job", job.id]
    return {"mcpServers": {LEAN_SERVER: {"type": "stdio", "command": sys.executable, "args": command}}}


def tries(d: Path, job_id: str) -> list[dict]:
    """Each time the job ran the Lean check, from `<job>.tries.jsonl`: time, ok, Lean's first error."""
    log = d / f"{job_id}.tries.jsonl"
    if not log.exists():
        return []
    return [json.loads(line) for line in log.read_text(encoding="utf-8").splitlines() if line.strip()]


def kill_tree(proc: subprocess.Popen) -> None:
    """Kill a job and everything it started, then collect what is left of its output.

    Killing only the launcher is not enough: on Windows `claude` is a `.cmd` wrapper, and the
    process doing the work kept the pipes open and ran on long after its time (C007).
    """
    if os.name == "nt":
        subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)], capture_output=True)
    else:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(proc.pid, signal.SIGKILL)
    proc.kill()
    with contextlib.suppress(subprocess.TimeoutExpired):  # a grandchild still holds a pipe: give up on it
        proc.communicate(timeout=30)


def stop_all() -> None:
    """Kill every job still running, so Ctrl+C on a cycle stops its jobs too."""
    with _live_lock:
        running = list(_live)
    for proc in running:
        kill_tree(proc)


def spend(data: dict) -> dict:
    """What one `claude -p` answer used, so the loop can say when it needs more compute.

    `cost_usd` is Claude Code's estimate at API prices; on a subscription it measures usage, not a bill.
    """
    usage = data.get("usage") or {}
    return {
        "cost_usd": round(float(data.get("total_cost_usd") or 0), 4),
        "turns": int(data.get("num_turns") or 0),
        "input_tokens": sum(
            int(usage.get(k) or 0)
            for k in ("input_tokens", "cache_creation_input_tokens", "cache_read_input_tokens")
        ),
        "output_tokens": int(usage.get("output_tokens") or 0),
    }


def run(d: Path, parallel: int = 3, timeout_s: float = 900) -> list[dict]:
    p = json.loads((d / "plan.json").read_text(encoding="utf-8"))
    jobs = [Job(**j) for j in p["jobs"]]
    with cf.ThreadPoolExecutor(max_workers=max(1, parallel)) as pool:
        results = list(pool.map(lambda j: run_job(d, j, model_for(j, p["model"]), timeout_s), jobs))
    (d / "report.md").write_text(report(p, results), encoding="utf-8", newline="\n")
    return results


def report(p: dict, results: list[dict]) -> str:
    lines = [f"# Cycle report: {p['target']}", "", *job_table(results), "", spend_line(results), ""]
    lines += [
        "A Lean block is *complete* when it compiles with no `sorry` and no trust escapes.",
        "Nothing here is in the library until a reviewed step copies it there.",
    ]
    return "\n".join(lines) + "\n"


def job_table(results: list[dict]) -> list[str]:
    """One row per job: its model, status, what Lean and the parser made of its blocks, and its spend."""
    lines = [
        "| job | model | status | Lean blocks (complete / compiled / total) | semagrams (valid / total) "
        "| s | turns | $ |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for r in results:
        c = r.get("checks", {"lean": [], "sgm": []})
        lb = c["lean"]
        sb = c["sgm"]
        lines.append(
            f"| {r['job']} | {r.get('model', '')} | {r['status']} "
            f"| {sum(1 for b in lb if b.get('complete'))} / "
            f"{sum(1 for b in lb if b.get('ok'))} / {len(lb)} | {sum(1 for b in sb if b['ok'])} / {len(sb)} "
            f"| {r.get('seconds', '')} | {r.get('spend', {}).get('turns', '')} "
            f"| {r.get('spend', {}).get('cost_usd', '')} |"
        )
    return lines


def spend_line(results: list[dict]) -> str:
    spent = [r["spend"] for r in results if r.get("spend")]
    line = (
        f"Spend: {sum(s['cost_usd'] for s in spent):.2f} USD at API prices; "
        f"{sum(s['input_tokens'] for s in spent):,} input and "
        f"{sum(s['output_tokens'] for s in spent):,} output tokens."
    )
    if timed_out := sum(1 for r in results if r.get("status") == "timeout"):
        line += f" {timed_out} job(s) timed out, and what they spent is not counted."
    return line
