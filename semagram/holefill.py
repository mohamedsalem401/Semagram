"""The hole replay's model rung: a cheap model fills the holes the bare tactics left open.

The hole replay (`holes.py`) found which holes of the library a bare tactic closes. This module
gives each hole it left open to a model, the way the hole funnel would: the model sees the goal
at the hole as Lean prints it, the declaration up to the hole (never the original block, nor
what follows it), and the definitions and earlier statements it may use. It answers with a tactic
block, or says the goal is false. Lean judges each answer; its errors go back for the next try,
up to `TRIES` tries. The plan and its bars are in research/hole-replay-plan.md ("The model rung").

Every try is kept, prompt and answer, so the tries can be read one by one: what the model saw,
what it wrote, and what Lean said (`.semagram/runs/hole-fill-<model>.jsonl`, git-ignored, and
`research/hole-fill-<model>.json` without the prompts).

Each model call is one `claude -p` run with no tools, from an empty folder, so the model cannot
read the repository, and the original proofs, behind the prompt.
"""

from __future__ import annotations

import json
import re
import subprocess
import tempfile
import textwrap
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass, field
from pathlib import Path

from . import holes, lean, paths, swarm

TRIES = 4
CALL_TIMEOUT_S = 300
ERRORS_SHOWN = 3
ERROR_CHARS = 600
FENCE_RE = re.compile(r"```(?:lean4?|)\s*\n(.*?)```", re.S)
FALSE_RE = re.compile(r"^\s*FALSE\s*:\s*(.+)", re.M)
HOLE_MARK = "?hole"
HAVE_NAME_RE = re.compile(r"have\b\s*([^\s:(]*)\s*:")  # an anonymous `have :` names `this`
CALL_RETRIES = 3  # a failed call (rate limit, network) is retried, then the run stops: it is not a try
# Holes whose control failed (research/hole-replay-plan.md, "The model rung"): reported, not counted.
NOT_COUNTED = frozenset(
    {"lean-mathlib/SemagramMathlib/A084068.lean:275", "lean-mathlib/SemagramMathlib/A084068.lean:280"}
)
# Kept whole in the context: what a goal's names may refer to. Theorems give only their statement.
KEPT_WHOLE = (
    "def ", "abbrev ", "structure ", "inductive ", "instance", "notation", "infix", "macro",
    "syntax ", "private def ", "protected def ", "noncomputable def ", "@[simp] def ",
    "@[reducible] def ", "namespace ", "section", "end", "open ", "variable",
)  # fmt: skip
STATEMENTS = ("theorem ", "lemma ", "private theorem ", "private lemma ", "protected theorem ")
# A line in column 0 that begins a declaration a hole can sit in (or its attributes).
DECLARATION_STARTS = (
    "theorem ", "lemma ", "def ", "abbrev ", "instance", "example", "private ", "protected ",
    "noncomputable ", "@[", "structure ", "inductive ",
)  # fmt: skip

SYSTEM = """\
You fill one hole in a Lean 4 proof ({lean}). {library}

Answer with one ```lean code block that holds only the tactics proving the goal at the hole: no
`by`, and not the line the hole sits on. Never use sorry, admit, native_decide or an axiom.
If you are sure the goal is false, answer instead with a line `FALSE: <one sentence why>`.
Keep any explanation short; the code block is what is checked."""

LIBRARY_CORE = "Only Lean's core library is available (no Mathlib), plus the definitions shown."
LIBRARY_MATHLIB = "Mathlib is available, plus the definitions shown."


@dataclass
class Attempt:
    k: int
    answer: str  # the model's whole reply
    block: str  # the tactic block taken from it, as inserted
    status: str  # "closed" | "error" | "timeout" | "false-claim" | "no-block" | "refused"
    errors: list[str] = field(default_factory=list)  # Lean's errors, as sent back
    seconds: float = 0.0  # the model call's wall time
    lean_seconds: float = 0.0
    cost_usd: float = 0.0
    output_tokens: int = 0


@dataclass
class Fill:
    hole: str
    file: str
    line: int
    kind: str
    lines: int  # tactic lines in the original block
    original: str  # the original block, for the reader; never shown to the model
    goal: str
    closed: bool = False
    tries: list[Attempt] = field(default_factory=list)
    cap: float = 0.0  # the hole's cap in the replay; a try gets `try_cap(cap)`


def _line_starts(code: str) -> list[int]:
    return [0] + [i + 1 for i, ch in enumerate(code) if ch == "\n"]


def declaration_start(code: str, hole: holes.Hole) -> int:
    """Where the declaration holding the hole starts, with its doc comment if it has one."""
    lines = code.split("\n")
    starts = _line_starts(code)
    d = hole.line - 1
    while d > 0 and not lines[d].startswith(DECLARATION_STARTS):
        d -= 1
    if d > 0 and lines[d - 1].rstrip().endswith("-/"):
        j = d - 1
        while j > 0 and not lines[j].lstrip().startswith("/--"):
            j -= 1
        d = j
    return starts[d]


def _chunks(code: str) -> list[str]:
    """Top-level commands: each starts at a line in column 0 that begins a command."""
    lines = code.split("\n")
    out: list[list[str]] = []
    for line in lines:
        if line.startswith(holes.COMMAND_STARTS) or not out:
            out.append([line])
        else:
            out[-1].append(line)
    return ["\n".join(c).rstrip() for c in out]


def _statement(chunk: str) -> str:
    """A theorem's header, up to its first `:=` outside brackets (its proof left out)."""
    depth = 0
    for k, ch in enumerate(chunk):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and chunk.startswith(":=", k):
            return chunk[:k].rstrip()
    return chunk.split("\n", 1)[0]


def condense(code: str) -> str:
    """What a hole may use from `code`: definitions whole, theorems by statement, comments dropped."""
    kept = []
    for chunk in _chunks(code):
        body = re.sub(r"/-[-!].*?-/\s*", "", chunk, flags=re.S).strip()  # doc and module comments
        body = "\n".join(ln for ln in body.split("\n") if not ln.lstrip().startswith("--")).strip()
        if not body or body.startswith(("import ", "set_option ")):
            continue
        attributes = re.match(r"(@\[[^\]]*\]\s*)*", body).group(0)
        rest = body[len(attributes) :]
        if rest.startswith(STATEMENTS):
            kept.append(_statement(body))
        elif rest.startswith(KEPT_WHOLE):
            kept.append(body)
    return "\n\n".join(kept)


def _module_path(name: str) -> Path | None:
    for project in (lean.LEAN_PROJECT, lean.MATHLIB_PROJECT):
        path = project / (name.replace(".", "/") + ".lean")
        if path.exists():
            return path
    return None


def imported_context(code: str) -> str:
    """The library modules `code` imports (and theirs), condensed, in the order Lean reads them."""
    seen: list[str] = []

    def visit(text: str) -> None:
        for m in re.finditer(r"^(?:public )?import (Semagram(?:Mathlib)?\.\S+)", text, flags=re.M):
            name = m.group(1)
            path = _module_path(name)
            if name in seen or path is None:
                continue
            visit(path.read_text(encoding="utf-8"))
            seen.append(name)

    visit(code)
    parts = []
    for name in seen:
        path = _module_path(name)
        assert path is not None
        parts.append(f"-- from {name}\n" + condense(path.read_text(encoding="utf-8")))
    return "\n\n".join(parts)


def goal_at(text: str, hole: holes.Hole, project: Path, timeout_s: float) -> str:
    """The goal at the hole, as Lean prints it when the hole holds `done`."""
    r = _check(holes.with_tactic(text, hole, "done"), project, timeout_s)
    for m in r.errors:
        if "unsolved goals" in m.text:
            return m.text.split("unsolved goals", 1)[1].strip()
    return "(Lean did not print the goal: " + "; ".join(e.text[:200] for e in r.errors[:2]) + ")"


def as_written(code: str, hole: holes.Hole) -> str:
    """The hole's original block as it would be written alone, from column 0.

    A block that starts on the line of its `by` or bullet has its first tactic at that line's
    column, so its other lines are cut back by that column, not by their own common indent.
    """
    code = code.replace("\r\n", "\n")
    lines = hole.block.split("\n")
    first, rest = lines[0], lines[1:]
    if not first.strip():
        return textwrap.dedent("\n".join(rest)).strip("\n")
    line_start = code.rfind("\n", 0, hole.start) + 1
    column = hole.start - line_start + len(first) - len(first.lstrip())
    cut = [ln[column:] if not ln[:column].strip() else ln.lstrip() for ln in rest]
    return "\n".join([first.strip(), *cut]).strip("\n")


def with_block(code: str, hole: holes.Hole, block: str) -> str:
    """`code` with the hole's block replaced by a tactic block of any length, indented under it."""
    code = code.replace("\r\n", "\n")
    lines = [ln.rstrip() for ln in textwrap.dedent(block).strip("\n").split("\n")]
    lines = [ln for ln in lines if ln.strip()] or ["skip"]
    col = holes._indent(code.split("\n")[hole.line - 1])
    if hole.kind == "have":
        inner = " " * (col + 2)
        body = " " + lines[0] if len(lines) == 1 else "\n" + "\n".join(inner + ln for ln in lines)
    else:
        inner = " " * (col + 2)
        body = lines[0] + "".join("\n" + inner + ln for ln in lines[1:])
    return code[: hole.start] + body + code[hole.end :]


def take_block(answer: str) -> str:
    """The last Lean code block of an answer, without a leading `by`."""
    found = FENCE_RE.findall(answer)
    if not found:
        return ""
    block = re.sub(r"^\s*by\b[ \t]*\n?", "", found[-1].strip("\n"), count=1)
    return textwrap.dedent(block).strip("\n")


def prompt(goal: str, declaration: str, context: str, earlier: list[Attempt]) -> str:
    parts = [
        "## The goal at the hole\n```\n" + goal + "\n```",
        "## Where it sits\nThe declaration up to the hole, which is marked `" + HOLE_MARK + "`; "
        "the lines after it are hidden.\n```lean\n" + declaration + "\n```",
    ]
    if context.strip():
        parts.append(
            "## What you may use\nDefinitions, and earlier results by statement, from this file and "
            "the library modules it imports.\n```lean\n" + context + "\n```"
        )
    for a in earlier:
        said = "\n".join(a.errors) or a.status
        parts.append(
            f"## Your try {a.k}\n```lean\n{a.block or a.answer[:800]}\n```\nLean said:\n```\n{said}\n```"
        )
    if earlier:
        parts.append(
            "Try again. If Lean's errors show the idea is wrong, change the idea, not only the syntax."
        )
    return "\n\n".join(parts)


def ask(system: str, text: str, model: str, folder: Path) -> dict:
    """One `claude -p` call with no tools, from an empty folder."""
    args = [
        swarm.find_claude(), "-p", "--output-format", "json", "--model", model, "--tools", "",
        "--setting-sources", "project", "--strict-mcp-config", "--disable-slash-commands",
        "--no-session-persistence", "--system-prompt", system,
    ]  # fmt: skip
    started = time.monotonic()
    try:
        proc = subprocess.run(
            args, input=text, cwd=folder, capture_output=True, text=True, encoding="utf-8",
            timeout=CALL_TIMEOUT_S,
        )  # fmt: skip
        data = json.loads(proc.stdout)
    except (subprocess.TimeoutExpired, json.JSONDecodeError) as e:
        return {
            "result": "",
            "is_error": True,
            "error": type(e).__name__,
            "seconds": time.monotonic() - started,
        }
    data["seconds"] = time.monotonic() - started
    return data


class CallFailedError(RuntimeError):
    """The model could not be reached: the hole is left for the next run, not recorded."""


def ask_retrying(system: str, text: str, model: str, folder: Path) -> dict:
    for attempt in range(CALL_RETRIES + 1):
        data = ask(system, text, model, folder)
        if not data.get("is_error"):
            return data
        if attempt < CALL_RETRIES:
            time.sleep(60 * (attempt + 1))
    raise CallFailedError(str(data.get("error") or data.get("result") or "is_error")[:ERROR_CHARS])


def _check(code: str, project: Path, timeout_s: float) -> lean.CheckResult:
    """`lean.check`, retried when the machine is out of memory, as the replay does."""
    for attempt in range(6):
        try:
            return lean.check(code, project=project, timeout_s=timeout_s)
        except (OSError, MemoryError):
            if attempt == 5:
                raise
            time.sleep(60)
    raise AssertionError("unreachable")


def _lean_errors(r: lean.CheckResult, hole: holes.Hole) -> list[str]:
    if r.status == "timeout":
        return ["Lean ran out of time on this block."]
    shown = [m for m in r.errors if m.line >= hole.line] or r.errors
    out = [
        f"line {m.line - hole.line + 1} of your block: {m.text}"[:ERROR_CHARS] for m in shown[:ERRORS_SHOWN]
    ]
    if r.ok and r.sorries:
        out.append("The proof uses sorry.")
    return out


def try_cap(cap: float) -> float:
    """A try's wall-time cap: three times the hole's replay cap, at least two minutes.

    The replay's cap was measured under the replay's own load; with other work on the machine,
    blocks that pass alone in 20 seconds ran past it (research/hole-replay-plan.md, "One change to
    the model rung"). Heartbeats still bound Lean's work, as in the loop.
    """
    return max(3 * cap, 120.0)


def fill_hole(
    code: str, hole: holes.Hole, mathlib: bool, cap: float, model: str, folder: Path
) -> tuple[Fill, list[dict]]:
    """Up to `TRIES` tries at one hole. Returns the fill and the full log (prompts included)."""
    project = lean.MATHLIB_PROJECT if mathlib else lean.LEAN_PROJECT
    text = holes.truncated(code, hole)
    start = declaration_start(text, hole)
    declaration = text[start : hole.start] + (" " if hole.kind == "have" else "") + HOLE_MARK
    context = (imported_context(code) + "\n\n" + condense(text[:start])).strip()
    goal = goal_at(text, hole, project, try_cap(cap))
    system = SYSTEM.format(lean=lean.toolchain(project), library=LIBRARY_MATHLIB if mathlib else LIBRARY_CORE)
    fill = Fill(hole.id, hole.file, hole.line, hole.kind, hole.lines, as_written(text, hole), goal, cap=cap)
    log: list[dict] = []
    for k in range(1, TRIES + 1):
        asked = prompt(goal, declaration, context, fill.tries)
        data = ask_retrying(system, asked, model, folder)
        answer = str(data.get("result", ""))
        usage = data.get("usage") or {}
        a = Attempt(
            k=k,
            answer=answer,
            block=take_block(answer),
            status="",
            seconds=round(data.get("seconds", 0.0), 1),
            cost_usd=round(float(data.get("total_cost_usd") or 0), 5),
            output_tokens=int(usage.get("output_tokens") or 0),
        )
        if not a.block and FALSE_RE.search(answer):
            a.status = "false-claim"
            a.errors = ["Lean has not refuted the goal. Keep trying to prove it."]
        elif not a.block:
            a.status = "no-block"
            a.errors = ["No ```lean code block was found in your answer."]
        elif lean.find_escapes(a.block):
            a.status = "refused"
            a.errors = [f"Refused: the block uses {', '.join(lean.find_escapes(a.block))}."]
        else:
            r = _check(with_block(text, hole, a.block), project, try_cap(cap))
            a.lean_seconds = r.seconds
            closed = r.ok and r.sorries == 0
            a.status = "closed" if closed else ("timeout" if r.status == "timeout" else "error")
            a.errors = [] if closed else _lean_errors(r, hole)
        fill.tries.append(a)
        log.append({"k": k, "prompt": asked, **asdict(a)})
        if a.status == "closed":
            fill.closed = True
            break
    return fill, [{"system": system}] + log


def progress_path(model: str) -> Path:
    return paths.state() / "runs" / f"hole-fill-{model}.jsonl"


def result_path(model: str) -> Path:
    return paths.root() / "research" / f"hole-fill-{model}.json"


def open_holes() -> list[tuple[str, holes.Hole, bool, float]]:
    """The holes the bare tactics left open in research/hole-replay.json, with their files and caps."""
    replay = json.loads(holes.result_path().read_text(encoding="utf-8"))
    left = {
        h["hole"]: h
        for h in replay["holes"]
        if not h["trivial"] and h["control"] == "ok" and not h["closed_by"]
    }
    out = []
    for path, mathlib in holes.library_files():
        code = holes.plain_header(path.read_text(encoding="utf-8"), mathlib=mathlib)
        rel = path.relative_to(lean.REPO).as_posix()
        for h in holes.find_holes(code, rel):
            if h.id in left:
                out.append((code, h, mathlib, left[h.id]["cap"] or 60.0))
    return out


def run(model: str = "haiku", workers: int = 4, limit: int = 0, log=print) -> dict:
    """Every open hole through the model rung; resumes from the progress file; writes the results."""
    todo = open_holes()
    if limit:
        todo = todo[:limit]
    done: dict[str, dict] = {}
    p = progress_path(model)
    if p.exists():
        for line in p.read_text(encoding="utf-8").splitlines():
            if line.strip():
                d = json.loads(line)
                done[d["fill"]["hole"]] = d["fill"]
    pending = [t for t in todo if t[1].id not in done]
    log(
        f"{len(todo)} open holes, {len(todo) - len(pending)} already filled in {p}, {len(pending)} to go",
        flush=True,
    )
    p.parent.mkdir(parents=True, exist_ok=True)
    with (
        tempfile.TemporaryDirectory() as empty,
        ThreadPoolExecutor(max_workers=workers) as pool,
        p.open("a", encoding="utf-8") as f,
    ):
        folder = Path(empty)
        running = {
            pool.submit(fill_hole, code, h, m, cap, model, folder): h.id for code, h, m, cap in pending
        }
        failed = []
        for k, future in enumerate(as_completed(running), 1):
            try:
                fill, full = future.result()
            except Exception as e:  # left for the next run; the others go on
                failed.append(running[future])
                why = f"{type(e).__name__}: {e}"
                log(f"[{k}/{len(pending)}] {running[future]} not recorded: {why}", flush=True)
                continue
            done[fill.hole] = asdict(fill)
            f.write(json.dumps({"fill": asdict(fill), "log": full}, ensure_ascii=False) + "\n")
            f.flush()
            last = fill.tries[-1].status if fill.tries else "-"
            outcome = f"closed on try {len(fill.tries)}" if fill.closed else last
            log(f"[{k}/{len(pending)}] {fill.hole} {fill.kind} {fill.lines}L -> {outcome}", flush=True)
    fills = [done[t[1].id] for t in todo if t[1].id in done]
    data = {
        "about": "The model rung of the hole replay (research/hole-replay-plan.md): each hole the bare "
        "tactics left open, every try the model made, and what Lean said. Prompts are in the git-ignored "
        f"progress file .semagram/runs/hole-fill-{model}.jsonl.",
        "model": model,
        "tries": TRIES,
        "toolchain": lean.toolchain(),
        "summary": summarize(fills),
        "fills": fills,
    }
    paths.write_atomic(result_path(model), json.dumps(data, ensure_ascii=False, indent=1) + "\n")
    return data


def have_name(code: str, hole: holes.Hole) -> str:
    """The name a `have` hole proves (`have p : T := by`); "" for a bullet."""
    if hole.kind != "have":
        return ""
    m = HAVE_NAME_RE.match(code, code.rfind("have ", 0, hole.start))
    return (m.group(1) or "this") if m else ""


def restates(block: str, name: str) -> bool:
    """Does the block open by writing the hole's own `have name ...` line again?"""
    lines = [ln.strip() for ln in block.splitlines() if ln.strip() and not ln.strip().startswith("--")]
    m = HAVE_NAME_RE.match(lines[0]) if lines else None
    return bool(name) and m is not None and (m.group(1) or "this") == name


def recheck_restated(model: str = "haiku", workers: int = 4, log=print) -> dict:
    """The check added after 26 holes (research/hole-replay-plan.md): each failed try on a `have`
    hole that restates the hole's own `have`, checked again with `exact <name>` after it. The
    holes it closes are a number of their own, beside the bar."""
    data = json.loads(result_path(model).read_text(encoding="utf-8"))
    where = {h.id: (code, h, m, cap) for code, h, m, cap in open_holes()}
    jobs = []
    for f in data["fills"]:
        if f["closed"] or f["hole"] in NOT_COUNTED:
            continue
        code, hole, mathlib, cap = where[f["hole"]]
        text = holes.truncated(code, hole)
        name = have_name(text, hole)
        for a in f["tries"]:
            if a["status"] in ("error", "timeout") and restates(a["block"], name):
                block = a["block"] + "\nexact " + name
                jobs.append((f["hole"], a["k"], with_block(text, hole, block), mathlib, try_cap(cap)))

    def check(job: tuple) -> tuple[str, int, bool]:
        hole_id, k, code, mathlib, cap = job
        r = _check(code, lean.MATHLIB_PROJECT if mathlib else lean.LEAN_PROJECT, cap)
        return hole_id, k, r.ok and r.sorries == 0

    fixed: dict[str, list[int]] = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for hole_id, k, ok in pool.map(check, jobs):
            fixed.setdefault(hole_id, [])
            if ok:
                fixed[hole_id].append(k)
    data["restated"] = {"tries_checked": len(jobs), "holes": fixed}
    data["summary"]["restated_fixed"] = sum(1 for ks in fixed.values() if ks)
    log(f"{len(jobs)} restating tries on {len(fixed)} holes; {data['summary']['restated_fixed']} close")
    paths.write_atomic(result_path(model), json.dumps(data, ensure_ascii=False, indent=1) + "\n")
    return data


def summarize(fills: list[dict]) -> dict:
    """The counts on the counted holes; the holes in `NOT_COUNTED` are named apart."""
    left_out = [f for f in fills if f["hole"] in NOT_COUNTED]
    fills = [f for f in fills if f["hole"] not in NOT_COUNTED]
    closed = [f for f in fills if f["closed"]]
    tries = [a for f in fills for a in f["tries"]]
    statuses: dict[str, int] = {}
    for a in tries:
        statuses[a["status"]] = statuses.get(a["status"], 0) + 1
    return {
        "holes": len(fills),
        "closed": len(closed),
        "share": round(len(closed) / len(fills), 4) if fills else 0.0,
        "closed_on_try": {k: sum(1 for f in closed if len(f["tries"]) == k) for k in range(1, TRIES + 1)},
        "closed_by_size": {
            size: [sum(1 for f in group if f["closed"]), len(group)]
            for size, group in _by_size(fills).items()
        },
        "false_claims": sum(1 for a in tries if a["status"] == "false-claim"),
        "closed_past_replay_cap": sum(1 for f in closed if f["tries"][-1]["lean_seconds"] > f["cap"]),
        "statuses": statuses,
        "cost_usd": round(sum(a["cost_usd"] for a in tries), 4),
        "not_counted": {f["hole"]: f["closed"] for f in left_out},
    }


def _by_size(fills: list[dict]) -> dict[str, list[dict]]:
    out: dict[str, list[dict]] = {"1": [], "2-3": [], "4-9": [], "10+": []}
    for f in fills:
        n = f["lines"]
        out["1" if n <= 1 else "2-3" if n <= 3 else "4-9" if n <= 9 else "10+"].append(f)
    return out


def verdict(share: float) -> str:
    """The model rung's bars (research/hole-replay-plan.md, "The model rung"), set before the run."""
    if share >= 0.5:
        return "the cheap rung carries the funnel: build it with this model as the second rung"
    if share >= 0.25:
        return "a useful rung, not enough alone: measure the next model up before building"
    return "this model does not carry the funnel: measure the next model up before building"


def report(data: dict) -> str:
    """research/hole-fill-<model>.md: the counts against the bars. The reading of the tries is apart."""
    s = data["summary"]
    model = data["model"]
    lines = [
        f"# The hole replay's model rung ({model}): the counts",
        "",
        f"*Generated by `python -m semagram holes fill --model {model}` from "
        f"[hole-fill-{model}.json](hole-fill-{model}.json). The bars are in "
        "[hole-replay-plan.md](hole-replay-plan.md), set before the run.*",
        "",
        f"- **Closed:** {s['closed']} of the {s['holes']} counted holes the bare tactics left open, "
        f"**{s['share']:.1%}**.",
        "- **Not counted** (control past its cap under load): "
        + (", ".join(f"`{h}` {'closed' if c else 'open'}" for h, c in s["not_counted"].items()) or "none")
        + ".",
        f"- **Bar:** {verdict(s['share'])}.",
        "- **Closed on try:** " + ", ".join(f"{k}: {n}" for k, n in s["closed_on_try"].items()) + ".",
        f"- **Goals called false** (every goal here is true): {s['false_claims']} tries.",
        f"- **Closed past the replay's cap** (Lean took longer than the hole's cap in the replay, "
        f"under this run's load): {s['closed_past_replay_cap']}.",
        "- **Tries by outcome:** " + ", ".join(f"{k} {n}" for k, n in sorted(s["statuses"].items())) + ".",
        f"- **Spend:** ${s['cost_usd']:.2f} at API prices, as Claude Code reported it.",
    ]
    if "restated" in data:
        r = data["restated"]
        lines.append(
            f"- **Restated `have`, checked after the run (not in the bar):** {s['restated_fixed']} more "
            f"holes close once `exact <name>` follows the restated line ({r['tries_checked']} tries on "
            f"{len(r['holes'])} holes checked)."
        )
    lines += [
        "",
        "## By the size of the original block",
        "",
        "| Tactic lines | Holes | Closed |",
        "|---|---|---|",
    ]
    for size, (closed, total) in s["closed_by_size"].items():
        lines.append(f"| {size} | {total} | {closed} |")
    return "\n".join(lines) + "\n"


def write_report(data: dict) -> Path:
    out = result_path(data["model"]).with_suffix(".md")
    paths.write_atomic(out, report(data))
    return out
