"""The cycle driver: one command runs a whole cycle, stage by stage, with Lean between the stages.

`swarm` runs one set of jobs at once. A cycle is six such sets in a row. Each stage is told what
the earlier ones found, and a mechanical gate decides whether the next one runs (docs/loop.md):

    novelty  the novelty scout searches the web for an earlier proof. Gate: `settled` ends the
             cycle; a second proof skips the stage
    explore  one imaginer per lens, the matcher, the interpolator
    state    the formalizer, again with what was refused while it fails. Gate: its semagram parses
             and names a new theorem, its definitions compile, the statement elaborates after them,
             and every check is true. A target that pins its own statement skips the job.
    prove    one prover per strategy; while none passes, repair rounds fed Lean's errors. Each
             prover may run the gate itself while it works (`leantool.py`). Gate: the named theorem,
             read after the formalizer's definitions, proves exactly the pinned statement on the
             standard axioms.
    judge    the critic: keep, fix or drop; asked again while it gives no verdict
    explain  the explainer and the librarian; the explainer again while its semagram fails. Gate:
             the semagram pins the same statement and checks, and names the proved theorem.

Every gate is in `gate.py`, which reads an agent's Lean without trusting it.

A cycle on a target that is already proved elsewhere runs only as a **second proof**
(`Options.second_proof` says what the earlier proof is): every job is told so, and the critic's
`keep` means correct and clearer than that one. When no proof passes, a prover file that compiled
cleanly without the pinned theorem is reported as a partial proof for a person to read.

The files are the state. Each job leaves `swarm`'s files and a `<job>.result.json`; a rerun on the
same folder skips every job that answered, so a cycle stopped by a crash or by its budget resumes
where it stopped. `report.md` is the page for a person, `review.md` drafts the walkthrough steps and
`cycle.json` holds the summary. Nothing reaches the library: a reviewed step copies what is kept.
"""

from __future__ import annotations

import concurrent.futures as cf
import json
import re
import time
from collections.abc import Callable
from dataclasses import asdict, dataclass, field
from pathlib import Path

from . import gate, paths, sgm, swarm
from .gate import Gate, Pin

Runner = Callable[[Path, swarm.Job, str, float, float], dict]  # dir, job, model, seconds, dollars

# A repair round may climb one rung, so a cheap prover's errors reach a bigger model.
LADDER = {"haiku": "sonnet", "sonnet": "opus"}
EXCERPT_CHARS = 3000  # what a later stage sees of each earlier answer; the folder keeps all of it
NOVELTY_SHARE = 0.1  # the most of a budget the novelty scout may spend: it is insurance, not the cycle
# The verdict word, alone: "fix: ..." and "**keep** — ..." count, "Fix-point ..." does not.
VERDICT_RE = re.compile(r"^[\W_]*(?:verdict[\W_]*)?(keep|fix|drop)(?!-?\w)[\W_]*(.*)$", re.I)
# The novelty scout's verdict, then a colon or a dash: "Open questions remain" is not a verdict, and
# what follows keeps its own punctuation, a link's brackets included.
NOVELTY_RE = re.compile(
    r"^[\W_]*(?:verdict[\W_]*)?(settled|partial|open)[*_`.]*(?:\s*(?::|—|–|-(?!\w))\s*(.*))?$", re.I
)
PINNED = "pinned.json"  # the statement the provers must prove, for their Lean check (`leantool.py`)


@dataclass
class Options:
    lenses: list[str] = field(default_factory=lambda: ["geometry", "algorithms", "probability"])
    strategies: list[str] = field(default_factory=lambda: ["induction", "telescope", "helper"])
    model: str = swarm.DEFAULT_MODEL
    repairs: int = 1  # rounds of repair for the formalizer and the provers, run only while all fail
    escalate: bool = False  # each repair round runs one model up the ladder
    budget_usd: float = 0.0  # stop before a stage once the cycle has spent this much; 0: no limit
    parallel: int = 4
    timeout_s: float = 900  # how long one job may run
    note: str = ""
    second_proof: str = ""  # the earlier proof and how it works, when the target is already proved


# ---------------------------------------------------------------- the critic


def parse_verdict(answer: str) -> tuple[str, str]:
    """The critic's verdict line: (`keep` | `fix` | `drop` | "", what follows it)."""
    for line in [x for x in answer.splitlines() if x.strip()][:5]:
        if m := VERDICT_RE.match(line.strip()):
            return m.group(1).lower(), m.group(2).strip(" *`_").rstrip(".")
    return "", ""


def parse_novelty(answer: str) -> tuple[str, str]:
    """The novelty scout's verdict line: (`settled` | `partial` | `open` | "", what follows it)."""
    for line in [x for x in answer.splitlines() if x.strip()][:5]:
        if m := NOVELTY_RE.match(line.strip()):
            return m.group(1).lower(), (m.group(2) or "").strip(" *`")
    return "", ""


# ---------------------------------------------------------------- running the stages


def _answer(d: Path, job_id: str) -> str:
    p = d / f"{job_id}.out.md"
    return p.read_text(encoding="utf-8") if p.exists() else ""


def _blocks(text: str, kind: str) -> list[str]:
    return [body for k, body in swarm.extract_blocks(text) if k == kind]


def _excerpt(text: str, limit: int = EXCERPT_CHARS) -> str:
    text = text.strip()
    return (
        text
        if len(text) <= limit
        else text[:limit] + "\n\n[cut here; the whole answer is in the cycle folder]"
    )


def _one_line(text: str) -> str:
    return " ".join(text.split())


def spent(d: Path) -> float:
    """What the cycle's jobs have cost so far, at API prices."""
    total = 0.0
    for p in d.glob("*.result.json"):
        total += float(json.loads(p.read_text(encoding="utf-8")).get("spend", {}).get("cost_usd") or 0)
    return round(total, 4)


def answered(d: Path, job: swarm.Job) -> dict | None:
    """The job's saved result if it answered; a job that failed or timed out runs again on resume."""
    saved = d / f"{job.id}.result.json"
    if saved.exists() and (r := json.loads(saved.read_text(encoding="utf-8"))).get("status") == "ok":
        return r
    return None


def run_jobs(
    d: Path,
    stage: str,
    jobs: list[swarm.Job],
    target: str,
    notes: dict[str, str],
    opts: Options,
    runner: Runner,
    most_usd: float = 0.0,
) -> list[dict]:
    """Run the jobs that have not answered yet, in parallel; a job that answered before is read back.

    `most_usd`, when set, caps each job's share of the budget further.
    """
    results: dict[str, dict] = {}
    todo: list[swarm.Job] = []
    for j in jobs:
        if (r := answered(d, j)) is not None:
            results[j.id] = r
            continue
        paths.write_atomic(d / f"{j.id}.prompt.md", swarm.compose(j, target, notes.get(j.id, "")))
        todo.append(j)

    # With a budget, each job may spend an equal share of what is left of it, so no job can run away.
    cap = max(opts.budget_usd - spent(d), 0.01) / len(todo) if opts.budget_usd and todo else 0.0
    if cap and most_usd:
        cap = min(cap, most_usd)

    def one(j: swarm.Job) -> dict:
        r = {**runner(d, j, swarm.model_for(j, opts.model), opts.timeout_s, cap), "stage": stage}
        paths.write_atomic(d / f"{j.id}.result.json", json.dumps(r, indent=1, ensure_ascii=False) + "\n")
        return r

    with cf.ThreadPoolExecutor(max_workers=max(1, opts.parallel)) as pool:
        try:
            for r in pool.map(one, todo):
                results[r["job"]] = r
        except KeyboardInterrupt:
            swarm.stop_all()
            raise
    return [results[j.id] for j in jobs]


def gate_dir(d: Path) -> Path:
    """Where the gates compile each agent's module: a scratch folder inside the cycle's own.

    Absolute, because Lean runs in the library's folder: a relative path would not reach the file.
    """
    return (d / "gate").resolve()


def target_pin(target: str, cycle: str = "") -> Pin | None:
    """The statement and checks a target semagram already pins, if it pins one.

    The theorem to prove is the semagram's first `lean:` name while it is unproved; once it is
    proved, a new proof gets a new name in the cycle's own namespace (`Semagram.C006.gauss_sum`).
    """
    path = swarm.SEMAGRAMS_DIR / f"{target}.sgm"
    if not (sgm.ID_RE.match(target) and path.exists()):
        return None
    s = sgm.load(path)
    if not s.statement:
        return None
    name = s.lean[0] if s.lean and s.status not in ("proved", "explained") else ""
    snake = target.replace("-", "_")
    name = name or f"Semagram.{cycle or 'Cycle'}.{snake if snake[0].isalpha() else 'n' + snake}"
    checks = [(c.name, c.expr) for c in s.checks]
    return Pin(s.statement, checks, name, "the target", s.headers.get("claim", ""))


def formalizer_pin(answer: str, job_id: str, work: Path) -> tuple[Pin | None, Gate]:
    """The formalizer's statement, checks, theorem name and definitions, if they pass the statement gate.

    `work` is the gate's scratch folder (`gate_dir`).
    """
    stated = None
    why = "the answer has no ```sgm block with a `statement:` line"
    for body in _blocks(answer, "sgm"):
        try:
            s = sgm.parse(body, "<formalizer>")
        except sgm.ParseError as e:
            why = "its semagram does not parse: " + "; ".join(p.message for p in e.problems[:4])
            continue
        if not s.statement:
            continue
        if not s.lean:
            why = "its semagram needs a `lean:` line naming the theorem the provers must prove"
            continue
        stated = s
        break
    if stated is None:
        return None, Gate(False, why)
    code = (_blocks(answer, "lean") or [""])[0]
    checks = [(c.name, c.expr) for c in stated.checks]
    g = gate.statement_gate(code, stated.statement, checks, stated.lean[0], work)
    if not g.ok:
        return None, g
    claim = stated.headers.get("claim", "")
    return Pin(stated.statement, checks, stated.lean[0], job_id, claim, g.judged), g


def save_pin(d: Path, pin: Pin) -> None:
    """Keep the pin in the cycle folder, where each prover's Lean check reads it."""
    paths.write_atomic(d / PINNED, json.dumps(asdict(pin), indent=1, ensure_ascii=False) + "\n")


def load_pin(d: Path) -> Pin | None:
    saved = d / PINNED
    if not saved.exists():
        return None
    data = json.loads(saved.read_text(encoding="utf-8"))
    return Pin(**{**data, "checks": [tuple(c) for c in data["checks"]]})


def gate_answer(answer: str, pin: Pin, work: Path) -> Gate:
    """The first Lean block in an answer that passes the proof gate, or why the last one failed."""
    g = Gate(False, "the answer has no ```lean block")
    for code in _blocks(answer, "lean"):
        g = gate.proof_gate(code, pin, work)
        if g.ok:
            break
    return g


# A line that opens or closes a scope, and one that starts a theorem, at the top level of a file.
SCOPE_RE = re.compile(r"^(namespace|(?:noncomputable[ \t]+)?section|mutual|end)\b[ \t]*(\S*)")
THEOREM_RE = re.compile(
    r"^(?:@\[[^\n]*?\][ \t]*)?(?:(?:private|protected)[ \t]+)*(?:theorem|lemma)[ \t]+([^\s:({\[]+)"
)


def top_theorems(code: str) -> list[str]:
    """The theorems a Lean file declares at the top level, by full name, read as text.

    Comments are removed first; each name is put under the namespaces open where it stands.
    """
    try:
        text = gate.strip_comments(code)
    except ValueError:
        return []
    opened: list[str] = []  # a namespace's name, or "" for a section or a `mutual` block
    names: list[str] = []
    for line in text.split("\n"):
        if m := SCOPE_RE.match(line):
            if m.group(1) == "end":
                opened = opened[:-1]
            else:
                opened.append(m.group(2) if m.group(1) == "namespace" else "")
        elif m := THEOREM_RE.match(line):
            prefix, name = ".".join(x for x in opened if x), m.group(1)
            full = f"{prefix}.{name}" if prefix and not name.startswith("_root_.") else name
            names += [full.removeprefix("_root_.")]
    return list(dict.fromkeys(names))


def partial_proofs(d: Path, job_ids: list[str], pin: Pin) -> list[dict]:
    """The provers' files that compiled cleanly but lack the pinned theorem, each with its own theorems.

    The gate refuses such a file, yet it may prove part of the claim, or all of it under another name
    (C010), so the report lists it for a person to read. `<job>.check.json` records which Lean blocks
    compiled with no `sorry` (`complete`); the formalizer's theorems are left out.
    """
    given = set(top_theorems(pin.defs))
    found = []
    for jid in job_ids:
        saved = d / f"{jid}.check.json"
        if not saved.exists():
            continue
        checked = json.loads(saved.read_text(encoding="utf-8")).get("lean", [])
        for code, check in zip(_blocks(_answer(d, jid), "lean"), checked, strict=False):
            names = [n for n in top_theorems(code) if n not in given]
            if check.get("complete") and names and pin.name not in names:
                found.append({"job": jid, "theorems": names})
                break
    return found


def defs_file(pin: Pin) -> str:
    """The formalizer's definitions as a Lean file, the way a prover should start its own."""
    body = re.sub(r"\n{3,}", "\n\n", "\n".join(x.rstrip() for x in pin.defs.split("\n")).strip("\n"))
    return "import Semagram\n" + (f"\n{body}\n" if body else "")


def pin_note(pin: Pin) -> str:
    lines = [
        "# The pinned statement",
        "",
        f"Prove it as `theorem {pin.name}`. Its statement must be exactly this proposition:",
        "",
        f"    {pin.statement}",
        "",
        f"It was pinned by {pin.source}. Checks that tie its definitions to the claim:",
        "",
        *[f"- `{cid}`: `{expr}`" for cid, expr in pin.checks],
        "",
        "# How the loop reads your file",
        "",
        "Start your file with the one below, exactly, then write your lemmas and the theorem. The loop "
        "removes comments and drops that copy of the definitions: it compiles them on their own, and "
        "your text as a module that imports them. Then a checker of its own reads both modules' "
        f"declarations, and Lean's kernel checks that `{pin.name}` proves the statement, as Lean "
        "read it after the definitions alone, on the standard axioms. So:",
        "",
        "- import only `Semagram` (or its modules); do not change or redefine the definitions below;",
        "- no `sorry`, `axiom`, `native_decide`, `unsafe`, `#eval`, `IO`, macros, `notation` or "
        "`syntax`; `set_option` only for `maxHeartbeats` or `maxRecDepth`; attributes like `@[simp]` "
        "are fine;",
        f"- declare `{pin.name}` at the top level, outside any `namespace`.",
        "",
        "```lean",
        defs_file(pin).rstrip(),
        "```",
    ]
    return "\n".join(lines)


def repair_job(job: swarm.Job, result: dict, round_no: int, opts: Options) -> swarm.Job:
    """The same job again, told why its answer was refused; one model up when the cycle escalates."""
    base = re.sub(r"-r\d+$", "", job.id)
    model = job.model
    if opts.escalate:
        used = result.get("model") or swarm.model_for(job, opts.model)
        model = LADDER.get(used, used)
    return swarm.Job(f"{base}-r{round_no}", job.role, job.angle, model)


# Why a job can stop before it answers.
STOPPED = {"timeout": "it ran out of time", "over budget": "it reached its share of the budget"}


def repair_note(gate: Gate, result: dict | None = None) -> str:
    if why := STOPPED.get((result or {}).get("status", "")):
        return "\n".join(
            [
                "# Your previous attempt",
                "",
                f"It stopped before it answered: {why}, so nothing it found was kept.",
                "",
                "Answer sooner this time. Write down the whole file as soon as you have a proof, and "
                "prefer a short argument to a long search.",
            ]
        )
    code = gate.code.rstrip() or "(no Lean block)"
    return "\n".join(
        [
            "# Your previous attempt, and what Lean said",
            "",
            f"Lean refused it: {gate.detail}",
            "",
            "```lean",
            code,
            "```",
            "",
            "Fix what Lean refused, and answer with the whole corrected file.",
        ]
    )


def restate_note(gate: Gate, answer: str) -> str:
    return "\n".join(
        [
            "# Your previous answer, and why the loop refused it",
            "",
            f"Refused: {gate.detail}",
            "",
            "Answer again in full, fixed. Your previous answer, as you wrote it:",
            "",
            _excerpt(answer, 3 * EXCERPT_CHARS),
        ]
    )


def second_proof_note(earlier: str) -> str:
    """What every job of a second-proof cycle is told: the target is proved, so clarity is the aim."""
    return "\n".join(
        [
            "# The target is already proved",
            "",
            f"An earlier proof exists: {earlier}",
            "",
            "So this cycle is not after a first proof. It is after a proof a person can follow: a picture, "
            "a named invariant, an argument that says why it holds. A generated certificate (cases checked "
            "by machine, or a general theorem fed machine-made tables) does not count, even when Lean "
            "accepts it.",
        ]
    )


CLARITY_QUESTION = "\n".join(
    [
        "# One more question: is it clearer?",
        "",
        "The target was proved before, as the note above says. Say whether this proof is clearer than "
        "that one, and why: what a person sees here that the earlier proof does not show. Here `keep` "
        "means correct *and* clearer. A correct proof that is no clearer gets `fix: <what would make it "
        "clearer>`, or `drop: no clearer than the earlier proof`.",
    ]
)


def start(target: str, opts: Options) -> Path:
    """A new cycle folder holding the target and the options; `drive` runs it."""
    d = swarm.next_cycle_dir()
    d.mkdir(parents=True)
    plan = {"target": target, "options": asdict(opts), "planned": time.strftime("%Y-%m-%dT%H:%M:%S")}
    paths.write_atomic(d / "cycle.json", json.dumps(plan, indent=1, ensure_ascii=False) + "\n")
    return d


def describe(target: str, opts: Options) -> str:
    """The stages and each job's model, without running anything (`cycle --dry-run`)."""
    stages = [
        ("novelty", [] if opts.second_proof else ["novelty"], "skipped: a second proof"),
        ("explore", [f"imaginer:{lens}" for lens in opts.lenses] + ["matcher", "interpolator"], ""),
        ("state", [] if target_pin(target) else ["formalizer"], "pinned by the target"),
        ("prove", [f"prover:{s}" for s in opts.strategies], ""),
        ("judge", ["critic"], ""),
        ("explain", ["explainer", "librarian"], ""),
    ]
    lines = [f"Cycle on {target}:"]
    for name, spec, skipped in stages:
        jobs = swarm.parse_job_spec(",".join(spec)) if spec else []
        listed = ", ".join(f"{j.id} ({swarm.model_for(j, opts.model)})" for j in jobs) or skipped
        lines.append(f"  {name:8} {listed}")
    climb = ", each one model up" if opts.escalate else ""
    lines.append(f"  repairs  up to {opts.repairs} round(s) while no proof passes{climb}")
    lines.append(f"  tries    each prover may run the gate on a file {swarm.LEAN_TRIES} times while it works")
    lines.append(f"  timeout  {opts.timeout_s:g} s a job")
    if opts.second_proof:
        lines.append(
            f"  second   a second proof, clearer than the earlier one: {_one_line(opts.second_proof)}"
        )
    if opts.budget_usd:
        share = "each job may spend an equal share of what is left"
        lines.append(f"  budget   ${opts.budget_usd:.2f} at API prices; {share}")
    return "\n".join(lines)


def _changed(
    options: dict, budget_usd: float | None, timeout_s: float | None, second_proof: str | None = None
) -> dict:
    new = {"budget_usd": budget_usd, "timeout_s": timeout_s, "second_proof": second_proof}
    return {**options, **{k: v for k, v in new.items() if v is not None}}


def describe_resume(
    d: Path, budget_usd: float | None = None, timeout_s: float | None = None, second_proof: str | None = None
) -> str:
    """What `cycle --resume` would do, without running anything (`--resume <dir> --dry-run`)."""
    plan = json.loads((d / "cycle.json").read_text(encoding="utf-8"))
    opts = Options(**_changed(plan["options"], budget_usd, timeout_s, second_proof))
    done = sorted(
        p.name.removesuffix(".result.json")
        for p in d.glob("*.result.json")
        if json.loads(p.read_text(encoding="utf-8")).get("status") == "ok"
    )
    lines = [
        describe(plan["target"], opts),
        f"  answered {len(done)} job(s), not run again: {', '.join(done) or 'none'}",
        f"  spent    ${spent(d):.2f} so far",
    ]
    if outcome := plan.get("summary", {}).get("outcome"):
        lines.append(f"  last run ended {outcome}")
    return "\n".join(lines)


def drive(d: Path, runner: Runner | None = None) -> dict:
    """Run, or resume, the cycle in `d` to its end: the outcome is in the returned summary.

    `runner` runs one job; by default `swarm.run_job`, a read-only Claude Code run.
    """
    runner = runner or swarm.run_job
    plan = json.loads((d / "cycle.json").read_text(encoding="utf-8"))
    target = plan["target"]
    opts = Options(**plan["options"])
    base_note = f"# A note from whoever started this cycle\n\n{opts.note}\n\n" if opts.note else ""
    if opts.second_proof:
        base_note += second_proof_note(opts.second_proof) + "\n\n"
    stages: list[dict] = []
    s: dict = {
        "target": target,
        "cycle": d.name,
        "stages": stages,
        "proofs": [],
        "verdict": "",
        "reasons": "",
        "second_proof": opts.second_proof,
    }

    def run(
        stage: str, jobs: list[swarm.Job], notes: dict[str, str], most_usd: float = 0.0
    ) -> list[dict] | None:
        pending = any(answered(d, j) is None for j in jobs)
        if pending and opts.budget_usd and spent(d) >= opts.budget_usd:
            s["stopped_before"] = stage
            return None
        results = run_jobs(d, stage, jobs, target, notes, opts, runner, most_usd)
        stages.append({"stage": stage, "jobs": [r["job"] for r in results], "gate": ""})
        return results

    def finish(outcome: str) -> dict:
        s["outcome"] = outcome
        s["spent_usd"] = spent(d)
        s["finished"] = time.strftime("%Y-%m-%dT%H:%M:%S")
        paths.write_atomic(
            d / "cycle.json", json.dumps({**plan, "summary": s}, indent=1, ensure_ascii=False) + "\n"
        )
        paths.write_atomic(d / "report.md", report(d, s))
        paths.write_atomic(d / "review.md", review(d, s))
        return s

    # novelty: has someone proved it already? A second proof knows they have, so it skips the scout.
    if opts.second_proof:
        stages.append({"stage": "novelty", "jobs": [], "gate": "skipped: a second proof"})
    else:
        scout = swarm.Job("novelty", "novelty", "")
        notes = {scout.id: base_note}
        for round_no in range(2):  # one restate round, while it gives no verdict
            stage = "novelty" if round_no == 0 else "novelty restated"
            looked = run(stage, [scout], notes, opts.budget_usd * NOVELTY_SHARE)
            if looked is None:
                return finish("budget")
            said = _answer(d, scout.id)
            verdict, detail = parse_novelty(said)
            stages[-1]["gate"] = verdict or "no verdict line"
            if verdict or round_no == 1:
                break
            scout = repair_job(scout, looked[0], 1, opts)
            notes = {scout.id: base_note + restate_note(Gate(False, NO_NOVELTY), said)}
        s["novelty"] = {"job": scout.id, "verdict": verdict, "detail": detail}
        if verdict == "settled":
            return finish("settled")

    # explore
    explore = swarm.parse_job_spec(
        ",".join([f"imaginer:{lens}" for lens in opts.lenses] + ["matcher", "interpolator"])
    )
    found_results = run("explore", explore, {j.id: base_note for j in explore})
    if found_results is None:
        return finish("budget")
    found = "# What the explorers found\n\n" + "\n\n".join(
        f"## {r['job']}\n\n{_excerpt(_answer(d, r['job']))}" for r in found_results
    )

    # state
    pin = target_pin(target, d.name)
    if pin is not None:
        g = gate.statement_gate("", pin.statement, pin.checks, pin.name, gate_dir(d))
        stages.append({"stage": "state", "jobs": [], "gate": f"pinned by the target; {g.detail}"})
        if not g.ok:
            return finish("unstated")
    else:
        job = swarm.Job("formalizer", "formalizer", "")
        notes = {job.id: base_note + found}
        for round_no in range(opts.repairs + 1):
            stated = run("state" if round_no == 0 else f"restate {round_no}", [job], notes)
            if stated is None:
                return finish("budget")
            answer = _answer(d, job.id)
            pin, g = formalizer_pin(answer, "the formalizer", gate_dir(d))
            stages[-1]["gate"] = g.detail
            if pin is not None:
                break
            job = repair_job(job, stated[0], round_no + 1, opts)
            notes = {job.id: base_note + found + "\n\n" + restate_note(g, answer)}
        if pin is None:
            return finish("unstated")
    s["statement"], s["pinned_by"], s["name"] = pin.statement, pin.source, pin.name
    save_pin(d, pin)
    s["checks"] = [c for c, _ in pin.checks]
    s["defs"] = defs_file(pin) if pin.defs.strip() else ""
    prove_note = base_note + pin_note(pin) + "\n\n" + found

    # prove, then repair while nothing has passed
    jobs = swarm.parse_job_spec(",".join(f"prover:{st}" for st in opts.strategies))
    notes = {j.id: prove_note for j in jobs}
    accepted: list[tuple[str, Gate]] = []
    tried: list[str] = []
    for round_no in range(opts.repairs + 1):
        results = run("prove" if round_no == 0 else f"repair {round_no}", jobs, notes)
        if results is None:
            return finish("budget")
        tried += [j.id for j in jobs]
        gates = [
            (j, r, gate_answer(_answer(d, j.id), pin, gate_dir(d)))
            for j, r in zip(jobs, results, strict=True)
        ]
        stages[-1]["gate"] = "; ".join(f"{j.id}: {g.detail}" for j, _, g in gates)
        accepted += [(j.id, g) for j, _, g in gates if g.ok]
        if accepted or round_no == opts.repairs:
            break
        jobs = [repair_job(j, r, round_no + 1, opts) for j, r, _ in gates]
        notes = {
            rj.id: prove_note + "\n\n" + repair_note(g, r) for rj, (_, r, g) in zip(jobs, gates, strict=True)
        }
    if not accepted:
        s["partials"] = partial_proofs(d, tried, pin)
        return finish("unproved")
    s["proofs"] = [{"job": jid, "name": g.name} for jid, g in accepted]
    for jid, g in accepted:
        paths.write_atomic(d / f"{jid}.proof.lean", g.judged)

    # judge, asking again while the critic gives no verdict
    proofs = "\n\n".join(
        f"From {jid}, as Lean judged it:\n\n```lean\n{g.judged.rstrip()}\n```" for jid, g in accepted
    )
    judge_note = base_note + pin_note(pin) + "\n\n# Proofs Lean accepted\n\n" + proofs
    critic = swarm.Job("critic", "critic", "")
    critic_note = judge_note + "".join(
        [
            f"\n\n{novelty_section(_answer(d, s['novelty']['job']))}" if s.get("novelty") else "",
            "\n\n" + CLARITY_QUESTION if opts.second_proof else "",
        ]
    )
    notes = {critic.id: critic_note}
    for round_no in range(opts.repairs + 1):
        judged = run("judge" if round_no == 0 else f"re-judge {round_no}", [critic], notes)
        if judged is None:
            return finish("budget")
        verdict = _answer(d, critic.id)
        s["verdict"], s["reasons"] = parse_verdict(verdict)
        stages[-1]["gate"] = s["verdict"] or "no verdict line"
        if s["verdict"] or round_no == opts.repairs:
            break
        critic = repair_job(critic, judged[0], round_no + 1, opts)
        notes = {critic.id: critic_note + "\n\n" + restate_note(Gate(False, NO_VERDICT), verdict)}
    if not s["verdict"]:
        return finish("unjudged")
    if s["verdict"] == "drop":
        return finish("dropped")

    # explain
    explain_note = "\n".join(
        [
            judge_note,
            "",
            "# The critic's answer",
            "",
            _excerpt(verdict),
            "",
            "# What your semagram must carry",
            "",
            "Where the critic asks for a fix to the claim or the explanation, make it. The statement, the "
            "checks and the proof stay exactly as Lean accepted them, so copy these lines as they are:",
            "",
            f"    lean: {pin.name}",
            f"    statement: {pin.statement}",
            *[f"    check {cid} : {expr}" for cid, expr in pin.checks],
        ]
    )
    explainer, librarian = swarm.Job("explainer", "explainer", ""), swarm.Job("librarian", "librarian", "")
    jobs, notes = [explainer, librarian], {"explainer": explain_note, "librarian": explain_note}
    for round_no in range(opts.repairs + 1):
        results = run("explain" if round_no == 0 else f"re-explain {round_no}", jobs, notes)
        if results is None:
            return finish("budget")
        g = explained(d, explainer.id, pin)
        stages[-1]["gate"] = g.detail
        if g.ok or round_no == opts.repairs:
            break
        previous = _answer(d, explainer.id)
        explainer = repair_job(explainer, results[0], round_no + 1, opts)
        jobs, notes = [explainer], {explainer.id: explain_note + "\n\n" + restate_note(g, previous)}
    return finish("proved")


NO_VERDICT = "the answer has no verdict: its first line must be `keep`, `fix` or `drop`, then the reasons"
NO_NOVELTY = (
    "the answer has no verdict: its first line must be `settled: <source and link>`, "
    "`partial: <what is known>` or `open: <where you looked>`, then the reasons"
)


def novelty_section(answer: str) -> str:
    """What the critic is told of the novelty scout's search, so it starts from there."""
    return "\n".join(
        [
            "# What the novelty scout found",
            "",
            "Before the cycle began, a scout searched the web for an earlier proof. It answered:",
            "",
            _excerpt(answer),
        ]
    )


def _normal(text: str) -> str:
    return " ".join(text.split())


def explained(d: Path, job_id: str, pin: Pin) -> Gate:
    """Check the explainer's semagram against the pin; save it as `draft.sgm` when it passes."""
    why = "the answer has no ```sgm block"
    pinned = sorted((cid, _normal(expr)) for cid, expr in pin.checks)
    for body in _blocks(_answer(d, job_id), "sgm"):
        try:
            s = sgm.parse(body, "<explainer>")
        except sgm.ParseError as e:
            why = "its semagram does not parse: " + "; ".join(p.message for p in e.problems[:4])
            continue
        if _normal(s.statement) != _normal(pin.statement):
            why = "its semagram pins a different statement from the one Lean accepted"
        elif sorted((c.name, _normal(c.expr)) for c in s.checks) != pinned:
            why = "its semagram's checks differ from the pinned ones: copy them as they are"
        elif pin.name not in s.lean:
            why = f"its semagram's `lean:` line does not name the proved theorem `{pin.name}`"
        else:
            paths.write_atomic(d / "draft.sgm", body.rstrip() + "\n")
            return Gate(
                True, f"the semagram `{s.id}` pins the same statement and checks, and names {pin.name}"
            )
    return Gate(False, why)


# ---------------------------------------------------------------- what a person reads


OUTCOMES = {
    "proved": "a proof of the pinned statement passed Lean's gate",
    "unproved": "no proof passed Lean's gate",
    "unstated": "no statement passed Lean's gate",
    "dropped": "a proof passed Lean's gate, and the critic dropped it",
    "unjudged": "a proof passed Lean's gate, and the critic gave no verdict",
    "budget": "the cycle stopped at its budget",
    "settled": "the novelty scout found an earlier proof, so the cycle spent nothing more",
}


def _where(d: Path) -> str:
    try:
        return d.resolve().relative_to(swarm.REPO).as_posix()
    except ValueError:
        return d.name


def next_budget(budget: float, spent_usd: float) -> float:
    """A budget that leaves room for at least the old budget again, whatever was overspent."""
    return round(max(2 * budget, spent_usd + budget), 2)


def report(d: Path, s: dict) -> str:
    plan = json.loads((d / "cycle.json").read_text(encoding="utf-8"))
    results = [json.loads(p.read_text(encoding="utf-8")) for p in sorted(d.glob("*.result.json"))]
    order = {st["stage"]: i for i, st in enumerate(s["stages"])}
    results.sort(key=lambda r: (order.get(r.get("stage", ""), 99), r["job"]))
    lines = [
        f"# Cycle {s['cycle']}: {s['target']}",
        "",
        f"**Outcome: {s['outcome']}**: {OUTCOMES[s['outcome']]}.",
    ]
    if s.get("stopped_before"):
        budget = plan["options"]["budget_usd"]
        lines.append(
            f"It stopped before the {s['stopped_before']} stage, having spent ${s['spent_usd']:.2f} of "
            f"${budget:.2f}. Resume it with a larger budget: `python -m semagram cycle --resume "
            f"{_where(d)} --budget {next_budget(budget, s['spent_usd']):g}`."
        )
    if n := s.get("novelty"):
        detail = f": {n['detail']}" if n["detail"] else ""
        said = f"says **{n['verdict']}**{detail}" if n["verdict"] else "gave no verdict"
        lines.append(f"The novelty scout {said}.")
    for p in s["proofs"]:
        lines.append(f"Lean accepted `{p['name']}` from {p['job']}.")
    if s.get("verdict"):
        lines.append(f"The critic says **{s['verdict']}**{': ' + s['reasons'] if s['reasons'] else ''}.")
    if s.get("second_proof"):
        lines += [
            "",
            "This is a **second proof**: the target was already proved, so the cycle aimed at a proof a "
            "person can follow, and the critic's `keep` means correct and clearer. The earlier proof, as the "
            "cycle was told:",
            "",
            f"> {_one_line(s['second_proof'])}",
        ]
    if s.get("statement"):
        lines += ["", f"Statement, pinned by {s['pinned_by']}: `{s['statement']}`"]
    lines += ["", "| stage | jobs | gate |", "|---|---|---|"]
    lines += [
        f"| {st['stage']} | {', '.join(st['jobs']) or '—'} | {_one_line(st['gate']) or '—'} |"
        for st in s["stages"]
    ]
    if n := s.get("novelty"):
        lines += [
            "",
            "## What the novelty scout found",
            "",
            f"Before the cycle began, the scout searched the web for an earlier proof (`{n['job']}.out.md`):",
            "",
            *[f"> {x}".rstrip() for x in _excerpt(_answer(d, n["job"])).splitlines()],
        ]
    if s.get("partials"):
        lines += [
            "",
            "## Partial proofs",
            "",
            f"No file proved `{s['name']}`, but these compiled with no `sorry` and declare theorems of their "
            "own. One may prove part of the claim, or all of it under another name. The gate takes only the "
            "pinned theorem, so read each beside the statement.",
            "",
            "| job | its theorems |",
            "|---|---|",
            *[
                f"| {p['job']} (`{p['job']}.out.md`) | {', '.join(f'`{n}`' for n in p['theorems'])} |"
                for p in s["partials"]
            ],
        ]
    if s.get("defs"):
        lines += [
            "",
            "## The definitions the statement reads",
            "",
            "The statement means what these say, so read them with it. Lean read them just before it, "
            "as below, with the comments removed.",
            "",
            "```lean",
            s["defs"].rstrip(),
            "```",
        ]
    lines += ["", "## Jobs", "", *swarm.job_table(results), "", swarm.spend_line(results), ""]
    provers = [r["job"] for r in results if r.get("stage", "").startswith(("prove", "repair"))]
    if provers:
        lines += [
            f"Each prover could run the gate on a file up to {swarm.LEAN_TRIES} times while it worked "
            "(`<job>.tries.jsonl`):",
            "",
            "| prover | tries | passed |",
            "|---|---|---|",
            *[_tries_row(jid, swarm.tries(d, jid)) for jid in provers],
            "",
        ]
    lines.append(
        "Every gate is mechanical: Lean compiled the file, the proof proves exactly the pinned statement on "
        "the standard axioms, and every check is true. Nothing here is in the library until a reviewed step "
        "copies it there and `verify-all` passes."
    )
    return "\n".join(lines) + "\n"


def _tries_row(job_id: str, tried: list[dict]) -> str:
    cap = " (all)" if len(tried) >= swarm.LEAN_TRIES else ""
    return f"| {job_id} | {len(tried)}{cap} | {sum(1 for t in tried if t.get('ok'))} |"


Step = tuple[str, str, list[str]]  # title, type, `Field: value` lines


def review(d: Path, s: dict) -> str:
    """Draft walkthrough steps for this cycle, in walkthroughs/README.md's format, numbered from 1."""
    where, target, outcome = _where(d), s["target"], s["outcome"]
    lead = _lead_steps(where, s)
    if outcome == "proved":
        names = ", ".join(f"`{n}`" for n in sorted({p["name"] for p in s["proofs"]}))
        fix = s["verdict"] == "fix"
        drafted = (d / "draft.sgm").exists()
        opened = "draft.sgm" if drafted else f"{s['proofs'][0]['job']}.proof.lean"
        if fix:
            why = f"My recommendation is **shelve it with the critic's fixes**: {_one_line(s['reasons'])}."
        elif s.get("second_proof"):
            why = "My recommendation is **shelve it**: Lean accepted the proof, and the critic found it "
            why += "clearer than the earlier one."
        else:
            why = "My recommendation is **shelve it**: Lean accepted the proof and the critic found "
            why += "nothing to fix."
        return _steps(
            [
                (
                    f"Cycle {s['cycle']}: {target}",
                    "check",
                    [
                        f"Open: {where}/report.md",
                        "Do: Read the statement beside the claim, with the definitions it reads, then the "
                        "critic's verdict.",
                        f"Expect: Lean accepted {names} as a proof of `{s['statement']}`, "
                        "and the statement says what the claim says.",
                        "Time: 3m",
                    ],
                ),
                (
                    f"Shelve {target}",
                    "approve",
                    [
                        f"Open: {where}/{opened}",
                        "Ask: Copy the proof into lean/Semagram/ and its semagram into semagrams/?",
                        f"Why: {why} It is marked proved only once `verify-all` passes for it."
                        + (
                            ""
                            if drafted
                            else " The explainer's semagram failed its gate: it needs rewriting."
                        ),
                        "Choice: shelve | Shelve it | the library grows by one checked result",
                        "Choice: hold | Hold it for another cycle | the proof waits in the cycle folder",
                        "Choice: drop | Drop it | nothing is kept",
                        "Time: 2m",
                    ],
                ),
            ],
            lead,
        )
    if outcome == "unjudged":
        return _steps(
            [
                (
                    f"The critic gave no verdict on {target}",
                    "choose",
                    [
                        f"Open: {where}/critic.out.md",
                        f"Ask: Lean accepted `{s['name']}`, but the critic answered without a verdict. "
                        "What should happen to it?",
                        "Why: My recommendation is **hold**: the proof is sound, but nobody has checked "
                        "that the statement is faithful to the claim or new.",
                        "Choice: hold | Hold it for another cycle | the proof waits in the cycle folder",
                        "Choice: shelve | Shelve it after reading the critic's answer | the library grows",
                        "Choice: drop | Drop it | nothing is kept",
                        "Time: 3m",
                    ],
                )
            ],
            lead,
        )
    if outcome == "dropped":
        return _steps(
            [
                (
                    f"The critic dropped {target}",
                    "check",
                    [
                        f"Open: {where}/critic.out.md",
                        "Do: Read the critic's reasons.",
                        f"Expect: {_one_line(s['reasons']) or 'a reason to drop it'}",
                        "Time: 3m",
                    ],
                )
            ],
            lead,
        )
    if outcome == "settled":
        found = s["novelty"]["detail"] or "see its answer"
        return _steps(
            [
                (
                    f"An earlier proof of {target}",
                    "choose",
                    [
                        f"Open: {where}/report.md",
                        f"Ask: The novelty scout found an earlier proof ({found}), so the cycle stopped "
                        "before it spent more. What should happen to the target?",
                        "Why: My recommendation is **list it**, once you have read the source: add it to "
                        "research/settled-elsewhere.json, so the ranking puts the entry last and `cycle` "
                        "refuses it without --second-proof. The scout is one agent's reading of the web.",
                        "Choice: list | Add the source to research/settled-elsewhere.json | the ranking and "
                        "`cycle` treat the entry as settled from now on",
                        "Choice: second | Run it again with --second-proof, saying what the earlier proof is "
                        "| about a cycle's cost; aims at a proof a person can follow",
                        "Choice: wrong | The scout is wrong: run it again with a --note saying why "
                        "| about a cycle's cost",
                        "Time: 3m",
                    ],
                )
            ],
            lead,
        )
    if outcome == "budget":
        return _steps(
            [
                (
                    f"Cycle {s['cycle']} stopped at its budget",
                    "approve",
                    [
                        f"Open: {where}/report.md",
                        f"Ask: Resume the cycle on {target}?",
                        "Why: My recommendation is **resume it**: it stopped before the "
                        f"{s['stopped_before']} stage, and the jobs that answered are not run again.",
                        "Choice: resume | Resume it with report.md's budget | spends up to that budget",
                        "Choice: stop | Leave it stopped | nothing more is spent",
                        "Time: 1m",
                    ],
                )
            ],
            lead,
        )
    return _steps(
        [
            (
                f"What next for {target}",
                "choose",
                [
                    f"Open: {where}/report.md",
                    f"Ask: The cycle ended {outcome}: {OUTCOMES[outcome]}. What should the loop do next?",
                    "Why: My recommendation is **retry**: a second cycle with two repair rounds that "
                    "climb to Opus sees what Lean refused this time.",
                    "Choice: retry | Run another cycle with --repairs 2 --escalate | about as much again",
                    "Choice: tree | Grow a proof tree for it in problems/ | slower; finds the missing lemma",
                    "Choice: park | Park it | nothing more is spent",
                    "Time: 2m",
                ],
            )
        ],
        lead,
    )


def _lead_steps(where: str, s: dict) -> list[Step]:
    """The steps that go before the outcome's own: a second proof's, and a partial proof's."""
    steps = []
    if s.get("second_proof"):
        steps.append(
            (
                f"A second proof of {s['target']}",
                "check",
                [
                    f"Open: {where}/report.md",
                    f"Do: Read what the cycle was told of the earlier proof: {s['second_proof']}",
                    "Expect: The cycle aimed at a proof a person can follow, not a first proof, so what it "
                    "found is worth keeping only if it is clearer than that one.",
                    "Time: 1m",
                ],
            )
        )
    if s.get("partials"):
        steps.append(_partial_step(where, s))
    return steps


def _partial_step(where: str, s: dict) -> Step:
    listed = "; ".join(f"{p['job']}: " + ", ".join(f"`{n}`" for n in p["theorems"]) for p in s["partials"])
    return (
        f"A partial proof of {s['target']}",
        "choose",
        [
            f"Open: {where}/{s['partials'][0]['job']}.out.md",
            f"Ask: No file proved `{s['name']}`, but these compiled cleanly with theorems of their own: "
            f"{listed}. Shelve what one of them proves, after a review?",
            "Why: My recommendation is **review it**: the gate takes only the pinned theorem, so a file that "
            "proves part of the claim, or all of it under another name, waits for a person. A reviewed step "
            "pins what it proves in a semagram of its own, and `verify-all` checks it again.",
            "Choice: review | Read it, then shelve what it proves as a partial result | a smaller result, "
            "pinned and checked again",
            "Choice: skip | Leave it in the cycle folder | nothing is kept",
            "Time: 4m",
        ],
    )


def _steps(steps: list[Step], lead: list[Step] | None = None) -> str:
    """The steps as walkthrough text, `lead` first."""
    out = []
    for n, (title, kind, fields) in enumerate([*(lead or []), *steps], start=1):
        out += [f"### {n}. {_one_line(title)} · {kind}", *[_one_line(f) for f in fields], ""]
    return "\n".join(out)


def resume(
    d: Path,
    budget_usd: float | None = None,
    timeout_s: float | None = None,
    runner: Runner | None = None,
    second_proof: str | None = None,
) -> dict:
    """Carry on a stopped cycle, optionally with a new budget, time limit for each job, or earlier proof.

    The jobs that answered are not run again, so only the jobs still to run hear of a second proof.
    """
    plan = json.loads((d / "cycle.json").read_text(encoding="utf-8"))
    if (options := _changed(plan["options"], budget_usd, timeout_s, second_proof)) != plan["options"]:
        plan["options"] = options
        paths.write_atomic(d / "cycle.json", json.dumps(plan, indent=1, ensure_ascii=False) + "\n")
    return drive(d, runner)
