"""The proof search, watched across cycles: what each open question of research/proof-search-plan.md
needs, counted from the cycle folders.

Most of the plan's questions cannot be answered by one pilot: whether a passing draft or a pooled
lemma ever makes a proof, whether provers use the skeleton check and whether its holes close, how much
of a prover's time is Lean's. Each is built and then watched. This module reads what the cycles
already log (`cycle.json`, `<job>.result.json`, `<job>.check.json`, `<job>.tries.jsonl`, the prompts,
`sketch.jsonl` and the merged sketches) and counts, for each cycle and for each arm (with and without
the sketch), what each question needs. It adds no logging of its own and spends nothing.

`python -m semagram monitor` writes `research/proof-search-monitor.md` and `.json`. The cycle folders
are git-ignored, so the page is a dated snapshot of the folders it was given, which it names.
"""

from __future__ import annotations

import json
import re
import statistics
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path

from . import cycle, drafts, paths, sketch, swarm, tree

PROVE_STAGES = ("prove", "repair")
LEAN_BLOCK = re.compile(r"```lean[^\n]*\n(.*?)```", re.S)
FROM_DRAFT = "a draft its `check_lean` passed"  # `cycle.judge_prover` marks such a proof so
CHECKPOINT = "This is the last file it checked"  # `drafts.checkpoint_note`
POOLED = "# Lemmas Lean has already checked in this cycle"  # `drafts.pool_note`


@dataclass
class Cycle:
    name: str
    target: str
    outcome: str
    sketched: bool  # the arm: the sketch stage ran (H25)
    spend: float = 0.0
    prove_spend: float = 0.0
    proofs: int = 0
    provers: int = 0
    timeouts: int = 0
    no_block: int = 0  # prover answers with no Lean block
    lean_lines: int = 0  # in the provers' answers
    refused_lines: int = 0  # in the answers of provers whose file did not pass
    prover_seconds: float = 0.0  # wall time of the jobs that logged Lean's time
    tries: int = 0
    lean_seconds: float = 0.0  # Lean's time on the tries that logged it
    try_seconds: list[float] = field(default_factory=list)
    skeletons: int = 0
    joined: int = 0
    holes: int = 0
    refuted_holes: int = 0
    from_drafts: int = 0  # proofs the gate took from a draft `check_lean` passed
    checkpoints: int = 0  # repair rounds that started from a stopped job's last draft
    pool_offered: int = 0  # repair rounds told of lemmas Lean passed in other jobs' tries
    pool_used: int = 0  # proofs that declare a lemma another job's clean draft held
    merged_steps: int = 0
    shared_steps: int = 0  # merged steps credited to two sketchers or more (P3's proxy)
    refuted_steps: list[dict] = field(default_factory=list)  # H26: each refuted step's two ranks


def _json(p: Path) -> dict:
    try:
        return json.loads(p.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}


def _lineage(job_id: str) -> str:
    return re.sub(r"-r\d+$", "", job_id)


def read_cycle(d: Path) -> Cycle:
    """One cycle folder, counted."""
    plan = _json(d / "cycle.json")
    s = plan.get("summary", {})
    opts = plan.get("options", {})
    target = " ".join(str(plan.get("target", "")).split())
    c = Cycle(
        d.name,
        target[:80] + ("…" if len(target) > 80 else ""),
        s.get("outcome", "not finished"),
        bool(opts.get("sketch_rounds")) or (d / sketch.LOG).exists(),
    )
    results = {p.name.removesuffix(".result.json"): _json(p) for p in sorted(d.glob("*.result.json"))}
    proved = {p["job"] for p in s.get("proofs", [])}
    c.proofs = len(proved)
    for jid, r in results.items():
        cost = float(r.get("spend", {}).get("cost_usd") or 0)
        c.spend += cost
        if not str(r.get("stage", "")).startswith(PROVE_STAGES):
            continue
        c.prove_spend += cost
        c.provers += 1
        c.timeouts += r.get("status") == "timeout"
        answer = (d / f"{jid}.out.md").read_text(encoding="utf-8") if (d / f"{jid}.out.md").exists() else ""
        blocks = LEAN_BLOCK.findall(answer)
        lines = sum(b.count("\n") for b in blocks)  # every line, blank ones too, as lean-timing.md counted
        c.no_block += r.get("status") == "ok" and not blocks
        c.lean_lines += lines
        c.refused_lines += 0 if jid in proved else lines
        tried = swarm.tries(d, jid)
        c.tries += len(tried)
        timed = [t["seconds"] for t in tried if "seconds" in t]
        if timed:
            c.lean_seconds += sum(timed)
            c.try_seconds += timed
            c.prover_seconds += float(r.get("seconds") or 0)
        plans = [t for t in tried if t.get("tool") == "skeleton"]
        c.skeletons += len(plans)
        c.joined += sum(1 for t in plans if t.get("joined"))
        c.holes += sum(int(t.get("holes") or 0) for t in plans)
        c.refuted_holes += sum(len(t.get("refuted") or []) for t in plans)
        prompt = d / f"{jid}.prompt.md"
        if prompt.exists():
            text = prompt.read_text(encoding="utf-8")
            c.checkpoints += CHECKPOINT in text
            c.pool_offered += POOLED in text
    for st in s.get("stages", []):
        if str(st.get("stage", "")).startswith(PROVE_STAGES):
            c.from_drafts += str(st.get("gate", "")).count(FROM_DRAFT)
    provers = [j for j, r in results.items() if str(r.get("stage", "")).startswith(PROVE_STAGES)]
    c.pool_used = _pool_used(d, proved, provers)
    c.merged_steps, c.shared_steps = _shared_steps(d)
    c.refuted_steps = [
        {"node": e["node"], "by_score": e.get("rank_by_score"), "written": e.get("rank_written")}
        for e in sketch.events(d)
        if e.get("event") == "step" and e.get("refuted")
    ]
    c.spend, c.prove_spend = round(c.spend, 2), round(c.prove_spend, 2)
    return c


def _pool_used(d: Path, proved: set[str], provers: list[str]) -> int:
    """Proofs that declare a theorem another lineage's clean draft held first: the pool, used."""
    used = 0
    for jid in proved:
        proof = d / f"{jid}.proof.lean"
        if not proof.exists():
            continue
        own = set(cycle.top_theorems(proof.read_text(encoding="utf-8")))
        others = {
            n
            for p in drafts.pool(d, [j for j in provers if _lineage(j) != _lineage(jid)], set())
            for n in p["theorems"]
        }
        used += bool(own & others)
    return used


def _shared_steps(d: Path) -> tuple[int, int]:
    """In the last merged sketch, how many steps, and how many the critic credited to several sketchers."""
    rounds = sorted(d.glob("sketch.r*.tree"))
    if not rounds:
        return 0, 0
    try:
        t = tree.parse(rounds[-1].read_text(encoding="utf-8"), rounds[-1].name)
    except tree.TreeError:
        return 0, 0
    steps = sketch.steps_of(t)
    return len(steps), sum(1 for n in steps if len(set(re.findall(r"sketcher-[\w-]+", n.by))) >= 2)


def folders(roots: list[Path]) -> list[Path]:
    """Every cycle folder under the roots, by name; a name met twice is read from the first root."""
    seen: dict[str, Path] = {}
    for root in roots:
        for d in sorted(root.glob("C[0-9][0-9][0-9]*")):
            if d.is_dir() and (d / "cycle.json").exists():
                seen.setdefault(d.name, d)
    return [seen[k] for k in sorted(seen)]


def _share(part: float, whole: float) -> str:
    return f"{part / whole:.0%}" if whole else "—"


def summarize(cycles: list[Cycle]) -> dict:
    """The counts each open question needs, over all the cycles and for each arm."""

    def arm(cs: list[Cycle]) -> dict:
        proofs = sum(c.proofs for c in cs)
        prove = sum(c.prove_spend for c in cs)
        return {
            "cycles": len(cs),
            "proved": sum(c.proofs > 0 for c in cs),
            "prove_spend": round(prove, 2),
            "prove_spend_per_proof": round(prove / proofs, 2) if proofs else None,
        }

    seconds = [x for c in cycles for x in c.try_seconds]
    total = {k: sum(getattr(c, k) for c in cycles) for k in (
        "spend", "prove_spend", "provers", "timeouts", "no_block", "lean_lines", "refused_lines",
        "prover_seconds", "tries", "lean_seconds", "skeletons", "joined", "holes", "refuted_holes",
        "from_drafts", "checkpoints", "pool_offered", "pool_used", "merged_steps", "shared_steps",
    )}  # fmt: skip
    refuted = [r for c in cycles for r in c.refuted_steps if r["by_score"] and r["written"]]
    return {
        "arms": {
            "sketch": arm([c for c in cycles if c.sketched]),
            "no sketch": arm([c for c in cycles if not c.sketched]),
        },
        "totals": {k: round(v, 2) if isinstance(v, float) else v for k, v in total.items()},
        "median_try_seconds": round(statistics.median(seconds), 1) if seconds else None,
        "h26": {
            "refuted_steps": len(refuted),
            "score_earlier": sum(1 for r in refuted if r["by_score"] < r["written"]),
            "written_earlier": sum(1 for r in refuted if r["by_score"] > r["written"]),
        },
    }


def _shown(p: Path) -> str:
    """A folder as the page names it: from the repository's root when it is inside it."""
    try:
        return p.resolve().relative_to(paths.root().resolve()).as_posix()
    except ValueError:
        return p.as_posix()


def watch(roots: list[Path]) -> dict:
    found = folders(roots)
    cycles = [read_cycle(d) for d in found]
    return {
        "made": time.strftime("%Y-%m-%d"),
        "folders": sorted({_shown(d.parent) for d in found}),
        "cycles": [asdict(c) for c in cycles],
        "summary": summarize(cycles),
    }


def report(data: dict) -> str:
    """The monitor as a page: each question's standing first, then every cycle."""
    s, t = data["summary"], data["summary"]["totals"]
    cs = data["cycles"]
    names = f"{cs[0]['name']} to {cs[-1]['name']}" if cs else "none"
    h26 = s["h26"]
    median = s["median_try_seconds"]

    def arm_line(key: str) -> str:
        a = s["arms"][key]
        per = f"${a['prove_spend_per_proof']:.2f}" if a["prove_spend_per_proof"] is not None else "—"
        return f"| {key} | {a['cycles']} | {a['proved']} | ${a['prove_spend']:.2f} | {per} |"

    lean_time = _share(t["lean_seconds"], t["prover_seconds"])
    questions = [
        (
            "H25: the sketch arm's prove spend per proof",
            "the arms below",
            "at least 30% less than without it, and no fewer proofs",
        ),
        (
            "Waste: Lean lines in the answers the gate refused",
            f"{t['refused_lines']} of {t['lean_lines']} ({_share(t['refused_lines'], t['lean_lines'])})",
            "falls as drafts, the pool and skeletons are used",
        ),
        (
            "Checkpoints: repair rounds that started from a stopped job's last draft",
            f"{t['checkpoints']} (of {t['timeouts']} timeouts, {t['no_block']} answers with no Lean block)",
            "a round started from a checkpoint that passes",
        ),
        (
            "Drafts: proofs taken from a draft `check_lean` passed",
            str(t["from_drafts"]),
            "any: each is a proof the loop used to lose",
        ),
        (
            "Pool: repair rounds told of other jobs' lemmas / proofs that use one",
            f"{t['pool_offered']} / {t['pool_used']}",
            "proofs that use a pooled lemma, over a dozen cycles",
        ),
        (
            "P4: skeletons checked / joined; their holes / refuted on small cases",
            f"{t['skeletons']} / {t['joined']}; {t['holes']} / {t['refuted_holes']}",
            "provers reach for it, and joined skeletons end in proofs",
        ),
        (
            "P5: Lean's share of the time of the provers that logged it",
            f"{lean_time} over {t['tries']} tries; median try {median if median is not None else '—'} s",
            "the part of a try that is Lean starting, before a warm Lean is weighed",
        ),
        (
            "P3: merged sketch steps credited to two sketchers or more",
            f"{t['shared_steps']} of {t['merged_steps']}",
            "the board stays dropped while this is low",
        ),
        (
            "H26: refuted steps the score put earlier / later than the order written",
            f"{h26['score_earlier']} / {h26['written_earlier']} of {h26['refuted_steps']}",
            "ten refuted steps before it is read",
        ),
    ]
    where = ", ".join(f"`{f}`" for f in data["folders"]) or "none"
    lines = [
        "# The proof search, watched",
        "",
        f"*Generated by `python -m semagram monitor` on {data['made']} from the cycle folders in {where} "
        f"({names}). The folders are git-ignored; this page is the snapshot. What each line is for is in "
        "[proof-search-plan.md](proof-search-plan.md).*",
        "",
        "## Where each question stands",
        "",
        "| Question | Count so far | Watching for |",
        "|---|---|---|",
        *[f"| {q} | {n} | {w} |" for q, n, w in questions],
        "",
        "## The two arms (H25)",
        "",
        "| Arm | Cycles | Proved | Prove spend | Per proof |",
        "|---|---|---|---|---|",
        arm_line("sketch"),
        arm_line("no sketch"),
        "",
        "## Every cycle",
        "",
        "| Cycle | Sketch | Outcome | Spend | Prove | Provers | Timed out | No Lean block "
        "| Lean lines (refused) | Tries | Skeletons (joined) | Drafts used | Target |",
        "|---|---|---|---|---|---|---|---|---|---|---|---|---|",
    ]
    for c in cs:
        lines.append(
            f"| {c['name']} | {'yes' if c['sketched'] else 'no'} | {c['outcome']} | ${c['spend']:.2f} | "
            f"${c['prove_spend']:.2f} | {c['provers']} | {c['timeouts']} | {c['no_block']} | "
            f"{c['lean_lines']} ({c['refused_lines']}) | {c['tries']} | {c['skeletons']} ({c['joined']}) | "
            f"{c['from_drafts'] + c['pool_used']} | {c['target']} |"
        )
    lines += [
        "",
        "Spend is at API prices, as each job reported it; a job that timed out reported none, so the prove "
        'spend of a cycle with timeouts is a floor. "Drafts used" counts proofs taken from a passing draft '
        "and proofs that use a pooled lemma.",
    ]
    return "\n".join(lines) + "\n"


def write(data: dict, out: Path | None = None) -> Path:
    out = out or paths.root() / "research" / "proof-search-monitor.md"
    paths.write_atomic(out.with_suffix(".json"), json.dumps(data, indent=1, ensure_ascii=False) + "\n")
    paths.write_atomic(out, report(data))
    return out
