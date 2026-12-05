"""What a prover's Lean tries leave behind: every file it checked, and the lemmas Lean passed.

`leantool.check` saves each file a prover sends to its Lean check as `drafts/<job>/<k>.lean`, and
logs the try in `<job>.tries.jsonl` with how long Lean took and whether the file compiled cleanly.
So nothing a job checked is lost with the job:

- a job that runs out of time, or answers with no Lean block, hands its last draft to its repair
  round (`checkpoint_note`): nine jobs of C004 to C015 timed out, and their repair rounds started
  from nothing;
- a draft that `check_lean` passed is judged again by the stage's gate when the job's answer is not
  a proof (`passed`), so a job that found a proof and then ran out of time still counts;
- the theorems of every draft that compiled cleanly, though it lacked the pinned theorem, are
  offered to the next round's jobs, whoever wrote them (`pool`, `pool_note`).

None of it is trusted. The gate judges every file again where it is used, so a draft or a pooled
lemma is something to read and copy, never something the gate accepts on its own.
"""

from __future__ import annotations

from pathlib import Path

from . import paths, swarm

FOLDER = "drafts"
CHECK = "check_lean"  # the tool whose passing tries are proofs; a skeleton's are plans
POOL_SHOWN = 40  # theorem names listed per draft in the note; the file itself holds them all


def save(d: Path, job_id: str, n: int, code: str, suffix: str = ".lean") -> str:
    """Keep the job's n-th try as it was sent; its path from the cycle folder, with `/`."""
    path = d / FOLDER / job_id / f"{n:02}{suffix}"
    paths.write_atomic(path, code)
    return path.relative_to(d).as_posix()


def kept(d: Path, job_id: str) -> list[tuple[str, dict]]:
    """Each try of the job whose draft is still on disk, oldest first: its text and its log entry."""
    out = []
    for entry in swarm.tries(d, job_id):
        draft = d / entry.get("draft", "")
        if entry.get("draft") and draft.is_file():
            out.append((draft.read_text(encoding="utf-8"), entry))
    return out


def last(d: Path, job_id: str) -> tuple[str, dict] | None:
    """The job's newest draft, with what Lean said about it, or None when it never ran the check."""
    every = kept(d, job_id)
    return every[-1] if every else None


def passed(d: Path, job_id: str) -> list[str]:
    """The drafts `check_lean` passed, newest first: each may be the job's proof though its answer is not."""
    proofs = [code for code, e in kept(d, job_id) if e.get("ok") and e.get("tool", CHECK) == CHECK]
    return proofs[::-1]


def pool(d: Path, job_ids: list[str], given: set[str]) -> list[dict]:
    """For each job, its newest draft that compiled cleanly with theorems of its own (not in `given`).

    A clean compile means Lean and its kernel passed every declaration (`gate.Gate.compiled`), so each
    theorem in the file is proved, whether or not the file proved the pinned statement.
    """
    found = []
    for jid in job_ids:
        for _code, entry in reversed(kept(d, jid)):
            names = [n for n in entry.get("theorems", []) if n not in given]
            if entry.get("compiled") and names:
                found.append({"job": jid, "draft": entry["draft"], "theorems": names})
                break
    return found


def pool_note(d: Path, found: list[dict]) -> str:
    """What the next round is told about the lemmas Lean has already passed in this cycle."""
    if not found:
        return ""
    where = d.resolve().as_posix()
    lines = [
        "# Lemmas Lean has already checked in this cycle",
        "",
        "Each file below compiled cleanly in an earlier `check_lean` try, so every theorem in it is "
        "proved; it lacked only the pinned theorem. Read the file, and copy into your own file any "
        "lemma you use, with its proof and the namespace it sits in: the gate checks your file again "
        "as a whole, so nothing is taken on trust.",
        "",
    ]
    for p in found:
        names = p["theorems"][:POOL_SHOWN]
        more = f" and {len(p['theorems']) - len(names)} more" if len(p["theorems"]) > len(names) else ""
        lines.append(f"- `{where}/{p['draft']}` ({p['job']}): " + ", ".join(f"`{n}`" for n in names) + more)
    return "\n".join(lines)


def checkpoint_note(code: str, entry: dict, why: str) -> str:
    """A stopped or blockless job's last draft, handed to its repair round with what Lean said of it."""
    why_not = entry.get("error") or "no reason was kept"
    said = "Lean passed it" if entry.get("ok") else f"Lean refused it: {why_not}"
    return "\n".join(
        [
            "# Your previous attempt",
            "",
            f"{why} This is the last file it checked with `check_lean` (try {entry.get('n', '?')}); {said}.",
            "",
            "```lean",
            code.rstrip(),
            "```",
            "",
            "Start from it rather than from nothing, and answer with the whole file as soon as it passes.",
        ]
    )
