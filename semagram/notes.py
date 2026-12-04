"""Parked notes: the maintainer's ideas, kept in `notes/` and published with the next commit.

The Notes page has a box. What is typed there is a draft, saved as it changes to the git-ignored
`.semagram/notes-draft.json`, and nobody acts on a draft. *Park it* turns the draft into
`notes/YYYY-MM-DD-<slug>.md` after the same privacy scan that published answers get. A loop
session reads the parked notes that have no outcome yet, acts on them, and appends a
`## What came of it` section, which the page shows under the note.
"""

from __future__ import annotations

import json
import re
import time

from . import paths, privacy

OUTCOME_HEADING = "## What came of it"
MAX_CHARS = 20_000


def _draft_path():
    return paths.state() / "notes-draft.json"


def read_draft() -> str:
    try:
        return str(json.loads(_draft_path().read_text(encoding="utf-8")).get("text", ""))
    except (FileNotFoundError, json.JSONDecodeError):
        return ""


def save_draft(text: str) -> dict:
    text = str(text)[:MAX_CHARS]
    saved = time.strftime("%Y-%m-%dT%H:%M:%S")
    paths.write_atomic(_draft_path(), json.dumps({"text": text, "saved": saved}, ensure_ascii=False))
    return {"saved": saved}


def _body_lines(text: str) -> list[str]:
    """The note's own lines: no headings, no outcome section."""
    body = text.split(OUTCOME_HEADING, 1)[0]
    return [ln.strip() for ln in body.splitlines() if ln.strip() and not ln.lstrip().startswith("#")]


def describe(name: str, text: str) -> dict:
    """What the page shows for one note: its date, a title, an excerpt and what came of it."""
    heading = next((ln.lstrip("# ").strip() for ln in text.splitlines() if ln.startswith("#")), "")
    lines = _body_lines(text)
    # Without a heading the first line is the title, so the excerpt starts after it.
    excerpt = " ".join(lines if heading else lines[1:])
    outcome = text.split(OUTCOME_HEADING, 1)[1].strip() if OUTCOME_HEADING in text else ""
    m = re.match(r"(\d{4}-\d{2}-\d{2})", name)
    return {
        "file": f"notes/{name}",
        "date": m.group(1) if m else "",
        "title": heading or (lines[0][:80] if lines else name),
        "excerpt": excerpt[:240] + ("…" if len(excerpt) > 240 else ""),
        "outcome": outcome,
    }


def list_notes() -> list[dict]:
    """Every note in `notes/`, newest first."""
    folder = paths.notes()
    if not folder.exists():
        return []
    files = sorted((p for p in folder.glob("*.md") if p.name.lower() != "readme.md"), reverse=True)
    return [describe(p.name, p.read_text(encoding="utf-8")) for p in files]


def slug(text: str) -> str:
    """A file name from the note's first real line: up to six lowercase words."""
    lines = _body_lines(text)
    words = re.findall(r"[a-z0-9]+", (lines[0] if lines else "").lower())
    return "-".join(words[:6])[:60].strip("-") or "note"


def park(text: str) -> dict:
    """Publish a note into `notes/`. Refuses empty text and anything that looks private."""
    text = str(text).strip()
    if not text:
        raise ValueError("the note is empty")
    if len(text) > MAX_CHARS:
        raise ValueError(f"a note is at most {MAX_CHARS} characters")
    hits = privacy.scan_text(text, "the note", privacy.load_patterns())
    if hits:
        raise privacy.PrivacyRefusedError(hits)
    base = f"{time.strftime('%Y-%m-%d')}-{slug(text)}"
    target = paths.notes() / f"{base}.md"
    n = 2
    while target.exists():
        target = paths.notes() / f"{base}-{n}.md"
        n += 1
    paths.write_atomic(target, text + "\n")
    save_draft("")
    return {"file": f"notes/{target.name}", "notes": list_notes()}
