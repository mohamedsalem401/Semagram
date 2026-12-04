"""Parked notes: the maintainer's ideas, kept in `notes/` and published with the next commit.

The Notes page has a box. What is typed there is a draft, saved as it changes to the git-ignored
`.semagram/notes-draft.json`, and nobody acts on a draft. *Park it* turns the draft into
`notes/YYYY-MM-DD-<slug>.md` after the same privacy scan that published answers get. A loop
session reads the parked notes that have no outcome yet, acts on them, and appends a
`## What came of it` section, which the page shows under the note.
"""

from __future__ import annotations

import contextlib
import json
import os
import re
import threading
import time

from . import paths, privacy

OUTCOME_HEADING = "## What came of it"
MAX_CHARS = 20_000
HEADING_RE = re.compile(r"^#{1,6}\s+(.*)$")
_park_lock = threading.Lock()


def _draft_path():
    return paths.state() / "notes-draft.json"


def read_draft() -> str:
    try:
        return str(json.loads(_draft_path().read_text(encoding="utf-8")).get("text", ""))
    except (FileNotFoundError, json.JSONDecodeError, UnicodeDecodeError):
        return ""


def save_draft(text: str) -> dict:
    text = str(text)
    if len(text) > MAX_CHARS:
        raise ValueError(f"a note is at most {MAX_CHARS} characters; this one has {len(text)}")
    saved = time.strftime("%Y-%m-%dT%H:%M:%S")
    paths.write_atomic(_draft_path(), json.dumps({"text": text, "saved": saved}, ensure_ascii=False))
    return {"saved": saved}


def _split(text: str) -> tuple[str, str]:
    """The note itself, and what came of it (empty until the loop has acted)."""
    body, _, outcome = text.partition(OUTCOME_HEADING)
    return body, outcome.strip()


def _body_lines(body: str) -> list[str]:
    """The note's own lines, without headings."""
    return [ln.strip() for ln in body.splitlines() if ln.strip() and not HEADING_RE.match(ln.strip())]


def describe(name: str, text: str) -> dict:
    """What the page shows for one note: its date, a title, an excerpt and what came of it."""
    body, outcome = _split(text.lstrip("\ufeff"))
    headings = (m.group(1).strip() for ln in body.splitlines() if (m := HEADING_RE.match(ln.strip())))
    heading = next(headings, "")
    lines = _body_lines(body)
    # Without a heading the first line is the title, so the excerpt starts after it.
    excerpt = " ".join(lines if heading else lines[1:])
    m = re.match(r"(\d{4}-\d{2}-\d{2})", name)
    return {
        "file": f"notes/{name}",
        "date": m.group(1) if m else "",
        "title": heading or (lines[0][:80] if lines else name),
        "excerpt": excerpt[:240] + ("…" if len(excerpt) > 240 else ""),
        "outcome": outcome,
    }


def list_notes() -> list[dict]:
    """Every note in `notes/`, newest first: by the date in its name, then by when it was written."""
    folder = paths.notes()
    if not folder.exists():
        return []
    files = [p for p in folder.glob("*.md") if p.name.lower() != "readme.md"]

    def newest(p):
        m = re.match(r"(\d{4}-\d{2}-\d{2})", p.name)
        return (m.group(1) if m else "", p.stat().st_mtime, p.name)

    return [
        describe(p.name, p.read_text(encoding="utf-8-sig", errors="replace"))
        for p in sorted(files, key=newest, reverse=True)
    ]


def slug(text: str) -> str:
    """A file name from the note's first real line: up to six lowercase words."""
    lines = _body_lines(_split(text)[0])
    words = re.findall(r"[a-z0-9]+", (lines[0] if lines else "").lower())
    return "-".join(words[:6])[:60].strip("-") or "note"


def _create(base: str, text: str) -> str:
    """Write a new file `notes/<base>.md`, or `<base>-2.md` and so on: never over an existing one."""
    folder = paths.notes()
    folder.mkdir(parents=True, exist_ok=True)
    n = 1
    while True:
        name = f"{base}.md" if n == 1 else f"{base}-{n}.md"
        try:
            fd = os.open(folder / name, os.O_WRONLY | os.O_CREAT | os.O_EXCL)
        except FileExistsError:
            n += 1
            continue
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        return name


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
    with _park_lock:
        name = _create(f"{time.strftime('%Y-%m-%d')}-{slug(text)}", text + "\n")
    # The note is written; clearing the draft is a courtesy, and a failure must not undo the park.
    with contextlib.suppress(OSError):
        save_draft("")
    return {"file": f"notes/{name}", "notes": list_notes()}
