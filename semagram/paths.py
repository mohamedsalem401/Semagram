"""Where the loop's files live.

The code always runs from this repository, but its *data* — semagrams, walkthroughs, answers,
private notes and the working state — can live elsewhere. `SEMAGRAM_ROOT` points at another copy,
so a check or a demo never touches the maintainer's real answers:

    SEMAGRAM_ROOT=/tmp/semagram-scratch python -m semagram serve --port 47945

The Lean project and its cache stay with the code (`semagram/lean.py`), because they are part of
what the code is, not of what the maintainer wrote.
"""

from __future__ import annotations

import os
import tempfile
import time
from pathlib import Path

CODE = Path(__file__).resolve().parent.parent


def root() -> Path:
    env = os.environ.get("SEMAGRAM_ROOT")
    return Path(env).resolve() if env else CODE


def semagrams() -> Path:
    return root() / "semagrams"


def walkthroughs() -> Path:
    return root() / "walkthroughs"


def answers() -> Path:
    return root() / "answers"


def private() -> Path:
    return root() / "private"


def notes() -> Path:
    return root() / "notes"


def state() -> Path:
    """Git-ignored working state: drafts, caches, cycles."""
    return root() / ".semagram"


def write_atomic(path: Path, text: str) -> None:
    """Write to a temporary file, then rename it into place: a crash never leaves half a file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        # On Windows the rename fails while another process (a reader, the indexer, an
        # antivirus) has the target open; that lasts milliseconds, so try a few times.
        for attempt in range(10):
            try:
                os.replace(tmp, path)
                return
            except PermissionError:
                if attempt == 9:
                    raise
                time.sleep(0.02 * (attempt + 1))
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
