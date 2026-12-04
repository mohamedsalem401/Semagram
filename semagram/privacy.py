"""Keep private information out of the public repository.

Semagram is built in public: the loop, the walkthroughs, the answers and the notes are all
committed. What is not committed is anything personal about the people running it. This module
is the guard that makes that rule hold without anyone having to remember it:

- `private/` is git-ignored. Personal notes, contact details, account names and anything a
  walkthrough answer needs but the public should not see go there.
- `private/patterns.txt` (also ignored) lists words that must never appear in a commit: a real
  name, a city, an employer. One per line; `#` starts a comment; matching ignores case.
- Built-in patterns catch the usual leaks: email addresses, phone numbers, home-folder paths,
  and tokens that look like API keys.

`python -m semagram privacy-scan` checks the files staged for commit; the pre-commit hook
(`python -m semagram hooks install`) runs it before every commit and refuses on a hit.
"""

from __future__ import annotations

import contextlib
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PRIVATE_PATTERNS = REPO / "private" / "patterns.txt"

ALLOWED_EMAIL_DOMAINS = ("users.noreply.github.com", "example.com", "example.org", "anthropic.com")

BUILTIN = {
    "email address": re.compile(r"\b[A-Za-z0-9._%+-]+@([A-Za-z0-9-]+\.)+[A-Za-z]{2,}\b"),
    "phone number": re.compile(r"(?<![\w.])\+\d[\d \-]{8,}\d\b"),
    "home folder path": re.compile(
        r"(?i)\b(?:[A-Z]:[\\/]+Users[\\/]+|/home/|/Users/)(?!runner\b|<)[A-Za-z0-9._-]+"
    ),
    "API key or token": re.compile(
        r"\b(?:sk-ant-[A-Za-z0-9_-]{10,}|sk-[A-Za-z0-9]{20,}|gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16})\b"
    ),
}

SKIP_SUFFIXES = (".png", ".jpg", ".jpeg", ".gif", ".ico", ".olean", ".ilean", ".zst", ".zip")


@dataclass
class Hit:
    path: str
    line: int
    kind: str
    text: str

    def __str__(self) -> str:
        return f"{self.path}:{self.line}: {self.kind}: {self.text}"


class PrivacyRefusedError(Exception):
    """Text meant for publishing holds something that looks private; nothing was written."""

    def __init__(self, hits: list[Hit]):
        super().__init__(f"{len(hits)} possible private detail(s) in text meant to be public")
        self.hits = hits


def load_patterns(path: Path = PRIVATE_PATTERNS) -> list[re.Pattern[str]]:
    if not path.exists():
        return []
    out = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        word = raw.split("#", 1)[0].strip()
        if word:
            out.append(re.compile(re.escape(word), re.I))
    return out


def scan_text(text: str, path: str, personal: list[re.Pattern[str]] | None = None) -> list[Hit]:
    hits: list[Hit] = []
    personal = personal or []
    for i, line in enumerate(text.splitlines(), start=1):
        for kind, rx in BUILTIN.items():
            for m in rx.finditer(line):
                found = m.group(0)
                if kind == "email address" and found.lower().endswith(ALLOWED_EMAIL_DOMAINS):
                    continue
                hits.append(Hit(path, i, kind, _redact(found)))
        for rx in personal:
            if rx.search(line):
                hits.append(Hit(path, i, "a word from private/patterns.txt", _redact(rx.pattern)))
    return hits


def _redact(s: str) -> str:
    """Never print the secret in full, even in our own error message."""
    s = s.replace("\\", "")
    return s if len(s) <= 4 else s[:2] + "*" * (len(s) - 4) + s[-2:]


def _git(*args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=REPO, capture_output=True, text=True, encoding="utf-8", check=True
    ).stdout


def staged_files() -> list[str]:
    out = _git("diff", "--cached", "--name-only", "--diff-filter=ACMR", "-z")
    return [p for p in out.split("\0") if p]


def tracked_files() -> list[str]:
    return [p for p in _git("ls-files", "-z").split("\0") if p]


def staged_text(path: str) -> str:
    """The staged version of a file, which is what the commit will contain."""
    return _git("show", f":{path}")


def scan(paths: list[str], staged: bool) -> list[Hit]:
    personal = load_patterns()
    hits: list[Hit] = []
    for p in paths:
        if p.startswith("private/") or p.lower().endswith(SKIP_SUFFIXES):
            continue
        try:
            text = staged_text(p) if staged else (REPO / p).read_text(encoding="utf-8")
        except (UnicodeDecodeError, subprocess.CalledProcessError, FileNotFoundError):
            continue
        hits.extend(scan_text(text, p, personal))
    return hits


HOOK = """#!/bin/sh
# Installed by `python -m semagram hooks install`. Refuses a commit that would publish private details.
exec python -m semagram privacy-scan --staged
"""


def install_hook() -> Path:
    hooks = REPO / ".git" / "hooks"
    hooks.mkdir(parents=True, exist_ok=True)
    target = hooks / "pre-commit"
    target.write_text(HOOK, encoding="utf-8", newline="\n")
    with contextlib.suppress(OSError):
        target.chmod(0o755)
    return target
