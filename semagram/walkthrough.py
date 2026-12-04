"""Walkthroughs: read `walkthroughs/S<n>.md`, keep a draft of the answers, and publish them.

A walkthrough is a short review, one step at a time (format: walkthroughs/README.md). This module
is everything the window needs besides drawing:

- `parse` turns the Markdown into steps, and reports every problem with its line;
- a **draft** of the answers is saved on every change to `.semagram/walkthroughs/S<n>.json`
  (git-ignored), so closing the window loses nothing;
- `finish` publishes the answers to `answers/S<n>.md` (for people) and `answers/S<n>.json` (for
  the loop), and moves private notes to `private/answers/S<n>.md`. It refuses when a public
  answer looks like it holds a private detail (`semagram/privacy.py`).
"""

from __future__ import annotations

import json
import os
import re
import tempfile
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path

from . import paths, privacy

STEP_TYPES = ("check", "choose", "approve", "form", "feedback")
FIELDS = ("Open", "Do", "Expect", "Ask", "Why", "Choice", "Field", "Concepts", "Time")
ID_RE = re.compile(r"^S\d+$")

# What a step's answer can be. `pending` is never stored: a step without an entry is pending.
STATUSES = ("done", "flagged", "answered", "skipped")


@dataclass
class Choice:
    key: str
    label: str
    tradeoff: str
    recommended: bool


@dataclass
class FormField:
    key: str
    label: str
    default: str


@dataclass
class Step:
    n: int
    title: str
    type: str
    open: str = ""
    do: str = ""
    expect: str = ""
    ask: str = ""
    why: str = ""
    choices: list[Choice] = field(default_factory=list)
    fields: list[FormField] = field(default_factory=list)
    concepts: list[str] = field(default_factory=list)
    time: str = ""
    line: int = 0


@dataclass
class Walkthrough:
    id: str
    title: str
    time: str
    intro: str
    steps: list[Step]

    def to_json(self) -> dict:
        return asdict(self)


@dataclass
class Problem:
    path: str
    line: int
    message: str

    def __str__(self) -> str:
        return f"{self.path}:{self.line}: {self.message}" if self.line else f"{self.path}: {self.message}"


class ParseError(Exception):
    def __init__(self, problems: list[Problem]):
        super().__init__("\n".join(str(p) for p in problems))
        self.problems = problems


TITLE_RE = re.compile(r"^#\s+(S\d+)\s+[—-]\s+(.+?)\s*$")
STEP_RE = re.compile(r"^###\s+(\d+)\.\s+(.+?)\s+·\s+(\w+)\s*$")
FIELD_RE = re.compile(r"^([A-Z][a-z]+):\s*(.*)$")


def parse(text: str, path: str = "<text>") -> Walkthrough:
    problems: list[Problem] = []
    lines = text.replace("\r\n", "\n").split("\n")

    def bad(line: int, message: str) -> None:
        problems.append(Problem(path, line, message))

    m = TITLE_RE.match(lines[0]) if lines else None
    if not m:
        raise ParseError([Problem(path, 1, "the first line must be `# S<n> — <title>`")])
    wid, title = m.group(1), m.group(2)
    total = ""
    intro: list[str] = []
    steps: list[Step] = []
    in_steps = False
    current: Step | None = None

    for i, raw in enumerate(lines[1:], start=2):
        line = raw.rstrip()
        if not in_steps:
            if line.startswith("Time:") and not total:
                total = line[5:].strip()
            elif line.strip() == "## Steps":
                in_steps = True
            else:
                intro.append(line)
            continue

        sm = STEP_RE.match(line)
        if sm:
            n, stitle, stype = int(sm.group(1)), sm.group(2), sm.group(3)
            if stype not in STEP_TYPES:
                bad(i, f"step type `{stype}` is not one of: {', '.join(STEP_TYPES)}")
            if n != len(steps) + 1:
                bad(i, f"step {n} should be step {len(steps) + 1}: steps are numbered 1, 2, 3, ...")
            current = Step(n=n, title=stitle, type=stype, line=i)
            steps.append(current)
            continue
        if not line.strip():
            continue
        fm = FIELD_RE.match(line)
        if current is None or not fm:
            bad(i, "expected `### <n>. <title> · <type>` or a `Field: value` line")
            continue
        key, value = fm.group(1), fm.group(2).strip()
        if key not in FIELDS:
            bad(i, f"unknown field `{key}:`; fields are: {', '.join(FIELDS)}")
            continue
        if key == "Choice":
            parts = [p.strip() for p in value.split("|")]
            if len(parts) != 3 or not parts[0]:
                bad(i, "a choice is `Choice: <key> | <label> | <trade-off>`")
                continue
            current.choices.append(Choice(parts[0], parts[1], parts[2], recommended=not current.choices))
        elif key == "Field":
            parts = [p.strip() for p in value.split("|")]
            if len(parts) != 3 or not parts[0]:
                bad(i, "a form field is `Field: <key> | <label> | <default>`")
                continue
            current.fields.append(FormField(parts[0], parts[1], parts[2]))
        elif key == "Concepts":
            current.concepts = [c.strip() for c in value.split(";") if c.strip()]
        else:
            setattr(current, key.lower(), value)

    if not in_steps:
        bad(0, "missing the `## Steps` heading")
    for s in steps:
        if s.type == "check" and not (s.do and s.expect):
            bad(s.line, "a check step needs `Do:` and `Expect:`")
        if s.type in ("choose", "approve") and len(s.choices) < 2:
            bad(s.line, f"a {s.type} step needs at least two `Choice:` lines, the recommendation first")
        if s.type in ("choose", "approve", "feedback") and not s.ask:
            bad(s.line, f"a {s.type} step needs `Ask:`")
        if s.type == "form" and not s.fields:
            bad(s.line, "a form step needs at least one `Field:` line")
        keys = [c.key for c in s.choices]
        if len(keys) != len(set(keys)):
            bad(s.line, "choice keys must be unique within a step")
    if problems:
        raise ParseError(problems)
    return Walkthrough(wid, title, total, "\n".join(intro).strip(), steps)


def _order(p: Path) -> int:
    return int(p.stem[1:]) if ID_RE.match(p.stem) else 0


def files() -> list[Path]:
    d = paths.walkthroughs()
    return sorted((p for p in d.glob("S*.md") if ID_RE.match(p.stem)), key=_order) if d.exists() else []


def load(wid: str) -> Walkthrough:
    if not ID_RE.match(wid):
        raise FileNotFoundError(wid)
    p = paths.walkthroughs() / f"{wid}.md"
    return parse(p.read_text(encoding="utf-8"), f"walkthroughs/{wid}.md")


def check_all() -> list[Problem]:
    problems: list[Problem] = []
    for p in files():
        try:
            parse(p.read_text(encoding="utf-8"), f"walkthroughs/{p.name}")
        except ParseError as e:
            problems.extend(e.problems)
    return problems


# --- answers -------------------------------------------------------------------------------------


def draft_path(wid: str) -> Path:
    return paths.state() / "walkthroughs" / f"{wid}.json"


def _write(path: Path, text: str) -> None:
    """tmp, then rename: a crash never leaves half a file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, suffix=".tmp")
    with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    os.replace(tmp, path)


def empty_state(wid: str) -> dict:
    return {"walkthrough": wid, "steps": {}, "updated": None, "finished": None}


def read_state(wid: str) -> dict:
    """The draft if there is one, else the published answers, else nothing answered yet."""
    for p in (draft_path(wid), paths.answers() / f"{wid}.json"):
        if p.exists():
            try:
                data = json.loads(p.read_text(encoding="utf-8"))
            except json.JSONDecodeError:
                continue
            data.setdefault("steps", {})
            return data
    return empty_state(wid)


def clean_state(w: Walkthrough, raw: dict) -> dict:
    """Keep only what a step can hold, so a broken or hostile client cannot write anything else."""
    steps_in = raw.get("steps") if isinstance(raw.get("steps"), dict) else {}
    by_n = {str(s.n): s for s in w.steps}
    out: dict[str, dict] = {}
    for n, ans in steps_in.items():
        step = by_n.get(str(n))
        if step is None or not isinstance(ans, dict) or ans.get("status") not in STATUSES:
            continue
        entry: dict = {"status": ans["status"]}
        choice = ans.get("choice")
        if isinstance(choice, str) and (choice in {c.key for c in step.choices} or choice == "other"):
            entry["choice"] = choice
        for key in ("other", "note", "private", "text"):
            value = ans.get(key)
            if isinstance(value, str) and value.strip():
                entry[key] = value.strip()[:5000]
        values = ans.get("fields")
        if isinstance(values, dict):
            keys = {f.key for f in step.fields}
            entry["fields"] = {k: str(v)[:200] for k, v in values.items() if k in keys}
        if isinstance(ans.get("at"), str):
            entry["at"] = ans["at"][:40]
        out[str(step.n)] = entry
    return {"walkthrough": w.id, "steps": out, "updated": _now(), "finished": raw.get("finished")}


def save_draft(wid: str, raw: dict) -> dict:
    w = load(wid)
    state = clean_state(w, raw)
    _write(draft_path(wid), json.dumps(state, indent=1, ensure_ascii=False))
    return state


def _now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%S")


def _answer_line(step: Step, ans: dict | None) -> str:
    if not ans:
        return "*Not answered.*"
    status = ans["status"]
    if status == "skipped":
        return "*Skipped.*"
    if step.type == "check":
        return "Looks right." if status == "done" else "**Something is off.**"
    if ans.get("choice") == "other":
        return "**Other:**\n\n" + _quote(ans.get("other", ""))
    if ans.get("choice"):
        c = next(c for c in step.choices if c.key == ans["choice"])
        rec = " *(the recommendation)*" if c.recommended else ""
        return f"**{c.key}**: {c.label}{rec}"
    if step.type == "form":
        vals = ans.get("fields", {})
        return "\n".join(f"- {f.label}: **{vals.get(f.key, f.default)}**" for f in step.fields)
    return _quote(ans["text"]) if ans.get("text") else "*No text.*"


def _quote(text: str) -> str:
    """Free text as a block quote, so a heading or a list in it cannot break the answers' outline."""
    return "\n".join(("> " + line).rstrip() for line in text.splitlines())


def render_public(w: Walkthrough, state: dict, date: str) -> str:
    out = [
        f"# {w.id} answers — {date}",
        "",
        f"Answers to [{w.id} — {w.title}](../walkthroughs/{w.id}.md).",
        "",
    ]
    for s in w.steps:
        ans = state["steps"].get(str(s.n))
        out += [f"### {s.n}. {s.title} · {s.type}", _answer_line(s, ans)]
        if ans and ans.get("note"):
            out += ["", _quote(ans["note"])]
        out.append("")
    return "\n".join(out)


def render_private(w: Walkthrough, state: dict, date: str) -> str | None:
    notes = [
        (s, state["steps"][str(s.n)]["private"])
        for s in w.steps
        if state["steps"].get(str(s.n), {}).get("private")
    ]
    if not notes:
        return None
    out = [f"# {w.id} private notes — {date}", "", "Git-ignored. Never published.", ""]
    for s, text in notes:
        out += [f"### {s.n}. {s.title}", text, ""]
    return "\n".join(out)


class PrivacyRefusedError(Exception):
    def __init__(self, hits: list[privacy.Hit]):
        super().__init__(f"{len(hits)} possible private detail(s) in the public answers")
        self.hits = hits


def finish(wid: str, raw: dict | None = None) -> dict:
    """Publish the answers. Returns the files written, relative to the root."""
    w = load(wid)
    state = clean_state(w, raw if raw is not None else read_state(wid))
    date = time.strftime("%Y-%m-%d")
    state["finished"] = _now()
    public_state = {
        **state,
        "steps": {n: {k: v for k, v in a.items() if k != "private"} for n, a in state["steps"].items()},
    }
    public_md = render_public(w, state, date)
    public_json = json.dumps(public_state, indent=1, ensure_ascii=False)
    hits = privacy.scan_text(
        public_md, f"answers/{wid}.md", privacy.load_patterns(paths.private() / "patterns.txt")
    )
    if hits:
        raise PrivacyRefusedError(hits)
    written = []
    _write(paths.answers() / f"{wid}.md", public_md + "\n")
    _write(paths.answers() / f"{wid}.json", public_json + "\n")
    written += [f"answers/{wid}.md", f"answers/{wid}.json"]
    private_md = render_private(w, state, date)
    if private_md:
        _write(paths.private() / "answers" / f"{wid}.md", private_md)
        written.append(f"private/answers/{wid}.md")
    _write(draft_path(wid), json.dumps(state, indent=1, ensure_ascii=False))
    return {"written": written, "state": state}


def summary(wid: str) -> dict:
    """For the list of walkthroughs: how far each one has got."""
    try:
        w = load(wid)
    except ParseError as e:
        return {
            "id": wid,
            "title": wid,
            "steps": 0,
            "answered": 0,
            "finished": None,
            "problems": [str(p) for p in e.problems],
        }
    state = read_state(wid)
    return {
        "id": w.id,
        "title": w.title,
        "time": w.time,
        "steps": len(w.steps),
        "answered": sum(1 for s in w.steps if str(s.n) in state["steps"]),
        "finished": state.get("finished"),
        "problems": [],
    }
