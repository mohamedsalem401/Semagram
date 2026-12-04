# Clean code in Semagram

Semagram's code is read by three kinds of reader: the maintainer, contributors, and the LLMs that
work on it. Code that all three can understand quickly is the goal. These rules serve that goal.
CI enforces the ones a machine can check.

## The principles

1. **One job per module and per function.** If you cannot say what a function does in one short
   sentence without "and", split it. Modules are listed with their jobs in
   [architecture.md](architecture.md). Keep the list true.
2. **Names say what a thing is or does.** Use `two_mul_sumTo`, `read_state`, `PrivacyRefusedError`,
   `nextPending`; avoid `data2`, `handle`, `util` and `helper`. A boolean reads as a fact:
   `verified`, `running`. An exception ends in `Error`.
3. **Comments say why, not what.** The code says what. Write a comment when a reader would
   otherwise ask "why this way?":
   - *"Names may contain apostrophes, so the closing quote is found by what follows it."*
   - *"Lean 4.36 quotes it with backticks; older versions used single quotes."*

   Every module opens with a docstring that says its job and its place in the whole.
4. **Plain data at the edges.** Modules exchange dataclasses and JSON-shaped dicts, not objects
   with hidden behaviour. Every CLI command prints plain text or JSON. Lean's answers are
   data (`CheckResult`), so they can be cached, diffed and tested.
5. **Deterministic by default.** The same input gives the same output:
   - Lean work is bounded by heartbeats, not wall time;
   - caches are keyed by everything that affects the answer;
   - files are written in a fixed order with `\n` line ends.
6. **Fail loudly, and say what to do next.** Avoid bare `except:` and avoid swallowing errors.
   Suppress an error only where it is expected, with `contextlib.suppress` and a comment saying
   why. An error message names the problem *and* the fix: *"The window is not installed. Run
   once: npm install --prefix app"*.
7. **Report every problem at once.** Parsers (`sgm.parse`, `walkthrough.parse`) collect every
   problem with its line before raising, so one run shows the whole list.
8. **No hidden state.** The files on disk are the state. A function that reads or writes data
   takes the path from `paths.py`, so tests and demos can point `SEMAGRAM_ROOT` elsewhere.
9. **Safe by construction.**
   - A file that people or a later run depend on (a draft, an answer, a cache entry) is written
     atomically: write a temporary file, then rename it.
   - Untrusted text is escaped before it reaches HTML: `esc()` in the page, before any
     `innerHTML`.
   - Paths from a request go through an allow-list.
   - Agents get read-only tools.
10. **Few dependencies.**
    - Python uses the standard library only. The one exception is the search grid
      (`semagram/grid/`), whose bank needs numpy as an optional extra (approved in walkthrough
      S6); nothing outside that package may import it.
    - The page is plain ES modules with no build step.
    - The window depends on Electron only.

    A new dependency needs an `approve` step in a walkthrough, because every dependency is
    something a newcomer must install and trust.

## Python

- Python 3.11 or newer. Start each module that has code with `from __future__ import annotations`. Use type
  hints on every public function.
- `ruff` runs the lint and the format, with the configuration in `pyproject.toml` (line length
  110). Run `ruff check . && ruff format .` before committing. CI fails on any finding.
- Use `pathlib.Path` for paths, `dataclass` for records, f-strings for text, and `json` with
  `ensure_ascii=False` for files people read.
- Files are UTF-8 with `\n` line ends, written with `encoding="utf-8", newline="\n"`.
- Use `subprocess.run` with a list of arguments, never a shell string, except where Windows
  needs `npm` through its shell.

## JavaScript

- Use ES modules and no framework. Pure logic goes in `web/lib.js` or `app/server.mjs` and has a
  `node --test` test. DOM and network code go in `web/app.js` or `app/main.mjs`.
- Escape every piece of data with `esc()` before it goes into HTML. `inline()` is the only
  Markdown for single lines; it escapes first and allows only `http(s)` and relative links.
- Use event delegation through `data-action` attributes, not inline `onclick`.
- Long documents use `marked` and `mermaid` from a CDN. The steps of a walkthrough must still
  work without them.

## Lean

House style is in [lean.md](lean.md). In short:

- define sums by structural recursion;
- state facts without division, and use subtraction only with the inequality that makes it safe;
- use `induction`, then `simp only [...]`, then `omega`;
- use no trust escapes;
- give every theorem a docstring that names its semagram and its level.

## Tests

- **Every module has tests.** A fixed bug gets a test that fails without the fix.
- **Tests never touch real data.** Anything that writes uses a temporary `SEMAGRAM_ROOT`
  (`tests/test_walkthrough.py`).
- **Tests that need Lean skip when it is missing.** The `lean` CI job runs them.
- **Test what the user sees,** for example: the window opens on the first walkthrough and saves
  a picture (the `window` CI job).

## Documents

- Use plain words and short sentences. One document has one job; link rather than repeat.
- Generated files (`semagrams/README.md`) say so at the top and are never edited by hand. CI
  checks they are current.
- A decision the code and docs cannot show goes in a short `notes/YYYY-MM-DD-<topic>.md`, with
  its reason. Notes record choices, not conversations.

## Commits

- One commit per finished piece of work; small steps toward it are squashed. The subject says
  what changed; a short body says why.
- Commits are authored by the maintainer, with no AI attribution trailers (see
  [CLAUDE.md](../CLAUDE.md)).
- The pre-commit hook must pass. Never use `--no-verify`.

## A review checklist

- [ ] Each new function has one job and a name that says it.
- [ ] Each comment answers "why".
- [ ] Errors say what to do next; nothing is swallowed without a reason.
- [ ] Data from outside (a request, an agent's answer, a file) is validated or escaped.
- [ ] Tests cover the change and use a scratch root if they write.
- [ ] `ruff check`, `ruff format --check` and `python -m unittest` pass, and so does
      `node --test` if JavaScript changed.
- [ ] [architecture.md](architecture.md) still describes the code.
