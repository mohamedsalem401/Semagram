# What is public, and what is not

Semagram is built in public. This repository holds:

- the code;
- the Lean library;
- the semagrams;
- the walkthroughs;
- the maintainer's answers;
- the notes;
- the cycle records.

All of it is meant to be read by anyone.

What stays out is anything personal about the people who run it: names beyond a public handle,
contact details, locations, employers, finances, health, and accounts.

## How it is kept out

- **`private/` is git-ignored.** A walkthrough answer that needs personal context keeps the
  public part in `answers/S<n>.md` and puts the rest in `private/answers/S<n>.md`.
- **`private/patterns.txt`** (also ignored) lists words that must never be committed. Put one per
  line; matching ignores case.
- **The pre-commit hook** (`python -m semagram hooks install`) scans every staged file. It
  checks for email addresses, phone numbers, home-folder paths, tokens that look like API keys,
  and the words in `private/patterns.txt`. On any hit it refuses the commit and prints the hit
  partly hidden.
- **CI scans the whole tree** (`privacy-scan --all`), so a commit made without the hook is still
  caught. CI has no `private/patterns.txt`, so it applies the built-in patterns only.
- **Publishing answers is scanned too.** The window's *Publish* button runs the same scan on
  the public answer and refuses on a hit. Private notes go to `private/answers/S<n>.md`.
- **Commit metadata is public.** Commits carry the author's name and email, and GitHub shows
  them to anyone. The maintainer chose to commit under their own email; a contributor who
  wants privacy there can use their GitHub no-reply address instead.

## For agents

An agent working on this repository (see [CLAUDE.md](../CLAUDE.md)) writes nothing personal
into a tracked file. That holds even when the maintainer mentions personal details in a
conversation. If a walkthrough step needs such a detail, the agent puts it in `private/` and
writes only a neutral summary into the public answer.
