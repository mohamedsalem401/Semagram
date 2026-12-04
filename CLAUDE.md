# Semagram

An AI-assisted loop for explainable mathematics. Before you change anything, read:

- [README.md](README.md);
- [docs/vision.md](docs/vision.md), which says what it is for;
- [docs/loop.md](docs/loop.md), which says how it works;
- [docs/architecture.md](docs/architecture.md), which says how the code fits together;
- [docs/clean-code.md](docs/clean-code.md), which says how to write it.

## Rules

- **Lean is the only judge.** Never mark a semagram `proved` or `explained` unless
  `python -m semagram verify-all` passes for it: its proofs use standard axioms only, each proves
  exactly its pinned `statement:`, and its `check` lines tie the definitions to the claim. Read the
  claim and the statement side by side before you shelve anything. "It looks right" is `idea`.
  "The numbers agree" is `tested`.
- **No trust escapes in the library.** Do not add `sorry`, `admit`, `axiom`, `native_decide`,
  `unsafe`, `implemented_by` or `extern` to `lean/Semagram/` or `lean-mathlib/SemagramMathlib/`.
  `verify` catches them through `#print axioms`; do not work around it.
- **The maintainer reviews; they don't edit.** Every question to them goes through a walkthrough
  step (`walkthroughs/S<n>.md`, format in [walkthroughs/README.md](walkthroughs/README.md)).
  Each step puts the recommendation first and always allows another answer. When they answer,
  write it to `answers/S<n>.md`, in their words where possible.
- **Private stays private.** This repository is public. Never write personal details into a
  tracked file. That covers names beyond the public handle, contact details, location, employer,
  money and health. It holds even when the maintainer mentions them in a conversation. Put such
  things in `private/` (git-ignored) and keep only a neutral summary in the public file. The
  pre-commit hook (`python -m semagram hooks install`) and CI both scan for leaks. Never bypass
  them with `--no-verify`. See [docs/privacy.md](docs/privacy.md).
- **Commits are the maintainer's.** Commit as the repository's configured git user (its local
  `user.name` and `user.email`, which are the maintainer's own). Do not add `Co-Authored-By` or
  other AI attribution trailers. Never write the maintainer's email address into a tracked file.
- **No downloads without approval.** Mathlib, datasets and new toolchains each go through an
  `approve` step in a walkthrough. Lean itself was approved on 4 Dec 2026.
- **Don't skip checks to save Claude calls.** Run the role, run the swarm, check the answer.
  Weigh the cost only when one thing would take a large share of the weekly limit, and then
  discuss it rather than skip it.
- **Honest novelty.** Never call a result new unless the critic has looked for it in the
  literature and in Mathlib. Name the likely source.

## Working on it

```bash
python -m unittest discover -s tests -t .
python -m semagram check
python -m semagram gallery --check     # semagrams/README.md is generated: run `gallery` after editing .sgm files
python -m semagram news --check        # NEWS.md is generated from loop/news.json: run `news` after editing it
python -m semagram lean build          # both packages; lean-mathlib/ once `lake exe cache get` ran there
python -m semagram verify-all
python -m semagram privacy-scan --all
python -m semagram walkthroughs check  # every S<n>.md parses
python -m semagram docs-check          # every relative link in the Markdown resolves
python -m semagram site --check        # the public site builds, and every link in it resolves
python -m semagram lean escapes        # no trust escapes in lean/Semagram/ or lean-mathlib/
ruff check . && ruff format --check .
node --test "semagram/web/*.test.mjs"
npm test --prefix app                  # after `npm install --prefix app`
python -m semagram window              # the walkthrough window (Electron)
```

CI runs all of these ([.github/workflows/check.yml](.github/workflows/check.yml)); a change is
done when they pass.

- The Python side uses the standard library only. Keep it that way unless a walkthrough
  approves a dependency. One is approved (S6): numpy, for the search grid in `semagram/grid/`
  only (`pip install "numpy>=2.0"`); its tests skip without it, and the `grid` CI job runs them.
- `semagrams/README.md` is generated. Edit the `.sgm` files, then run `python -m semagram gallery`.
- Lean: the library is core Lean 4 only, with the toolchain pinned in `lean/lean-toolchain`. A result
  that needs Mathlib goes in the side package `lean-mathlib/` (approved in S4), on Mathlib `v4.36.0`
  with the same toolchain: `lake exe cache get`, then `lake build`, there. Its names start with
  `SemagramMathlib.`, and `verify-all` checks them there. Follow the house style in
  [docs/lean.md](docs/lean.md). After changing either package, run `lean build`, then
  `verify-all`.
- A swarm cycle's working folder (`.semagram/cycles/`) is git-ignored. What is worth keeping is
  copied into `semagrams/`, `lean/` and a `cycles/C<n>.md` record by a reviewed step.
- The output is the point: semagrams, the Lean library and the tools. Write a note in `notes/`
  only for a decision that the code and docs cannot show. Keep it short, and leave out the
  conversation that led to it.
- Keep commits few: one per finished piece of work, not one per step. Messages say what changed
  and why in a few lines, without retelling the request.
