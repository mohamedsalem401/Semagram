# Architecture

How the code is laid out, how the parts talk, and where each file on disk comes from. For *why*
Semagram exists, read [vision.md](vision.md). For how the loop runs a cycle, read
[loop.md](loop.md).

## The parts

```mermaid
flowchart LR
  subgraph people [People]
    window["Window (app/, Electron)"]
    browser[Browser or Mosaic tile]
    cli["python -m semagram ..."]
  end
  subgraph server [Local server: serve.py]
    page["Page (web/: app.js, lib.js)"]
    api[JSON API]
  end
  window -->|starts or reuses| api
  window --> page
  browser --> page
  page --> api
  api --> wt[walkthrough.py]
  api --> sgm[sgm.py]
  cli --> sgm
  cli --> lean[lean.py]
  cli --> swarm[swarm.py]
  cli --> cycle[cycle.py]
  cycle --> swarm
  cycle --> sketch[sketch.py]
  sketch --> gate
  cycle --> gate[gate.py]
  swarm --> gate
  gate --> lean
  cli --> privacy[privacy.py]
  swarm -->|read-only jobs| claude[(claude CLI)]
  claude -->|a prover's check_lean and check_skeleton, over MCP| leantool[leantool.py]
  leantool --> cycle
  leantool --> skeleton[skeleton.py]
  leantool --> drafts[drafts.py]
  cycle --> drafts
  cli --> monitor[monitor.py]
  monitor --> cycle
  swarm --> lean
  swarm --> sgm
  wt --> privacy
  lean -->|lake env lean --json| leanbin[(Lean 4)]
  wt --> files[(files on disk)]
  sgm --> files
```

There is one process per role:

- the **server** (`semagram/serve.py`) reads and writes the files;
- the **window** (`app/main.mjs`) is a frame around the server's page;
- the **CLI** (`semagram/__main__.py`) runs one command and exits.

There is no database. The files in the repository *are* the state, so `git` is the history and
the review tool.

## Modules

Each module has one job. The arrows below are its imports inside the package. They point one
way only, and there are no cycles.

| Module | Job | Imports |
|---|---|---|
| `paths.py` | Where the data lives (`SEMAGRAM_ROOT`, else the repository); atomic writes | — |
| `sgm.py` | The `.sgm` format: parse, validate, dump, Mermaid, shape | — |
| `tools/sequences.py` | Exact finite differences, polynomial fits, counterexample hunt | — |
| `grid/nodes.py` | The search grid's node-functions (`n`, `sq`, `cumsum`, `%`, ...), each with who proposed it and why; expressions computed exactly | — |
| `grid/views.py` | The ways a target is read before it is compared: differences, ratios, sums, residues, one class of n, `t(2n)` beside `t(n)` | — |
| `grid/recurrence.py` | The recurrence scorer: linear recurrences at any lag, found modulo a prime and solved in exact fractions | — |
| `grid/evidence.py` | What a hit is worth: the bits it saves against a fixed base code of the target's terms; scrambled copies for the false-alarm test | — |
| `grid/lengths.py` | What a pattern costs to say, which is its bar: one prefix code over every pattern, with several scalers mixed | `grid/evidence`, `grid/recurrence`, `grid/views` |
| `grid/clock.py` | Seconds and calls for each stage of a run, and the most memory held | — |
| `grid/bank.py` | Every distinct sequence that expressions of up to D nodes make, built once and looked up by hash (numpy) | `grid/clock`, `grid/nodes` |
| `grid/scan.py` | One target against the bank and the recurrence scorer: hits, their bits and lengths, groups, the digest for a prompt | `grid/bank`, `grid/clock`, `grid/evidence`, `grid/lengths`, `grid/nodes`, `grid/recurrence`, `grid/views` |
| `grid/key.py` | The answer keys: G0's OEIS conjectures, and G1's formulas drawn from entries outside it; which items count | `oeis`, `paths` |
| `grid/trial.py` | A blind test on a key against the bars set in research/grid-g1-plan.md; a reason for every miss; the timing | `grid/bank`, `grid/clock`, `grid/evidence`, `grid/key`, `grid/lengths`, `grid/scan`, `oeis` |
| `grid/report.py` | A blind test's results as `research/grid-g1.md` (or `grid-g1-on-g0.md`) and `.json` | `grid/key`, `grid/trial`, `oeis`, `paths` |
| `grid/quantities.py` | Quantities built from a problem's base quantities by the node types the hard proof steps need: classes of n mod q, square and cube parts, places among families, one operation on two, extension by recurrence; the named sequences | `grid/recurrence` |
| `grid/relations.py` | Exact polynomial relations among quantities and named sequences, weighed like the grid's lines; the tests that tell a workaround of something frozen from a find | `grid/evidence`, `grid/quantities` |
| `grid/freeze.py` | The freeze loop: build, describe, relate, shelve the strongest new lines, freeze them by value, drop the workarounds (research/grid-freeze-plan.md) | `grid/evidence`, `grid/quantities`, `grid/recurrence`, `grid/relations`, `grid/scan` |
| `lean.py` | Lean as data: `check`, `axioms`, `verify`, `build`, `compile_module`, `run`, the cache; each asked in the package a name lives in (`lean/` or `lean-mathlib/`) | — |
| `holes.py` | The hole replay: cut the library's proofs into holes (`have name : T := by` blocks, bullets), put one tactic of a fixed list in each, and count what Lean closes (research/hole-replay-plan.md) | `lean`, `paths` |
| `holefill.py` | The hole replay's model rung: give each hole the bare tactics left open to a model with no tools (the goal, the declaration up to the hole, what came before), 4 tries with Lean's errors between, every try kept for reading | `holes`, `lean`, `paths`, `swarm` |
| `privacy.py` | Scan text and staged files for private details; the git hook | — |
| `walkthrough.py` | Parse `S<n>.md`; draft, clean and publish answers | `paths`, `privacy` |
| `notes.py` | The Notes page: the draft box, parking a note into `notes/`, what came of each | `paths`, `privacy` |
| `progress.py` | The Progress page: counts, news, directions, hypotheses, tools, research and problems, read from files | `news`, `notes`, `paths`, `sgm`, `walkthrough` |
| `news.py` | News ranked by tier (`loop/news.json` to `NEWS.md`); each tier held to its rule | `paths`, `sgm` |
| `atlas.py` | The tool atlas: tactics, methods and cited lemmas per field of Mathlib, read as text | `paths` |
| `oeis.py` | OEIS conjectures: read the database from its git mirror, test each formula on the terms, rank; mark the entries settled elsewhere, by lefttosolve.com or a source in `research/settled-elsewhere.json` | `paths` |
| `afp.py` | Isabelle's Archive of Formal Proofs read as text: proof methods per theorem by topic, tagged as the atlas tags tactics; beside Mathlib | `papers`, `paths` |
| `agents.py` | lefttosolve.com's AI-written Lean proofs, read as text: tactics by source against Mathlib's; which OEIS entries they settle | `atlas`, `paths` |
| `conjectures.py` | google-deepmind/formal-conjectures read as text: statements by category, AMS subject and source; which lefttosolve settled | `agents`, `msc`, `paths` |
| `history.py` | Seven Mathlib releases about six months apart, read as the atlas reads Mathlib today: automation, tags and chosen tactics by release | `atlas`, `paths`, `projects` |
| `isabelle.py` | Isabelle's own HOL library (`src/HOL` of the distribution) read as text with the AFP's reader: methods by session, automation field by field against the AFP | `afp`, `paths` |
| `libraries.py` | Every digest on one page, from their JSON alone; automation by AMS subject across libraries | `msc`, `papers`, `paths`, `provers` |
| `msc.py` | The AMS subjects (MSC2020) by two-digit code | — |
| `metamath.py` | Metamath's set.mm read as text: each proof's exact uses; borrowing between fields, beside the atlas's; which axioms each theorem rests on | `papers`, `paths` |
| `provers.py` | Rocq's Mathematical Components (with Odd Order and Four Colour) and HOL Light read as text: tactics per theorem by field, tagged as the atlas tags Lean's; HOL Light's AI-written files apart | `paths` |
| `projects.py` | Lean research projects outside Mathlib (FLT, PFR, Carleson and others) read as text: open theorems, automation against the Mathlib field each cites most, what they borrow from Mathlib; generated files apart | `atlas`, `paths` |
| `retro.py` | Nine of those projects' main theorems read backwards: each lemma tree from the theorem down, its shape, what its top, middle and bottom thirds use, and how much of it the atlas's tactic sets by field cover | `atlas`, `paths`, `projects` |
| `prose.py` | ProofWiki's and the Stacks project's proofs in prose (NaturalProofs): fields from categories, the atlas's methods named in words, exact borrowing from links; beside Mathlib and set.mm | `papers`, `paths` |
| `papers.py` | arXiv metadata harvested over OAI-PMH; each abstract tagged with its fields and tools; compared with the atlas | `paths` |
| `tree.py` | Proof trees grown from both ends (`problems/<id>.tree`), and the sketches cycles write in the same format: parse, validate, write, draw | `paths`, `sgm` |
| `typeset.py` | Semagram prose as HTML for the site: variables in italics, exponents, signs, links | — |
| `figure.py` | A semagram's graph laid out in layers and drawn as SVG, for the site | `sgm`, `typeset` |
| `leanscan.py` | The Lean library read as text, with no Lean: where each declaration is, and how many lines a proof takes with everything it rests on | `paths` |
| `website.py` | The public site ([site.md](site.md)): each semagram as a page that reads like a paper; the ranked library, open problems in numbers, the news, feed, sitemap, link check | `figure`, `leanscan`, `news`, `paths`, `sgm`, `typeset` |
| `swarm.py` | Plan a cycle's jobs, run them with each role's tools, check every answer | `gate`, `lean`, `sgm` |
| `gate.py` | Judge an agent's Lean without trusting it: strip comments, refuse what could steer Lean or run code, compile its text as modules of its own, and let a checker of ours replay them through the kernel | `lean`, `sgm` |
| `cycle.py` | Drive a whole cycle: the novelty scout, then up to seven swarms in a row, the sketch first and the rest gated by Lean; resume, budget, second proofs, report (with the sketch, partial proofs and the provers' tries) and review | `drafts`, `gate`, `paths`, `sgm`, `sketch`, `swarm`, `tree` |
| `sketch.py` | The sketch stage (S8): read the agents' proof trees, merge their branches, score each step by load and weak evidence, check the riskiest on small cases in Lean, and log every round to `sketch.jsonl` | `gate`, `paths`, `tree` |
| `leantool.py` | The Lean checks a prover runs while it works, as two MCP tools on stdio for one job: `check_lean` (the proof gate) and `check_skeleton`; each try logged and its file kept | `cycle`, `drafts`, `gate`, `lean`, `skeleton`, `swarm` |
| `skeleton.py` | A proof's plan in Lean before its steps are proved: holes stated over the pinned definitions and checked on small cases, and a theorem that they imply the pinned statement, judged by the same gate | `cycle`, `gate`, `sketch` |
| `drafts.py` | What a prover's tries leave behind: every file it checked, its last one for a repair round after a timeout, a passing one the stage's gate judges again, and the clean lemmas offered to the next round | `paths`, `swarm` |
| `monitor.py` | The proof search watched across cycle folders: what each open question of research/proof-search-plan.md needs, counted, as `research/proof-search-monitor.md` | `cycle`, `drafts`, `paths`, `sketch`, `swarm`, `tree` |
| `workspace.py` | The Mosaic profile: validate it, list its pages | — |
| `serve.py` | HTTP: the page, the read API, the guarded write API | `paths`, `sgm`, `walkthrough`, `notes`, `progress` |
| `__main__.py` | The CLI: one function per command | `sgm` at the top; the rest inside the command that needs it |

Apart from `sgm`, the CLI imports a module only inside the command that needs it, so
`python -m semagram check` never loads the Lean or HTTP code.

The page is split the same way:

- `web/lib.js` holds pure functions: Markdown for one line, progress, routes, answer wording.
  `node --test` checks them.
- `web/app.js` holds the DOM, the events and the network calls.

The window is split the same way:

- `app/server.mjs` finds or starts the server; `node --test` checks it.
- `app/main.mjs` is the Electron part.

## Files on disk

| Path | Written by | In git |
|---|---|---|
| `semagrams/*.sgm` | people, the explainer role, a reviewed shelving step | yes |
| `semagrams/README.md` | `python -m semagram gallery` (generated) | yes |
| `loop/news.json` | the session that finishes a piece of work | yes |
| `NEWS.md` | `python -m semagram news` (generated) | yes |
| `site/` | `python -m semagram site` (generated: the public site) | no |
| `lean/Semagram/**` | people, a reviewed shelving step | yes |
| `walkthroughs/S<n>.md` | the session that prepares a review | yes |
| `answers/S<n>.md`, `.json` | the server, when the maintainer publishes | yes |
| `cycles/C<n>.md`, `notes/*.md` | the session that runs or decides something | yes |
| `private/` | the server (private notes), the maintainer | **no** |
| `.semagram/walkthroughs/S<n>.json` | the server: the draft, saved on every change | no |
| `research/settled-elsewhere.json` | people: OEIS entries proved outside lefttosolve.com, each source with where and when it was read | yes |
| `.semagram/cache/lean/` | `lean.py` and `gate.py`: one JSON answer per (toolchain, library, text), the library being that package's files and pinned Mathlib; only Lean's own verdicts, from a build as new as the sources | no |
| `.semagram/cycles/C<n>/` | `swarm.py`, `cycle.py` and `leantool.py`: prompts, answers, checks, results, report, review, the pin, each prover's tool config and tries, and every file it checked in `drafts/`; the gate's modules in `gate/`; the sketch (`sketch/`, `sketch.r<k>.tree`, `sketch.tree`, `sketch.all.tree`) and its log, `sketch.jsonl` | no |
| `lean/.lake/` | `lake build` | no |

Drafts, published answers and Lean cache entries go to a temporary file first, which is then
renamed into place. A crash can leave an old file, but never half a file.

## Flows

### Answering a walkthrough

1. The window looks for a Semagram server on ports 47940–47949. It asks `/api/health` and reuses
   a server that answers. Otherwise it starts `python -m semagram serve --port <first free>` and
   waits for its ready line.
2. The page loads `/api/walkthroughs/S<n>`, which returns the parsed steps and the saved
   answers. It opens at the first step that is still pending.
3. Each change goes to `PUT /api/walkthroughs/S<n>/state`, 350 ms after the last keystroke.
   That covers a mark, a pick, a skip and a note. `walkthrough.clean_state` keeps only what a
   step can hold, then the draft is written.
4. **Publish** sends `POST /api/walkthroughs/S<n>/finish`. The server:
   - renders `answers/S<n>.md` and `.json`;
   - scans them with `privacy.py` and refuses with a 409 on a hit;
   - moves private notes to `private/answers/S<n>.md`.
   A Claude Code session reads the answers from there.

### A swarm cycle

`swarm plan` writes one prompt per job. Each prompt is made of:

- the common rules;
- the role;
- its angle;
- the target;
- a digest of the library with shape overlaps.

`swarm run` then runs each job as a read-only `claude -p` call. It extracts the ```` ```lean ````
and ```` ```sgm ```` blocks from each answer and checks them with `sgm.parse`, and with
`lean.check` once `gate.scan` has passed them.
It writes a report. Nothing reaches the library until a reviewed step copies it there.

### A cycle, unattended

`cycle.start` writes `cycle.json` with the target and the options. `cycle.drive` then runs the
stages in order: novelty, explore, state, prove, judge and explain. For each job it writes the
prompt with a note of what the earlier stages found, runs it through `swarm.run_job`, and saves
`<job>.result.json`. Between stages it reads the answers' blocks itself:

- the novelty scout's first line says whether the target is settled, which ends the cycle;
- the formalizer's definitions, statement and checks go through `gate.statement_gate`;
- each prover's file goes through `gate.proof_gate`;
- the critic's first line gives the verdict.

Once the statement is pinned, the driver saves it as `pinned.json` in the cycle folder. Each prover
job gets a config, `<job>.mcp.json`, under which Claude Code starts `python -m semagram lean-tool`
as a child of its own: a stdio MCP server with two tools. `check_lean` runs `cycle.judge_file` on the
prover's file against `pinned.json`, in `gate/tries/<job>/`, so provers running at once never compile
over each other's modules or the stage gate's. `check_skeleton` checks a plan the same way: each hole
through `gate.statement_gate`, then the skeleton theorem through `gate.proof_gate` against a pin the
loop builds, `(holes) → (pinned statement)`, so no file with an unproved lemma is ever asked of Lean.
Each try is logged to `<job>.tries.jsonl` (its tool, Lean's seconds, whether the file compiled cleanly
and its theorems) and its file kept in `drafts/<job>/`; the tools stop after `swarm.LEAN_TRIES` tries
between them. The stage's gate falls back on a draft `check_lean` passed when the answer is not a
proof, a repair round after a timeout gets the job's last draft, and every round after the first is
told of the lemmas other jobs' clean drafts hold (`drafts.py`). A timeout's `kill_tree` ends the server with the job, and a job that
answers closes its input; `tests/test_leantool.py` checks the first on each system CI runs.

No agent text shares a file with the lines that decide. Both gates remove comments, then build
modules in the cycle's scratch folder `gate/`, against the built library. The folder's path is made
absolute, because Lean runs in the library's folder:

- `SemagramGate.Defs` holds the formalizer's definitions.
- `SemagramGate.Pinned` is ours. It imports the definitions, pins the statement as
  `SemagramGate.pinned` and runs the checks, before any prover has written a line.
- `SemagramGate.Proof_<hash>` holds one prover's text. It imports the definitions, never the
  statement.

Then a checker of ours, [`lean/Gate/Check.lean`](../lean/Gate/Check.lean), runs in a separate
`lean` process. It imports only the library and reads each module's `.olean` as data: its
constants, and nothing else. It replays them through the kernel, so a declaration that skipped the
kernel when it was compiled (`set_option debug.skipKernelTC true`) is refused. It reads the
statement again over the definitions' constants alone, and the kernel must find that reading equal
to `SemagramGate.pinned`. If the definitions' notation or instances changed how the statement
reads, it is not. Last, the kernel must accept
`theorem SemagramGate.proof : SemagramGate.pinned := @<name>`, and `collectAxioms` lists what that
rests on. So a macro, notation, instance, attribute or option in an agent's module acts only while
that module compiles, and cannot change the verdict.

`gate.scan` still refuses, before Lean runs, what could steer Lean or run code: macros, notation,
options, attributes, `#eval`, `IO`, `include_str` and imports other than `Semagram`. It also
refuses characters a reader cannot see. In the definitions, the statement and the checks it refuses
names that could pass for others, such as `List.sυm` with a Greek upsilon. Those two guard what a
reader sees, which the kernel's comparison of types cannot. Soundness no longer rests on the
scanner; a test patches it out and shows the checker still refuses. Three things still do:

- compiling an agent's module runs its elaboration-time code, so the scanner guards this machine;
- the checks run by `#eval` in `Pinned`, after the definitions, so a definition could still change
  how a check reads if the scanner missed it;
- the library itself is trusted, as everywhere else.

Behind the gate, nothing is shelved without the maintainer's review, and `verify-all` checks every
shelved proof again in the library.

The gate caches Lean's answers like `lean.check`: only when Lean judged every module, with no
timeout and no error from before it could read a file, and only from a build as new as the
library's sources. The definitions' and statement's answers, kept in the scratch folder as
`pin.json` for the cycle's other proofs, follow the same rule.

A saved result is never run again, which is what makes `--resume` work. At the end it writes
`report.md`, `review.md` (walkthrough steps) and the summary in `cycle.json`. When no proof passed,
the report also lists the provers' files that compiled cleanly without the pinned theorem, as
partial proofs for a person to read.

Before any of this, `python -m semagram cycle` reads the target for OEIS A-numbers. It refuses one
that is proved elsewhere, unless it is given `--second-proof`; then every job's note says the target
is proved, and the critic is asked whether this proof is clearer ([loop.md](loop.md)).

### The verify gate

`verify-all` asks Lean for the axioms of every `lean:` name in every proved semagram, in the
package the name lives in: `lean/` for `Semagram.`, `lean-mathlib/` for `SemagramMathlib.`. CI runs
it after:

- `lake build --wfail` in both packages, which fails on any warning, so a `sorry` fails;
- `lean escapes`, which fails on any trust escape in the source text.

## Boundaries

- **Agents cannot write.** Swarm jobs get the `Read`, `Grep` and `Glob` tools, and no shell.
  Two roles get one thing more (`swarm.ROLE_TOOLS`): a prover may run the gate on its file
  (`check_lean`), which writes only in the scratch folder and lets no text reach Lean past the
  scanner; the novelty scout may use `WebSearch` and `WebFetch`. The loop does the checking.
- **Agents' Lean is untrusted.** Lean compiles an agent's text only after `gate.scan` has passed
  it, so the text cannot run code on this machine. A gate never takes an agent's word, or its
  file's own lines, for what was proved: the checker imports none of it, and the kernel checks
  every declaration again.
- **The server listens on 127.0.0.1 only** and accepts writes only from its own pages:
  - the `Host` must be the server's own;
  - an `Origin`, when sent, must be the server's own;
  - the body must be JSON.
  A web page in a browser cannot post answers to it, and DNS rebinding fails on the `Host` check.
- **Documents are read through an allow-list** (`serve.read_doc`). It allows only known folders
  and `.md`, `.sgm`, `.lean`, `.json` or `.toml` files. It never reads `private/`, dot-folders or a `..` path.
- **The window is sandboxed.** It runs with context isolation, a sandbox and no Node in the page.
  Links to other sites open in the system browser.
- **Private stays private.** The pre-commit hook, CI and the publish step all run the same
  scanner ([privacy.md](privacy.md)).

## Where to add things

| To add | Change | Test in |
|---|---|---|
| a swarm role | `loop/roles/<role>.md`, `swarm.ROLES`, `swarm.ROLE_MODELS`, and `swarm.ROLE_TOOLS` if it needs more than reading | `tests/test_misc.py`, `tests/test_cycle.py` (`JobTests`) |
| a node-function of the grid | a `Node` in `grid/nodes.py` with its reason and who proposed it, and its fast copy in `grid/bank.py` (`FAST`) | `tests/test_grid.py` (`test_the_fast_values_are_the_exact_values` holds the two copies together) |
| a view of the grid | a `View` in `grid/views.py`, with `rebuild` if it can be turned back into the target | `tests/test_grid.py` (`ViewTests`) |
| a walkthrough step type | `walkthrough.STEP_TYPES` and its checks, `web/app.js` (`primary`, `actionsBlock`), `web/lib.js` (`describeAnswer`) | `tests/test_walkthrough.py`, `web/lib.test.mjs` |
| a CLI command | a `cmd_<name>` in `__main__.py` and an entry in `COMMANDS` and the module docstring | the test for the module it calls |
| a page of the public site | a `*_page` function in `website.py`, a line in `website.build`, [site.md](site.md) | `tests/test_website.py` |
| a library file | `lean/Semagram/<Name>.lean`, its import in `lean/Semagram.lean`, a semagram; or, when it needs Mathlib, the same in `lean-mathlib/SemagramMathlib/` | `verify-all` (CI) |
| an API route | `serve.Handler`, with writes going through `_write` | `tests/test_walkthrough.py` (`ServerTests`) |

## Continuous integration

`.github/workflows/check.yml` runs on every push. A change merges only when every job passes.

| Job | Checks |
|---|---|
| lint | `ruff check`, `ruff format --check`, every JavaScript file parses |
| python (3.11 on Linux, 3.13 on Windows) | semagrams, walkthroughs, the gallery is current, links resolve, the site builds with no broken link, no private details, unit tests |
| grid | the search grid's tests with numpy installed, the one optional dependency |
| lean | `lake build --wfail` in `lean/` (from the last green build, so only changed files rebuild), no trust escapes, the unit tests with Lean |
| verify | both packages built with `--wfail` (Mathlib from its cache, the core library from its last green build), `verify-all` with Lean's earlier answers restored, the tests that need Mathlib |
| web | `node --test` for the page and window helpers |
| window | Electron opens on the first walkthrough under `xvfb` and saves a picture, kept as an artifact |
