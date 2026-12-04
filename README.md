# Semagram

**A high-level wrapper on Lean 4 for writing AI-assisted mathematical proofs in a human-readable
way.** AI agents propose ideas and proofs, and Lean checks every one. Each checked proof is kept
with a *semagram*: a diagram of the idea, written in plain text, that people and LLMs can both
read. Around the wrapper runs a loop: a swarm of small agents imagines pictures, matches ideas
across fields and interpolates between known results, and every result that survives joins a
growing library.

> In Ted Chiang's *Story of Your Life*, the story *Arrival* is based on, Louise uses the word
> *semagram* for a single written unit of the heptapods' language: a whole thought, drawn at
> once. Each entry in this library aims to be that: one idea, seen whole, readable by a person
> and by a machine.

```mermaid
flowchart LR
  n_layer[/"layer: the k-th odd number 2k + 1 drawn as an L"/]
  n_square[/"square: a k by k square of dots"/]
  n_bigger[/"bigger: the (k + 1) by (k + 1) square"/]
  n_claim{{"claim: 1 + 3 + ... + (2n - 1) = n * n"}}
  n_layer -->|wraps| n_square
  n_square -->|grows-to| n_bigger
  n_bigger -->|proves| n_claim
```

*Odd numbers build squares*, as a semagram (excerpt). Lean has checked it three ways: by layers,
through Gauss's sum, and by telescoping. See [the gallery](semagrams/README.md).

## Read it

**<https://mohamedsalem401.github.io/Semagram/>** has every semagram as a page that reads like a
short paper: a summary, the statement, the key idea, the figure, the argument step by step, and
then the evidence, with the Lean proof, its checks and who proved it first. The library ranks
the results and counts the open problems that Lean has checked a proof of.

| | |
|---|---|
| ![The library: open problems in numbers, then the results, ranked and tagged](docs/images/site-library.png) | ![An entry: its summary, tags, statement and the open problems it settles](docs/images/site-entry.png) |
| ![The key idea, the figure drawn from the semagram, and the argument step by step](docs/images/site-figure.png) | ![Open problems: how they are counted, and who settled each one first](docs/images/site-problems.png) |

## What is here

| Path | What it is |
|---|---|
| [docs/vision.md](docs/vision.md) | **Start here.** What Semagram is for, and what "breakthrough" honestly means |
| [docs/loop.md](docs/loop.md) | The cycle: the swarm's roles, the funnel from idea to proof, the human review |
| [docs/semagram-format.md](docs/semagram-format.md) | The `.sgm` format: diagrams that LLMs read and write |
| [docs/lean.md](docs/lean.md) | The Lean wrapper (check, axioms, verify, cache) and the library's house style |
| [docs/library.md](docs/library.md) | How the library climbs: facts, tools, methods, theories |
| [docs/architecture.md](docs/architecture.md) | How the code fits together: modules, files on disk, flows, boundaries |
| [docs/site.md](docs/site.md) | The public site: each semagram as a page that reads like a short paper |
| [docs/clean-code.md](docs/clean-code.md) | How to write code here, and the review checklist |
| [semagrams/](semagrams/README.md) | The semagrams, drawn |
| [lean/](lean/Semagram) | The Lean library (core Lean 4) |
| [lean-mathlib/](lean-mathlib) | Results that need Mathlib, in a package of their own on Mathlib v4.36.0 |
| [loop/roles/](loop/roles) | The swarm's role prompts |
| [walkthroughs/](walkthroughs) | Reviews for the maintainer, one per milestone; [answers/](answers) holds the answers |
| [app/](app) | The window for answering walkthroughs (Electron) |
| [mosaic/](mosaic) | A workspace layout: the viewer beside Lean, Loogle and the OEIS |
| [atlas/](atlas) | The tool atlas: which tools each field of Mathlib uses, generated from its source, and the same for [arXiv papers](atlas/papers.md) and [AI-written proofs](atlas/agents.md) |
| [research/](research) | Digests of published work: the OEIS's conjectures, read, tested on their terms and ranked |
| [problems/](problems) | Problems in progress, each a proof tree grown from the goal and from what is known |
| [notes/](notes) | Notes parked from the window's Notes page, and short records of decisions |

## Try it

You need Python 3.11+ and, for anything involving proofs,
[Lean 4 through elan](https://lean-lang.org/install/). The Python side uses only the standard
library.

```bash
python -m semagram check                       # validate the semagrams
python -m semagram lean build                  # build the Lean library (seconds; no Mathlib)
python -m semagram verify-all                  # ask Lean to verify every proved semagram
python -m semagram match cubes-from-triangles  # cross-match candidates by shape
python -m semagram guess 1 9 36 100 225 441 784 --offset 1   # interpolate: sums of cubes
python -m semagram serve                       # the viewer on http://127.0.0.1:47940/
python -m semagram site                        # the public site, as static HTML in site/
python -m unittest discover -s tests -t .      # the tests
```

To answer a walkthrough, open the window. It needs [Node 20+](https://nodejs.org/):

```bash
npm install --prefix app     # once
python -m semagram window    # step by step: mark, pick, skip, note, publish
```

![The walkthrough window](docs/window.png)

To run a swarm you also need [Claude Code](https://claude.com/claude-code):

```bash
python -m semagram swarm plan cubes-from-triangles imaginer:geometry,imaginer:physics,matcher,interpolator
python -m semagram swarm run .semagram/cycles/C001 --parallel 4
```

Each agent is read-only. The loop pulls every Lean block out of the answers and checks it
itself, and `report.md` shows which blocks Lean accepted.

## Status

Version 0.1 was built on 4 December 2026. Its first swarm test,
[cycle C001](cycles/C001.md), proved Nicomachus's theorem (the cubes add up to the square of a
triangle number) in core Lean. The proof went into the library unchanged. The first full cycle,
[C002](cycles/C002.md), proved the sum of squares three ways. The same night the loop:

- ranked the 25,370 conjectures stated in OEIS entries by testing each formula on its terms
  ([research/oeis-conjectures.md](research/oeis-conjectures.md));
- proved the conjecture in [OEIS A173644](semagrams/a173644.sgm), as lefttosolve.com had a week
  before. In [C003](cycles/C003.md) the swarm extended it from 7 to
  [every modulus](semagrams/least-square-steps.sgm);
- re-proved six facts across fields through three bridges, each one a Lean structure:
  [gnomons](semagrams/gnomons.sgm), [Pascal's columns](semagrams/pascal-columns.sgm) and
  [orbits](semagrams/orbits.sgm);
- read Mathlib's 191,895 theorems for the [tool atlas](atlas/README.md);
- proved the conjectures in [OEIS A249265](semagrams/a249265.sgm) and [A248982](semagrams/a248982.sgm),
  and with them Sela Fried's Conjecture 2 (arXiv:2410.07237), from one lemma in core Lean. All three
  had been proved a week earlier on [lefttosolve.com](https://lefttosolve.com), so this is an
  independent proof. The same argument reduces [A245621](semagrams/a245621.sgm) to one cubic curve,
  and proves in Lean that the conjecture in [A249264](semagrams/a249264.sgm), which lefttosolve
  refuted, holds up to a(985) and fails first at a(986);
- tagged 158,558 arXiv abstracts with their fields and tools ([atlas/papers.md](atlas/papers.md));
- read lefttosolve.com's 38,411 AI-written Lean proofs ([atlas/agents.md](atlas/agents.md)). They
  lean on automation more than Mathlib does (32.8% of tactic uses against 24.8%). They prove
  10,015 of the OEIS entries in our ranking, which now lists those last, and refute part of 1,325.

That afternoon it went on to read other libraries of published proofs:

- Metamath's set.mm, whose 48,514 proofs name every result they use
  ([atlas/metamath.md](atlas/metamath.md)). How much a field borrows from other fields ranks alike
  there and in Mathlib (Spearman 0.75 over nine fields): number theory most, category theory least.
- formal-conjectures' 9,077 Lean statements, 1,895 of them open research problems
  ([atlas/conjectures.md](atlas/conjectures.md)). lefttosolve.com has a whole proof or disproof
  of 194 statements still tagged open there; each needs a person to check the statement.
- Isabelle's Archive of Formal Proofs, 322,743 theorems in 1,065 entries
  ([atlas/afp.md](atlas/afp.md)). 18.6% of them replay a proof Sledgehammer found. Unlike
  borrowing, how much a field leans on automation does not rank alike there and in Mathlib.
- ProofWiki's 19,234 proofs in prose ([atlas/prose.md](atlas/prose.md)), which link each result
  they use. The methods they name in words rank as Mathlib's tactics use them (Spearman 0.89), but
  their borrowing between fields ranks with neither formal library.
- Rocq's Mathematical Components, with the Odd Order and Four Colour proofs, and HOL Light: 82,326
  theorems ([atlas/provers.md](atlas/provers.md)). In HOL Light the files written by Claude and GPT
  models use less automation than people's (9.8% against 14.3%) and run three times as long, the
  reverse of what AI provers do in Lean.
- Fourteen Lean research projects outside Mathlib, from Fermat's Last Theorem to Carleson's theorem:
  25,903 theorems people wrote, 1,613 still `sorry` ([atlas/projects.md](atlas/projects.md)). Most
  lean on automation less than the Mathlib field they cite most, and six of thirteen differ from
  it by more than 5 points, so even within Lean the project matters as well as the field.
- Isabelle's own HOL library, 63,948 theorems ([atlas/isabelle.md](atlas/isabelle.md)). It and
  the AFP built on it lean on automation alike overall (52.3% against 51.7%) but not field by
  field: the same finding in a second prover.
- Mathlib through time, seven releases from September 2023 to November 2026
  ([atlas/history.md](atlas/history.md)). Its automation rose at every release, from 19.0% to
  24.7%, as `simp` spread and `grind` arrived.
- Nine of those projects' main theorems, read backwards down their lemma trees
  ([atlas/retro/](atlas/retro/README.md)). Each main theorem is a thin layer over one auxiliary
  theorem that carries 66% to 99.9% of its tree, automation does not rise with depth, and the
  atlas's tactics by field would have offered 54% to 81% of the moves, missing the estimates
  (`linarith`, `gcongr`, `calc`).
- All of them on one page ([atlas/libraries.md](atlas/libraries.md)). Fields rank alike for
  automation in Mathlib and the AI-written proofs that build on it (Spearman 0.62 over 15 AMS
  subjects), and not in the AFP: automation follows the prover and the library, not the field.

What the loop has done is ranked in [NEWS.md](NEWS.md), from notable to diamond; platinum or above
means an open problem solved here first. The first platinum is the conjecture in
[OEIS A084068](semagrams/a084068.sgm), open in its entry since 2025: the gcd of each
square-triangular pair is the entry's sequence. It was proved with Mathlib, in `lean-mathlib/`, and
is a few lines from Euler's description of those pairs, so it may well be known in substance. The
other OEIS conjectures proved here had been proved first, on lefttosolve.com or, for the cellular
automata, in A. R. Cohen's preprint of November 2026, so those are gold.

Every proof is held to its claim by a pinned Lean statement and checked by `verify-all`. The
library has 410 theorems. Also built:

- the format, with its parser and validator, and proof trees grown from both ends;
- the Lean wrapper;
- the shape matcher and the sequence tools;
- the swarm planner and runner, with each role on its own model;
- the cycle driver, which runs a whole cycle unattended with Lean gating each stage ([docs/loop.md](docs/loop.md));
- the viewer and the window: walkthroughs, the progress page, and the notes page;
- the privacy guard;
- CI.

Not built yet: a scheduler. Mathlib is used beside the core library, in [lean-mathlib/](lean-mathlib), and `verify-all` checks the proofs there.

## Built in public

What matters here is the output: proved semagrams and the library behind them. The reviews and
cycle records that produced them are kept alongside, so every result can be traced. Personal details stay out, enforced by a pre-commit scan
([docs/privacy.md](docs/privacy.md)).

## License

MIT. See [LICENSE](LICENSE).
