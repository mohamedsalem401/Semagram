# The loop

One **cycle** takes one target from an idea to a checked, explained library entry. The AI does
the work. Lean decides what is true. A person reviews the direction through walkthroughs.

```mermaid
flowchart LR
  seed([Seed: scout picks a target]) --> imagine
  subgraph swarm [The swarm, in parallel]
    imagine[Imagine: pictures through several lenses]
    match[Cross-match: same shape, other fields]
    interp[Interpolate: families, special cases, guess]
  end
  imagine --> numbers
  match --> numbers
  interp --> numbers
  numbers{{Numbers: hunt for counterexamples}} --> formalize
  formalize[Formalize: Lean statement + small cases] --> prove
  prove[Prove: several strategies at once] --> judge
  judge{{Lean judges: compiles, no sorry, standard axioms}} -->|rejected| prove
  judge -->|accepted| critic
  critic[Critic: truth, faithfulness, novelty] --> explain
  explain[Explain: the final semagram] --> shelve
  shelve[Shelve: librarian files it] --> walk
  walk([Walkthrough: the maintainer reviews]) --> seed
```

## The funnel

A candidate moves up a status only by passing a check, and every check above `tested` is
mechanical:

| Status | Means | Who moves it there |
|---|---|---|
| `idea` | someone imagined it | any role |
| `tested` | numbers agree on a range, no counterexample (`tools/sequences.hunt`) | the loop, by computing |
| `stated` | the claim is pinned as a Lean `statement:` that compiles; the small-case `example`s pass | Lean |
| `proved` | every `lean:` name proves exactly the `statement:`, with only standard axioms, and every `check` is true (`verify-all`) | Lean |
| `explained` | proved, and the explanation has passed the critic and a walkthrough | the maintainer |

Most candidates die cheap. A numeric counterexample costs nothing, and a failed `decide` on
small cases costs a second. Only a candidate that survives those reaches the expensive part:
many prover attempts in parallel.

The models follow the same funnel. By default (`--model funnel`) the scout and librarian run on
Haiku; the imaginer, interpolator, matcher, formalizer and explainer on Sonnet; the prover and
critic on Opus. `--model opus` puts every job on one model, and `prover:induction@sonnet` puts one
job on its own. Lean checks every stage, so a weaker model costs attempts, not correctness; the
cycle report records each job's model and spend, which is how hypothesis H4 gets tested.

## The roles

Each role is a prompt in [`loop/roles/`](../loop/roles). Every role also gets
[`_common.md`](../loop/roles/_common.md): the rules, the output contract, and honesty about
novelty.

| Role | Job | Angle |
|---|---|---|
| scout | proposes the next targets, just beyond the library's edge | — |
| imaginer | finds pictures of the target | a **lens**: geometry, physics, probability, algorithms, games, ... |
| matcher | finds library entries with the same shape in another field | — |
| interpolator | finds the family the target belongs to; fits formulas with `guess` | — |
| formalizer | writes the Lean statement and small-case checks | — |
| prover | writes the proof | a **strategy**: induction, telescope, bridge, helper |
| critic | tries to break it: truth, faithfulness, triviality, novelty | — |
| explainer | writes the final semagram, tied to the proof | — |
| librarian | decides the level, file and names; merges duplicates | — |

A **swarm** is a set of jobs for one target, for example:

```
python -m semagram swarm plan cubes-from-triangles \
  imaginer:geometry,imaginer:physics,imaginer:probability,matcher,interpolator
python -m semagram swarm run .semagram/cycles/C001 --parallel 5
```

Each job is a read-only Claude Code run. It may read the repository but not write to it. The
loop pulls the ```` ```lean ```` and ```` ```sgm ```` blocks out of each answer and checks them
itself, so an agent cannot mark its own homework. The cycle folder keeps everything: what each
agent was given, what it answered, and what the checks found. `report.md` sums it up on one page.

## A whole cycle, unattended

`python -m semagram cycle <target>` runs the whole cycle with no one starting each stage. It
runs five swarms in a row. Each one is told what the earlier ones found, and a mechanical gate
decides whether the next one runs:

| Stage | Jobs (S1's twelve) | Gate before the next stage |
|---|---|---|
| explore | an imaginer per lens, the matcher, the interpolator | none |
| state | the formalizer, skipped when the target pins its own `statement:` | its semagram parses and names a new theorem; its definitions compile with no `sorry`, the statement elaborates after them, and every check is true |
| prove | a prover per strategy, then repair rounds while none passes | the named theorem, in a module of its own, proves exactly the pinned statement on the standard axioms, by the kernel's check |
| judge | the critic, again while it gives no verdict | `drop` ends the cycle |
| explain | the explainer and the librarian | the semagram pins the same statement and checks, and names the proved theorem |

The gates never take an agent's file as it stands, because a cycle that counts as proved is a
reward the agents can game. No agent text shares a file with the lines that decide.
[`gate.py`](../semagram/gate.py) compiles the formalizer's definitions as a module of their own,
then pins the statement and runs the checks in a module of ours that imports them. Each prover's
file is a module of its own too, which imports the definitions but never the statement. Then a
checker of ours ([`Check.lean`](../lean/Gate/Check.lean)) runs in a separate Lean process. It
imports none of those modules. It reads their declarations as data and replays them through Lean's
kernel. It reads the statement again over the definitions alone, and the kernel must find the
prover's theorem proves exactly that, on the standard axioms. So a macro, a notation or an
instance in an agent's file cannot change the verdict, and neither can an option that skips the
kernel. The gate still removes comments and refuses anything that could run code here: `#eval`,
`IO`, macros, notation, options, attributes, and imports other than `Semagram`. It also refuses
invisible characters and names that could pass for others, which guard what a reader sees. The
verdict no longer rests on the scanner. The reviewers' attacks on the gate are regression tests
in `tests/test_cycle.py`, also with the scanner switched off. Nothing is shelved without review, and
`verify-all` checks every shelved proof again on its own.

A **repair round** is the arrow from "Lean judges" back to "Prove": each prover gets its own
attempt back with what Lean said. The formalizer and the explainer get the same treatment when
their semagram or statement is refused. `--repairs` sets the number of rounds for each. With
`--escalate`, each round runs one model up, Haiku to Sonnet to Opus, so the cheap model tries
first and the big one only sees what it got wrong.

```
python -m semagram cycle cubes-from-triangles --dry-run       # the jobs and their models; runs nothing
python -m semagram cycle "the sum of the first n cubes" --budget 5
python -m semagram cycle --resume .semagram/cycles/C004 --budget 10
python -m semagram cycle --resume .semagram/cycles/C004 --timeout 1800   # give each job 30 minutes
python -m semagram cycle --resume .semagram/cycles/C004 --dry-run   # what a resume would run
```

`--budget` is in dollars at API prices, which on a subscription measures usage rather than a
bill. The driver checks it before each stage. Within a stage, each job may spend an equal share
of what is left, through the `claude` CLI's `--max-budget-usd`. The CLI checks that cap after each
turn, so a job may pass it by one turn; it then stops and reports what it spent. A cycle may end
a little over budget for the same reason.

`--timeout` is how long one job may run, in seconds (900 unless set). A job that runs out of
time is killed with everything it started, and the spend it never reported is missing from the
total; the report says how many jobs that was. A repair round tells the next attempt that the
last one stopped early, rather than that it gave no Lean block.

The files are the state. A rerun on the same folder skips every job that has answered, so a
cycle stopped by a crash, Ctrl+C or its budget carries on where it stopped.

The folder ends with three files for people. `report.md` gives the outcome, the pinned
statement, each gate's verdict and the spend. `review.md` drafts the walkthrough steps: shelve
it, retry it or resume it. `draft.sgm` and `<job>.proof.lean` hold what would be shelved. The
outcome is one of `proved`, `unproved`, `unstated`, `dropped`, `unjudged` (the critic gave no
verdict) and `budget`. Even `proved` puts nothing in the library. A reviewed step copies the
proof into `lean/Semagram/`, and the semagram is marked proved only when `verify-all` passes.

## Cross-matching

Every semagram has a **shape**: its edges with the names erased, as (kind of source,
relation, kind of target). Two semagrams from different fields with overlapping shapes are
candidates for a cross-match. They may be the same argument in different clothes.

`python -m semagram match <id>` ranks the library by overlap. For example, the
`cubes-from-triangles` idea ranks `odd-squares` first: both build a square out of L-shaped
layers. The matcher role starts from this ranking and then reads the semagrams themselves,
because a shape score alone says little.

## Interpolation

`python -m semagram guess` fits an exact polynomial to a sequence with Newton's forward
differences. It does not claim a fit unless at least two extra terms confirm it:

```
$ python -m semagram guess 1 9 36 100 225 441 784 --offset 1
a(n) = (1/4)*n^4 + (1/2)*n^3 + (1/4)*n^2   (degree 4, n from 1, 2 term(s) beyond the minimum confirm it)
```

That formula is `(n(n+1)/2)^2`, the square of Gauss's sum. This is the bridge that the
`cubes-from-triangles` semagram asks Lean to prove.

## The human in the loop

The maintainer does not write code or proofs. They answer **walkthroughs**
(`walkthroughs/S<n>.md`). Each step puts its recommendation first and always allows another
answer. The step types follow the sibling loops:

- `check`: read something and confirm it;
- `choose`: pick one;
- `approve`: allow something that costs money or downloads;
- `form`: set some numbers;
- `feedback`: free text.

The answers are recorded in `answers/S<n>.md` and committed, so the project's direction is
public and traceable. The next walkthrough is written from them.

## What exists today and what does not

Built (v0.1):

- the format, with a parser and validator;
- the Lean wrapper, with checks, axioms, a cache and a build step;
- the first library: three proofs of odd squares, Gauss's sum, and telescoping;
- the cubes, proved by the swarm in [cycle C001](../cycles/C001.md);
- the shape matcher, the sequence tools and the swarm planner and runner;
- the viewer, the Mosaic workspace, the privacy guard, and CI;
- the walkthrough window, which goes step by step with marks, skips and private notes.

Built since: the cycle driver, which runs whole cycles unattended (above).

Not built yet:

- choosing the next target by the directions' weights;
- a scheduler that starts cycles by itself;
- Mathlib.
