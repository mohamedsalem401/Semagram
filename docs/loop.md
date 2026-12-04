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

Not built yet:

- an automatic driver that runs whole cycles unattended;
- Mathlib;
- a scheduler.

Walkthrough S1 asks which of these comes first.
