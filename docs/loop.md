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
  numbers{{Numbers: hunt for counterexamples}} --> sketch
  sketch[Sketch: the argument in English, as a tree] --> attack
  attack[Attack and merge: keep every branch] -->|revise| sketch
  attack -->|settled| formalize
  formalize[Formalize: Lean statement + small cases] --> steps
  steps{{Riskiest steps on small cases}} -->|refuted| sketch
  steps --> prove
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
Haiku; the novelty scout, imaginer, interpolator, matcher, formalizer and explainer on Sonnet; the
prover and critic on Opus. `--model opus` puts every job on one model, and
`prover:induction@sonnet` puts one job on its own. Lean checks every stage, so a weaker model costs
attempts, not correctness; the cycle report records each job's model and spend, which is how
hypothesis H4 gets tested.

## The roles

Each role is a prompt in [`loop/roles/`](../loop/roles). Every role also gets
[`_common.md`](../loop/roles/_common.md): the rules, the output contract, and honesty about
novelty.

| Role | Job | Angle |
|---|---|---|
| novelty | searches the web for an earlier proof of the target, before a cycle spends on it | — |
| scout | proposes the next targets, just beyond the library's edge | — |
| imaginer | finds pictures of the target | a **lens**: geometry, physics, probability, algorithms, games, ... |
| matcher | finds library entries with the same shape in another field | — |
| interpolator | finds the family the target belongs to; fits formulas with `guess` | — |
| sketcher | writes the argument in English as a proof tree, each step with its evidence | a **strategy**, as the provers' |
| sketch critic | attacks the sketches and merges them, keeping every branch; `settled` or `revise` | — |
| formalizer | writes the Lean statement and small-case checks | — |
| steps | states the sketch's riskiest steps in Lean, with small-case checks | — |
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

Each job is a read-only Claude Code run. It may read the repository but not write to it, and it
has no shell. Two roles get one thing more (`swarm.ROLE_TOOLS`): a prover may run the loop's own
gate on a file, and the novelty scout may search and fetch web pages. The loop pulls the
```` ```lean ```` and ```` ```sgm ```` blocks out of each answer and checks them itself, so an agent
cannot mark its own homework. The cycle folder keeps everything: what each agent was given, what
it answered, and what the checks found. `report.md` sums it up on one page.

## A whole cycle, unattended

`python -m semagram cycle <target>` runs the whole cycle with no one starting each stage. It
runs up to eight swarms in a row. Each one is told what the earlier ones found, and a mechanical gate
decides whether the next one runs:

| Stage | Jobs (S1's twelve, and S5's scout) | Gate before the next stage |
|---|---|---|
| novelty | the novelty scout, skipped for a second proof | `settled` ends the cycle |
| explore | an imaginer per lens, the matcher, the interpolator | none |
| sketch | a sketcher per strategy, then the sketch critic, for up to two rounds | none: a sketch informs what follows, and is kept |
| state | the formalizer, skipped when the target pins its own `statement:` | its semagram parses and names a new theorem; its definitions compile with no `sorry`, the statement elaborates after them, and every check is true |
| steps | one job states the sketch's riskiest steps over the pinned definitions, with small-case checks | none: a refuted step sends the sketch back for one more round |
| prove | a prover per strategy, with the sketch as their plan, then repair rounds while none passes; each may run the gate itself as it works | the named theorem, in a module of its own, proves exactly the pinned statement on the standard axioms, by the kernel's check |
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

**Sketch first (S8).** Before S8 a cycle went from the explorers' pictures straight to "pin a
statement, write the whole Lean proof", and kept nothing unless a file passed. In C004 to C015 the
prove stage took 79% of the spend, two thirds of it on files the gate refused, and in C012 and C015
the provers found the argument by hand and the cycle kept none of it
([research/lean-timing.md](../research/lean-timing.md)). So the argument now comes first, in
English, as a proof tree in the format of [problems/README.md](../problems/README.md):

- **Sketchers**, one per strategy and on Opus, write the argument most important step first. Each
  step says why it is believed (`evidence:` by heart, small cases by hand, numbers, or a library
  fact), keeps alternative routes (`alt:`) and wrong turns (`refuted:`), and says who proposed it.
- **The sketch critic** attacks the sketches, merges them into one tree, and says `settled` or
  `revise`. Up to `--sketch-rounds` rounds (2); `--sketch-rounds 0` runs a cycle as before, which is
  the other arm of H25.
- The formalizer pins the claim **with the sketch in front of it**, so the statement has the
  argument's shape (C004's missing cut, C010's three rules in one).
- **Steps**: each step gets a score, how much of the argument rests on it (its load) times how weak
  its evidence is, more when the critic doubts it. The `--early` (3) highest go to Lean first, only
  as statements over the pinned definitions with small-case checks, seconds each. A check that
  gives `false` refutes the step, and the sketchers get one more round with Lean's reason (H26).
- **The provers** get the tree as their plan: the steps Lean checked as lemmas to prove, the rest in
  the order of their scores.

The sketch may spend `--sketch-share` (a quarter) of a budget at most. It never gates the cycle: a
sketch that cannot be read is logged and the cycle goes on. Nothing in it is marked proved: an
agent's tree may not carry `lean:` or the evidence only Lean gives. Whatever the outcome, the cycle
folder keeps every sketcher's tree (`sketch/`), each round's merge (`sketch.r<k>.tree`), the last
one with Lean's word on its steps (`sketch.tree`), every node of every sketch in one tree
(`sketch.all.tree`), and one event a line in `sketch.jsonl`: each sketch, each merge with what it
kept, dropped, doubted and refuted, each round's scores beside the order written, each step Lean
checked, and the end. When no proof passes, `review.md` offers to keep the sketch as a problem's
tree, so the next cycle starts from the argument.

**The novelty scout** runs first, alone, on Sonnet. It searches the web for an earlier proof: the
OEIS entry and its history, lefttosolve.com and its pull requests in
github.com/lefttosolve2/open-math-agents, `research/settled-elsewhere.json`, Mathlib, arXiv,
Zenodo and the literature. It has the read-only tools and `WebSearch` and `WebFetch`, nothing more.
Its answer starts with one verdict line:

- `settled: <source and link>` ends the cycle, with the outcome `settled`, before it spends
  anything more. `report.md` names the source and quotes the scout. `review.md` recommends adding
  the source to `research/settled-elsewhere.json`, or running the cycle again with
  `--second-proof`.
- `partial: <what is known>` and `open: <where it looked>` let the cycle carry on. The scout's
  answer goes into the critic's note and into `report.md`.

An answer with no verdict line is asked once more, as the critic's is; after that the cycle carries
on. With `--second-proof` the target is known to be proved, so the scout does not run. With a
budget, the scout may spend a tenth of it at most: it is insurance, not the cycle. Like any job, it
is not run again on `--resume` once it has answered.

**Provers ask Lean as they work.** Each prover job, repair rounds included, has one more tool,
`check_lean`. It runs the gate the stage ends with on a whole file: comments removed, the scanner,
then Lean against the pinned statement. It answers whether the pinned theorem passed and, if not,
Lean's errors by line of the file. So a prover can try, read the error and try again within one
job, instead of hearing from Lean once per repair round. The tool is a small MCP server,
[`leantool.py`](../semagram/leantool.py), which Claude Code starts for that job alone
(`<job>.mcp.json`). It adds no shell and no way to write files: the scanner reads the text before
Lean does, and Lean compiles it in the cycle's scratch folder, inside the job's time limit and
budget. A job may try 30 times. Each try is logged to `<job>.tries.jsonl` with how long Lean took,
and `report.md` counts them for each prover. The tool is advisory: the stage's own gate judges the
final answer again.

**Plans and drafts (S10).** The same server offers `check_skeleton`, for a plan before its steps are
proved. The prover states each step as a hole, a proposition over the pinned definitions with
small-case checks, and writes a theorem that the holes imply the pinned statement. Lean checks each
hole on its small cases, so a false step fails in seconds, and then the skeleton, by the same gate
against a statement the loop builds from the holes. The holes are hypotheses of an ordinary theorem,
so no file with an unproved lemma is ever asked of Lean, and nothing about trust changes
([skeleton.py](../semagram/skeleton.py)). Every file a prover checks is kept in `drafts/<job>/`, so a
job loses nothing when it stops ([drafts.py](../semagram/drafts.py)):

- a repair round after a timeout, or after an answer with no Lean block, starts from the job's last
  draft and what Lean said of it;
- when a job's answer is not a proof but a draft its `check_lean` passed is, the stage's gate judges
  that draft again and takes it;
- every repair round is told of the lemmas in other jobs' drafts that compiled cleanly, to copy if
  they help. The gate checks them again in whichever file uses them.

`python -m semagram monitor` counts, across the cycle folders, how often each of these is used and
whether it ends in a proof, beside each arm's prove spend per proof
([research/proof-search-monitor.md](../research/proof-search-monitor.md)).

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
python -m semagram cycle "Rule 35, OEIS A271061" --second-proof "a preprint proves it by a certificate"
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

**A target settled elsewhere.** Before it spends anything, `cycle` reads the target for OEIS
A-numbers: `A271061`, or `a271061` in a semagram id. If an entry it names is proved elsewhere, it
refuses and says where. That is on lefttosolve.com, when its proofs are in
`.semagram/corpus/open-math-agents`, or in a source listed in
[`research/settled-elsewhere.json`](../research/settled-elsewhere.json), such as A. R. Cohen's
congress-lean. `--second-proof TEXT` lets it run anyway, as a second proof. TEXT says what the
earlier proof is and how it works. Then:

- every job's note says the target is already proved (TEXT), and that the aim is a proof a person
  can follow: a picture, a named invariant, no generated certificate;
- the critic is asked one more question: is this proof clearer than the earlier one, and why? Its
  `keep` then means correct *and* clearer;
- `report.md` and `review.md` say it is a second proof and quote TEXT.

`--resume` takes `--second-proof` too, and saves it in the cycle's options, as it does `--timeout`.
A resume of a cycle on a settled target is refused without it. The ranking
(`python -m semagram oeis`) reads the same two sources, so settled entries go to the bottom of
[research/oeis-conjectures.md](../research/oeis-conjectures.md).

**Partial proofs.** When no proof passes, a prover's Lean block may still have compiled cleanly,
with no `sorry` (the `complete` flag in `<job>.check.json`), but without the pinned theorem. Such a
file may prove part of the claim, or all of it under another name. In C010 a file proved the pinned
statement for two of its three rules, as `rule43_59_conjecture`, and the gate refused it only for the
name. So `report.md` lists each such job with its top-level theorems, and `review.md` adds a step
that suggests a reviewed partial shelve. The gate never accepts one by itself.

The files are the state. A rerun on the same folder skips every job that has answered, so a
cycle stopped by a crash, Ctrl+C or its budget carries on where it stopped.

The folder ends with three files for people. `report.md` gives the outcome, the scout's verdict,
the pinned statement, each gate's verdict, the provers' tries and the spend. `review.md` drafts
the walkthrough steps: shelve it, retry it or resume it. `draft.sgm` and `<job>.proof.lean` hold
what would be shelved. The outcome is one of `proved`, `unproved`, `unstated`, `dropped`,
`unjudged` (the critic gave no verdict), `budget` and `settled` (the scout found an earlier proof).
Even `proved` puts nothing in the library. A reviewed step copies the proof into `lean/Semagram/`,
and the semagram is marked proved only when `verify-all` passes.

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
