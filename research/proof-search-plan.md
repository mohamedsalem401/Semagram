# Covering more ways to a proof for less: five experiments, stress-tested

*Written on 5 Dec 2026 before any of the five ran. The maintainer asked which ideas might make the
loop cover a large surface of possible proofs faster or for less, so that they could be tested. Then,
the same day and before this page was committed, they asked for it to be stress-tested: build what
holds, build what only a dozen cycles can settle where the first evidence is good and watch it, and
drop the rest. This page is the plan after that test. The counts below come from the cycle folders
of C004 to C015 and from Lean, and every one can be recounted with `python -m semagram monitor`.*

## What the test changed

| | The idea | What the records say | Now |
|---|---|---|---|
| P1 | Close helper lemmas with a battery of tactics | The hole replay ([hole-replay-plan.md](hole-replay-plan.md)), committed first, asks the same question with bars of its own. Two sets of bars on one question let a result pick the one it passes | Replaced by the hole replay, running now; its bars decide the free rung |
| P2 | 24 Haiku outlines against 3 Opus outlines | In C015 the key fact came from a Sonnet imaginer, a cheap breadth stage the loop already has. The arms were matched by count, not spend. 24 outlines make more clusters than 3 by construction. A bigger model remembers more, so the bias is not shared | Redesigned; waits for S10's spend cap |
| P3 | A board, so a route is paid for once | "All nine provers found it on their own" is wrong: the imaginer named it, and it was in all nine prompts. Six of the nine were repair rounds of the same three jobs | Dropped. Its proxy is watched |
| P4 | Skeleton first, then holes | The skeleton needs no mode that lets unproved lemmas through: the holes can be hypotheses of an ordinary theorem. C013's provers sent `sorry` skeletons to `check_lean` unasked | The skeleton check is built and watched; the funnel waits for the replay |
| P5 | A warm Lean | Lean took 20% of the C013 provers' time, above the 15% bar, but a warm server saves only Lean's start, which the share does not measure | Not built. Each try now logs Lean's seconds; the bar moves to the start's share |
| — | Drafts, checkpoints and a lemma pool | 9 timeouts and 11 answers with no Lean block in C004 to C015. The scratch folder already held every try's file, and nothing read it back | Built and watched |

## Where the waste is, recounted

The plan said the folders of C004 to C015 were not on this machine. They are, in the worktree
`.claude/worktrees/cycle-driver/.semagram/cycles/`, and [the monitor](proof-search-monitor.md) reads
them. It counts 8,190 Lean lines in the prover answers of C004 to C015 (C013 aside), as
[lean-timing.md](lean-timing.md) did. 4,926 of them (60%) are in answers the gate refused;
lean-timing's 4,661 left out the C010 file a person shelved by hand. The prove stages cost $62.29
(lean-timing: $62.30), and nine jobs timed out.

Two of the three kinds of waste hold up. Work is thrown away with the file, and breadth is bought at
Opus prices. The third does not. In [C015](../cycles/C015.md), the geometry imaginer wrote that Rule
337 is the Ulam–Warburton automaton seen through its complement, and that line was in every prover's
prompt. The provers built on a shared finding, as the loop intends; they did not find it nine times.
In [C012](../cycles/C012.md), one of the three provers of the first round stated the "eight
different dynamics" in those words, and the explorers did not. The sketch stage (S8) now hands every
prover one merged plan, which is the design working, not waste.

## The experiments

### P1. The free rung: the hole replay
P1's question, whether automation alone closes the steps the loop needs, is the hole replay's, which
is committed with its own tactic list and bars and is running: 425 counted holes of the library, six
core tactics, each hole alone. Its bars decide. At 50% or more, the funnel gets automation as its
first rung; between 20% and 50%, the cheap-model rung carries it; under 20%, the effort goes into
sketches. P1's own bars (30% and 10%) are dropped, so that one question has one set of bars. P1's
induction-wrapped tactics are not in the replay; they can be a second replay with bars of their own.

### P2. Breadth from cheap models (the census), redesigned
The question stands: can many cheap outlines name the fact a proof turns on as often as a few
expensive ones? Four flaws are fixed before it runs:

- **Spend, not counts.** Narrow (Opus, one outline per proving strategy) runs first. Its measured
  spend per target is Wide's cap, and Haiku outlines run until the cap is reached.
- **Sound clusters only.** The judge marks each cluster sound, unsure or wrong, and only sound ones
  count as routes. Three outlines can never make more than three clusters, so counting every
  cluster would hand Wide the result.
- **A third arm, free.** For the targets with cycle records (C010, C012, C015), the explorers'
  answers say whether the stage the loop already has named the key fact. In C015 it did; in C012 it
  did not.
- **Memory is not shared.** The plan said both arms share what the models remember of these proofs.
  A bigger model remembers more, so a Narrow win may be recall. A Wide win is the stronger result.

Each outline runs in an empty folder with no tools, given only the OEIS name, the conjecture and the
definition. The bars: Wide names the key fact for at least as many targets as Narrow, and gives at
least 2 more sound routes per target, then a cheap census runs before the sketchers and each Opus
sketcher takes a different route. If Narrow names it for 3 or more targets than Wide, the census is
dropped. Otherwise the census goes to the critic only. Spend: S10 sets the cap.

### P3. The board: dropped
The board's premise was duplication, and the records do not show it (above). A board also costs
something the records value: independent provers that reach the same reduction corroborate it. The
sketch critic already merges routes between rounds. What stays is a free count, from the merged
sketches: steps the critic credits to two sketchers or more. If that count is high over a dozen
sketch cycles, the board comes back as a plan with its own bars.

### P4. Skeleton first, then holes
**Built: the skeleton check.** A prover states each step as a hole (`step <id>`, a one-line
`statement:` over the pinned definitions, `check` lines) and gives a file whose theorem
`<name>_skeleton` proves `(hole 1) → … → (pinned statement)`. The `check_skeleton` tool checks each
hole on its small cases, then the skeleton through the same gate, against a statement the loop builds
from the holes ([skeleton.py](../semagram/skeleton.py)). The answer tells the prover to prove each
hole as `<name>_hole_<id>` and close with `<name>_skeleton <name>_hole_a …`, which passes the
ordinary gate; a test runs exactly that through Lean. So S10's choice between a scratch mode that
allows unproved lemmas and pinning each hole is gone: this way has Lean check the plan early, and
the gate is untouched.

Why build it now: the provers already reach for it. In C013, the one cycle whose provers could run
Lean, the first try of two of its three provers was a file with `sorry` stubs, which the gate must
refuse. Draft, Sketch and
Prove (Jiang et al., 2023) and the subgoal decomposition of DeepSeek-Prover-V2 (2025) both put an
informal argument's steps into Lean as unproved subgoals before any is proved, and both found it
paid; the Lean blueprints of large projects work the same way.

**Waits: the hole funnel.** Proving holes as jobs of their own, up the ladder from the free rung to
Haiku, Sonnet and Opus, is the hole replay's decision. If it is built, it is built on this check.

**Dropped: successive halving by fewest holes left.** A skeleton with one hole, the whole claim, has
the fewest. Progress is the share of a skeleton's holes closed, and a hole that is the pinned
statement itself is refused. With three provers there are three skeletons, too few to halve.

The bar for the funnel stays as written: as many targets proved, for at least 30% less prove spend
per proof, against the pilot's sketch arm; three targets can refute, and can only point towards
support. Meanwhile the monitor counts skeletons checked, joined and refuted.

### P5. A warm Lean: measured, not built
The desk measure ran on C013, from its 39 logged tries and the files the gate kept in its scratch
folder: Lean took 1,354 of the provers' 6,822 seconds, 20%, from 2% to 48% by job. That is above
the 15% bar. But the bar measured the wrong thing. A warm server saves the time Lean takes to start
and import the library, not the time it takes to elaborate a proof, and C013's long tries (one of
300 s, one of 283 s, one of 158 s) are elaboration. A module that only imports the library took 3 to
11 s here, while another run kept eight Lean processes busy; unloaded, it is less.

So each try now logs Lean's seconds. The new bar: build a warm Lean only if, over the next twelve
cycles, Lean's start is at least half the time of the median try. The answer it gives is advisory in
any case, and the gate at the end of the stage stays cold and separate.

## Built, and watched

- **Drafts and checkpoints** ([drafts.py](../semagram/drafts.py)). Every file a prover sends to its
  Lean tools is kept in `drafts/<job>/`, and each try's log says how long Lean took and whether the
  file compiled cleanly. A repair round after a timeout, or after an answer with no Lean block,
  starts from the job's last draft. When a job's answer is not a proof but a draft its `check_lean`
  passed is, the gate judges that draft again and takes it.
- **The lemma pool.** Every repair round is told which files of other jobs compiled cleanly, with
  their theorems, to copy if they help. A clean compile means Lean and its kernel passed every
  declaration, so each lemma is proved, and the gate checks it again wherever it is used.
- **The monitor** ([monitor.py](../semagram/monitor.py)), which writes
  [proof-search-monitor.md](proof-search-monitor.md): for each cycle and each arm, the prove spend per
  proof, the Lean lines in refused files, timeouts and checkpoints, proofs from drafts, pooled lemmas
  that proofs use, skeletons and their holes, Lean's share of the time, the sketch steps credited to
  several sketchers, and H26's refuted steps. Its baseline is C004 to C015.

When to read it, and what would change the plan:

| What | Read after | Kept if | Else |
|---|---|---|---|
| Drafts and checkpoints | 12 cycles | any proof from a draft, or a round from a checkpoint that passes | kept: they cost no spend, only disk |
| The pool | 12 cycles | at least one proof uses a pooled lemma | the note leaves the prompts; it costs tokens in every repair round |
| The skeleton check | 12 cycles | provers use it, and a joined skeleton ends in a proof at least once | the tool and its prompt paragraph go |
| A warm Lean | 12 cycles | Lean's start is half the median try or more | stays unbuilt |
| The board | 12 sketch cycles | steps credited to several sketchers are a quarter of the merged steps or more | stays dropped |

## What else was considered

- **Splitting a statement into its cases**, so that C010's proof of two of three rules counts. The
  loop already reports such files and offers a reviewed partial shelve ("Partial proofs" in
  [docs/loop.md](../docs/loop.md)). Experiment C in [grid-steps-plan.md](grid-steps-plan.md) asks how
  to find the cases.
- **The nearest library proof as a template.** It needs a with-and-without run like H17, so it waits
  until P2 and the funnel have set a cheaper baseline.

## Order and cost

The hole replay is running and costs no Claude spend. P2 needs no cycle; its cap is S10's. The
skeleton check, the drafts, the pool and the monitor are built and cost nothing until a cycle runs.
H25's pilot is the next cycle spend, and the monitor reads it like any other cycle.

## What this does not settle

Whether the gains add up: each idea is measured alone against the same baseline. The targets are
mostly cellular automata and averaging sequences, so a result here says little about other fields.
C013 is the only cycle whose provers could run Lean, so every figure about tries rests on one
stopped cycle of 39 tries. The judges in P2 are models, with samples checked by Claude and every row
shown, so the maintainer can mark them again.
