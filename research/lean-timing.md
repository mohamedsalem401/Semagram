# When Lean comes in: what cycles C004 to C015 spent

*5 Dec 2026. Read from the twelve cycle folders the driver ran (`.semagram/cycles/C004` to `C015`,
git-ignored), for walkthrough [S8](../walkthroughs/S8.md). The question, from the maintainer: does
the loop push its work into Lean too early, so that it throws away code it should never have
written, and loses ideas it should have kept?*

**Answer: yes in substance, though not in the letter.** The loop does not put every statement into
Lean. Its explorers write almost none. But a cycle goes from the explorers' pictures straight to
"pin one Lean statement, then write the whole Lean proof", with no step between where an argument
is written in English, attacked, and kept. A passing Lean file is the only thing a cycle can end
with. So the argument is worked out inside each prover job, under Lean's pressure, and it is lost
when the file fails.

## Where the spend went

Spend is at API prices, as each job reported it. Nine jobs timed out and reported nothing, so the
prove stage is undercounted: C007's first run alone used about 1.3 million Opus output tokens that
no report counts.

| Stage | Jobs | Spend | Output tokens | Lean lines written |
|---|---|---|---|---|
| prove (with repair rounds) | 59 | $62.30 (79%) | 2,045,495 (73%) | 8,190 |
| explore | 60 | $10.07 | 558,860 | 67 |
| judge | 6 | $2.05 | 23,713 | 0 |
| state (and restate) | 17 | $3.39 | 84,172 | 416 |
| explain | 12 | $1.12 | 94,452 | 1,257 |

Of the 59 prover answers, 11 passed the gate. They cost $20.02. The 48 refused ones cost $42.28,
two thirds of the prover spend. Of the 8,190 Lean lines the provers wrote, 4,661 (57%) are in files
the gate refused, and 2,253 reached the library.

## What the logs show

1. **The argument was found in English, then dropped.** In [C012](../cycles/C012.md) the provers
   worked out by hand that the 17 rules follow eight different dynamics. In
   [C015](../cycles/C015.md) all nine provers, over three rounds, worked from the fact that Rule 337
   is the Ulam–Warburton automaton turned inside out, and each round worked out its details again,
   because a repair round hands back Lean's errors and not the argument. *(Corrected on 5 Dec 2026:
   this page first said the provers found the fact on their own. The geometry imaginer named it,
   and it was in every prover's prompt; see [proof-search-plan.md](proof-search-plan.md).)* Neither cycle reached the
   critic: the driver ends `unproved` before the judge stage. Neither argument is in a tree or a
   semagram; it survives only as prose in the cycle records. One C012 prover wrote that a proof
   "written blind" would not compile, and so gave no file at all.
2. **The statement is pinned before anyone has an argument.** In [C004](../cycles/C004.md) the
   statement left out the cut into L's, so two proofs passed ($2.34) of a claim that did not join
   the picture; the critic caught it afterwards. In [C010](../cycles/C010.md) three rules were
   pinned as one, Rule 35's picture is different, and the gate refused all nine files, including
   one that proved Rules 43 and 59; it was rescued by hand. In C012, 17 rules with eight dynamics
   were pinned as one.
3. **When the idea was right, Lean was not the hard part.** C005, C006 and C008 each passed in the
   first round. In [C011](../cycles/C011.md) a prover spent 1,111 s and $3.62 on a 704-line file
   that failed on one line ("No goals"); the repair round fixed it in one turn for $0.86. Late Lean
   is cheap to repair; a wrong or missing argument is not.
4. **The prover prompt now asks for Lean from the first minute.** S5 gave provers `check_lean`,
   and the role says "use it early and often ... do not write a long proof blind". Only C013 used
   it, and it was stopped. Its 30 logged tries start with `sorry` stubs and type mismatches within
   the first minutes. No finished cycle has measured the tool yet.

## Where Lean early earned its keep

The case against Lean is not one-sided, and the change should keep what worked:

- **Prose by heart is wrong often enough to matter.** The Haiku scout made a false mathematical
  claim in [C003](../cycles/C003.md). A C012 prover quoted a term of A147562 "from memory". Two
  novelty claims were wrong (C003, C006). An English argument needs cheap checks that are not
  Lean: numbers, simulation, small cases, a critic.
- **Small-case checks are cheap and catch wrong statements.** The formalizer's `decide` examples
  cost seconds; no pinned statement in these cycles was false.
- **The data are thin.** Twelve cycles, mostly cellular automata, mostly on Opus, and most before
  provers could run Lean at all. Whether sketching first helps is a hypothesis to test, not a
  finding.

## What this suggests

A **sketch** stage between explore and state: provers write the argument in English, as a proof
tree (`problems/*.tree`), each step marked with its evidence (by heart, numbers, small cases) and
what rests on it. A critic attacks the sketch, and the sketches are merged. The statement is
pinned after that, so it has the argument's shape. Lean is then taken in order of risk, not of
writing: first the steps that most of the argument rests on and that are least checked, as a
statement with small-case `decide`s, which costs seconds; the full proof once the sketch stops
changing. A step Lean refutes goes back to the sketch, and the sketch is kept when Lean does not
finish, with its steps at `idea` or `tested`. Nothing is marked `proved` without Lean; that rule
does not move.

Where the line between sketching and Lean sits is itself the research question. S8 asks to record
it as two hypotheses and to test it in a small pilot.
