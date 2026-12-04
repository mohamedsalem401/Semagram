# The founding note

*Written on 4 December 2026, from the request that started the project. It says what Semagram is
for; [loop.md](loop.md) says how it works.*

## What it is

Semagram is an AI-assisted loop for mathematics. Its goal is **explainable mathematical
discoveries**: results that a machine has checked and that a person can understand.

It is a sibling of its author's other research loops. Pare runs machine-learning experiments, and
auto-review has a research loop of its own. Each has the same shape: the AI does the heavy
lifting in cycles, and a person reviews the work through short walkthroughs.

## The ideas it is built from

1. **A library of mathematical tools.** The library is made of small pieces that compose:
   definitions, lemmas, proof methods, and, in time, whole theories. Each piece is checked, and
   each makes the next one cheaper to reach.
2. **Imagination.** Agents look for ways to *see* a statement: a picture, a physical analogy, a
   game, a walk. Most good proofs start as a picture.
3. **Cross-matching ideas between fields.** The same pattern often turns up in different
   fields. A layering argument in geometry can be a telescoping sum in algebra. A balance in
   physics can be an inequality. The loop compares the *shapes* of ideas and looks for matches.
4. **Interpolation.** Between two known results there is usually a family that contains both,
   and a parameter can be varied to find the cases in between. The loop fits exact formulas to
   data and asks what lies between and beyond the facts it knows.
5. **AI swarms.** Many small agents work on one target at once. Each has a single role (imagine,
   match, interpolate, formalize, prove, criticize, explain, file) and a single angle. Breadth
   comes from the swarm. Correctness comes from Lean.
6. **Cycles.** Each cycle picks a target, works on it, has the result checked, explains it, and
   adds it to the library. Then the next cycle starts from a bigger library.

## Diagrams that LLMs can read

A **semagram** is one idea, written as a small graph in plain text. Its nodes are the objects
and the pictures. Its edges are the moves between them. Its steps are the explanation, in
order. The text is easy for a model to write and read, it diffs cleanly in git, and it draws as a
diagram for people. It can name the Lean declarations that prove its claim.

The format is in [semagram-format.md](semagram-format.md).

## Lean as the judge

Lean 4 is the loop's only judge of truth. Semagram puts a thin wrapper around it
([lean.md](lean.md)) that turns every check into data. It answers three questions: did this
compile, did it use `sorry`, and which axioms does the result rest on? The checks are
deterministic. The same text, toolchain and library always give the same answer, so every answer
can be cached and trusted.

This is what lets the AI **brute-force mathematics in a beautiful way**. The swarm can try many
ideas, proofs and phrasings, because only what Lean accepts is kept. Whatever is kept has to be
explained at a high level, as a picture and a few steps, and the explanation is tied to the
checked proof.

Over many cycles the library is meant to climb: from facts, to tools (definitions with their
lemmas), to methods (proof patterns that prove many facts), to theories (structures that
capture a pattern shared across fields). [library.md](library.md) describes these levels.

## Built in public, kept private where it matters

The whole loop lives in this repository and is public:

- the code;
- the walkthroughs;
- the maintainer's answers to them;
- the notes;
- the cycle records.

Personal information stays out. It goes in the git-ignored `private/` folder, and a pre-commit
check refuses commits that would leak it ([privacy.md](privacy.md)).

## What "breakthrough" means here, honestly

A loop that starts from core Lean will not prove a famous open conjecture in its first month.
The path is in three stages:

1. **Calibrate on known mathematics.** Rediscover classical results (sums of powers, Fibonacci
   identities, binomial identities) and check that the loop finds them, proves them, and explains
   them well. Every claim of "new" is checked against the literature first.
2. **Reach the edge.** Take on small statements that are true but rarely formalized or
   explained, and conjectures about integer sequences that a computer can test.
3. **Aim at real gaps.** Work on open problems where Lean can check a proposed answer, and
   where a picture of *why* would be worth as much as the proof itself.

Each stage is entered through a walkthrough, when the evidence says the loop is ready for it.

## The name

In Ted Chiang's *Story of Your Life* (the novella the film *Arrival* is based on), the linguist
Louise uses *semagram* for a single written unit of the heptapods' language. Their writing is not
read in a line. A whole thought is drawn at once, with its end in view from the start.

That is the goal for each unit of this library: one idea, seen whole, that a person and a
machine can both read.
