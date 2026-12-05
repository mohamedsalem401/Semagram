# From the grid to a proof: the results

*Run on 5 Dec 2026, on the plan committed before anything ran: [grid-proofs-plan.md](grid-proofs-plan.md).
The automata half: tool L is [grid-proofs-ca.py](grid-proofs-ca.py), L2 is
[grid-proofs-ca2.py](grid-proofs-ca2.py), and the Lean writers are G
([grid-proofs-lean.py](grid-proofs-lean.py)) and G2 ([grid-proofs-lean2.py](grid-proofs-lean2.py)).
The problems in n are [grid-proofs-n.py](grid-proofs-n.py), with their own report
[grid-proofs-n.md](grid-proofs-n.md). Claude did the judging. Every row is shown so the maintainer
can mark it again.*

## In short

| Test | Result | The plan's verdict |
|---|---|---|
| T1. No step given | 2 of 10 named, both automata; of the five problems in n, none named and one partly | at most 2: a step must be given |
| T2. One step given | 2 of 8: A269815 and A271005, from L2's laws proved by G2; none in n | under half: one step is not enough to build on |
| T3. Known steps in a row | 3 of 25 transitions found, all in n | under half: the chain does not become a role's tool |
| T4. The open pool U1 | 0 of 8 | the method does not take down the open pool |
| T5. Reach and controls | a law for 542 of 1,024 rules (L2 adds 9); G2 proves 550 of the 551; no conflict | T4's claims stand (there are none) |
| T6. Frozen paths | 0 of 11: no frozen piece gives a step elsewhere | the pieces are specific to their problems |

What works with no help is narrow but real. For about half the rules, the grid finds the whole
picture as a small table over a cell's features, with no step given. G2 then writes a Lean proof
that the picture holds at every stage, and nothing is edited by hand: Lean accepts 550 of the 551
laws found. But the family's open conjectures sit on the other side. None of the 186 conjectures
on rules with a law is open, and the eight open ones are on rules that neither a table nor a digit
automaton describes.

## The automata: what L, L2, G and G2 do

**L** looks at each cell's features: whether it is on an axis or a diagonal, residues of x, y and t,
and its distance inside the growing edge. A *law* is a small table over at most four features. It
says which cells differ from the background, at every stage from some t0 on. L fits the table on
stages up to 40, and keeps it only if it predicts every cell of stages 41 to 80.

**L2** is the richer language declared before it ran. It adds residues mod 3, 6 and 8, wider edge
distances, and a band along the axes. It runs only on the rules L left without a law, and is
reported apart.

**G** turns a law into a core-Lean file that proves it for every stage:

- outside the light cone |x| + |y| ≤ t, every cell is the background;
- stage t0 is checked cell by cell;
- one induction step carries the law from stage t to t + 1. It splits on the five cells the rule
  reads and the cell it writes, and `omega` or `decide` closes each case.

G writes the whole file from the rule number and the law. Lean is the judge.

**G2**, written during the run, replaces G's step ([grid-proofs-lean2.py](grid-proofs-lean2.py)).
G's split is on whether the law holds at each of six cells, and a law with a large table turns each
of those into a long disjunction that `omega` must take apart. G timed out or ran out of memory on
31 laws. G2 splits on the cell's *situation* instead: a few small numbers, such as a coordinate
clamped to −2..2, a residue, or an edge distance clamped to a short range. Every feature of the
cell, of its four neighbours and of itself one stage later is a formula in these numbers.

- Python checks each formula on 400,000 cells first. Lean then proves it with `omega`.
- Each number gets a lemma, proved once, that lists its values, each with a linear fact about the
  cell: x ≤ −2, x = −1, and so on, or y % 3 = 1.
- The step splits on these lemmas one at a time. Where Python never saw a combination of values,
  `omega` shows from the facts collected so far that it cannot occur. So a gap in Python's sample
  makes Lean fail rather than the proof go wrong.
- In each final case every number is known, and `decide` evaluates the rule on the law's values.
  Rule 43's step has 430 cases.

The first version of G2 proved each split complete with `omega` on the unfolded clamps. That ran
Rule 245's check past 11 GB of memory. The linear facts brought it to 2.5 GB and 197 seconds.

Stage t0 is checked cell by cell inside the light cone, and by the same split outside it.

## T1. No step given

| Problem | What the proof turns on | L's law | Mark |
|---|---|---|---|
| A269815 (Rules 43, 59) | ON cells are one colour of a checkerboard square, OFF cells the other colour of a larger one | none | not |
| A270088 (Rule 73) | the seed's influence has died out by stage 4; only the blinking is left | from stage 4, no cell differs from the background | **named** |
| A270287 (Rules 145, 153) | at stage 2^k four lone dots each grow into a copy of the early pattern | none | not |
| A271005 (Rules 245, 501) | two steps turn "all ON except a plus of arm k" into the same picture with arm k + 1 | none | not |
| A271061 (Rule 261) | the plane becomes "everything ON except the origin", and that picture returns every two steps | from stage 0, only the cell on both an axis and a diagonal (the origin) differs | **named** |

L ran on Rule 35 for A269815, as the plan wrote, and found no law. The proof is about Rules 43 and
59, and L found none for them either.

**The problems in n: 0 of 5 named, 1 partly.** Q's top quantity for A084068 is 2r² from the blind
program's square-triangular search, with the line t(n) = 34 t(n−1) − t(n−2) + 4. It points at the
square-triangular numbers the proof is built on, but not at their split into a square and twice a
square. The other four top lists are trivial quantities, such as n and quotients that are 0. The
rows are in [grid-proofs-n.md](grid-proofs-n.md).

**In all, 2 of 10 named.** The plan's bar: at most 2 means a step must be given.

**L2, reported apart.** L2 names two more:

- Rules 43 and 59: a checkerboard (x + y mod 2), alternating with t mod 2, inside the square
  t − 2 max(|x|, |y|) that grows at half speed. That is A269815's insight. The half-speed feature
  is one the plan's writer added after reading this insight (deviation 2 of the plan).
- Rules 245 and 501: the band min(|x|, |y|) (a plus), the diagonals, and the diamond
  t − 2|x| − 2|y| that grows at half speed, alternating with t mod 2. That is A271005's "plus of
  arm k".

G2 proves all four laws in Lean (T2 and T5). A270287's picture is self-similar: four copies of
the early pattern, then sixteen. No table over a fixed set of features can state it.

## T2. One step given: 2 of 8

T1 left eight problems unnamed: three automata and the five in n.

For an automaton, the plan gives the picture its proof starts from and compares it with the
pictures. A problem counts if a further step of its proof comes out. Here the further step is the
induction: the picture at stage t gives the same picture at stage t + 1.

- **A269815 (Rules 43, 59): counts.** The stated picture is L2's law. G2 proves, in Lean and with
  no hand edit, that it carries from every stage to the next. Each rule's step has 430 cases.
- **A271005 (Rules 245, 501): counts.** The L2 laws of both rules are the stated "plus of arm k",
  and G2 proves that each carries to the next stage, in 1,314 cases.
- **A270287 (Rules 145, 153): not.** Neither rule has a law. Its picture is a digit automaton (see
  "Beyond tables"), the kind A. R. Cohen's preprint uses, but no tool here writes such a proof.

G2 was written during this run, after T1 failed, to replace G's step (see T5). Without it, no
further step comes out for any automaton, and T2 is 0 of 8.

**The problems in n: 0 of 5.** C, the chain of lags and residues, was given the quantities each
proof's first step introduces. It finds identities between them and recurrences of each, but never
the step that comes next. In every one of these proofs that step is a lemma about all n: no
even-place term is a cube, no lifting term is a Fibonacci number, the collisions solve a Pell
equation. A line that holds on 200 terms can show such a lemma only as a column of zeros. The rows
are in [grid-proofs-n.md](grid-proofs-n.md).

**2 of 8 count.** The plan's bar is half of the T1 failures, so giving one step is not enough to
build on.

## T3. Known steps, one after another: 3 of 25

The proof trees of A173644 and A245621, and the `insight:` lines of the other nine, give 25
transitions from one step to the next. C was given the quantities named up to each step.

- A173644, 2 of 3: the least d depends only on n mod 7 (`d = 7 − (2n mod 7)`), and raising n by 7
  adds 2d to a(n).
- A084068, 1 of 4: m = PH, as a telescoping sum of m's differences.
- A245621, A248982, A249264 and A249265: 0 of 9.
- The automata, 0 of 9: C takes quantities in n, and these proofs move between pictures.

The three that came out are each a formula in quantities already named. Every miss in n is a lemma,
a gcd, a Pell equation, or a number past the 200 terms. **3 of 25** is under the bar of half, so
the chain does not become a role's tool. The rows are in [grid-proofs-n.md](grid-proofs-n.md).

## T4. The open pool U1: 0 of 8

The eight entries are the x-axis of Rule 137 (A279141 to A279144) and of Rule 782 (A284024 to
A284027), each with a 2024 recurrence conjecture. All eight hold on n ≤ 600, far past the 22 to 36
terms the entries hold. Nothing here proves them.

- **No law.** L and L2 find no law for Rule 137 or Rule 782.
- **The axis does move as a wave.** Away from the origin, Rule 137's rows |y| ≤ 2 repeat exactly
  every 8 stages, shifted 8 cells outward: cell(t + 8, x − 8, y) = cell(t, x, y), on stages 30 to
  160. Row 3 does not. For Rule 782 only the axis itself does. This wave is what the recurrences
  record: the factor 1 − 10⁸x⁸ shifts the digits by eight places every eight stages.
- **But the wave is not closed.** A band of rows would give a proof if its next stage depended only
  on the band. It does not. We marked the cells needed to know the band, going back in time. A
  neighbour is not needed when the rule gives the same result whatever it holds. The needed cells
  still spread at the speed of light: from rows |y| ≤ 2 of Rule 137 at stage 120, they reach
  |y| = 50 by stage 57. Rule 782 spreads the same way. So the axis's regularity is carried by the
  whole plane, and the plane is not a table of features.

- **Not a digit automaton either.** A. R. Cohen proved several entries of this family with
  automata that read the binary digits of the stage and the coordinates (the congress-lean
  preprint, in [settled-elsewhere.json](settled-elsewhere.json)). Such a picture has a finite
  *2-kernel*: halve the scale k times, at each of the 8^k offsets, and only a fixed number of
  distinct pictures ever appears. Rules 137 and 782 fail this. Their counts of distinct pictures at
  k = 2, 3, 4 are 63, 410, 2,677 and 40, 288, 2,176, still growing about sevenfold per level (see
  "Beyond tables" below).

So the open axes are regular, but neither of the two known kinds of law describes the plane they
sit in. A proof of them would need a third kind.

## T5. Reach, with negative controls

- **Reach.** L finds a law for 542 of the 1,024 rules. L2 adds 9 of the 482 left: Rules 43, 59,
  62, 65, 245, 321, 323, 427 and 501. Eight of the nine hold from stage 0; Rule 427's holds from
  stage 20. Every law is in [grid-proofs-laws.json](grid-proofs-laws.json), with G2's verdict.
- **Out of sample.** All 542 laws of L still predict every cell of stages 81 to 200, with no
  exception, and so does Rule 427's law, the one L2 law G2 cannot prove (see below).
- **Proved.** G2 proves 550 of the 551 laws in Lean: all 542 of L's and 8 of L2's 9. Half of L's
  laws take under 20 seconds and none over 2.5 minutes. L2's take 4 to 15 minutes each, checked
  several at once. Rule 62 ran past its 15 minutes on a busy machine the first time, and passed in
  13 when given an hour. The one law left is Rule 427's, which starts at stage 20. G2 checks the first stage
  cell by cell with `decide`, and its `cell` is the plain recursion: at stage 20 that is about
  5²⁰ calls. G, the first writer, proved 364 of the 395 laws it finished.
- **The family.** Only 217 of the 3,291 family entries are about a rule with a law (157 with L's
  laws alone). They hold 186 of the 566 conjectures. lefttosolve.com proved 147 and disproved 36.
  Cohen's preprint proved A270084 and A271005, and the loop proved A271061. None of the eight open
  ones is among them.
- **Controls.** A law that Lean proves is the automaton itself from stage t0 on, so it cannot agree
  with a disproved conjecture there. One entry needs a word. lefttosolve marks A270088 disproved,
  yet Rule 73's law gives its closed form. The two agree: lefttosolve refuted Barker's recurrence,
  which reaches back to a(2) = 40, and stage 3 comes before the law's start at stage 4. The closed
  form for n > 2 is true, and the loop proved it.

## T6. Frozen paths: 0 of 11

The pieces that produced a known step are frozen in `MARKS` of
[grid-proofs-n.py](grid-proofs-n.py) and in the laws' feature sets:

- from A173644: the quantity r − n (its d), and the move "lag 7 of a, with d as a leaf";
- from A084068: the quantity 2r² (`square_triangular.big`), and the move "lag 1 of m, with P and H
  as leaves";
- from the automata: the feature sets of the laws of Rules 73 and 261 (L), and of Rules 43, 59 and
  245 (L2).

Each problem was then left out in turn, with the other problems' pieces tried first on it.

- **The automata.** A frozen feature set gives a law only where one was already found: on Rule 73,
  whose law is empty, any feature set works, and on Rule 261 the set of Rule 245 refits the same
  picture. Nothing new for A269815, A270287 or A271005, and nothing for Rules 137 or 782.
- **The problems in n.** A frozen piece is named after another program's locals, so only its
  shape carries over: "a local minus n", or "a lag of a, with a found quantity as a leaf". Q
  already forms every "Y − n" from the base quantities. Tried first, none of them states a step of
  the left-out problem: each satisfies the recurrence of Y itself, shifted by n. C already takes
  lags of a with every known quantity as a leaf. So freezing changes only the order in which
  things are tried.

By the plan's bar, the pieces are specific to the problems they came from.

## Beyond tables: digit automata

This part is exploratory, added after T4 failed. It holds no bar.

A picture is a *digit automaton* (2-automatic) when a finite automaton that reads the binary digits
of t, x and y gives each cell. Such a picture has a finite 2-kernel. Take every stage and
coordinate of the form 2^k t + a, 2^k x + b, 2^k y + c, for each k and each offset below 2^k, and
only finitely many distinct pictures appear. [grid-proofs-kernel.py](grid-proofs-kernel.py) counts
them in a window of 12 at k = 2, 3 and 4 ([grid-proofs-kernel.json](grid-proofs-kernel.json)).

- **701 rules** look automatic: the count stops growing from k = 3 to k = 4. **256** are
  explosive, growing fourfold or more per level, and **67** grow slowly.
- **Every rule with a law is among the 701.** A law is a formula in sums, comparisons and residues,
  and every such set is a digit automaton (Büchi and Bruyère), so this is a check, not a finding.
- **A270287's Rules 145 and 153** have a kernel of 9 pictures. That is the self-similar picture no
  table states, and an automaton states it at once.
- **The unsettled entries split along the same line.** Of the 18 conjectures lefttosolve has not
  settled, Cohen's preprint proved 7. Their rules have small kernels: five stop growing, and
  Rules 35 and 337 grow by 8 and 3 at the last level. The eight of U1 sit on Rules 137 and 782,
  which are explosive (63, 410, 2,677 and 40, 288, 2,176).

So the reach has a clear edge. Tables, which G2 proves, and digit automata, which a writer like G2
could prove by splitting on binary digits instead of a situation, cover the easy side. The open
conjectures are on the other side, where neither finite description exists in this window.

**Followed up in [grid-digits.md](grid-digits.md).** Finder D turns the kernels of the 150
automatic rules without a law into explicit automata, and 143 of them predict every cell to stage
511. A third writer, G3, proves them in core Lean by induction on the digits, and Lean accepts
all 143, Rules 145 and 153 among them.

## What this settles, and what it does not

- The grid finds a proof's picture with no step given only when the picture is a small table:
  2 of 5 automata with L, 4 of 5 with L2. G2 then proves such a picture in Lean with no help, at
  scale: 550 of the 551 laws found.
- The problems in n are not like that. Q and C find identities and recurrences among quantities,
  but the steps of these proofs are lemmas about all n, and 200 terms show a lemma only as a column
  of zeros. In a row of known steps, C finds the next one 3 times in 16, each time a formula in
  quantities already named.
- No test here makes the method certain to work on problems it has not seen. The open conjectures
  of this family are exactly where its laws stop: no rule with an open conjecture has a law, and
  Rules 137 and 782 are not digit automata either. Taking them down needs a third kind of
  description, which this run did not find.
