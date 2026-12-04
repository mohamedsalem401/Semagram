# The search grid: a first probe

*Measured on 4 Dec 2026 by a throwaway script on one core of a laptop, with numpy. The script is not in the repository (numpy is not approved; walkthrough S6 asks). The numbers here are what S6's steps rest on.*

**Result:** a grid of 12 node-functions makes 213 million expressions of up to 8 nodes, which are only 3.0 million distinct sequences, built in 24 seconds. Scored against that bank, four known targets gave back their known patterns, and eight scrambled copies gave no strong hit, once a hit is weighed in bits of evidence rather than counted as an exact match. The nodes were chosen by someone who knew the targets, so this shows the grid can work, not that it does.

## The words

- **Node-function:** one operation on a sequence, such as `n mod 7`, a square, a running sum or a factorial.
- **Bank:** every distinct sequence that expressions of up to some number of nodes make, on n = 1 to 60. Two expressions that make the same sequence are kept once. The bank is built once and used for every target.
- **View:** a way of reading the target before comparing it: the target itself, its differences, its values mod m, one residue class `t(7n + 3)`, or another input such as `t(2n)`, `t(n^2)` or `t(2^n)`.
- **Hit:** a view of the target that equals a bank sequence on n = 1 to 40. It is **confirmed** when it also holds on n = 41 to 60, which the search never saw.
- **Scorer:** one measure of a hit. No hit is ranked by a single number.
- **Scrambled copy:** the target with its inputs shuffled, so it keeps its values and loses its structure. Whatever the grid finds there is noise.
- **Strategy:** the order in which nodes and views are tried. The probe has one: smallest first.

## How big the space is

The probe's nodes: the leaves `n`, 1, 2, 3, 5, 7; six one-input nodes (square, triangular number, half, running sum, power of two, factorial); six two-input nodes (`+`, `*`, `-`, whole division, `mod`, gcd).

| Nodes in an expression | Expressions as written | Distinct sequences | Seconds |
|---|---|---|---|
| 4 | 5,184 | 855 | 0.0 |
| 5 | 69,984 | 6,299 | 0.0 |
| 6 | 979,776 | 47,903 | 0.2 |
| 7 | 14,276,736 | 375,360 | 1.5 |
| 8 | 213,311,232 | 3,032,908 | 22.4 |

Dropping duplicates shrinks the space about 70 times at 8 nodes. What is left still grows about 8 times with each node. So a hundred times the compute buys about two more nodes, and a search by size alone ends near 11 or 12 nodes whatever is rented. More node-functions make each step steeper.

Depth has to come from elsewhere: views on the target's side (a view and a bank expression meet in the middle), exact linear relations among bank sequences, and strategies that choose what to try.

## What it found

Each target went through about 290 views.

| Target | Found, and confirmed on the unseen terms |
|---|---|
| The sum of the first n cubes | `t(n)` is the square of the n-th triangular number (3 nodes) |
| OEIS A173644, proved here ([a173644](../semagrams/a173644.sgm)) | each class of n mod 7 is a straight line: the second difference of `t(7n + r)` is 0 for every r |
| Collatz steps to reach 1 | `t(2^n) = n`; `t(2n) - t(n) = 1`; `t(4n) - t(n) = 2` |
| The number of divisors | `t(2^n) = n + 1`; `t(n^2)` is always odd |

What it did not find: A173644's closed form, which takes about 13 nodes, and any formula for the number of divisors, which needs prime factors and the probe has no node for them. Every Collatz hit is a fact anyone knows; nothing here points toward the conjecture.

## False alarms

Exact match is not enough. The number of divisors is even for every n that is not a square, so `t mod 2` is nearly all zeros, and a scrambled copy still "equals" simple bank sequences: 36 and 39 of its views matched on n up to 40, and 16 and 26 of those held on the unseen terms.

Weighing each hit in **bits of evidence** removes them. The bits are how unlikely the matched values are, judged by the values the same view takes on five other scrambled copies. A hit counts as strong when its bits pass the size of the search (the base-2 log of views times bank, about 30 bits) by a margin of 10.

| Target | Hits on the real target | Strong | Strong on two scrambled copies |
|---|---|---|---|
| Sum of cubes | 169 | 163 | 0, 0 |
| A173644 | 105 | 105 | 0, 0 |
| Collatz steps | 10 | 10 | 0, 0 |
| Number of divisors | 26 | 8 | 0, 0 |

The real strong hits carried 236 to 584 bits. The best hit on any scrambled copy carried 14.

Rank correlation, the soft scorer, does not rank anything by itself. Of 349,547 bank sequences, about 260,000 correlate above 0.5 with a real target, because they share its trend. Scrambled copies still reach 0.55 to 0.67 at best on 40 terms. Their top fifty fall to 0.13 to 0.31 on the unseen terms, and the real targets' hold at 0.50 and 0.89, so a correlation is worth reading only on terms the search did not see, and only after the trend is taken out.

Many strong hits say the same thing: 163 for the cubes, all of which follow from one. They have to be grouped before anyone reads them.

## What is not shown

- The nodes and views were picked knowing the targets. A blind test freezes them first.
- Four targets and eight scrambled copies are few.
- Whether a hit helps a proof was not tested. Finding the pattern is the half others have done; the half that is new here is handing it to the swarm and to Lean.

## Others who have done the first half

- [LODA](https://loda-lang.org/) mines programs for OEIS sequences with volunteers' machines; it passed 100,000 programs in 2023.
- Gauthier, Olšák and Urban, [Alien Coding](https://arxiv.org/abs/2301.11479) (2023): a search that learns from its own finds wrote programs for 84,587 OEIS sequences.
- [The Ramanujan Machine](https://arxiv.org/abs/1907.00205) (2019): a meet-in-the-middle search that conjectured continued fractions for constants, proved later by others.
- The OEIS's own Superseeker tries a fixed list of transforms on a sequence sent to it.

None of them carries a found pattern on to a checked proof.

## The plan S6 asks about

| Step | What | Done when |
|---|---|---|
| G0 | A blind test on an answer key, with the nodes, views and bars fixed first | recall by depth, strong hits on scrambled copies, and cycles with and without the grid's digest are measured against the bars |
| G1 | Node-functions, views, scorers and strategies as one file each, with who proposed it and why | a new one joins by passing the answer key, and strategies are hypotheses with a test |
| G2 | The digest goes to the interpolator and the formalizer, at the loop's Numbers stage | a cycle report shows which hits each role used |
| G3 | More depth or more pairs of sequences, on a GPU or rented machines | only if G0's recall is still rising at the laptop's depth |
