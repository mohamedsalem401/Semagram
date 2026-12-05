# T1 to T3 for the problems in n

*The problems-in-n half of [grid-proofs-plan.md](grid-proofs-plan.md). Program:
[grid-proofs-n.py](grid-proofs-n.py); output: [grid-proofs-n.json](grid-proofs-n.json). Claude did the
judging. Every row is shown so the maintainer can mark it again.*

## Readings and deviations, declared before each part ran

Where the plan leaves a choice open, this is the choice the program makes.

1. **Base quantities.** The locals of `a` keep their own names. The locals of any other function
   are named `function.local`. When `conjecture` itself calls `a`, those calls' locals are left
   out, because they are the same columns at another n. Constant columns are dropped, like short
   ones and repeats.
2. **Q's step 4.** A candidate counts as a restatement, and is dropped, when its strongest line is
   one of these:
   - word for word the strongest line of a(n);
   - a recurrence with the same lags and coefficients (any constant) as that line;
   - a recurrence with the same lags and coefficients as the conjecture's own recurrence.
3. **Q's ranking.** Candidates with no whole-sequence line come after all those with one, ordered
   by the bits their strongest line saves.
4. **`//` and mod** are taken only by a positive number, as the grid's own nodes do.
5. **C's moves.**
   - Lags are read from the whole-sequence lines among a quantity's four strongest lines.
   - Moduli are read from a `% m` or `mod m` on the right-hand side of any of those lines.
   - At most three of each are used, smallest first, with lags up to 40 and moduli from 2 to 64.
6. **C's first move is to scan the starting quantity on its own.** A proof step counts as
   produced when it shows up either in that scan or in a chain line. The plan's "a quantity X whose
   line has a lag" needs X's line, and this scan is how C gets it.
7. **C's leaves** are all the known quantities, base and given, whose first 32 values fit the
   bank's 64-bit rows. A quantity too large for that is still a target, but not a leaf.
8. **C's rounds.** The next round starts from the chain targets (at most three, by bits saved)
   that a line using a leaf described.
9. **C+, an extra outside the plan, not counted.** Each round also scans every known quantity Y
   itself, with the same leaves. The plan's C scans only Y(n) − Y(n − p) and Y mod m. A line such as
   "a(n) is P(n) at odd n" needs Y itself. C+ is reported apart and counts toward no bar.
10. **A084068's N past n = 10** comes from N(n + 1) = 6N(n) − N(n − 1) + 2, checked against the blind
    program's own search for n up to 10. The search takes minutes per term past n = 12.
11. **T3's given quantities** are every quantity a step's text names, gathered up to step k. A
    transition whose text names nothing new reuses the last chain run.
12. **Automata in T3.** C takes quantities in n, and the five automata proofs move between
    pictures. Their transitions are listed as "not applicable: picture". They count in the total
    as not found.
13. **C's bank has 6 nodes, not 7.** The plan fixes 7 only for Q. With ten extra leaves, a bank
    took 4 s to build at 5 nodes, 51 s at 6 and 760 s at 7, measured before C ran. About 40 builds
    are needed. A leaf line that takes 7 nodes is therefore out of C's reach.
14. **A leaf line must use some other quantity.** This was declared after C's first output came
    back and before anything was judged; T2 and T3 were then rerun. In that first output every
    target was "described" by its own leaf (`a: t(n) = q_a`), or by a telescoping sum of the
    quantity it was formed from (`a(n) - a(n-1): t(2) + ... + t(n) = q_a - 1`). A line now counts
    only if it uses a leaf other than the target itself and the quantity it was formed from. Up to
    12 lines per target are read, not 6, so the excluded lines do not crowd out the rest.

## T1. No step given: Q on five problems

For each problem, Q scanned the base quantities and every one-operation result (72 to 130
candidates after repeats were dropped). It dropped the restatements (12 to 30) and ranked the rest
by the length of their shortest whole-sequence line. These are the top five.

| Problem | Top five quantities, with their line | What the proof turns on | Mark |
|---|---|---|---|
| A084068 | `square_triangular.big` (= 2r²): `t(n) = 34 t(n-1) - t(n-2) + 4`, on 7 terms; `n ± big` and `big - n`: the same recurrence with one more factor; `r · big`: `204, -1190, 204, -1` | the coprime split N(N + 1) = 2m² into a square and twice a square, given by Pell numbers | partly |
| A245621 | `gcd(n, a)` and `gcd(s, k)`: `t(n) = -t(n-1) - t(n-2) - t(n-3) + 5`; `a // c`; `n % c`: `t(n) = -t(n-1) + 1`; `k // c = 2` | every step is forced unless an even-place term is a cube | not |
| A248982 | `n + k`: `t(n-1) + 2`; `n`; `k // s = 0`; `k // a = 0`; `n · k` | keep or lift the average to the next Fibonacci number; forced unless a lifting term is Fibonacci | not |
| A249264 | `a % j`; `k % j`: `-t(n-1) + 1`; `n // a = 0`; `k // t = 2`; `n + k` | collisions of n(5n - 3)/2 with triangular numbers, from a Pell equation | not |
| A249265 | `n // g = 0`; `k // h = 0`; `n + k`; `n`; `s // f = n` (the average is f: the definition) | forced unless an even-place term is Fibonacci | not |

**0 of 5 named, 1 partly.** Ranking by the shortest line puts trivial quantities first: n itself,
2n + 1, and quotients that are 0 or 2. Ranked by bits saved instead (not the plan's rule; shown
only as an observation), the top places go to products of two quantities, such as `a · s`. Each
satisfies a longer recurrence, as any product of two sequences that satisfy recurrences does. One
line outside the top five is worth a note: for A084068, `a · prev` satisfies
`t(n) = 6 t(n-1) - t(n-2) + 2`, the square-triangular recurrence.

## T2. One step given: C on the five problems

Each problem got the quantities its proof's first step introduces, as read from its `insight:`
line and fixed in the program before C ran:

- A084068: the Pell numbers P and their companions H;
- A245621: the term at even places (0 at odd places), and its distance above the cube below it;
- A248982: the average; the lifting term, which would lift the average to the next Fibonacci
  number; and whether the lifting term is itself a Fibonacci number;
- A249264: n(5n − 3)/2, and its gap to the triangular numbers, 8v + 1 − ⌊√(8v + 1)⌋²;
- A249265: the term at even places, and whether it is a Fibonacci number.

A row counts when a line of C states a step of the proof that comes after the given one. Many of
C's lines restate a definition in a disguise that rule 14 does not catch, such as
`gcd(x, pow(x, c))`, which is x, or a telescoping sum of a lag. They are read as what they say.

| Problem | Lines of C nearest a further step | Step? |
|---|---|---|
| A084068 | Pell identities between the given P and H, such as `H(n) - H(n-1) = 2(H - P)` and `P(n) - P(n-2)`, whose sum is H − 3. Also `a(n) - a(n-2) = 2(P - a(n-1))`, which is true because a alternates between H and P, but it does not say so. The insight's m, the root, is in the base only for n ≤ 12 (TOO_SLOW), too few for a lag target. | not |
| A245621 | Nothing about cubes. `s(n) - s(n-1) = a` is the definition of s. The even term's own line is a recurrence of order 7 with a constant. | not |
| A248982 | The indicator's own scan, `t(n) = 0` from n = 6: no lifting term is a Fibonacci number. That restates a given quantity's values, which the lemma explains. Fibonacci identities between the average f and the next Fibonacci number g, such as `average(n) - average(n-4) = g - f`. | not |
| A249264 | `s(n) - s(n-2) = heptagonal + tri(n)` at even n: the conjecture's own form, a(2n − 1) + a(2n). Nothing about collisions or a Pell equation. The first collision, at n = 221, is past the 200 terms. | not |
| A249265 | The even term's own line, `t(n) = 2 t(n-2) + t(n-4) - 2 t(n-6) - t(n-8)`: the Fibonacci recurrence squared, which every F(k + 1) + ck F(k) satisfies. So C finds the family the lemma is about, but not the member, and not that it is never a Fibonacci number. The indicator has no strong line. | not |

**0 of 5 count.** C finds identities between the quantities it is given, and recurrences of
each. It never states the step that comes next, which in every one of these proofs is a lemma: no
even-place term is a cube, no lifting term is a Fibonacci number, the collisions solve a Pell
equation. Those are facts about all n, and a line that holds on 200 terms can only restate them as
a column of zeros.

The three automata that T1 did not name are in [grid-proofs.md](grid-proofs.md). With them, T2
counts 2 of 8. The bar is half of the T1 failures, so giving one step is not enough to build on.

## T3. Known steps, one after another

The steps are those of `problems/a173644.tree`, `problems/a245621.tree` and the `insight:` lines.
For each transition from step k to step k + 1, C ran from the quantities named up to step k.
Transitions with no new quantity reuse the run before them (reading 11), so their lines are the same.

| Problem | Transition | Line of C | Found? |
|---|---|---|---|
| A173644 | 1 → 2: the least d depends only on n mod 7 | `d: t(n) = 7 - (2n mod 7)`, on all 200 terms | found |
| A173644 | 2 → 3: raise n by 7, d stays, a(n) grows by 2d | `a(n) - a(n-7) = d + d`, from n = 8 | found |
| A173644 | 3 → 4: each class mod 7 is a straight line | the same run: `7a(n) - 7a(n-7) = 14d`, which is step 3 again | not |
| A245621 | 1 → 2: no cube lies strictly between j³ and (j + 1)³ | `average = ⌊n/2⌋³` and `j^3 = ⌊(n - 1)/2⌋³`: the cubes are named, the gap between them is not | not |
| A245621 | 2 → 3: every step is forced unless an even term is a cube | the even term's recurrence of order 7 with a constant; nothing about cubes | not |
| A245621 | 3 → 4: 7j³ + 12j² + 8j + 2 is never a cube | the same run | not |
| A245621 | 4 → 5: no congruence rules it out | the same run | not |
| A084068 | 1 → 2: N and N + 1 are 2P² and H² | the recurrences of N, N + 1 and m (`6 t(n-1) - t(n-2)`), with no square or Pell number | not |
| A084068 | 2 → 3: m = PH | `m(n) - m(n-1)` sums to `P · H - 1`: m is PH | found |
| A084068 | 3 → 4: gcd(N, m) is P or H | the same run: Pell identities such as `cur(n) - cur(n-2) = 2(P - prev)` | not |
| A084068 | 4 → 5: the recurrence picks out that gcd | the same run | not |
| A248982 | 1 → 2: forced unless a lifting term is a Fibonacci number | the average's Fibonacci recurrence and `g(n) - g(n-4) = f`: identities of the Fibonacci numbers f and g | not |
| A248982 | 2 → 3: F(n + 2) + c F(n + 1) is never a Fibonacci number | the lifting term satisfies the squared Fibonacci recurrence, so it has the lemma's shape; the indicator is `t(n) = 0` from n = 6, which restates step 2 | not |
| A249264 | 1 → 2: the collisions solve a Pell equation | the triangular gap: `t(n) = 2 t(n-36) - t(n-72) - 2`, a period of 36 with no Pell equation; the first collision is past n = 200 | not |
| A249264 | 2 → 3: the first collision is 121771 | the same run | not |
| A249265 | 1 → 2: F(n + 1) + 2n F(n) is never a Fibonacci number | the even term satisfies the squared Fibonacci recurrence; the indicator has no strong line | not |
| A269815 | 2 transitions | not applicable: picture | not |
| A270088 | 2 transitions | not applicable: picture | not |
| A270287 | 2 transitions | not applicable: picture | not |
| A271005 | 1 transition | not applicable: picture | not |
| A271061 | 2 transitions | not applicable: picture | not |

**3 of 25 found** (3 of the 16 transitions in n). The bar is half, so the chain does not become a
role's tool. The three that came out share a shape: the next step is a *formula* in quantities
already named (a residue, a lag, a product). Every miss is a step of another kind: a lemma about
all n, a gcd, a Pell equation, or a number past the 200 terms. The scan reads columns, and those
steps are not columns.
