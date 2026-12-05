# Can the grid find a proof's intermediate steps? The results

*Run on 5 Dec 2026, on the plan committed before anything ran: [grid-steps-plan.md](grid-steps-plan.md).
The program is [grid-steps.py](grid-steps.py), its output [grid-steps.json](grid-steps.json), and the
blind programs it traced are in [grid-steps/](grid-steps/), checked against the OEIS terms by
`grid-steps/check.py`. Claude did the judging. Every row is shown so the maintainer can mark it again.*

## In short

| Experiment | Result | The plan's verdict |
|---|---|---|
| A. Traced definition | 3 of 11 named, 3 partly, 5 not | 2 or 3: trace, and let a role choose the columns to scan |
| B. Building blocks | 0 of 6 | drop it |
| C. Where it breaks | 2 of 3 | build it, but plain simulation gives the same answer without the grid |
| D. Referee | 3 of 5 caught | build it; it is plain code, not the grid |
| E. Folds | best 1.19×, everything together at most 1.33× | no option is a several-fold candidate |

On this record the grid does not cut the time to a proof several-fold. The plain checks (simulate,
compare, compute both sides) are worth building, because they are cheap and caught most recorded
mistakes. They save about a sixth of the spend, not most of it.

## A. The traced definition

The tracer records each local of the definition for every n, and five counts for each stage of a
cellular automaton. Each row below gives the strongest line that bears on the proof's `insight:`.

| Problem | What the proof turns on | The digest's line | Mark |
|---|---|---|---|
| A084068 | N(N+1) = 2m² splits into a square and twice a square, given by Pell numbers | `square_triangular.big: t(n) = 34 t(n-1) - t(n-2) + 4`; `a.prev: t(n) = 6 t(n-2) - t(n-4)` (the definition unrolled) | partly |
| A173644 | the least d with n² + 7m = (n + d)² depends only on n mod 7 | `a.r - n: t(n) = 7 - (2n mod 7)`, on all 200 n | **named** |
| A245621 | every step is forced unless an even-place term is a cube | `a.s: t(n) = n · ⌊n/2⌋³` and `a.c: t(n) = ⌊n/2⌋` (the average and its cube root; they restate the definition) | not |
| A248982 | each term keeps the average or lifts it to the next Fibonacci number; one lemma on F(n+2) + c F(n+1) | `a.f: t(n) = t(n-2) + t(n-4)`: the average moves up the Fibonacci numbers every second step | partly |
| A249264 | collisions with triangular numbers, from a Pell equation, first at a(986) | `a.s: t(2n) = n² · n`; nothing about collisions (the trace stops at n = 200) | not |
| A249265 | every step is forced unless an even-place term is a Fibonacci number; the addition formula | `a.f, a.g, a.h: t(n) = t(n-2) + t(n-4)` (the conjecture's Fibonacci numbers again) | not |
| A269815 | ON cells are one colour of a checkerboard square, OFF cells the other colour of a larger one | `radius: t(n) = ⌊(n+1)/2⌋`, parities, and recurrences that hold on 3 to 16 terms | not |
| A270088 | the seed's influence has died out by stage 4; only the blinking is left | `changed since t - 1: t(n) = 0` from stage 5 | **named** |
| A270287 | at stage 2^k four lone dots each grow into a copy of the early pattern: four times as many cells per doubling | `off the background: t(n) = 4 t(n-32)`, with `16 t(n-48)` and `64 t(n-56)` | **named** |
| A271005 | two steps turn "all ON except a plus of arm k" into the same picture with arm k + 1 | `on the axes: t(n) = t(n-2) + 4` and `radius: t(n) = ⌊n/2⌋`: a plus whose arms grow by one cell every two steps | partly |
| A271061 | the plane becomes "everything ON except the origin", and that picture returns every two steps | none: the digest is empty | not |

A270287 is the generous call. Its line holds on 23 stages and says "four copies", not "four lone
dots". Marked strictly it is 2 named, which falls in the same band.

**Not counted.** C012 (A270222, Rule 131): `on the axes: t(n) = t(n-2) + 4` and `radius: t(n) = n`.
Neither names the rules' dynamics. C015 (A271286, Rule 337): plus arms and radius again, and nothing
of the Ulam–Warburton picture turned inside out. Both are **not**.

**Seen in the trace, missed by the grid.** Rule 261's five columns are constant from stage 0. Exactly
one cell differs from the background at every stage, and nothing changes. That is A271061's whole
insight. Rule 73's count of cells off the background reads 1, 5, 5, 9 and then 0 from stage 4,
which is A270088's insight. The grid reported nothing for Rule 261. The base code already prices a
constant column at almost nothing, so no line can save bits on it. A plain test ("is this column
constant, or periodic, from some stage on?") would have named both.

## B. The problem's own building blocks

Each problem's three columns with the strongest patterns became leaves `c1`, `c2` and `c3`. The
target was then scanned again for n up to 40.

| Problem | Leaves | Strong lines that use a leaf | Counts? |
|---|---|---|---|
| A084068 | `a.cur - n`, `a.prev`, `a.prev - n` | `t(n) = n + c1`: the definition | no |
| A173644 | `a.v`, `a.v - n`, conjecture's `a.v` | `t(n) mod 2 = c2 mod 2`: the definition | no |
| A245621 | `a.s`, `a.s - n`, `a.x - n` | `t(n) = n + c3`; `t(2n+1) = n³` (the conjecture); a sum mod 9! (noise) | no |
| A248982 | `a.s`, `a.s - n`, conjecture's `a.s` | none | no |
| A249264 | conjecture's `a.s`, `a.s`, `a.s - n` | none | no |
| A249265 | `a.s`, `a.s - n`, conjecture's `a.s` | a sum mod 7⁷ (noise) | no |

The strongest columns are the definition's own running values, so every identity they give is the
definition unfolded. **0 of 6.**

## C. Where it breaks

1. **A249264's collisions.** The n up to 6·10⁸ where n(5n − 3)/2 is triangular are 1, 5, 221,
   1513, 71065, 487085, 22882613 and 156839761. They follow t(n) = 322 t(n−2) − t(n−4) − 96. Computed
   by hand afterwards, that rule gives 7368130225 and 50501915861 next, and both are collisions. The
   grid reported nothing. Eight terms leave one check for a rule with three coefficients, so it
   cannot pay for itself. **No.**
2. **C010's three rules.** The digests split Rule 35 from Rules 43 and 59, which is the split the
   pictures make. **Yes.**
3. **C012's seventeen rules.** The digests group them as {131}, {163, 171, 227, 235},
   {771, 787, 835, 851} and {803, 811, 819, 827, 867, 875, 883, 891}. This is exactly the grouping
   the pictures make at every stage up to 63. **Yes.** (Declared before the scan: the truth is
   picture equality, because the record's "eight dynamics" disagreed with itself. One prover's five
   classes split the last group by parity and by "exactly one". The simulation shows those eight
   rules draw the same picture.)

That is 2 of 3. Both successes match what comparing the simulated pictures says directly, and that
comparison is also how the truth was decided. The grid added nothing to it.

## D. The referee

| Cycle | What went wrong before Lean | Caught by computing or simulating? |
|---|---|---|
| C003 | a false claim | not known from the record |
| C004 | the cut was not pinned | no: the statement was true, only incomplete |
| C010 | Rules 35, 43 and 59 pinned as one picture | yes, before the prover starts |
| C012 | 17 rules pinned as one | yes, before the prover starts |
| C012 | a term quoted from memory | yes |

**3 of 5.** It is a plain function, so its value belongs to plain code and not to the grid. It
cannot judge novelty claims, timeouts or Lean syntax.

## E. How many folds

The 12 cycles C004 to C015 spent $99.18. Each option is credited with the spend its experiment says
it would have removed. As the plan says, this is an upper bound.

| Option | Spend removed | Fold |
|---|---|---|
| A. Traced definition | none of the missing arguments was named. Generously, crediting C008 and C011 with their whole prove stage: $8.90 | 1.0×, or 1.10× generously |
| B. Building blocks | $0 | 1.0× |
| C. Where it breaks | the provers after C010's and C012's wrong statements: $8.84 + $7.09 | 1.19× |
| D. Referee | the same two cycles | 1.19× |
| All of them | $24.83 | 1.33× |

**The ceiling.** Suppose every dollar spent on proving that failed, or needed repair, had been
saved. That covers C009, C010, C012, C013 and C015, plus C011's repair: $52.47. The fold would still
be only 2.1×. When the argument was right, proving was already cheap. So several folds cannot come
from saving spend on the problems the loop already proves. They can only come from proving what
it failed on, so the right measure is proofs per dollar. The biggest single item is C013,
$20.24 on Rule 35 with the argument missing. No automatic column named its checkerboard.

## What the literature says

None of these studies measures the time an idea saves apart from the time it takes to formalize it.

- **Counterexamples before proving:** Nitpick found counterexamples for 12 to 163 of 200 mutated
  theorems, depending on the theory ([1](https://www21.in.tum.de/~nipkow/pubs/frocos11.pdf),
  [2](https://www21.in.tum.de/~nipkow/pubs/itp10.pdf)). In Draft, Sketch, and Prove, an informal
  proof was worth 5.3 points, and filling the gaps 9.0 ([3](https://arxiv.org/abs/2210.12283)).
- **Traced runs:** Daikon's inferred invariants reached about 90% precision and recall
  ([6](https://www.cs.purdue.edu/homes/xyzhang/fall07/Papers/generate-specs-issta2002.pdf),
  [7](https://plse.cs.washington.edu/daikon/pubs/PolikarpovaCM2009-abstract.html)). DIG recovered
  all 41 polynomial invariants of its benchmark
  ([8](https://profsforrest.github.io/homepage/data/publications/2014-tosem-vu-invariants.pdf)).
- **Building blocks (theory exploration):**
  - HipSpec proved 80 of 85 ([9](https://www.cse.chalmers.se/~jomoa/papers/hipspec-cade.pdf)).
  - TheSy took CVC4 from 70 to 260 ([10](https://arxiv.org/abs/2009.04826)).
  - lfind went from 27.5% to 52.7% ([5](https://cseweb.ucsd.edu/~lerner/papers/lfind-oopsla2022.pdf)).
  - Lemmanaid reached 50% and 29% ([11](https://arxiv.org/abs/2504.04942)).
  - LEGO-Prover went from 47.1 to 50.4 ([12](https://arxiv.org/abs/2310.00656)), but its learned
    lemmas were rarely reused ([13](https://arxiv.org/abs/2410.20274)).
  - DreamProver went from 55 to 104 ([14](https://arxiv.org/abs/2604.26311)).
- **Learning from where a guess fails:** ICE-DT solved 100 of 133 and PIE 87 of 101
  ([15](https://www.cs.mcgill.ca/~xsi/data/nips18.pdf),
  [16](https://saswat.padhi.me/assets/pdf/pldi2016_pie.pdf)).

These programs are short and their invariants polynomial, which is where tracing does well. Our
proofs turn on pictures and on number theory, where it did worse here.

## What to build

1. **The referee, as plain code.** Before a prover starts: compute both sides of every pinned
   statement on small cases; simulate every rule a statement names and compare the pictures; check
   every quoted term against the entry. It caught 3 of 5 recorded mistakes and found C012's grouping
   exactly. It costs no Claude calls.
2. **Tracing as a tool a role asks for, not a stage that always runs.** It named 3 of 11 on its
   own, so a role that understands the problem chooses the quantity, as the A173644 pilot did. Run
   the plain tests on each traced column first: constant, periodic, or equal to another column from
   some stage on. Use the grid only for what is left. The plain tests would have named A270088 and
   A271061, which the grid's base code priced as nothing new.
3. **Drop building blocks.** They gave 0 of 6.

For several folds, the target is the argument the loop failed to find: Rule 35, Rule 131's groups,
Rule 337. The automata's arguments are all pictures (a checkerboard, a plus, four dots), and no
column of counts named any of the three. Whether a prover handed the drawn stages would find them is
not tested here. Like any claim that a helper is used, that needs H17's cycles run with and without
it.

## What this does not settle

- Whether provers use what they are given (H17).
- Claude judged the marks. Marking A270287 down leaves the verdict as it is. Marking any one of the
  three partly rows as named gives 4, which is the "build it" band; nothing more.
- The problems are mostly automata and averaging sequences.
- During the run, two fixes changed no recorded value: a 30-second limit per traced call (A084068's
  conjecture side took 478 s at n = 13), and keeping the leaves registered for the whole scan.
