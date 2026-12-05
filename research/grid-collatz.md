# The grid on Collatz's sequences

*Run on 5 Dec 2026 with `python research/grid-collatz.py 7`: a bank of up to 7 nodes, and each
sequence computed here (200 terms for those in n, 49 levels of the tree of steps, and the record
setters below 3,000,000). It asks whether the grid says anything about the 3x + 1 problem beyond
what the rule itself makes plain. It decides nothing.*

## What it says

| Sequence | The digest | What it is |
|---|---|---|
| A006577, steps to reach 1 | `t(2n) - t(n) = 1` | plain from the rule: one halving step more |
| A006666, halving steps | `t(2n) - t(n) = 1` | plain from the rule |
| A006667, tripling steps | `t(2n) = t(n)` | plain from the rule |
| A025586, the highest point | even from n = 3 on | plain: the top comes right after a 3x + 1 step |
| the dropping time of n (steps until the path first goes below n) | 1 at every even n; a rule at lags 32, 64, ..., 160 said to describe the whole sequence | the first is plain; the rule is false (below) |
| A060445, the dropping time of 2n + 1 | 3 at every 4n + 1; a rule at lags 16, 32, ..., 160 said to describe the whole sequence | the first is the start of Terras's theorem (1976): for most n, n mod 2^k fixes the dropping time; the rule is false |
| A005186, how many numbers take k steps | nothing strong | |
| A033491, the smallest number that takes k steps | nothing strong | |
| A006877, starts that set a record for steps | nothing strong (the nearest came 28 bits short) | |
| A006884, starts that set a record for the highest point | nothing strong (the nearest came 8 bits short) | |

Nothing is unusual. Every strong line is either one step of the rule or classical.

## Two false claims, and why

On both dropping times the grid's strongest group was a recurrence that "describes the whole
sequence", with coefficients such as 12464693/3560771. Tried on terms the scan never saw (n = 201
to 2000), the first is wrong for 225 of 1,800 and the second for 450 of 1,800. They fail on the
classes of n whose dropping time n mod 32 (or mod 16) does not fix: the first misses are at
n = 207, 219, 223, 231, ..., which are 15, 27, 31 and 7 mod 32.

The cause is in what counted as evidence. The recurrence scorer fixes a rule's coefficients from
its first independent equations and counts every later equation the rule gets right as a
prediction. Here the later equations were all in classes where the dropping time is constant, and
any rule of this shape whose coefficients add up to 1 gets those right (the five coefficients of
the first rule add up to exactly 1). So the 25 predictions behind its 41 bits never tested its
coefficients; those were fixed by the few irregular terms, and nothing checked them. G1's key
could not show this, because its formulas are true recurrences; a sequence that is regular on
most classes and irregular on a few does.

Two ways to fix it, for the next key and plan (G1's key cannot be used to tune them):

- count as evidence only the equations that would have failed under a rival rule of the same
  lag and order: an equation every rule of that shape satisfies tests nothing;
- or charge a rule for writing its coefficients, the plain two-part code. 12464693/3560771 alone
  takes about 45 bits, which is more than the rule saved.

The first is the principled one. The second is simpler and also stops this case, at some cost to
true recurrences with large coefficients.

## What it suggests

On a problem as worked over as this one, every simple rule on the standard sequences is known, so
the grid can only find them again. As with the problems already proved
([grid-insight-pilot.md](grid-insight-pilot.md)), its use is as a quick test of whether a quantity
someone chose has a simple rule, and on irregular sequences its whole-sequence claims need the
fix above before they can be trusted.
