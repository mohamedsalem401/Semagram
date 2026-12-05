# F1 to F5: freezing what the grid finds

*The tests of [grid-freeze-plan.md](grid-freeze-plan.md). Loop: `semagram/grid/freeze.py`, with the
node types in `quantities.py` and the relations and workaround tests in `relations.py`. Program:
[grid-freeze.py](grid-freeze.py); output: [grid-freeze.json](grid-freeze.json), which holds every
shelved line, side item and dropped line with its round, its saving and the reason it was dropped.
Claude did the judging. The marks give every F1 line a kind by its number, so the maintainer can
mark again.*

## What came out

- **F1, the key with no step given: 11 of 16 on the shelf, 15 with the side list.** The bar for
  "the gaps can be filled" is 9. K5 is the one step stated nowhere.
- **F2, freezing pays.** With freezing off the shelves hold 6 key steps, 10 with the side list. The
  5 extra in F1 are all in two problems: K1 to K4 in A084068 and K7 in A245621.
- **F3, the detector does not hold.** No wrong drop among the 180 dropped lines read. But 93 of the
  240 shelved lines rebuild an earlier line, against a bar of 24. Without the 40 that only restate
  an earlier line class by class, it is still 53.
- **F4, the controls fail.** On shuffled data the loop shelved 2, 20, 0, 40, 0 and 18 lines, against
  a bar of 1 per problem. As registered, F1 does not stand. The lines are facts about single values,
  which shuffling keeps (every Fibonacci number stays one), not order found in noise. That reading
  comes after the result and does not change it.
- **F5, pool U2, no bar.** Of 43 entries, 13 say the conjecture back, 13 say something it implies,
  and 17 say nothing about a, or nothing at all: copies of n and junk, mostly on entries too short
  for the copy test.
- **No new step.** Of the 240 F1 lines, 20 state a key step and 19 state something else that is
  true and not a rebuild. All 19 are parts of the same proofs or one step from them: the
  recurrences of N, r and the two roots, the averages' closed forms, the odd-place term equal to
  the average, and in A084068 the root of b − 1 following a Pell recurrence, which is the classical
  descent. The other 201 are rebuilds (93) and junk (108).

## Readings and deviations, declared before the final run

Where the plan leaves a choice open, this is the choice the loop makes. Items 1 to 15 were settled
on trial runs of A084068 alone, before anything was marked. Items 16 to 21 came after F1 runs v1 to
v3 on all six problems, before the final run and before marking. The code was frozen before the
final run of F1, F2 and F4; F5 ran after it, unchanged.

1. **The bank has depth 6**, as chain C used it in [grid-proofs-n.py](grid-proofs-n.py): 3 s to build
   and 0.5 s a scan, against 56 s and 2 s at 7.
2. **Ranking.** An item's strength is the share of its quantity's cost it saves, to a tenth; then
   the shorter; then the larger net saving. Raw bits grow with the size of the numbers, so they
   rank a big quantity's weak line above a small quantity's exact one.
3. **A relation's price** includes its coefficients and the names of its quantities, and it saves
   only on the terms it was not fitted on.
4. **A workaround quantity** is a multiple of one frozen quantity, or of one shift of it by up to 3
   places, or a combination at the same place of frozen quantities or their products two at a time,
   plus 1, n, n² and (−1)^n. Never several shifts of one quantity at once: Pell numbers and their
   companions are combinations of two shifts of each other, and the plan forbids one banning the
   other.
5. **The closure rule.** A sum, difference or product of recurrence sequences has a recurrence
   anyway, and so has a class of one. Its line is dropped when the parts' recurrences, at any lag up
   to 12, account for its order.
6. **The rewrite rule.** A combination whose line is its part's line rescaled, or plus 1, n, n² or
   (−1)^n, is dropped; so is a degree-1 relation between a quantity and one of its parts.
7. **A closed form in the named sequences is preferred** to the scan's line for the same quantity:
   it implies any recurrence the quantity has.
8. **Base quantities left out:** loop counters (n plus a constant), constants, the conjecture's own
   locals, a later base quantity with the same values as an earlier one, and one that is an earlier
   one rescaled (x = αy + β) and shares an ingredient with it.
9. **Moduli for the class split** are read only from the base quantities' own lines.
10. **No combination of two class splits.**
11. **Questions** ("x is never a cube on the terms seen") are asked only of quantities made with no
    operation on two quantities, and go to a side list beside the shelf. They save no bits, so they
    have no bar and do not count toward the 40 lines.
12. **No relation search among combinations by + − ×**: such a combination is a relation of its
    parts already.
13. **What is frozen at the start** is written out in `INITIAL` in grid-freeze.py: the definitions as
    the blind program computes them, and the conjectures as recurrences where they have one.
14. **A relation counts for a quantity it determines**: every monomial holding that quantity is a
    power of it alone.
15. **A quantity with one value on nine terms in ten** is left out: there is nothing to describe.
16. **Sparse pricing.** A relation is priced by the better of two codes: on as many rows as all its
    columns need, or on as many as its own columns need, plus the bits to name which columns.
17. **A class with few terms** is matched against at most as many catalogue columns as it has
    terms, less three.
18. **The relation test divides** by the quantities near the candidate that are nonzero on its
    terms: those it names and those that frozen relations tie to them, six at most.
19. **A place's definition is frozen when the place is made**: x = i² + gap below, and the gaps on
    either side add up to 2i + 1; likewise for cubes and triangular numbers.
20. **Copies are not made.** A new quantity equal to one of the same routes past its first 8 terms,
    on at least 20 common terms, is dropped when it is made, and counted.
21. **"Never past k".** A question is also asked when a quantity's members lie only among its first
    8 terms; it says from where.

F5 was run twice. The first run stopped at its 19th entry, when Windows refused to open the output
file for writing for a moment. Writing now goes through a temporary file and retries. The second
run is the one reported.

## F1. The key, with no step given

| Key | Step | F1 | F2 |
|---|---|---|---|
| K1 | A084068: one of N and N + 1 is a square, the other twice a square | 26: N + 1 is a square at even n; 36: N + 1 = 2b² at odd n, b = r // a; with 8 and 9 for N | — |
| K2 | a(n) is the root of N's square part, N = a² or 2a², alternating | 8: N's square core is ½(−1)^n + 3/2; 9: a² = −½ N · core + 3/2 N | — |
| K3 | r is the product of the two roots | 19: r = a · root of (big // N), and big // N is N + 1 | — |
| K4 | a unit relation between the roots | 18: (N // a)² = 2 (r // a)² − ½(−1)^n − 3/2, which is b² − 2a² = 1 at even n and a² − 2b² = −1 at odd n | — |
| K5 | the factors are coprime, and gcd(N, r) is the root a | — | — |
| K6 | A173644: each class of n mod 7 is a straight line in n | 2, 3, 7, 8, 9, 14, 15: all seven | 17, 18, 22, 23, 24, 29, 30: all seven |
| K7 | A245621: the even-place term is a cubic | 11: a[2k] = 7/8 n³ − 9/4 n² + 5/2 n − 1, which is 7k³ − 9k² + 5k − 1 | — (30 has a // c = 7c² − 9c + 4 only) |
| K8 | the average is a cube, of ⌈n/2⌉ or the like | 2: c = ¼(−1)^n + ½ n − ¼, which is ⌊n/2⌋ | 2: the same |
| K9 | no even-place term is a cube | side: never a cube on its 100 terms, strictly between cube(i) and cube(i + 1) | side: the same |
| K10 | A248982: the average is a Fibonacci number with a linear index | 8: f[2k] = F(k) + 2F(k + 1), which is F(k + 3) | 10: the same |
| K11 | the even-place term is F(m + 2) + 2m F(m + 1) | 10: a[2k] = F(k) + F(k + 1) + 2k F(k + 1) | 22: the same |
| K12 | no even-place term is a Fibonacci number | side: never one past k = 4 | side: the same |
| K13 | A249264: the odd-place term is n(5n − 3)/2, the even-place term the triangular average | 3: a[2k] = k(k + 1)/2; 5: a[2k + 1] = (5n² + 4n − 1)/8, which is m(5m − 3)/2 with m = k + 1 | 4 and 10: the same |
| K14 | a heptagonal number is triangular exactly on a Pell equation, first past the start at 221 | side: a[2k + 1] is triangular exactly when X² − 1280 Y² = 1024, X = 80n + 32; the first past the terms seen is n = 441, the 221st odd place | side: the same |
| K15 | A249265: the even-place term is F(m + 1) + 2m F(m) | 7: a[2k] = F(k + 1) + 2k F(k) | 22: the same |
| K16 | no even-place term is a Fibonacci number | side: never one past k = 3 | side: the same |

F1 states 11 on the shelf and 4 more on the side list. The bar is 9 of 16, so by F1 alone the gaps
can be filled. Three things weaken that:

- **The node types and every rule above were chosen on these six problems.** F1 is in-sample. It
  shows the gaps *can* be filled, as the plan says, and nothing about other proofs.
- **K6 restates the frozen conjecture.** A173644's conjecture is a(n) = 2a(n − 7) − a(n − 14), and
  "each class is a line" says the same with the coefficients filled in. The key counts it, so it is
  counted.
- **K7 and the odd half of K13 follow by one subtraction** from closed forms of the partial sums
  shelved before them, and those are the definition with the average's closed form put in. The
  proofs go the same way, so the real step is the average's closed form (K8, and A249264's line 1).
- **K5 is not stated.** gcd(N, r) = a is the frozen definition, and no line says that N and N + 1,
  or the two roots, are coprime.

## F2. Freezing pays

With freezing off, nothing is frozen and nothing is dropped but exact repeats and copies (item 20).
The shelves hold 6 key steps (K6, K8, K10, K11, K13, K15), and the same 4 on the side lists. F1
holds 5 more: the bar is 2. The rest of the F2 shelves are the naive lines freezing exists to stop.
A084068's is the definition said again (lines 4 to 6 and 21 to 26) and 20 recurrences of sums and
products such as N + r. A245621's is mostly sums and differences such as a + s and c − s, and
floors of them.

The gain is in two problems only. On the other four the key steps come in round 1, before freezing
has anything to do.

## F3. Workarounds caught

**Wrong drops: 0.** Claude read 30 dropped lines per problem, drawn with the fixed seed. None states
K5, K9, K12, K14 or K16, the key steps the shelves lack. The reason a line gives is often loose: "x
rebuilds the frozen a" names only the first frozen quantity of the combination that gives x's
values.

**Misses: 93 of 240.** A shelved line was marked as one of five kinds:

- **key**: it states a key step;
- **new**: true, and not a rebuild of an earlier line;
- **rebuild**: it says what an earlier shelved or frozen line says, through a definition, a copy,
  a substitution or a floor;
- **class rebuild**: a closed form or line for one class of a quantity whose line for all n was
  already shelved or frozen;
- **junk**: a floor, mod or gcd built on known quantities, true and saying nothing a reader of the
  earlier lines needs.

Rebuilds and class rebuilds are the misses.

| Problem | Dropped | Read | Wrong drops | Key | New | Rebuild | Class rebuild | Junk | Misses per 10 lines |
|---|---|---|---|---|---|---|---|---|---|
| A173644 | 277 | 30 | 0 | 7 | 1 | 1 | 18 | 13 | 4.8 |
| A084068 | 215 | 30 | 0 | 6 | 7 | 21 | 3 | 3 | 6.0 |
| A245621 | 222 | 30 | 0 | 2 | 2 | 22 | 2 | 12 | 6.0 |
| A248982 | 349 | 30 | 0 | 2 | 4 | 1 | 4 | 29 | 1.3 |
| A249264 | 667 | 30 | 0 | 2 | 1 | 6 | 10 | 21 | 4.0 |
| A249265 | 328 | 30 | 0 | 1 | 4 | 2 | 3 | 30 | 1.3 |
| All | 2058 | 180 | 0 | 20 | 19 | 53 | 40 | 108 | 3.9 |

The bar is at most 2 wrong drops and at most 1 miss in 10 lines. The detector fails on misses, in
every problem, and would fail without the class rebuilds too (2.2 in 10). The line numbers of every
kind are in `marks` in the JSON.

What gets through, by kind:

- **A closed form put into a frozen definition.** s[2k] = n⁴/8 is s = n c³ with c = n/2
  (A245621 lines 3 and 10; A249264 lines 2 and 4). The relation test multiplies frozen relations by
  1, n or one quantity; putting c = n/2 into c³ needs c², so it is out of reach.
- **A copy the copy test does not see.** A place is not compared with the combinations: "the square
  gap above big" is N + 1, so big = gap² − gap is the definition again (A084068 lines 10, 12, 24,
  25, 28 and 29).
- **A fact said again through a floor.** After a² = N(3 − core)/2, the line N // core = a² says it
  again (A084068 11, 15, 16, 30, 34, 38; most of A245621 16 to 40). Floor division has no frozen
  definition, so no relation test can see through it.
- **n times a recurrence.** s's line follows from f's and s = n f (A248982 4, A249265 3).
- **Class splits.** The closure rule drops a class's recurrence but not its closed form or its scan
  line (40 lines).

Junk is the other half: floors, mods and gcds of known quantities that are periodic or nearly so.
They clear the bar because the bar prices bits, and a periodic sequence saves them. A248982 and
A249265 have 29 and 30 such lines, from round 4 on.

## F4. Controls

| Problem | Lines shelved | Stopped | What they are |
|---|---|---|---|
| A173644 | 2 | no line clears the bar | v[2k] and v[2k + 1] are squares: the frozen "v is a square", class by class |
| A084068 | 20 | 30 minutes | big = i² + i and N = core · root², with core 1 or 2, for each value; the same for the gaps beside big; restated through floors |
| A245621 | 0 | no line clears the bar | |
| A248982 | 40 | 40 lines | f and g, class by class, are Fibonacci numbers (1 to 4); gcd(f, g) is one (5); 35 lines of gcds, floors and mods of Fibonacci indices |
| A249264 | 0 | no line clears the bar | |
| A249265 | 18 | 30 minutes | f, g and h class by class (1 to 5); gcd(f, h), gcd(f, g) and gcd(g, h) are Fibonacci numbers (6 to 8); 10 lines on their indices |

The bar is at most 1 line per problem, and four problems are over it. As registered, the new node
types find patterns in shuffled data, and **F1 does not stand**.

What the lines are does not change that, but it says what to fix:

- **Every line is a fact about single values.** Shuffling each base quantity on its own keeps its
  values, so it keeps every fact that holds value by value: each f is a Fibonacci number, each big
  is i(i + 1), each N is a square or twice one. The gcd of two Fibonacci numbers is a Fibonacci
  number whatever the order (gcd(F_m, F_n) = F_gcd(m, n), Lucas, 1876). The plan assumed a shuffle
  leaves nothing to find. That was wrong for the node types that look at one value at a time:
  places, square parts and memberships.
- **A frozen membership does not cover its classes.** "v is a square" is frozen; "v at even n is a
  square" is a new quantity with new values, so it is shelved. In F1 this did not show, because
  each class was frozen by an earlier line first.
- **The 30-minute cap stops a run only between rounds**: A084068 and A249265 ran 40 and 75 minutes.

## F5. Pool U2

The 45 conjectures of pool U2 are in 43 entries. Each ran from the entry's terms a and from n,
named j, both frozen, for at most ten lines and 300 seconds. There is no bar. What the first ten
lines are, entry by entry:

| What the lines are | Entries |
|---|---|
| nothing clears the bar | A077594, A091680, A395495 |
| only j = n, class by class | A103673, A210247 |
| the conjecture said again: its closed form on each class, or n times its recurrence | A039824, A212294, A227589, A235399, A245621, A246779, A246780, A261993, A270084, A270287, A271005, A284670, A366724 |
| something the conjecture implies, said another way | A025064, A186783, A251619, A261878, A270088, A274334, A284672, A284815, A288249, A326169, A338089, A365020, A395008 |
| only copies of n and junk | A032096, A032098, A171775, A179967, A214799, A226917, A269815, A271061, A288247, A322048, A338024, A352148 |

None says anything toward a proof. With only the terms to look at, the loop can at best say the
conjecture back: A270088's root of a is 2 t(n − 1) + 1, so a is (2^(n + 1) − 1)², which is the
conjectured 4 · 4^n − 4 · 2^n + 1 factored; A284815's gcd(a, n) = n from n = 17 is a = 0 seen
through a gcd.

Most lines are copies of n, for two reasons. Since j is n, any quantity equal to n, such as j % a
once a > n, or gcd(j % a, j), is a closed form in n, and a closed form is never a workaround. And
many entries are short: the twelve with only junk have 10 to 29 terms, A171775 and A214799 have
11 and 10. The copy test needs 20 common terms and the workaround test 15, so on a short entry
neither runs, and the cube core of the cube core of n, which is the cube core again, is shelved
nine times.

The first ten lines of every entry:

<details><summary>A025064: 10 lines, stopped at 10 lines shelved</summary>

1. `(a // j): t(n) = t(n-27) + 83  (from n = 3)`
2. `(a // j)[2k+0]: t(n+1) - t(n) = (5 + (n // sq(3)))  (t(k) is (a // j)[2k+0] at n = 2k+0; from k = 9)`
3. `(a // j)[2k+1]: t(n+1) - t(n) = (7 - (n // sq(3)))  (t(k) is (a // j)[2k+1] at n = 2k+1; from k = 8)`
4. `((a // j) // j): t(n) mod 3 = (sq(7) // cumsum(3))  (from n = 5)`
5. `square core of ((a // j) // j): t(n) mod 2 = 1  (from n = 5)`
6. `[(((a // j) // j) * j)] = 3 n (from n = 17)`
7. `[(j * square core of ((a // j) // j))] = 3 n (from n = 17)`
8. `[((a // j) // ((a // j) // j))] = n + 5 (from n = 17)`
9. `[((a // j) // square core of ((a // j) // j))] = n + 5 (from n = 17)`
10. `[((a // j) // j)] = - 2 [square core of ((a // j) // j)] + 3 [square root of (((a // j) // j) * square core of ((a // j) // j))]`

</details>

<details><summary>A032096: 10 lines, stopped at 10 lines shelved</summary>

1. `cube core of j[2k+1]: t(n) = t(n-1) + 2  (t(k) is cube core of j[2k+1] at n = 2k+1; from k = 0)`
2. `cube core of j: t(2n+1) = (n + cumsum(1))  (from n = 1)`
3. `cube core of cube core of j[2k+1]: t(n) = t(n-1) + 2  (t(k) is cube core of cube core of j[2k+1] at n = 2k+1; from k = 0)`
4. `(cube core of j[2k+1] % a[2k+1]): t(n) = t(n-1) + 2  (t(k) is (cube core of j[2k+1] % a[2k+1]) at n = 2k+1; from k = 0)`
5. `gcd(cube core of j[2k+1], j[2k+1]): t(n) = t(n-1) + 2  (t(k) is gcd(cube core of j[2k+1], j[2k+1]) at n = 2k+1; from k = 0)`
6. `cube core of (cube core of j[2k+1] % a[2k+1]): t(n) = t(n-1) + 2  (t(k) is cube core of (cube core of j[2k+1] % a[2k+1]) at n = 2k+1; from k = 0)`
7. `cube core of gcd(cube core of j[2k+1], j[2k+1]): t(n) = t(n-1) + 2  (t(k) is cube core of gcd(cube core of j[2k+1], j[2k+1]) at n = 2k+1; from k = 0)`
8. `cube core of cube core of cube core of j[2k+1]: t(n) = t(n-1) + 2  (t(k) is cube core of cube core of cube core of j[2k+1] at n = 2k+1; from k = 0)`
9. `(cube core of cube core of j[2k+1] % a[2k+1]): t(n) = t(n-1) + 2  (t(k) is (cube core of cube core of j[2k+1] % a[2k+1]) at n = 2k+1; from k = 0)`
10. `gcd(cube core of cube core of j[2k+1], j[2k+1]): t(n) = t(n-1) + 2  (t(k) is gcd(cube core of cube core of j[2k+1], j[2k+1]) at n = 2k+1; from k = 0)`

</details>

<details><summary>A032098: 10 lines, stopped at 10 lines shelved</summary>

1. `cube core of j: t(2n+1) = (n + cumsum(1))  (from n = 1)`
2. `j = - 6 [cube core of j] + 7 [square root of (cube core of j * j)]`
3. `square root of (cube core of j * j): t(2n+1) = (n + cumsum(1))  (from n = 1)`
4. `[square root of (cube core of j * j)]^2 = [cube core of j] * [square root of (j * square root of (cube core of j * j))]`
5. `j = - 4/3 [cube core of j] + 7/3 [square root of (j * square root of (cube core of j * j))]`
6. `square root of (j * square root of (cube core of j * j)): t(2n+1) = (n + cumsum(1))  (from n = 1)`
7. `cube core of square root of (j * square root of (cube core of j * j)): t(2n+1) = (n + cumsum(1))  (from n = 1)`
8. `[square root of (cube core of square root of (j * square root of (cube core of j * j)) * square root of (cube core of j * j))]^2 = [cube core of j] * [square root of (cube core of square root of (j * square root of (cube core of j * j)) * square root of (j * square root of (cube core of j * j)))]`
9. `[square root of (cube core of square root of (j * square root of (cube core of j * j)) * square root of (j * square root of (cube core of j * j)))]^2 = [cube core of square root of (j * square root of (cube core of j * j))] * [square root of (cube core of square root of (j * square root of (cube core of j * j)) * j)]`
10. `[gcd(cube core of square root of (j * square root of (cube core of j * j)), square root of (cube core of j * j))]^2 = [cube core of j]^2 - 3 [cube core of j] + 3 [gcd(cube core of square root of (j * square root of (cube core of j * j)), square root of (cube core of j * j))]`

</details>

<details><summary>A039824: 8 lines, stopped at no line left clears the bar</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `[(a // j)] = n - 1 (from n = 5)`
4. `a[2k+0] = n^2 - 3 (from n = 10)`
5. `a[2k+1] = n^2 - 3 (from n = 9)`
6. `[gcd((a // j), a)] = - 1/2 (-1)^n + 3/2 (from n = 9)`
7. `gcd(a, j): t(n) = - t(n-1) - t(n-2) + 5  (from n = 7)`
8. `j[2k+1]^2 = - 5/3 a[2k+1] * [gcd((a // j), a)[2k+1]] + 89/9 [gcd((a // j), a)[2k+1]]^2 + 13/3 a[2k+1] - 25 [gcd((a // j), a)[2k+1]] + 121/9`

</details>

<details><summary>A077594: 0 lines, stopped at no line left clears the bar</summary>

No line.

</details>

<details><summary>A091680: 0 lines, stopped at no line left clears the bar</summary>

No line.

</details>

<details><summary>A103673: 2 lines, stopped at no line left clears the bar</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`

</details>

<details><summary>A171775: 10 lines, stopped at 10 lines shelved</summary>

1. `cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
2. `cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
3. `cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
4. `cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
5. `cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
6. `cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
7. `cube core of cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
8. `cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
9. `cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
10. `cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`

</details>

<details><summary>A179967: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 0)`
2. `((j % a) % a): t(n) = n  (from n = 0)`
3. `gcd((j % a), j): t(n) = n  (from n = 0)`
4. `(((j % a) % a) % a): t(n) = n  (from n = 0)`
5. `(gcd((j % a), j) % a): t(n) = n  (from n = 0)`
6. `gcd(((j % a) % a), j): t(n) = n  (from n = 0)`
7. `gcd(gcd((j % a), j), j): t(n) = n  (from n = 0)`
8. `gcd(((j % a) % a), (j % a)): t(n) = n  (from n = 0)`
9. `((((j % a) % a) % a) % a): t(n) = n  (from n = 0)`
10. `((gcd((j % a), j) % a) % a): t(n) = n  (from n = 0)`

</details>

<details><summary>A186783: 10 lines, stopped at 10 lines shelved</summary>

1. `(a // j): t(n) = t(n-2) + 1  (from n = 5)`
2. `(j % a): t(n) = n  (from n = 4)`
3. `gcd(a, j): t(n) = gcd(n, tri(n))  (from n = 5)`
4. `(a % j): t(n) = half(gcd(n, half(sq(n))))  (from n = 5)`
5. `cube core of gcd(a, j): t(n) = gcd(n, tri(n))  (from n = 5)`
6. `gcd((j % a), j): t(n) = n  (from n = 4)`
7. `((a % j) % a): t(n) = - t(n-1) + t(n-2) + t(n-3) + 1  (from n = 3)`
8. `gcd((j % a), a): t(n) = - t(n-1) + t(n-2) + t(n-3) + 3  (from n = 4)`
9. `((a // j) % a): t(n) = t(n-2) + 1  (from n = 4)`
10. `cube core of gcd((j % a), a): t(n) = - t(n-1) + t(n-2) + t(n-3) + 3  (from n = 4)`

</details>

<details><summary>A210247: 2 lines, stopped at no line left clears the bar</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`

</details>

<details><summary>A212294: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `a[2k+0] = n + 4 (from n = 6)`
4. `a[2k+1] = n + 4 (from n = 9)`
5. `gcd(a, j): t(n) mod 2 = (n % 2)  (from n = 5)`
6. `square root of gcd(a, j)[2k+0]: t(n) mod 2 = (n % 2)  (t(k) is square root of gcd(a, j)[2k+0] at n = 2k+0; from k = 3)`
7. `(j // gcd(a, j)): t(n) = (n // gcd(n, sq(2)))  (from n = 5)`
8. `a[2k+1] and j[2k+1] are coprime on every term`
9. `[((j // gcd(a, j))[2k+0] * square root of gcd(a, j)[2k+0])] = 1/2 n (from n = 6)`
10. `(j[2k+0] // square root of gcd(a, j)[2k+0]): t(n) = - t(n-1) + t(n-2) + t(n-3) + 6  (t(k) is (j[2k+0] // square root of gcd(a, j)[2k+0]) at n = 2k+0; from k = 3)`

</details>

<details><summary>A214799: 10 lines, stopped at 10 lines shelved</summary>

1. `cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
2. `cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
3. `cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
4. `cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
5. `cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
6. `cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
7. `cube core of cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
8. `cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
9. `cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`
10. `cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of cube core of j: t(n) = gcd(n, tri(tri(tri(n))))  (from n = 3)`

</details>

<details><summary>A226917: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 4)`
2. `cube core of j: t(2n+1) = (n + cumsum(1))  (from n = 2)`
3. `gcd((j % a), j): t(n) = n  (from n = 2)`
4. `((j % a) % a): t(n) = n  (from n = 4)`
5. `cube core of cube core of j: t(2n+1) = (n + cumsum(1))  (from n = 2)`
6. `(cube core of j % a): t(2n+1) = (n + cumsum(1))  (from n = 2)`
7. `gcd(cube core of j, j): t(2n+1) = (n + cumsum(1))  (from n = 2)`
8. `gcd(((j % a) % a), j): t(n) = n  (from n = 2)`
9. `gcd(gcd((j % a), j), j): t(n) = n  (from n = 2)`
10. `square root of (gcd((j % a), j) * j): t(n) = n  (from n = 2)`

</details>

<details><summary>A227589: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+1] = n`
2. `j[2k+0] = n`
3. `gcd(a, j): t(n) mod 2 = (1 % (pow2(n) % 5))  (from n = 2)`
4. `(a % j): t(n) = - t(n-1) + t(n-2) + t(n-3) + 1  (from n = 5)`
5. `a[2k+1] = 3/2 n + 1/2 n^2 + 3 (from n = 5)`
6. `gcd(a, j)[2k+0]: t(n) mod 2 = (n % 2)  (t(k) is gcd(a, j)[2k+0] at n = 2k+0; from k = 2)`
7. `j[2k+0]^2 = 4 [(a % j)[2k+0]]^2 - 16 [(a % j)[2k+0]] + 16`
8. `a[2k+0] = 3/2 n + 1/2 n^2 + 2 (from n = 4)`
9. `[(a % j)[2k+0]] = 1/2 n + 2 (from n = 6)`
10. `(j // (a % j)): t(2n+0) = 1  (from n = 5)`

</details>

<details><summary>A235399: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+1] = n`
2. `j[2k+0] = n`
3. `[(a % j)] = 5/4 (-1)^n + 1/2 n - 9/4 (from n = 9)`
4. `a[2k+0] = 9/2 n - 1 (from n = 6)`
5. `a[2k+1] = 9/2 n - 7/2 (from n = 5)`
6. `[(j % (a % j))] = - 5/2 (-1)^n + 9/2 (from n = 24)`
7. `gcd(a, j): t(n) mod 3 = gcd(n, tri(cumsum(1)))  (from n = 3)`
8. `square root of gcd((a % j), a): t(n) = - t(n-2) - t(n-4) - t(n-6) + 5  (from n = 3)`
9. `cube core of gcd((a % j), a): t(2n+1) = gcd(tri(7), (n - 3))  (from n = 5)`
10. `gcd((a % j), a): t(2n+0) = gcd(pow2(3), (n + 7))  (from n = 3)`

</details>

<details><summary>A245621: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `gcd(a, j): t(n) = - t(n-1) - t(n-2) - t(n-3) + 5  (from n = 1)`
4. `a[2k+0] = 5/2 n - 9/4 n^2 + 7/8 n^3 - 1`
5. `a[2k+1] = 3/8 n - 3/8 n^2 + 1/8 n^3 - 1/8`
6. `(a // j): t(n) = - t(n-1) + t(n-2) + t(n-3) + t(n-8) + t(n-9) - t(n-10) - t(n-11) + 32  (from n = 1)`
7. `[(a // j)[2k+0]] = 7/8 j[2k+0]^2 - 9/4 j[2k+0] + 2`
8. `[(a // j)[2k+0]] = - 9/4 n + 7/8 n^2 + 2`
9. `((a // j) // gcd(a, j)): t(n) = 2 t(n-4) - 2 t(n-12) + t(n-16)  (from n = 1)`
10. `((a // j) // j): t(n) = t(n-2) + t(n-8) - t(n-10)  (from n = 9)`

</details>

<details><summary>A246779: 4 lines, stopped at no line left clears the bar</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `a[2k+0] = n + 17 (from n = 26)`
4. `a[2k+1] = n + 17 (from n = 25)`

</details>

<details><summary>A246780: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+1] = n`
2. `j[2k+0] = n`
3. `a[2k+0] = n + 5 (from n = 18)`
4. `a[2k+1] = n + 5 (from n = 17)`
5. `square core of (a - j): t(n) = 5  (from n = 16)`
6. `(a % square core of (a - j)): t(n) = t(n-5)  (from n = 15)`
7. `gcd(a, j): t(n) = t(n-5)  (from n = 16)`
8. `cube core of (a // square core of (a - j)): t(n) = 5/22 t(n-5) + 2/11 t(n-10) + 3/22 t(n-15) + 1/11 t(n-20) + 1/22 t(n-25) + 133/22  (from n = 16)`
9. `cube core of (j // square core of (a - j)): t(n) = - 1/4 t(n-5) + 1/2 t(n-10) + 5/4 t(n-15) + 2 t(n-20) + 11/4 t(n-25) - 91/4  (from n = 16)`
10. `square core of (a // square core of (a - j)): t(n) = 6337/5033 t(n-5) - 16148/5033 t(n-10) + 16847/10066 t(n-15) - 44395/10066 t(n-20) - 3833/5033 t(n-25) + 339349/10066  (from n = 16)`

</details>

<details><summary>A251619: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `[gcd(a, j)] = 1/2 (-1)^n + 3/2 (from n = 13)`
4. `(j // a): t(n) = t(n-2) + 1  (from n = 27)`
5. `[(j // a)[2k+0]] = 1/2 n (from n = 18)`
6. `[(j // a)[2k+1]] = 1/2 n - 1/2 (from n = 33)`
7. `gcd((j // a), gcd(a, j)): t(n) mod 2 = (1 % (pow2(n) % 5))  (from n = 1)`
8. `((j // a) // a): t(n) = t(n-4) + 1  (from n = 27)`
9. `((j // a) // a)[2k+0]: t(n) = half(n)  (t(k) is ((j // a) // a)[2k+0] at n = 2k+0; from k = 9)`
10. `gcd(((j // a) // a), gcd((j // a), gcd(a, j))): t(n) = - t(n-1) - t(n-2) - t(n-3) - t(n-4) - t(n-5) - t(n-6) - t(n-7) + 9  (from n = 1)`

</details>

<details><summary>A261878: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `[(a // j)] = 1/4 (-1)^n + 1/2 n - 5/4 (from n = 13)`
4. `square core of gcd(a, j): t(n) = t(n-12)  (from n = 19)`
5. `gcd(a, j): t(n) = t(n-12)  (from n = 19)`
6. `[(a // (a // j))] = - (-1)^n + n + 1 (from n = 13)`
7. `gcd((a // j), j): t(n) = t(n-12)  (from n = 10)`
8. `gcd((a // j), a): t(n) = 2 t(n-4) - t(n-8)  (from n = 21)`
9. `(square core of gcd(a, j) % (a // j)): t(n) = t(n-12)  (from n = 19)`
10. `(gcd(a, j) % j): t(n) = t(n-12)  (from n = 19)`

</details>

<details><summary>A261993: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `a[2k+0] = - 1/2 n + 1/2 n^2 - 2 (from n = 18)`
4. `(a // j): t(n) = t(n-2) + 1  (from n = 19)`
5. `gcd(a, j): t(n) mod 2 = (1 % (pow2(n) % 5))  (from n = 5)`
6. `[(a // j)[2k+0]] = 1/2 n - 1 (from n = 6)`
7. `(a // (a // j)): t(n) = t(n-2) + 2  (from n = 19)`
8. `gcd((a // j), j): t(n) mod 2 = half(gcd(2, cumsum(half(n))))  (from n = 3)`
9. `(j % (a // j)): t(n) mod 2 = (n % 2)  (from n = 5)`
10. `(gcd(a, j) // (a // j)): t(n) = 0  (from n = 18)`

</details>

<details><summary>A269815: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 0)`
2. `((j % a) % a): t(n) = n  (from n = 0)`
3. `gcd((j % a), j): t(n) = n  (from n = 0)`
4. `(((j % a) % a) % a): t(n) = n  (from n = 0)`
5. `(gcd((j % a), j) % a): t(n) = n  (from n = 0)`
6. `gcd(((j % a) % a), j): t(n) = n  (from n = 0)`
7. `gcd(gcd((j % a), j), j): t(n) = n  (from n = 0)`
8. `gcd(((j % a) % a), (j % a)): t(n) = n  (from n = 0)`
9. `((((j % a) % a) % a) % a): t(n) = n  (from n = 0)`
10. `((gcd((j % a), j) % a) % a): t(n) = n  (from n = 0)`

</details>

<details><summary>A270084: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 0)`
2. `(a * j): t(n) = 13 t(n-1) - 64 t(n-2) + 148 t(n-3) - 160 t(n-4) + 64 t(n-5) + 108  (from n = 2)`
3. `((a * j) // a): t(n) = n  (from n = 0)`
4. `((j % a) % a): t(n) = n  (from n = 0)`
5. `gcd((a * j), j): t(n) = n  (from n = 0)`
6. `gcd((j % a), j): t(n) = n  (from n = 0)`
7. `(j % (a * j)): t(n) = n  (from n = 1)`
8. `(((a * j) // a) % a): t(n) = n  (from n = 0)`
9. `(((j % a) % a) % a): t(n) = n  (from n = 0)`
10. `(gcd((a * j), j) % a): t(n) = n  (from n = 0)`

</details>

<details><summary>A270088: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 0)`
2. `square root of a: t(n) = 2 t(n-1) + 1  (from n = 3)`
3. `gcd(a, j): t(n) = gcd(n, sq(cumsum(pow2(n))))  (from n = 4)`
4. `((j % a) % a): t(n) = n  (from n = 0)`
5. `gcd((j % a), j): t(n) = n  (from n = 0)`
6. `(j % square root of a): t(n) = n  (from n = 4)`
7. `((j % a) % square root of a): t(n) = n  (from n = 4)`
8. `(a // square root of a): t(n) = 2 t(n-1) + 1  (from n = 3)`
9. `(j % (a // square root of a)): t(n) = n  (from n = 0)`
10. `gcd((j % square root of a), j): t(n) = n  (from n = 0)`

</details>

<details><summary>A270287: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 0)`
2. `(a * j): t(n) = 13 t(n-1) - 64 t(n-2) + 148 t(n-3) - 160 t(n-4) + 64 t(n-5) + 9  (from n = 2)`
3. `((a * j) // a): t(n) = n  (from n = 0)`
4. `((j % a) % a): t(n) = n  (from n = 0)`
5. `gcd((a * j), j): t(n) = n  (from n = 0)`
6. `gcd((j % a), j): t(n) = n  (from n = 0)`
7. `(j % (a * j)): t(n) = n  (from n = 1)`
8. `(((a * j) // a) % a): t(n) = n  (from n = 0)`
9. `(((j % a) % a) % a): t(n) = n  (from n = 0)`
10. `(gcd((a * j), j) % a): t(n) = n  (from n = 0)`

</details>

<details><summary>A271005: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 0)`
2. `gcd(a, j): t(n) = gcd(n, tri(pow2(cumsum(2))))  (from n = 2)`
3. `(a * j): t(n) = 12 t(n-1) - 52 t(n-2) + 96 t(n-3) - 64 t(n-4)  (from n = 3)`
4. `((a * j) // a): t(n) = n  (from n = 0)`
5. `((j % a) % a): t(n) = n  (from n = 0)`
6. `gcd((a * j), j): t(n) = n  (from n = 0)`
7. `gcd((j % a), j): t(n) = n  (from n = 0)`
8. `(j % (a * j)): t(n) = n  (from n = 1)`
9. `(((a * j) // a) % a): t(n) = n  (from n = 0)`
10. `(((j % a) % a) % a): t(n) = n  (from n = 0)`

</details>

<details><summary>A271061: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 0)`
2. `gcd(a, j): t(n) = gcd(n, half(pow(5, n)))  (from n = 2)`
3. `((j % a) % a): t(n) = n  (from n = 0)`
4. `gcd((j % a), j): t(n) = n  (from n = 0)`
5. `(gcd(a, j) % a): t(n) = gcd(n, half(pow(5, n)))  (from n = 0)`
6. `gcd((j % a), a): t(n) = gcd(n, half(pow(5, n)))  (from n = 2)`
7. `gcd(a, gcd(a, j)): t(n) = gcd(n, half(pow(5, n)))  (from n = 2)`
8. `(((j % a) % a) % a): t(n) = n  (from n = 0)`
9. `(gcd((j % a), j) % a): t(n) = n  (from n = 0)`
10. `gcd(((j % a) % a), j): t(n) = n  (from n = 0)`

</details>

<details><summary>A274334: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `(a // j): t(n) = 1  (from n = 18)`
4. `square core of (a - j): t(n) = 21  (from n = 51)`
5. `(j // (a // j)): t(n) = t(n-1) + 1  (from n = 18)`
6. `(square core of (a - j) % (a // j)): t(n) = 0  (from n = 18)`
7. `[(j // (a // j))[2k+1]] = n (from n = 25)`
8. `((j // (a // j)) // (a // j)): t(n) = t(n-1) + 1  (from n = 18)`
9. `(j // (square core of (a - j) % (a // j))): t(n) = n  (from n = 9)`
10. `((j // (a // j)) // (square core of (a - j) % (a // j))): t(n) = half(n)  (from n = 9)`

</details>

<details><summary>A284670: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `a[2k+0] = n + 40 (from n = 26)`
4. `(a // j): t(n) = 1  (from n = 41)`
5. `(a // (a // j)): t(n) = t(n-4) + 4  (from n = 41)`
6. `(j // (a // j)): t(n) = t(n-4) + 4  (from n = 41)`
7. `((a // j) // (j // (a // j))): t(n) mod 2 = half(1)  (from n = 13)`
8. `(j % (a // (a // j))): t(n) = t(n-26) + 26  (from n = 22)`
9. `gcd((a // (a // j)), a): t(n) = t(n-4) + 4  (from n = 41)`
10. `gcd((j // (a // j)), j): t(n) = t(n-4) + 4  (from n = 41)`

</details>

<details><summary>A284672: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `(a // j): t(n) = 1  (from n = 35)`
4. `square core of (a // j): t(n) = 1  (from n = 35)`
5. `(a // (a // j)): t(n) = t(n-13) + 13  (from n = 35)`
6. `(j // (a // j)): t(n) = t(n-13) + 13  (from n = 35)`
7. `((a // (a // j)) // a): t(n) = 1  (from n = 35)`
8. `((a // (a // j)) // (a // j)): t(n) = t(n-13) + 13  (from n = 35)`
9. `((j // (a // j)) // (a // j)): t(n) = t(n-13) + 13  (from n = 35)`
10. `((a // (a // j)) // square core of (a // j)): t(n) = t(n-13) + 13  (from n = 35)`

</details>

<details><summary>A284815: 4 lines, stopped at no line left clears the bar</summary>

1. `[gcd(a, j)] = n (from n = 17)`
2. `j[2k+0] = n`
3. `j[2k+1] = n`
4. `[square root of (gcd(a, j) * j)] = n (from n = 17)`

</details>

<details><summary>A288247: 10 lines, stopped at 10 lines shelved</summary>

1. `cube core of j: t(2n+1) = (n + cumsum(1))  (from n = 3)`
2. `j = - 6 [cube core of j] + 7 [square root of (cube core of j * j)]`
3. `square root of (cube core of j * j): t(2n+1) = (n + cumsum(1))  (from n = 3)`
4. `(cube core of j * j): t(n) = 2/5 t(n-4) + 11/5 t(n-8) - 8/5 t(n-12) + 416/5  (from n = 5)`
5. `[square root of ((cube core of j * j) * cube core of j)] = [square root of (cube core of j * j)] * [square root of square root of (cube core of j * j)]`
6. `[square root of ((cube core of j * j) * square root of (cube core of j * j))] = [square root of ((cube core of j * j) // square root of (cube core of j * j))] * [square root of (cube core of j * j)]`
7. `(j % (cube core of j * j)): t(n) = n  (from n = 11)`
8. `((cube core of j * j) // square root of (cube core of j * j)): t(2n+1) = (n + cumsum(1))  (from n = 3)`
9. `cube core of ((cube core of j * j) // square root of (cube core of j * j)): t(2n+1) = (n + cumsum(1))  (from n = 3)`
10. `[square root of (cube core of j * j)] = [square core of ((cube core of j * j) * square root of ((cube core of j * j) * square root of (cube core of j * j)))] * [square root of ((cube core of j * j) // cube core of ((cube core of j * j) // square root of (cube core of j * j)))]`

</details>

<details><summary>A288249: 10 lines, stopped at 10 lines shelved</summary>

1. `(a // j): t(n) = t(n-1) + 2  (from n = 9)`
2. `[(a // (a // j))] = n (from n = 7)`
3. `(j % (a // j)): t(n) = n  (from n = 11)`
4. `((a // j) % j): t(n) = t(n-1) + 1  (from n = 9)`
5. `cube core of gcd((a // j), j): t(n) = gcd(n, sq(3))  (from n = 7)`
6. `[gcd((a // j), j)]^2 = [square core of gcd((a // j), j)]^2 + 10 [gcd((a // j), j)] - 10 [square core of gcd((a // j), j)]`
7. `[((a // (a // j)) * j)] = n^2 (from n = 7)`
8. `[gcd((a // (a // j)), j)] = n (from n = 7)`
9. `(a // (j % (a // j))): t(n) = t(n-1) + 2  (from n = 10)`
10. `((a // j) % (j % (a // j))): t(n) = t(n-1) + 1  (from n = 10)`

</details>

<details><summary>A322048: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 3)`
2. `cube core of j: t(2n+1) = (n + cumsum(1))  (from n = 1)`
3. `gcd((j % a), j): t(n) = n  (from n = 1)`
4. `((j % a) % a): t(n) = n  (from n = 3)`
5. `cube core of cube core of j: t(2n+1) = (n + cumsum(1))  (from n = 1)`
6. `gcd(cube core of j, j): t(2n+1) = (n + cumsum(1))  (from n = 1)`
7. `cube core of gcd(cube core of j, j): t(2n+1) = (n + cumsum(1))  (from n = 1)`
8. `gcd(((j % a) % a), j): t(n) = n  (from n = 1)`
9. `gcd(gcd((j % a), j), j): t(n) = n  (from n = 1)`
10. `square root of (gcd((j % a), j) * j): t(n) = n  (from n = 1)`

</details>

<details><summary>A326169: 8 lines, stopped at no line left clears the bar</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `a[3k+0]: t(n+2) - 2 t(n+1) + t(n) = ((half(n) - 5) // 7)  (t(k) is a[3k+0] at n = 3k+0; from k = 9)`
4. `a[3k+2]: t(n) = t(n-1) + 3  (t(k) is a[3k+2] at n = 3k+2; from k = 9)`
5. `a[3k+1]: t(n) = t(n-1) + 3  (t(k) is a[3k+1] at n = 3k+1; from k = 9)`
6. `a[2k+0]: t(n) = t(n-1) + 2  (t(k) is a[2k+0] at n = 2k+0; from k = 14)`
7. `a[2k+1]: t(n) = t(n-1) + 2  (t(k) is a[2k+1] at n = 2k+1; from k = 14)`
8. `(a % j): t(n) = 2/3 t(n-14) + 44/3  (from n = 33)`

</details>

<details><summary>A338024: 10 lines, stopped at 10 lines shelved</summary>

1. `(j % a): t(n) = n  (from n = 3)`
2. `cube core of j: t(2n+1) = (n + cumsum(1))  (from n = 1)`
3. `j = - 6 [cube core of j] + 7 [square root of (cube core of j * j)]`
4. `square root of (cube core of j * j): t(2n+1) = (n + cumsum(1))  (from n = 1)`
5. `(cube core of j % a): t(2n+1) = (n + cumsum(1))  (from n = 3)`
6. `((j % a) + cube core of j): t(n) = t(n-2) + 2 t(n-8) - 2 t(n-10) - 4  (from n = 3)`
7. `[((cube core of j % a) - ((j % a) + cube core of j))] = - n`
8. `(cube core of j - ((j % a) + cube core of j)): t(n) = t(n-1) - 1  (from n = 2)`
9. `[square root of (cube core of j * j)]^2 = [cube core of j] * [square root of (j * square root of (cube core of j * j))]`
10. `j = - 4/3 [cube core of j] + 7/3 [square root of (j * square root of (cube core of j * j))]`

</details>

<details><summary>A338089: 10 lines, stopped at 10 lines shelved</summary>

1. `cube core of j: t(2n+1) = (n + cumsum(1))  (from n = 1)`
2. `(a + j): t(n) = t(n-1) + t(n-2) + t(n-3) - 2 t(n-5) - 4  (from n = 5)`
3. `(a - j): t(n) = t(n-1) + t(n-2) + t(n-3) - 2 t(n-5) + 4  (from n = 5)`
4. `(j - a): t(n) = t(n-1) + t(n-2) + t(n-3) - 2 t(n-5) - 4  (from n = 5)`
5. `[(a - (a + j))] = - n`
6. `[((a + j) - (a - j))] = 2 n`
7. `((a + j) % (a - j)): t(n) = t(n-1) + 2  (from n = 2)`
8. `j = - 6 [cube core of j] + 7 [square root of (cube core of j * j)]`
9. `square root of (cube core of j * j): t(2n+1) = (n + cumsum(1))  (from n = 1)`
10. `[((a - (a + j)) * j)] = - n^2`

</details>

<details><summary>A352148: 10 lines, stopped at 10 lines shelved</summary>

1. `cube core of j[2k+1]: t(2n) - t(n) = (n + n)  (t(k) is cube core of j[2k+1] at n = 2k+1; from k = 0)`
2. `cube core of j[2k+0]: t(n) = 2 t(n-4) - t(n-8)  (t(k) is cube core of j[2k+0] at n = 2k+0; from k = 1)`
3. `cube core of cube core of j[2k+1]: t(2n) - t(n) = (n + n)  (t(k) is cube core of cube core of j[2k+1] at n = 2k+1; from k = 0)`
4. `gcd(cube core of j[2k+1], j[2k+1]): t(2n) - t(n) = (n + n)  (t(k) is gcd(cube core of j[2k+1], j[2k+1]) at n = 2k+1; from k = 0)`
5. `cube core of gcd(cube core of j[2k+1], j[2k+1]): t(2n) - t(n) = (n + n)  (t(k) is cube core of gcd(cube core of j[2k+1], j[2k+1]) at n = 2k+1; from k = 0)`
6. `square root of (cube core of j[2k+1] * j[2k+1]): t(2n) - t(n) = (n + n)  (t(k) is square root of (cube core of j[2k+1] * j[2k+1]) at n = 2k+1; from k = 0)`
7. `cube core of cube core of j[2k+0]: t(n) = 2 t(n-4) - t(n-8)  (t(k) is cube core of cube core of j[2k+0] at n = 2k+0; from k = 1)`
8. `cube core of cube core of cube core of j[2k+1]: t(2n) - t(n) = (n + n)  (t(k) is cube core of cube core of cube core of j[2k+1] at n = 2k+1; from k = 0)`
9. `gcd(cube core of cube core of j[2k+1], j[2k+1]): t(2n) - t(n) = (n + n)  (t(k) is gcd(cube core of cube core of j[2k+1], j[2k+1]) at n = 2k+1; from k = 0)`
10. `cube core of cube core of gcd(cube core of j[2k+1], j[2k+1]): t(2n) - t(n) = (n + n)  (t(k) is cube core of cube core of gcd(cube core of j[2k+1], j[2k+1]) at n = 2k+1; from k = 0)`

</details>

<details><summary>A365020: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+1] = n`
2. `j[2k+0] = n`
3. `(a // j): t(n) = 1  (from n = 43)`
4. `(j // (a // j)): t(n) = t(n-22) + t(n-33) + 28  (from n = 20)`
5. `(a // (a // j)): t(n) = t(n-4) + 4  (from n = 43)`
6. `(j % (a // (a // j))): t(n) = t(n-26) + 26  (from n = 22)`
7. `(j // (a // j))[2k+0]: t(n) = 2 t(n-12) + 24  (t(k) is (j // (a // j))[2k+0] at n = 2k+0; from k = 11)`
8. `gcd((j // (a // j)), j): t(n) = - 1/6 t(n-3) + 7/6 t(n-21) + 7/3 t(n-24) + 7/6 t(n-27) + 151/6  (from n = 18)`
9. `gcd((a // (a // j)), a): t(n) = t(n-4) + 4  (from n = 43)`
10. `((j // (a // j)) // (a // j)): t(n) = t(n-11) - 32 t(n-22) + 32 t(n-44) + 267  (from n = 9)`

</details>

<details><summary>A366724: 4 lines, stopped at no line left clears the bar</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `a[2k+0] = 41/12 n - 13/24 n^2 + 1/12 n^3 + 1/24 n^4 - 3`
4. `a[2k+1] = 41/12 n - 13/24 n^2 + 1/12 n^3 + 1/24 n^4 - 3 (from n = 5)`

</details>

<details><summary>A395008: 10 lines, stopped at 10 lines shelved</summary>

1. `j[2k+0] = n`
2. `j[2k+1] = n`
3. `square core of gcd(a, j): t(n) mod 3 = (gcd(n, pow2(7)) % 3)  (from n = 1)`
4. `gcd(a, j): t(n) mod 3 = (gcd(n, pow2(7)) % 3)  (from n = 1)`
5. `gcd(a, j)[2k+0]: t(n) = (2 * gcd(n, pow2(5)))  (t(k) is gcd(a, j)[2k+0] at n = 2k+0; from k = 9)`
6. `(a // gcd(a, j)): t(n) mod 3 = (gcd(n, pow2(7)) % 3)  (from n = 1)`
7. `(a // square core of gcd(a, j)): t(n) mod 3 = (gcd(n, pow2(7)) % 3)  (from n = 1)`
8. `[square root of ((a // gcd(a, j)) * a)]^2 = [(a // gcd(a, j))] * [(a // square core of gcd(a, j))]`
9. `(a // gcd(a, j))[2k+1]: t(n) = 16 t(n-5)  (t(k) is (a // gcd(a, j))[2k+1] at n = 2k+1; from k = 7)`
10. `((a // square core of gcd(a, j)) * gcd(a, j)): t(n) = 256 t(n-20)  (from n = 19)`

</details>

<details><summary>A395495: 0 lines, stopped at no line left clears the bar</summary>

No line.

</details>

## What this means

The node types can state most of the hard steps of these six proofs: the square parts, the unit
relation, the classes, the Fibonacci closed forms and the Pell transform all came out with no step
given. Freezing makes room for them: without it, A084068's shelf is the definition and sums of it.

But the loop does not yet stop itself from filling the shelf with what it already has. Two lines in
five rebuild an earlier one, and almost every other line past the key steps is junk. And the
control, as designed, cannot tell a fact about values from a pattern in their order, so it cannot
vouch for F1.

None of the 240 lines is a step the proofs do not have. The maintainer's hope was that the paths left
after freezing would be new steps. On these six problems, what is left once the key steps are found
is rebuilds and junk.

Not done here, and each a choice for the maintainer:

- the detector gaps of F3: a substituted closed form, a place that is a copy, a floor's definition,
  n times a recurrence, class closed forms, and memberships by class;
- a control that kills order and keeps values (one shuffle for all base quantities, counting only
  lines that use the order), or a bar that does not count value-by-value facts;
- a bar for junk: a line about a floor, mod or gcd of known quantities that must save more than its
  parts' lines.
