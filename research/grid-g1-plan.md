# G1: the search grid weighed as compression (the plan, set before the run)

*Written and committed on 5 Dec 2026 before G1 ran. The commit that adds this page is the
pre-registration: the scoring, the key and the bars below are fixed by it. If any of them changes
after the run, G1's key no longer judges the change, and a new key and a new plan are needed.
The maintainer accepted this plan and its bars in conversation on 5 Dec 2026 (H24).*

## Why

G0 ([grid-g0.md](grid-g0.md)) passed narrowly, and its misses pointed at the scoring rather than
the search. For 229 of its 285 conjectures the recurrence scorer proposed the right rule, one that
also held on the third of the terms it was never shown. 107 of those 229 were still not found:

- **Each correct term was worth about log2 of the number of terms shown.** Evidence was measured
  against shuffled copies of the target, and a shuffle keeps every value, so foretelling a
  12-digit number exactly earned about 4.4 bits at the median. Written plainly, the same values
  cost about 24 bits each. With a bar near 39 bits, a rule needed about nine correct predictions
  beyond the terms that fixed it: G0 found 11% to 18% of the targets shown 13 to 19 terms, and
  68% to 73% of those shown 20 or more.
- **The bar grew with the whole search.** Every node added to the bank raised the bar of every
  hit by about 3 bits: 173 found beside a 3-node bank, 126 beside the 9-node one.
- **The key held items no method could find.** S6's twelve-term rule was applied to the entry,
  not to the terms where the formula holds: 28 items held on 0 to 7 shown terms.

## The scoring

Code: `semagram/grid/evidence.py`, `lengths.py`, `scan.py` at this page's commit.

- **Evidence is compression.** The shown terms are written in one fixed base code: each term a
  value seen before, priced by how often it has come up, or a new value, priced by its size (the
  Chinese restaurant process with concentration 1, new values in the Elias delta code). A hit's
  evidence is the bits it saves on the terms it foretells exactly, never on those that fixed its
  coefficients or that a view copies from the target. A property that pins terms down (`t(2n)`
  beside `t(n)`, one class of n) saves what those terms would have cost; a residue of the values
  saves at most what the residues cost.
- **Each hit's bar is its own length.** Every pattern has a length in one prefix code: its family
  (1 bit), for an expression its view (4 bits, one of 16), the shown term it holds from (Elias
  delta), and which pattern it is, said by whichever of three scalers is shortest for it plus
  log2 3 bits to say which: *by size* (size in Elias delta, then one of that size), *small first*
  (size in unary, then one of that size), *flat* (one of the whole family, S6's way). By Kraft's
  inequality and the union bound, if the terms carried no pattern the chance that any hit passes
  its length by the margin is at most 2^-margin, however large the bank.
- **A hit is strong at 10 bits saved beyond its length** (S6's margin). Groups are ranked by what
  their best hit saves beyond its length. The scan tries the target from its first term and with
  2, 4 or 8 left off, and no longer stops trying once a whole-sequence hit appears.
- Unchanged from G0: the node-functions, the views, the recurrence scorer, the bank of 9 nodes,
  "found" meaning among the five strongest groups and agreeing with the formula on terms the grid
  never saw.

## The key

`research/grid-key-g1.json`, written by `python -m semagram grid key --g1` from oeis/oeisdata at
121d610dbf, sha256 `eb71dbd0cfe0c9c1fa16faca48a5b8a5cce1b6409a83e1edfa8b4a0c9a042b7e`.

- Formulas an entry states as known (`%F` lines that are not conjectures), read and tested against
  the entry's terms exactly as G0's conjectures were.
- Only entries outside G0's key, not dead, and not defined by a formula of their own (as every
  entry in G0's key is: "other", "counting" or "other formula"), so the name does not hand the
  formula over.
- One formula per entry, drawn with seed 20261205; 600 in all, in G0's mix of kinds: 307
  recurrences, 256 closed forms, 37 generating functions.
- An item counts only if its formula holds on at least 12 of the terms the grid is shown (the
  first two thirds). Every drawn item does.

This key is likely easier than G0's: its entries are longer (32 known terms at the median) and
every item has at least 12 shown terms where its formula holds. The 40% bar is S6's and is kept;
the comparison with G0 lives in the practice run below, not in G1's recall.

## The bars

| Bar | Set |
|---|---|
| The formula among the five strongest groups, share of the counted items | at least 40% |
| Strong hits on scrambled copies of the shown terms | at most 0 in at least 1,000 |
| The strongest group, when it describes the whole sequence, right on every held-out term | at least 95% of those times |
| The full 9-node bank finds no fewer than any smaller bank (3 to 8 nodes) | always |

H24 is supported if every bar holds, refuted otherwise. Reported beside the verdict and deciding
nothing: each scorer alone, the count by bank depth and by kind, a reason for every miss, whether
coming close to a bank sequence is a signal (H19), and the timing.

## Practice on G0's key

The same scoring runs on G0's key, counting only the items that pass the twelve-term rule, and
writes `research/grid-g1-on-g0.md`. G1's scoring was designed after reading G0's misses, so that
run is practice: it shows what changed on the old key and decides nothing.

## What ran before this commit

The unit tests (`tests/test_grid.py`), and one development check on the false-alarm side only:
scrambled copies of G0's shown terms through the new scan with a 6-node bank, 1,140 copies, no
strong hit, the nearest 8.4 bits under its bar. Nothing else under the new scoring has run on a
real target: not G1's key, and not G0's recall.
