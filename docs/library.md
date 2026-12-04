# The library, and how it climbs

The library is the loop's memory. Each cycle should leave it a little more capable, not only a
little bigger. Every entry has two halves:

- **Lean declarations** in `lean/Semagram/`, which make it true;
- a **semagram** in `semagrams/`, which makes it understood.

Neither counts without the other. A proof nobody can explain is not reusable by the swarm, and
an explanation with no proof is only an idea.

## Levels

| Level | What it is | Example now | What earns the level |
|---|---|---|---|
| `fact` | one theorem | `sum_odd_eq_sq` | Lean checked it |
| `tool` | a definition plus the lemmas that make it usable | `sumRange` with `sumRange_sub` | used by at least two facts |
| `method` | a proof pattern that proves many facts | telescoping (odd squares, and the cubes) | proved at least two facts that did not need it to be stated |
| `theory` | a structure or class that captures a pattern shared across fields | *none yet* | instances in at least two fields |

The climb is the point. Brute force at the bottom of the library is expensive. Once a method or
a theory is in place, the next fact often takes one line: `sum_odd_eq_sq_by_telescope` is a few
lines because `sumRange_sub` exists. A theory does the same for a whole family of facts.

## Rules for adding

- **The librarian decides placement.** That covers the level, the file and the names (see
  [`loop/roles/librarian.md`](../loop/roles/librarian.md)).
- **No duplicates.** A new statement that is a special case of an existing one is derived from
  it, not proved again. The exception is a second proof by a different route: that proof is
  itself a method worth keeping, and its semagram says so.
- **Names say what the statement says:** `two_mul_sumTo`, `sumOdd_add_self`.
- **Every entry has a semagram** with `status: proved` or `explained`, whose `lean:` names
  verify. CI enforces this with `verify-all`.
