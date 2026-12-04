# Lean: the wrapper and the library

## Why Lean

Lean 4 checks proofs mechanically. Once Lean accepts a proof, its truth does not depend on
trusting the agent that wrote it. That is what makes brute force safe. The swarm can try a
hundred approaches, wrong ones included, and only what Lean accepts survives.

## The wrapper (`semagram/lean.py`)

Every answer is plain data, and `python -m semagram lean ...` prints it as JSON.

| Call | Question | Answer |
|---|---|---|
| `check(code)` | Does this Lean text compile? | `ok`, `status` (`ok`, `error` or `timeout`), each message with its line, the count of `sorry`s, and the trust escapes found in the text |
| `axioms(name)` | Which axioms does this declaration rest on? | the list, as Lean prints it with `#print axioms` |
| `verify(name)` | Is this a real proof? | it exists, it compiles, and its axioms are a subset of `propext`, `Classical.choice` and `Quot.sound` |
| `build()` | Does the library build? | `lake build` in `lean/` |
| `compile_module(code, root, module)` | Does this file compile as a module of its own? | as `check`, and its `.olean` under `root`, for the cycle's gate |
| `run(source, stdin)` | What does this Lean program of ours print? | its status and output; the gate runs its checker, `lean/Gate/Check.lean`, this way |

```
$ python -m semagram lean verify Semagram.Sums.sum_odd_eq_sq
[{"name": "Semagram.Sums.sum_odd_eq_sq", "found": true, "verified": true,
  "axioms": ["propext", "Quot.sound"], "nonstandard": [], ...}]
```

### Why `verify` looks at axioms, not only at errors

A proof that says `sorry` still compiles. Lean only warns about it. Other escapes compile too:

- an `axiom` that someone added;
- `native_decide`, which trusts the compiler;
- `implemented_by`.

The robust check is to ask Lean which axioms the result depends on. `sorry` shows up as
`sorryAx`, and `native_decide` shows up as `Lean.ofReduceBool`. Any axiom outside the standard
three fails verification, whatever the source text looks like. The wrapper still scans the text
for escapes, but that scan is only an early warning.

### Determinism, and the cache

With the same toolchain (`lean/lean-toolchain`), the same library and the same text, Lean gives
the same answer. Work is bounded by **heartbeats** (`maxHeartbeats`, 400,000 by default), which
count work done rather than time passed. So a check that passes on one machine passes on every
machine.

Every answer is therefore cached in `.semagram/cache/lean/`, under a hash of the toolchain, the
library and the text. A repeated question costs nothing.

The hash covers the library's sources, but Lean answers from its built `.olean` files. So an answer
is cached only when the build matches every source (`build_is_current`), and only when it is Lean's
verdict on the text (`CheckResult.answered`). An answer from a stale build, after a pull and before
`lean build`, is not kept, and neither is an error from the operating system, such as a file Lean
could not open. The next ask runs Lean again. The build matches when each `.olean` is at least as
new as its source; when it is not, Lake is asked (`lake build --no-build`), because a rebase or a
checkout gives unchanged files new times, and Lake compares contents.

The wall clock is still capped, at 300 s, so that a runaway tactic cannot hang the loop. A
timeout is reported as `timeout`, never as a failed proof.

### How checks run

`check` writes the text to a temporary file inside the Lean project and runs
`lake env lean --json` on it. The project matters because it makes `import Semagram` work. The
`--json` flag makes Lean print one JSON message per line. The `set_option maxHeartbeats` line
goes after the imports, and message line numbers are mapped back to the caller's text.

### Is the proof about the claim?

Lean checks a proof of the statement it is given. It cannot tell whether that statement is the
claim. Two mechanical checks close most of that gap, and `verify-all` runs both:

1. **The statement is pinned.** A semagram writes its claim as a Lean proposition
   (`statement:`). Every name in `lean:` must prove exactly that proposition: Lean elaborates
   `example : <statement> := @<name>`, so a proof of a weaker, narrower or different fact fails.
2. **The definitions are tied to the words.** Each `check` line is a `Bool` expression, evaluated
   by Lean, that compares a library definition with a brute-force reading of the claim on small
   inputs. A `sumOdd` that does not add odd numbers fails here, even if every proof about it is
   correct.

What is left is reading: the claim and the statement are shown side by side in the gallery, and
the critic role compares them. That reading is short, because the statement is one line.

## The library (`lean/Semagram/`)

The library uses core Lean 4 only, with no Mathlib, so it builds in seconds with no download.
Results that need Mathlib live beside it, in `lean-mathlib/` (below).

| File | Contents |
|---|---|
| `Sums.lean` | `sumTo`, `sumOdd`; Gauss's sum; odd squares by induction; the bridge `sumOdd n + n = 2 * sumTo n`; odd squares again through the bridge |
| `Telescope.lean` | `sumRange`; telescoping on the naturals (`sumRange_sub`); odd squares a third time, by telescoping; linearity tools (`sumRange_add`, `sumRange_mul`) from cycle C002 |
| `Cubes.lean` | Nicomachus's theorem, `1^3 + ... + n^3 = (1 + ... + n)^2`, by telescoping `(sumTo k)^2`. Written by the swarm in cycle C001 and shelved unchanged |
| `Squares.lean` | The sum of squares, `6 (1^2 + ... + n^2) = n(n + 1)(2n + 1)`, three ways: growing a box, telescoping, and cube shells plus Gauss. Written by the swarm in cycle C002 |

The three proofs of one fact are on purpose. Each takes a different route: layers, two triangles,
and gaps between squares. Each route is a method the swarm can reuse on the next target.

`lean/Gate/Check.lean` is not part of the library. It is the cycle gate's checker
([architecture.md](architecture.md)), a tool of ours that imports `Lean` to replay modules through
the kernel. `lake build` does not build it, and the library's rules on trust escapes do not cover
it: it is `unsafe` only to run the library's own initializers.

## Mathlib beside the library (`lean-mathlib/`)

Approved in walkthrough S4: a second package, `SemagramMathlib`, on Mathlib `v4.36.0` with the
library's toolchain. It is for what core Lean makes slow or impossible to state: primes, divisors,
digits, limits. The core library never imports it, so the library still builds in seconds.

```bash
cd lean-mathlib
lake exe cache get   # Mathlib's compiled files (about 5 GB); compiling them would take hours
lake build
```

It is held to the library's rules: `lean escapes` scans it, its files use Mathlib's module system
(`module`, `public import`, `@[expose] public section`, so that proofs may unfold its
definitions), and CI builds it with warnings as errors. Its versions are pinned in
`lake-manifest.json`, so every machine builds the same Mathlib, and that manifest is part of the
cache key for every answer asked there.

`verify-all` holds its proofs to their claims as it does the core library's. A semagram whose
`lean:` names start with `SemagramMathlib.` is asked about in `lean-mathlib/`, with
`import SemagramMathlib` (`lean.project_for`); its checks are evaluated there too, so they may use
Mathlib. `python -m semagram lean build` builds both packages, the second once Mathlib's cache is
fetched. Its first result is the conjecture in OEIS A084068 (`SemagramMathlib/A084068.lean`),
which uses Mathlib's solution of Pell's equation (`Pell.eq_pell`) to list every square-triangular
pair.

### House style for proofs

- Define sums by structural recursion, so that `decide`, `rfl` and `simp` can unfold them.
- State facts without natural-number division: write `2 * sumTo n = n * (n + 1)`, not
  `sumTo n = n * (n + 1) / 2`.
- Use subtraction only where the statement needs it, and then carry the inequality that makes it
  safe, as `sumRange_sub` does.
- Prefer `induction`, then `simp only [defs, Nat.mul_add, Nat.add_mul, ...]`, then `omega`.
  `omega` handles linear arithmetic and treats a product like `k * k` as an opaque atom, so
  expanding products first is usually enough.

## Installing Lean

Install [elan](https://lean-lang.org/install/), then run `python -m semagram lean build`. The
wrapper finds `lake` on `PATH` or in `~/.elan/bin`, so it works even if elan did not change
`PATH`. CI installs Lean the same way and runs `verify-all` on every push.
