# lean-mathlib

Results that need Mathlib, in a package beside the core library (`../lean/`), approved in
walkthrough S4. Mathlib is pinned at `v4.36.0`, with the library's toolchain.

```bash
lake exe cache get   # Mathlib's compiled files, downloaded rather than compiled
lake build
```

The rules are the library's: no `sorry`, `axiom`, `native_decide` or other trust escape
(`python -m semagram lean escapes` scans this folder too), and a result counts only when Lean has
checked it. See [docs/lean.md](../docs/lean.md).
