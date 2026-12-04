"""The search grid: the loop's cheapest look for a pattern in a sequence.

A target sequence is read through several **views** (itself, its differences, its residues, ...).
Each view is compared with a **bank**: every distinct sequence that expressions of a few
**node-functions** make. A view that equals a bank sequence is a **hit**, and a hit is weighed in
bits of evidence against scrambled copies of the target, because an exact match alone raises false
alarms (research/grid-probe.md). A second scorer looks for linear recurrences.

A hit is `tested` at most: Lean still decides. The grid runs before any model does, at the loop's
Numbers stage, and costs no tokens.

- `nodes`, `views`, `recurrence`, `evidence`, `key`: standard library only.
- `bank`, `scan`, `trial`, `report`: need numpy, the one optional dependency (approved in walkthrough S6).
  `pip install "semagram[grid]"` installs it; nothing outside this package imports it.
"""
