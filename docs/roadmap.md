# Roadmap

What gets built next, in order. Each milestone ends with something you can open and use. The
loop may take its own recommendation on any choice below; you review those choices in the next
walkthrough.

| # | Milestone | Done when |
|---|---|---|
| M1 | **Notes page.** Park a note in the window; it is privacy-scanned and saved to `notes/`, then published with the next commit. | A note typed in the window appears in `notes/` and in the page's list. |
| M2 | **Progress page.** What Semagram is and where it stands: counts, directions with their weights, hypotheses, tools and methods, research digested, problems. | The page shows every section from the repository's own files, with nothing typed by hand. |
| M3 | **Methods, fields and tags.** Proof methods (induction, contradiction, contraposition, counterexample, double counting, pigeonhole, telescoping, ...) as semagrams, each with a Lean schema theorem. Every tool and method carries `fields:` and `tags:` (visual, algebraic, combinatorial, analytic, logical, computational). | `verify-all` passes for every method, and the progress page lists methods by tag. |
| M4 | **The tool atlas.** Read Mathlib's source as a corpus of published proofs. Count which tactics and lemmas each field uses, and find which tools are field-specific and which are universal. | `atlas/README.md` (generated) answers "which tools does each field use, and which travel between fields", with the numbers. |
| M5 | **Proof trees from both ends.** A problem keeps a tree: subgoals grown backward from the goal, facts grown forward from the library, and the places where the two meet. | `problems/<id>.tree` parses, is drawn in the page, and its proved nodes are checked by Lean. |
| M6 | **Sums of powers, continued.** Fourth powers; a core `choose`; Pascal's identity, so that one method gives every power. Cheap models do the cheap jobs. | Fourth powers and Pascal's identity are proved and held to pinned statements. |
| M7 | **Open problems.** Conjectures stated in OEIS entries are downloaded and ranked, and the elementary ones are attempted, each with a proof tree. | A ranked list, attempts with trees, and an honest novelty note for anything proved. |
| M8 | **Cross-field proofs.** Re-prove known results, from simple to harder, using only tools from an unrelated field. The bridge between the fields is written as a Lean structure, never as an axiom. | At least three facts re-proved across fields, each tagged with both fields. |
| M9 | **Papers to tools.** Paper abstracts are tagged with their fields and the tools they use, and the field-and-tool statistics are recomputed with them. | The atlas includes papers next to Mathlib. |
| M10 | **Proofs by AI agents.** lefttosolve.com's Lean proofs are read as text and their tactics counted as the atlas counts Mathlib's. The OEIS ranking lists entries proved there last and marks those refuted there. | `atlas/agents.md`; the ranking lists last what lefttosolve proved and marks what it refuted. |
| M11 | **Metamath.** set.mm, where every proof names the results it uses, read as text: borrowing between fields, the most used results, what rests on choice. | `atlas/metamath.md`, its borrowing set beside Mathlib's. |
| M12 | **Open conjectures, formalised.** google-deepmind/formal-conjectures read by subject and status, against what lefttosolve settled. | `atlas/conjectures.md`. |
| M13 | **Isabelle's Archive of Formal Proofs.** Proof methods and automation per AFP topic, beside Mathlib and the AI proofs. | `atlas/afp.md`. |
| M14 | **Proofs in prose.** ProofWiki's proofs tagged with their fields and methods, beside the formal libraries. | `atlas/prose.md`. |
| M15 | **Every library on one page.** Theorems, fields, automation, methods and borrowing across all the digests. | `atlas/libraries.md`. |
| M16 | **News, ranked.** What the loop has done, by tier from notable to diamond; platinum or above means an open problem solved here first. | `NEWS.md`, the Progress page. |
| M17 | **Rocq and HOL Light.** Mathematical Components (with the Odd Order and Four Colour proofs) and HOL Light, tactics by field beside Lean's; HOL Light's AI-written files beside its human-written ones. | `atlas/provers.md`. |
| M18 | **Lean research projects.** Fourteen projects that build on Mathlib in their own repositories: how much is still `sorry`, how much they lean on automation against the Mathlib field they build on (H11), and which Mathlib fields they borrow from. | `atlas/projects.md`. |
| M19 | **Isabelle's own library.** The HOL sessions of the Isabelle distribution, read as the AFP is: automation field by field against the AFP built on it (H12). | `atlas/isabelle.md`. |
| M20 | **Mathlib through time.** Seven releases about six months apart, read as the atlas reads Mathlib today: automation and the spread of tactics such as `omega` and `grind` (H13). | `atlas/history.md`. |
| M21 | **Retrospective digestion.** Big Lean proofs (FLT, PFR, Carleson and the other projects of M18) read backwards: the shape of each main theorem's proof (its lemma tree, the methods at each step), patterns that recur across projects, and whether the atlas (its tactic sets by field and its method signs) would have suggested each step (H14, H15). The swarm's roles leave no trace in a finished proof, so they are not judged here. Asked for in S4's feedback. | `atlas/retro/`: a page per project, then one across them. |
| M22 | **Mathlib beside the core library.** A second Lean package, `lean-mathlib/`, on Mathlib `v4.36.0` with its build cache, held by `verify-all` and the escape scan to the core library's rules, so the loop can state and prove the OEIS conjectures about primes, divisors, digits and limits. Approved in S4. | `lake build` passes; one OEIS conjecture proved there. |
| M23 | **The search grid, blind-tested (G0).** A bank of every distinct sequence that small expressions of node-functions make, views of a target, a recurrence scorer, and hits weighed in bits against scrambled copies. Tested blind on the OEIS conjectures that are formulas, against bars set in S6 before the run (H16). Needs numpy, approved in S6. | `research/grid-g0.md`, with a reason for every miss (from the scoring before M24). |
| M24 | **The grid's registries (G1).** First the scoring: a hit is weighed as compression, the bits it saves against a fixed base code, and held to its own length in one prefix code over every pattern, so a deeper bank no longer raises a short pattern's bar; tested blind on a second key drawn from formulas the OEIS states as known, against bars set before the run (H24, [research/grid-g1-plan.md](../research/grid-g1-plan.md)). Then the registries: node-functions, views, scorers and strategies as lists that grow, each entry with who proposed it and why. A run picks its own subset of nodes and its own inputs. Strategies are hypotheses: field-first (H18), following the paths that come close (H19), contrast with values known not to belong (H21), a node set chosen by a model (H22), bisection on a node's argument (H23). The bar by size (H20) is one of G1's scalers. | `python -m semagram grid trial` writes `research/grid-g1.md`; each strategy has a measured answer beside smallest-first, on targets the grid was not tuned on. |
| M25 | **The grid in the cycle (G2).** The digest of the strongest groups goes to the interpolator and the formalizer, and any role may ask for a scan of its own. An A/B over the same targets, with and without it (H17). The spend is discussed in a walkthrough first. | The A/B's count of targets proved and its spend, for both arms. |
| M26 | **The grid at scale (G3).** More cores, a deeper bank, rented compute if M24 and M25 show that depth is what is missing. S6 said later, and by measurement. | A measured answer to "what does one more node buy?". |
| M27 | **Sketch first (S8).** A cycle writes the argument in English as a proof tree before it pins a statement: sketchers, a critic that attacks and merges, Lean on the riskiest steps' small cases first, and the provers working from the tree. Every branch is kept and every round logged (`sketch.jsonl`). The balance between sketching and Lean is a setting, measured as H25 and H26. Planned in [research/lean-timing.md](../research/lean-timing.md). | A pilot of three targets with and without the sketch, with each arm's proofs and spend. |

M1 to M23 are built. M24's scoring is built and passed its blind test ([research/grid-g1.md](../research/grid-g1.md)); its registries, M25 and M26 are planned. M27's sketch stage is built; its pilot is next. M23's result is [research/grid-g0.md](../research/grid-g0.md). M7 proved the conjecture in OEIS A173644, and the swarm extended it to every
modulus ([C003](../cycles/C003.md)); later, the conjectures in A249265 and A248982
(`lean/Semagram/Greedy.lean`). M8's bridges are in `lean/Semagram/Bridges.lean`. M9's digest is
[atlas/papers.md](../atlas/papers.md), M10's is [atlas/agents.md](../atlas/agents.md), M11's is
[atlas/metamath.md](../atlas/metamath.md), M12's is [atlas/conjectures.md](../atlas/conjectures.md),
M13's is [atlas/afp.md](../atlas/afp.md), M14's is [atlas/prose.md](../atlas/prose.md), M15's is [atlas/libraries.md](../atlas/libraries.md),
M16's is [NEWS.md](../NEWS.md), M17's is [atlas/provers.md](../atlas/provers.md), M18's is
[atlas/projects.md](../atlas/projects.md), M19's is [atlas/isabelle.md](../atlas/isabelle.md), and M20's
is [atlas/history.md](../atlas/history.md). M21's pages are in [atlas/retro/](../atlas/retro/README.md). M22's package, [lean-mathlib/](../lean-mathlib), builds on
Mathlib v4.36.0, `verify-all` checks its proofs there, and its first result is the conjecture in
OEIS A084068 ([semagrams/a084068.sgm](../semagrams/a084068.sgm)), open in the entry since 2025.

The ideas behind M2, M5, M8 and M9 come from the maintainer's first parked note,
[notes/2026-12-04-progress-trees-and-cross-field-tools.md](../notes/2026-12-04-progress-trees-and-cross-field-tools.md).
