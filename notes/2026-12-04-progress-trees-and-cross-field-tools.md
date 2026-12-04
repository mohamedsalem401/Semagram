# Semagram
we should also create a page about what this project is about and its progress, a good way to view the extracted hypothesis, directions, tools, research digested, problems we're interested about etc.
one of the ideas to keep in mind is that when we're stuck on a problem we might try to keep a tree of the things to prove that would lead to the orginal problem, we can also try to branch from both sides, i.e. we branch from what we know, and we branch from the problem (the end)

let's have a different fields that we can label the tools with and also let's tag already existing paper → tool , to then maybe test out if some statistical aspect exists between a field and the tools used or even if a type of tools is more useful in more cases
  - like visual vs algebric tools
  - field specific tools

The initial way to get deep unexplored areas of connecting ideas, we should redo the proof from simpler to more and then more increasing complexity but by only using tools that have not been used in that field but belong in another unrelated fields like proofing Derivative of a Linear Term cx but using number theory tools, you have to create your own axioms or mappings between the two fields

## What came of it

- **Progress page:** the window's Progress tab shows the directions, hypotheses, tools, research and problems, read from files.
- **Trees from both ends:** `problems/*.tree`, checked by `verify-all`. A173644 closed where the two ends met; A245621 is down to one open node, a cubic curve.
- **Fields and tags:** every semagram and every tactic carries fields and a tag: visual, algebraic, combinatorial, analytic, logical or computational.
- **Papers to tools:** 158,558 arXiv abstracts tagged ([atlas/papers.md](../atlas/papers.md)). Visual tools are named across the most fields (8.5 of 30) and logical ones across the fewest (1.2). Among Mathlib's tactics it is nearly the reverse (hypothesis H2).
- **Tools from another field:** three bridges in `lean/Semagram/Bridges.lean`, each a structure rather than an axiom, each proving two facts usually proved inside another field (H6, supported).
