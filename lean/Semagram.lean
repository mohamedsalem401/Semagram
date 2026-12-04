/-
Semagram's library: small, checked facts and tools, each with a semagram in `semagrams/`
that explains it. Lean is the judge; the semagram is the explanation.

Levels (see docs/library.md):
- fact   : a single theorem
- tool   : a definition plus the lemmas that make it usable
- method : a proof pattern that proves many facts (telescoping, layering, double counting)
- theory : a structure or class that captures a pattern shared across fields
-/
import Semagram.Sums
import Semagram.Telescope
import Semagram.Cubes
import Semagram.Squares
import Semagram.Methods
import Semagram.Powers
import Semagram.Oeis
import Semagram.Bridges
import Semagram.Greedy
import Semagram.Table
import Semagram.CA
import Semagram.Rule73
import Semagram.Rule245
import Semagram.Rule145
import Semagram.Rule43
