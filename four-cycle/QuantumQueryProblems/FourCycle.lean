import QuantumQueryProblems.FourCycle.Basic
import QuantumQueryProblems.FourCycle.Lower.Rectangles
import QuantumQueryProblems.FourCycle.Lower.Distributions
import QuantumQueryProblems.FourCycle.Lower.Interactions
import QuantumQueryProblems.FourCycle.Lower.StarAverages
import QuantumQueryProblems.FourCycle.Lower.LocalComparison
import QuantumQueryProblems.FourCycle.Lower.RectangleSums
import QuantumQueryProblems.FourCycle.Lower.QueryError
import QuantumQueryProblems.FourCycle.Lower.QueryBound
import QuantumQueryProblems.FourCycle.Lower.Parameters
import QuantumQueryProblems.FourCycle.Lower.Verifier
import QuantumQueryProblems.FourCycle.Lower.Finding
import QuantumQueryProblems.FourCycle.Lower.Masks
import QuantumQueryProblems.FourCycle.Lower.MaskedFinder
import QuantumQueryProblems.FourCycle.Lower.Main

/-!
# Four-cycle detection

Quantum query bounds for detecting a four-cycle in an `N`-vertex graph.

* **Lower bound** (`QuantumQueryProblems.FourCycle.Lower`, endpoints in
  `QuantumQueryProblems.FourCycle.Lower.Main`): Theorem 1 of *A superlinear quantum query lower
  bound for four-cycle detection* (draft of 19 November 2026). For `N ≥ 10⁴⁵`, two-sided
  bounded-error detection with `t` adjacency queries needs `N^{19/18}/10⁴⁸ ≤ t` in the XOR model
  (`QuantumQueryProblems.FourCycle.Lower.detection_lower`), also for graphs on two public parts
  of sizes `N/2` and `N - N/2` promised to have at most one four-cycle
  (`QuantumQueryProblems.FourCycle.Lower.unique_bipartite_detection_lower`); the value-oracle
  versions (`_std`) give `N^{19/18}/(2·10⁴⁸) ≤ t`. The plan is
  `four-cycle/FORMALIZATION_PLAN.md`, the correspondence with the paper
  `four-cycle/PAPER_CORRESPONDENCE.md`. The proof: the rectangle
  combinatorics (`Lower.Rectangles`); the rectangle-free and planted laws, the planting bound and
  the five-point local comparison map (`Lower.Distributions`, `Lower.LocalComparison`); the
  degree tail, the interaction counts and the star estimates (block) and (move)
  (`Lower.Interactions`, `Lower.StarAverages`); the rectangle sums and the query bound for the
  comparison map `Υ` (`Lower.RectangleSums`, `Lower.QueryError`, `Lower.QueryBound`); the
  parameters and the planted finding bound `√σ ≤ (t + 4)√K n^{-19/18}` for `n ≥ 10⁶`
  (`Lower.Parameters`, `Lower.Verifier`, `Lower.Finding`); a finder with `672t` value queries and
  success at least `49/4096` built from any promised `t`-query decider (`Lower.Masks`,
  `Lower.MaskedFinder`); and the transport to all graph sizes (`Lower.Main`). The tests are
  `FourCycle/Test/Endpoints.lean` and `FourCycle/Test/Axioms.lean`.
-/
