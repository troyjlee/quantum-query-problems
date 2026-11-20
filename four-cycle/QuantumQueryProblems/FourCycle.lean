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

/-!
# Four-cycle detection

Quantum query bounds for detecting a four-cycle in an `N`-vertex graph.

* **Lower bound** (in progress, `QuantumQueryProblems.FourCycle.Lower`): `Ω(N^{19/18})` adjacency
  queries for two-sided bounded-error detection, also for bipartite graphs with a public
  bipartition and at most one four-cycle (*A superlinear quantum query lower bound for four-cycle
  detection*, draft of 19 November 2026). The plan is `four-cycle/FORMALIZATION_PLAN.md`, the
  correspondence with the paper `four-cycle/PAPER_CORRESPONDENCE.md`. Done so far: the rectangle
  combinatorics of milestone 1 (`QuantumQueryProblems.FourCycle.Lower.Rectangles`); milestone 2,
  the rectangle-free law, the planted laws and the planting bound
  (`QuantumQueryProblems.FourCycle.Lower.Distributions`) and the five-point local comparison map
  (`QuantumQueryProblems.FourCycle.Lower.LocalComparison`); milestone 3, the degree tail, the
  interaction counts and the star estimates (block) and (move)
  (`QuantumQueryProblems.FourCycle.Lower.Interactions`,
  `QuantumQueryProblems.FourCycle.Lower.StarAverages`); milestone 4, the rectangle sums and the
  query bound for the comparison map `Υ` (`QuantumQueryProblems.FourCycle.Lower.RectangleSums`,
  `QuantumQueryProblems.FourCycle.Lower.QueryError`,
  `QuantumQueryProblems.FourCycle.Lower.QueryBound`); milestone 5, the parameters and the planted
  finding bound `√σ ≤ (t + 4)√K n^{-19/18}` for `n ≥ 10⁶`
  (`QuantumQueryProblems.FourCycle.Lower.Parameters`,
  `QuantumQueryProblems.FourCycle.Lower.Verifier`, `QuantumQueryProblems.FourCycle.Lower.Finding`);
  and milestone 6, a finder with `672t` value queries and success at least `49/4096` built from
  any promised `t`-query decider (`QuantumQueryProblems.FourCycle.Lower.Masks`,
  `QuantumQueryProblems.FourCycle.Lower.MaskedFinder`).
-/
