import QuantumQueryProblems.FourCycle.Basic
import QuantumQueryProblems.FourCycle.Lower.Rectangles
import QuantumQueryProblems.FourCycle.Lower.Distributions
import QuantumQueryProblems.FourCycle.Lower.Interactions
import QuantumQueryProblems.FourCycle.Lower.StarAverages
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
  combinatorics of milestone 1 (`QuantumQueryProblems.FourCycle.Lower.Rectangles`); the
  rectangle-free law as a conditioned Bernoulli distribution
  (`QuantumQueryProblems.FourCycle.Lower.Distributions`, the part of milestone 2 that milestone 3
  needs); and milestone 3, the degree tail, the interaction counts and the star estimates (block)
  and (move) (`QuantumQueryProblems.FourCycle.Lower.Interactions`,
  `QuantumQueryProblems.FourCycle.Lower.StarAverages`); and milestone 6, a finder with `672t`
  value queries and success at least `49/4096` built from any promised `t`-query decider
  (`QuantumQueryProblems.FourCycle.Lower.Masks`,
  `QuantumQueryProblems.FourCycle.Lower.MaskedFinder`).
-/
