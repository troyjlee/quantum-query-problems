import QuantumQueryProblems.FourCycle.Basic
import QuantumQueryProblems.FourCycle.Lower.Rectangles

/-!
# Four-cycle detection

Quantum query bounds for detecting a four-cycle in an `N`-vertex graph.

* **Lower bound** (in progress, `QuantumQueryProblems.FourCycle.Lower`): `Ω(N^{19/18})` adjacency
  queries for two-sided bounded-error detection, also for bipartite graphs with a public
  bipartition and at most one four-cycle (*A superlinear quantum query lower bound for four-cycle
  detection*, draft of 19 November 2026). The plan is `four-cycle/FORMALIZATION_PLAN.md`, the
  correspondence with the paper `four-cycle/PAPER_CORRESPONDENCE.md`. Done so far: the rectangle
  combinatorics of milestone 1 (`QuantumQueryProblems.FourCycle.Lower.Rectangles`).
-/
