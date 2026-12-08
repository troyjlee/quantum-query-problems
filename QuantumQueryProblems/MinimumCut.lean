import QuantumQueryProblems.MinimumCut.Basic
import QuantumQueryProblems.MinimumCut.Oracle
import QuantumQueryProblems.MinimumCut.Contraction
import QuantumQueryProblems.MinimumCut.Lower.Counting
import QuantumQueryProblems.MinimumCut.Lower.Transfer
import QuantumQueryProblems.MinimumCut.Lower.HardGraph
import QuantumQueryProblems.MinimumCut.Lower.CutClassification
import QuantumQueryProblems.MinimumCut.Lower.OrderedArray
import QuantumQueryProblems.MinimumCut.Lower.Main
import QuantumQueryProblems.MinimumCut.Lower.PaperOracles
import QuantumQueryProblems.MinimumCut.Upper.NearCuts
import QuantumQueryProblems.MinimumCut.Upper.Enumeration
import QuantumQueryProblems.MinimumCut.Upper.LearnMatrix
import QuantumQueryProblems.MinimumCut.Upper.LearnArray
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Projection
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Packing
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Sampling
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Filter
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.LearnPacking
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.LowerBound
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Main
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Matrix
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Array
import QuantumQueryProblems.MinimumCut.Upper.Compose
import QuantumQueryProblems.MinimumCut.Upper.Template
import QuantumQueryProblems.MinimumCut.Upper.ReadAll
import QuantumQueryProblems.MinimumCut.Upper.Main
import QuantumQueryProblems.MinimumCut.Upper.PaperOracles
import QuantumQueryProblems.MinimumCut.Upper.Closed

/-!
# Minimum cut

Quantum query bounds for the minimum cut of a weighted graph, after Simon Apers and Troy Lee,
*Quantum complexity of minimum cut* [AL]. The cut sparsifier follows T. Lee, *Cut Sparsifiers
of Weighted Graphs from Õ(√(mn)/ε) Quantum Queries*, manuscript in progress, 2026 [CS]. The plan
is `docs/minimum-cut/FORMALIZATION_PLAN.md`.

* The shared layer (`QuantumQueryProblems.MinimumCut`): weighted graphs, shores, cut weights,
  the minimum cut value, and the three outputs (value, shore, edges of an approximate minimum
  cut) (`Basic`); the adjacency matrix and adjacency array readings, neighbour tables, the
  ordered adjacency array, and the paper's array oracle on valid slots (`Oracle`); atoms of a
  family of shores, crossing edges and the weight of a contraction, and the near-minimum non-star
  shores (`Contraction`).
* The lower bound (`QuantumQueryProblems.MinimumCut.Lower`): exact counting and support recovery
  (Theorem 27, Lemma 28) with explicit adversary matrices (`Counting`); adversary bounds through
  readings that query one bit at a time (`Transfer`); the hard graphs `G_M` of Section 6.2
  (`HardGraph`), their cuts and Lemma 30 (`CutClassification`); one query to `M` per query to
  `G_M` (`OrderedArray`); Theorem 29 and Corollary 31 (`Main`); and the same bounds for the
  paper's oracles, which add the answer into the answer register (`PaperOracles`).
* The upper bound (`QuantumQueryProblems.MinimumCut.Upper`): Lemma 2, the weight of the contraction
  of the near-minimum non-star cuts, with Claims 15 and 16 (`NearCuts`); bounded enumeration
  (Theorem 11) from the library's prediction-tree dual (`Enumeration`); Proposition 14 and the
  subroutines of Lemma 18 other than the sparsifier, in the adjacency matrix (`LearnMatrix`) and the
  adjacency array (`LearnArray`); and the cut sparsifier of the plan's milestone U3: cut
  projections, the canonical forest packing, one sampling round, insertion and filtering, learning
  the packing (`Sparsifier.Projection`, `Sparsifier.Packing`, `Sparsifier.Sampling`,
  `Sparsifier.Filter`, `Sparsifier.LearnPacking`), and a lower bound on tables that matches it for
  `k (n − 1) > 0`, `√(N k (n − 1))/341` queries for `2 k (n − 1) ≤ N` (`Sparsifier.LowerBound`); the
  rounds composed on a table of slots (`Sparsifier.Main`), and the adjacency matrix and adjacency
  array forms with the constant-accuracy instances (`Sparsifier.Matrix`, `Sparsifier.Array`); the
  composition of relation solvers (`Compose`); the exact part of Theorem 17 with the corrected
  threshold of Algorithm 6, line 5 (`Template`); the read-all caps (`ReadAll`); Theorem 17 for any
  oracle and Theorem 19 in both models, with the cut edges (`Main`); Theorem 19 for the paper's
  oracles, which add the answer into the answer register (`PaperOracles`); and the budgets of
  Theorem 19 in closed polylogarithmic form, with Theorem 19 restated through them (`Closed`).
-/
