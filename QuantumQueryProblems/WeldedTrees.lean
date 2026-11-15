import QuantumQueryProblems.WeldedTrees.WordOracle
import QuantumQueryProblems.WeldedTrees.Basic
import QuantumQueryProblems.WeldedTrees.Graph
import QuantumQueryProblems.WeldedTrees.Oracle
import QuantumQueryProblems.WeldedTrees.Distributions
import QuantumQueryProblems.WeldedTrees.Paths
import QuantumQueryProblems.WeldedTrees.WordHybrid
import QuantumQueryProblems.WeldedTrees.SeqCoupling
import QuantumQueryProblems.WeldedTrees.Lower.SingleCycle
import QuantumQueryProblems.WeldedTrees.Lower.Main

/-!
# Welded trees

The quantum query lower bound for pathfinding in welded trees graphs, after Carolan, Childs,
Coudron, Gilani, Miloschewsky and Podder, *Algorithmic Wave-Particle Duality: Pathfinding in
Welded Trees is Hard*, arXiv:2611.05912v1 [WT26]. The plan is
`docs/welded-trees/FORMALIZATION_PLAN.md`.

* Word-XOR queries (`WordOracle`): the execution of a library algorithm with an oracle that XORs a
  whole answer word, and its relational success (the prototype of a library interface).
* The model (`Basic`, `Graph`, `Oracle`, `Distributions`, `Paths`): colors, words and labels; the
  two binary trees with structural indices, columns and a fixed proper coloring; the permuted edge
  classes, the neighbor function and the word oracle `O_σ^{(wt)}`; the distributions `D_prod` and
  `D_sing` and valid welded trees instances; colored and label-only entrance–exit walks. Its
  structural facts are proved (milestone WT1): column sizes and the color counts of Lemma 3.2, the
  neighbor functions are involutions, the permuted classes are large (Observation 3.3), the
  single-cycle event has positive probability, `D_sing` is uniform on it, and its support consists
  of valid instances.
* The hybrid argument (`WordHybrid`): along a coupling of two input distributions whose inputs
  rarely disagree, conditioned on the second, an acceptance probability transfers from the first
  to the second (generic; milestone WT7).
* Sequential couplings (`SeqCoupling`): a random bijection whose conditional marginals are
  bounded by `1/(r − 1)` can be coupled with a uniform one with per-point disagreement at most
  `(2/m) ∑_{s=2}^{m} 1/s` (generic; milestone WT7).
* Transfer to a single-cycle weld (`Lower/SingleCycle`): a coupling of `D_prod` and `D_sing`, and
  Lemma 4.13, `p_{D_sing} ≤ 2 p_{D_prod} + 32 n q²/2^n` for every acceptance predicate on outputs
  (milestone WT7).
* The lower bound (`QuantumQueryProblems.WeldedTrees`, `Lower/Main`): Theorem 4.1 and Theorem 1.1,
  constant success and the worst case. Statements only (milestone WT0); the proofs come in later
  milestones.
-/
