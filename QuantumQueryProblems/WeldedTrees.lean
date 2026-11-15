import QuantumQueryProblems.WeldedTrees.WordOracle
import QuantumQueryProblems.WeldedTrees.Basic
import QuantumQueryProblems.WeldedTrees.Graph
import QuantumQueryProblems.WeldedTrees.Oracle
import QuantumQueryProblems.WeldedTrees.Distributions
import QuantumQueryProblems.WeldedTrees.Paths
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
* The lower bound (`QuantumQueryProblems.WeldedTrees`, `Lower/`): Theorem 4.1 and Theorem 1.1,
  constant success and the worst case. Statements only (milestone WT0); the proofs come in later
  milestones.
-/
