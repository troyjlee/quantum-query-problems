import QuantumQueryProblems.WeldedTrees.WordOracle
import QuantumQueryProblems.WeldedTrees.Basic
import QuantumQueryProblems.WeldedTrees.Graph
import QuantumQueryProblems.WeldedTrees.Heap
import QuantumQueryProblems.WeldedTrees.Oracle
import QuantumQueryProblems.WeldedTrees.Distributions
import QuantumQueryProblems.WeldedTrees.Paths
import QuantumQueryProblems.WeldedTrees.WordHybrid
import QuantumQueryProblems.WeldedTrees.SeqCoupling
import QuantumQueryProblems.WeldedTrees.Lower.SingleCycle
import QuantumQueryProblems.WeldedTrees.Operator
import QuantumQueryProblems.WeldedTrees.PermOracle.Database
import QuantumQueryProblems.WeldedTrees.PermOracle.Single
import QuantumQueryProblems.WeldedTrees.PermOracle.Registers
import QuantumQueryProblems.WeldedTrees.PermOracle.AssignmentTest
import QuantumQueryProblems.WeldedTrees.Compressed.Basic
import QuantumQueryProblems.WeldedTrees.Compressed.Ordinary
import QuantumQueryProblems.WeldedTrees.Compressed.Exact
import QuantumQueryProblems.WeldedTrees.Compressed.Bridge
import QuantumQueryProblems.WeldedTrees.PostQuery
import QuantumQueryProblems.WeldedTrees.Verifier
import QuantumQueryProblems.WeldedTrees.Compressed.Recording
import QuantumQueryProblems.WeldedTrees.Good.Forest
import QuantumQueryProblems.WeldedTrees.Good.Space
import QuantumQueryProblems.WeldedTrees.Good.Coefficients
import QuantumQueryProblems.WeldedTrees.Good.Sectors
import QuantumQueryProblems.WeldedTrees.Good.Transfer
import QuantumQueryProblems.WeldedTrees.Good.EdgeBlock
import QuantumQueryProblems.WeldedTrees.Good.LabelOps
import QuantumQueryProblems.WeldedTrees.Good.EdgeInsert
import QuantumQueryProblems.WeldedTrees.Good.EdgeDelete
import QuantumQueryProblems.WeldedTrees.Good.Preservation
import QuantumQueryProblems.WeldedTrees.Good.BoundaryAdjust
import QuantumQueryProblems.WeldedTrees.Good.ClassLocal
import QuantumQueryProblems.WeldedTrees.Good.ExactQuery
import QuantumQueryProblems.WeldedTrees.Lower.Assembly
import QuantumQueryProblems.WeldedTrees.Lower.Main
import QuantumQueryProblems.WeldedTrees.WordSim
import QuantumQueryProblems.WeldedTrees.Lower.OracleModels
import QuantumQueryProblems.WeldedTrees.Upper.Main
import QuantumQueryProblems.WeldedTrees.Upper.Layers
import QuantumQueryProblems.WeldedTrees.Upper.Transduction
import QuantumQueryProblems.WeldedTrees.Upper.Walk
import QuantumQueryProblems.WeldedTrees.Upper.Exit
import QuantumQueryProblems.WeldedTrees.Upper.Collision

/-!
# Welded trees

The quantum query lower bound for pathfinding in welded trees graphs, after Carolan, Childs,
Coudron, Gilani, Miloschewsky and Podder, *Algorithmic Wave-Particle Duality: Pathfinding in
Welded Trees is Hard*, arXiv:2611.05912v1 [WT26]. The plan is
`docs/welded-trees/FORMALIZATION_PLAN.md`; the correspondence with the paper, result by result, is
`docs/welded-trees/PAPER_CORRESPONDENCE.md`, and small instances of the definitions are checked in
`Test/WeldedTreesExamples.lean`.

* Word-XOR queries (`WordOracle`): the execution of a library algorithm with an oracle that XORs a
  whole answer word, and its relational success (the prototype of a library interface).
* The model (`Basic`, `Graph`, `Heap`, `Oracle`, `Distributions`, `Paths`): colors, words and
  labels; the two binary trees with structural indices, columns and a fixed proper coloring, and
  the elementary facts about their heap indexing (`Heap`, shared by the later files); the permuted
  edge classes, the neighbor function and the word oracle `O_σ^{(wt)}`; the distributions
  `D_prod` and `D_sing` and valid welded trees instances; colored and label-only entrance–exit
  walks. Its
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
* Operator tools (`Operator`): [WT26, Lemmas 2.1–2.4] in finite dimension (Lemma 2.4 in the case
  `Π = Π' = 1`, the one used); milestone P2.
* Compressed permutation oracles (`PermOracle/`), on top of Kim's vendored formalization
  (`vendor/kim-cpo/`, the libs `QuantumOracle` and `RepresentationTheory`), which supplies the
  databases, the compression, the isometry `I_s` and the estimate [WT26, (18)]:
  the database interface and level spaces (`Database`, milestone P1b); one register: ordinary and
  exact compressed queries, Observation 2.5, Proposition 2.6, Observation 2.7, (13), (18) and
  Lemma 2.8 (`Single`); several registers with coherent control, the product isometry of (41) and
  Lemma 2.8 for it (`Registers`); simultaneous assignment tests, Lemma 3.11 (`AssignmentTest`);
  milestones P1b–P4.
* The compressed welded trees oracles (`Compressed/`): the label and edge registers and databases,
  the oracle with its permutations in registers (`Basic`); the ordinary compressed oracle `cpWT` of
  Definition 3.4 (`Ordinary`); the five-call oracle, Observation 3.5, the exact oracle `cpWT^` of
  Definition 3.6 and Observation 3.7 (`Exact`); Lemma 3.8 (`Bridge`); milestone WT2.
* Path verification and the recording bridge:
  classical queries after an algorithm, as an algorithm (`PostQuery`, generic); loop erasure,
  the verifier of Algorithm 3.9 with its one-sided guarantee, the verifiers and the color recovery
  for label-only outputs as algorithms with `7q + 3` queries (`Verifier`); the recorded graph,
  crossings, Algorithm 3.10 and Theorem 3.12, and the relaxed long-output bound
  (`Compressed/Recording`); milestone WT3.
* The good space (`Good/`): abstract colored forests with partial labels, their placements, tree
  components and fixed data, and the reference distributions (`Forest`); descriptions, canonical
  good vectors, the good space and its projector, `Π_Cross Π^{good}_t = 0`, Observation 4.2 and the
  description by coefficient functions (`Space`); Lemmas 4.3–4.5 with explicit constants
  (`Coefficients`); milestone WT4.
* Ordinary compressed queries preserve goodness (`Good/Preservation`): the small-parameter
  assumptions (49) with an explicit constant and their consequences at every record count up to
  `6q + 6`; Lemmas 4.6–4.8 for the four recording operators and Theorem 4.9 for `cpWT`, with
  explicit constants (milestone WT5). Proof modules: sector reductions, databases of valid
  assignments and good-vector transformations (`Good/Sectors`), the coefficient representation of
  good vectors (`Good/Transfer`), the block form of `pC_edge` (`Good/EdgeBlock`), the label
  compressions and the answer operator (`Good/LabelOps`), and the insertion and deletion estimates
  (63) of Lemma 4.6 (`Good/EdgeInsert`, `Good/EdgeDelete`).
* Exact compressed queries preserve goodness (`Good/ExactQuery`): the enlarged boundaries
  `B_b = V_bd ∪ V_class(b)`, Lemma 4.10 (boundary adjustment), Lemma 4.11 (the local terms of
  Lemma 3.8 preserve the good space for `B_b`) and Proposition 4.12 for the exact oracle `cpWT^`,
  with explicit constants (milestone WT6). Proof modules: the comparison of the coefficient spaces
  for `B` and `B ∪ R` (`Good/BoundaryAdjust`) and the class-local surgery of canonical good vectors
  (`Good/ClassLocal`).
* Putting it all together (`Lower/Assembly`, [WT26, Section 4.5]): the leakage bound (75), the
  crossing probability, the chain through Algorithm 3.9, Lemma 4.13 and Theorem 3.12 under (49),
  the complementary regime, the short/long split of label-only outputs, and the arithmetic of
  Theorem 1.1 and of the query bound (milestone WT8).
* The lower bound (`QuantumQueryProblems.WeldedTrees`, `Lower/Main`): Theorem 4.1 and Theorem 1.1,
  constant success and the worst case (statements of milestone WT0), each derived from a version
  with an explicit constant (milestone WT8). The endpoints are restated in full in
  `Test/WeldedTreesEndpoints.lean`.
* Other oracle models (`WordSim`, generic; `Lower/OracleModels`): value queries simulated by
  word-XOR queries; Theorem 1.1 and the query bounds for the value oracle on the label table and
  for the adjacency-list oracle, with explicit constants (milestone WT9). These are restated in
  full in `Test/WeldedTreesEndpoints.lean` too.
* The upper bounds (`Upper/Main`, plan `docs/welded-trees/UPPER_BOUND_PLAN.md`): exit finding with
  `10⁴ (n + 1)` and shortest-path finding with `⌊10⁴ (n + 1) 2^{n/3}⌋` adjacency-list queries on
  every valid instance, their word-XOR and value-oracle versions, and the tightness against the
  lower bounds. Statements of milestone UB0, all proved: `exit_finding` in UB5, and with it
  `exit_finding_word`; `path_finding` in UB6, and with it `path_finding_word`,
  `pathfinding_tight_adjacency` and `pathfinding_tight_word`; `exit_finding_value` and
  `path_finding_value` in UB7, and with them `pathfinding_tight_value`. The correspondence with the
  sources is `docs/welded-trees/UPPER_BOUND_CORRESPONDENCE.md` (milestone UB8); the endpoints are
  restated in `Test/WeldedTreesEndpoints.lean`.
  Valid instances as layered graphs (`Upper/Layers`, milestone UB3): at positive height no parallel
  edges, the degrees and layer sizes, and the exit test; at every height the column sizes and the
  distance `2n + 1`; nonbacktracking walks to the leaves,
  Hall's condition for the weld, and the assembled shortest path.
  Belovs's transduction (`Upper/Transduction`, milestone UB4): on the edge
  space of a valid instance of positive height, extended by two dangling edges, one step
  `U = R_B R_A` of the walk satisfies `−U (|s⟩ + v) = (−1)^{n+1} |t⟩ + v` exactly, with an explicit
  catalyst `v` of squared norm at most `5(n + 1)` [Bel24, Theorem 8].
  The walk with adjacency-list queries (`Upper/Walk`, milestone UB5): the
  diffusion `D` reads the three ports of the label in the first register and reflects the second
  about `φ_u`; `U_reg = Sw D Sw D` agrees with `U` on the oriented states, and the `12`-query
  routine realizes `−U_reg`, which transduces `|s⟩` into `(−1)^{n+1} |t⟩`. Exit finding
  (`Upper/Exit`): the transducer algorithm [BJY23, Theorem 5.5] with a clock of `320 (n + 1)`
  values, a verification of the exit test and two trials give the exit with probability at least
  `207/256` and never a wrong label, with `7680 (n + 1) + 6` queries.
  Pathfinding (`Upper/Collision`, milestone UB6): after the exit, `2^a` left walks
  (`a = ⌈n/3⌉`), two searches of the right leaves for one joined to a stored leaf (amplitude
  amplification through a derived oracle of depth `3 (n + 1)`, at least `2^a` marked strings by
  Hall's condition), and the splice of the two walks; a shortest walk with probability at least
  `(207/256)(8/9) ≥ 2/3` and `pathBudget n ≤ 10⁴ (n + 1) 2^{n/3}` queries.
  The value oracle (`Upper/Main`, milestone UB7): one adjacency-list query from six value queries
  (`adjacency_value_simulation`: the three colored values at `v`, decoded by `valuePort`), which
  carries exit finding and pathfinding to the value oracle.
-/
