import QuantumQueryProblems.GraphCollision.Basic
import QuantumQueryProblems.GraphCollision.Reductions
import QuantumQueryProblems.GraphCollision.Padding
import QuantumQueryProblems.GraphCollision.Lower.Incidence
import QuantumQueryProblems.GraphCollision.Lower.Parameters
import QuantumQueryProblems.GraphCollision.Lower.Distributions
import QuantumQueryProblems.GraphCollision.Lower.Basis
import QuantumQueryProblems.GraphCollision.Lower.Planting
import QuantumQueryProblems.GraphCollision.Lower.Adversary
import QuantumQueryProblems.GraphCollision.Lower.QueryProjections
import QuantumQueryProblems.GraphCollision.Lower.IndexCount
import QuantumQueryProblems.GraphCollision.Lower.Cancellation
import QuantumQueryProblems.GraphCollision.Lower.QueryCases
import QuantumQueryProblems.GraphCollision.Lower.QueryCount
import QuantumQueryProblems.GraphCollision.Lower.QueryBound
import QuantumQueryProblems.GraphCollision.Lower.Estimates
import QuantumQueryProblems.GraphCollision.Lower.Main
import QuantumQueryProblems.GraphCollision.Lower.Padded

/-!
# Graph collision

Quantum query bounds for graph collision on a known graph, after Cornelissen, Gilani, Kintali,
Le Gall, Patro and Zhou, *Breaking the quantum barriers for Graph Collision*, arXiv:2611.05356v1.
The plan is `docs/graph-collision/FORMALIZATION_PLAN.md`.

* The shared layer (`QuantumQueryProblems.GraphCollision`): the problem, marked volume
  (Definition 2.1, Lemma 2.2), the bipartite double cover (Lemma 2.3), and isolated-vertex
  padding with relabelling to `Fin n`.
* The lower bound (`QuantumQueryProblems.GraphCollision.Lower`): the point–line incidence graph
  over a finite field and the parameters (6.1); the input distributions, the bases of Lemma 6.2
  and the orthogonal coordinate changes; the planting map (Lemma 6.3), the corrections, the
  adversary matrix (6.4) and its numerator (Lemma 6.4); the local query projections (Lemma 6.5),
  the change in the number of indices (Lemma 6.6), the reduction of the denominator to
  counting ((6.5)–(6.6)), the queries on the planted line (Lemma 6.8), and the counting bound
  (Lemma 6.9, with the library's weighted counting, Lemma 6.7) with the uniform bound
  `‖E_v D‖ ≤ 10`; explicit estimates for the parameters, the adversary ratio, and the operational
  endpoints: Theorem 6.1 (`q √(ln q)/5000` queries on `G_q` for `q ≥ 2^20`) and Theorem 1.2
  (`√(n ln n)/30000` queries on a padded incidence graph on `Fin n` for every `n ≥ 2^41`).
* The upper bound (Theorem 1.1, `Õ(n^{11/17})`) is a later track.
-/
