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
import QuantumQueryProblems.GraphCollision.Upper.ListWalk
import QuantumQueryProblems.GraphCollision.Upper.BipartiteTest
import QuantumQueryProblems.GraphCollision.Upper.CoverTest
import QuantumQueryProblems.GraphCollision.Upper.FewMarked
import QuantumQueryProblems.GraphCollision.Upper.MarkedSampling
import QuantumQueryProblems.GraphCollision.Upper.DegreeReduction
import QuantumQueryProblems.GraphCollision.Upper.Partition
import QuantumQueryProblems.GraphCollision.Upper.LeastSquares
import QuantumQueryProblems.GraphCollision.Upper.Extraction
import QuantumQueryProblems.GraphCollision.Upper.Estimation
import QuantumQueryProblems.GraphCollision.Upper.PieceReduction
import QuantumQueryProblems.GraphCollision.Upper.VolumeReduction
import QuantumQueryProblems.GraphCollision.Upper.Main
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Main
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Rectangular
import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Family
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Public

/-!
# Graph collision

Quantum query bounds for graph collision on a known graph.

* `Upper.thirteenTwentyFirsts_real` gives `Õ(n^{13/21})` on every graph.
  `Upper.thirteenTwentyFirsts_rectangular` gives leading term
  `max (√X) (X^{8/21} Y^{5/21})` when the side sizes fit `X ≥ Y ≥ 1`.
* `Lower.TreeGrowth.family_adversary`, `Lower.TreeGrowth.family_asymptotic`
  and `Lower.TreeGrowth.loss_tendsto` give
  `√n exp((1/(8 ln 2) - o(1)) (ln ln n)²)` on a bipartite family, even with at most
  one marked edge. See `docs/graph-collision/NEW_BOUNDS.md` for both proofs.
* `Upper.fiveEighths_real` bounds the query complexity by `Õ(n^{5/8})` on every graph.
  `Upper.fiveEighths_rectangular` gives the bipartite bound with leading term
  `max (√X) (X^{3/8} Y^{1/4})` for side bounds `X ≥ Y ≥ 1`.
  See `docs/graph-collision/FIVE_EIGHTHS.md` for the proof and the algorithm.

The following developments formalize the results of Cornelissen, Gilani, Kintali,
Le Gall, Patro and Zhou, *Breaking the quantum barriers for Graph Collision*, arXiv:2611.05356v1.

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
* The upper bound (`QuantumQueryProblems.GraphCollision.Upper`, Theorem 1.1, `Õ(n^{11/17})`): the
  three collision tests, namely the cover test (Lemma 2.7), the bipartite test through a list walk
  on all configurations (Lemma 2.8), and few marked vertices in a cover (Lemma 2.9); degree
  reduction (Lemma 4.2) and the low-degree algorithm (Lemma 4.8); and the endpoint
  `Upper.theorem_1_1`: one algorithm with `⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉`
  value queries decides graph collision with error at most `ε` on every input.
-/
