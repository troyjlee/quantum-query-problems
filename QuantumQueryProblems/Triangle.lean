import QuantumQueryProblems.Triangle.Lower.Graph
import QuantumQueryProblems.Triangle.Lower.Distributions
import QuantumQueryProblems.Triangle.Lower.LocalComparison
import QuantumQueryProblems.Triangle.Lower.Degrees
import QuantumQueryProblems.Triangle.Lower.StarAverages
import QuantumQueryProblems.Triangle.Lower.TriangleSums
import QuantumQueryProblems.Triangle.Lower.QueryError
import QuantumQueryProblems.Triangle.Lower.QueryBound
import QuantumQueryProblems.Triangle.Lower.Verifier
import QuantumQueryProblems.Triangle.Lower.Parameters
import QuantumQueryProblems.Triangle.Lower.Theorem51
import QuantumQueryProblems.Triangle.Lower.Tripartite
import QuantumQueryProblems.Triangle.Lower.Main
import QuantumQueryProblems.Triangle.Lower.DetectCost
import QuantumQueryProblems.Triangle.Lower.Split
import QuantumQueryProblems.Triangle.Lower.Tests
import QuantumQueryProblems.Triangle.Lower.FinderCost
import QuantumQueryProblems.Triangle.Lower.Finder
import QuantumQueryProblems.Triangle.Lower.Detection
import QuantumQueryProblems.Triangle.Lower.SubgraphReduction
import QuantumQueryProblems.Triangle.Lower.Corollary12
import QuantumQueryProblems.Triangle.Upper.Main
import QuantumQueryProblems.Triangle.Upper.PlainEndpoints
import QuantumQueryProblems.Triangle.Lower.PlainEndpoints

/-!
# Triangle finding

Quantum query bounds for finding a triangle in an `N`-vertex graph.

* **Lower bound** (`QuantumQueryProblems.Triangle.Lower`): the `Ω(N^{13/12})` lower bound of
  Cornelissen, Gilani and Zhou, *A Quantum Lower Bound for Triangle Finding*.
  * `QuantumQueryProblems.Triangle.Lower.theorem_5_1`: planted triangles in a host graph.
  * `QuantumQueryProblems.Triangle.Lower.theorem_1_1`: `N^{13/12}/50000 ≤ t` for
    `N ≥ 3·10⁸`, in the unordered adjacency model.
  * `QuantumQueryProblems.Triangle.Lower.theorem_1_1_std`: the value-oracle version.
  * `QuantumQueryProblems.Triangle.Lower.detection_lower`: the same bound, with a smaller
    constant, for detecting a triangle (via the search-to-decision reduction of Cornelissen,
    Gilani and Patro); `detection_lower_std` for the value oracle.
  * `QuantumQueryProblems.Triangle.Plain.theorem_5_1_plain`, `theorem_1_1_plain` and
    `detection_lower_plain`: the three in the standard XOR model (on the host edges, and on the
    pairs of distinct vertices), with the XOR-model constants.
  * `QuantumQueryProblems.Triangle.Lower.corollary_1_2`: Corollary 1.2,
    `(N/(2k))^{13/12}/(2·10¹⁶) ≤ t` for detecting a fixed connected non-bipartite graph on `k`
    vertices, `N ≥ 3·10⁸ k`, by a deterministic reduction from triangle detection
    (`exists_triangle_reduction`); `corollary_1_2_std` for the value oracle and
    `QuantumQueryProblems.Triangle.Plain.corollary_1_2_plain` for the standard XOR model.
* **Upper bound** (`QuantumQueryProblems.Triangle.Upper`): the log-free `O(N^{5/4})` bound of
  Carette, Laurière and Magniez, *Extended learning graphs for triangle finding*, Theorem 5.1,
  from a dual adversary certificate built on the library's arc systems.
  * `QuantumQueryProblems.Triangle.Upper.detCost_upper`: `detCost N ≤ 16793600 · N^{5/4}`.
  * `QuantumQueryProblems.Triangle.Upper.detection_upper`: the XOR-model detector;
    `finding_upper`: the value-oracle finder, within `(10¹¹ · 16793600 + 1200) · N^{5/4}` queries.
  * `QuantumQueryProblems.Triangle.Plain.detection_upper_plain` and `finding_upper_plain`: both
    in the standard XOR model on the pairs of distinct vertices.
-/
