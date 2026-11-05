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
-/
