import QuantumQueryProblems.Triangle.Lower.DetectCost
import QuantumQueryComplexity.Quantum.AdaptiveRun
import QuantumQueryComplexity.Quantum.Plurality

/-!
# Finding a triangle with a detector

The search-to-decision reduction of Cornelissen–Gilani–Patro [CGP26, Lemma 3.4], made explicit
and deterministic. Given optimal detectors at every size, it finds a triangle in an `N`-vertex
graph with `O(D(N))` value queries, where `D = detCost`.

**The algorithm.** It keeps a vertex set `S`, initially all of `Fin N`, that contains a triangle
with high probability. At level `j`, `|S| ≤ m_j = ⌊N/2^j⌋`.

1. Split `S` into 8 parts of nearly equal size. A triangle has at most three vertices, so it lies
   in the union of some three parts. There are 56 such unions, each of size at most `m_{j+1}`
   once `m_j ≥ 25`.
2. Test each union `U` for a triangle:
   * take the optimal XOR detector for `m_{j+1}` vertices;
   * run it on the subgraph induced on `U`, with the remaining vertices isolated (index
     restriction, `QAlg.restrictIdx`);
   * convert it to the value oracle (`QAlg.simToStd`, 2 value queries per query);
   * amplify it to error `2^{-(j+9)}` by `12(j+9)` runs (`amplify_plurality`;
     `(4/3)¹² ≤ 32`).
3. Replace `S` by the first union that tests positive. The choice of the next tests depends on
   this outcome, so the levels are composed adaptively (`Realizes.bind`).
4. When `m_j < 25`, read all pairs of `S` and output a triangle among them, using at most
   `4·300 = 1200` value queries.

The total error is at most `∑_j 56·2^{-(j+9)} < 1/3`. Regularity gives
`D(m_{j+1}) ≤ 2359296 · D(N) / 2^{(j+1)/2}`, so the cost is at most
`∑_j 1344 (j + 9) D(m_{j+1}) + 1200 ≤ 10¹¹ D(N) + 1200`. Here `1344 = 56 · 12 · 2` and
`∑_j (j + 9) 2^{-(j+1)/2} < 27.6`.

This replaces [CGP26]'s random choice of a sub-vertex-set by a deterministic partition (a change
of proof). It also recurses along a single chain, with geometrically decreasing error, instead
of making three recursive calls with certificate checks.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-- **The finder.** For every `N ≥ 1` there is a value-oracle algorithm that makes
`q ≤ 10¹¹ · D(N) + 1200` queries and outputs a triangle with probability at least `2/3` on every
`N`-vertex graph that contains one. -/
theorem exists_finder {N : ℕ} (hN : 0 < N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (q : ℕ),
      (q : ℝ) ≤ 100000000000 * detCost N + 1200 ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ successProbOn A q adjRead (fun G o => IsTriangleOut G o) G := by
  sorry

end QuantumQueryProblems.Triangle.Lower
