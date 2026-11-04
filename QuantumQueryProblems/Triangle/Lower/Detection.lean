import QuantumQueryProblems.Triangle.Lower.Finder

/-!
# Triangle detection: an `Ω(N^{13/12})` lower bound

**Detection** asks whether an `N`-vertex graph contains a triangle. An algorithm outputs a bit,
and it is correct on `G` if the bit is `true` exactly when `G` contains a triangle
(`IsDetectOut`). This is the decision version of Theorem 1.1. Cornelissen–Gilani–Zhou state it
on page 3, deriving it from the search-to-decision reduction of Cornelissen–Gilani–Patro
[CGP26, Lemma 3.4]; the paper does not prove it.

If an algorithm makes `t` XOR queries in the unordered adjacency model and is correct with
probability at least `2/3` on every `N`-vertex graph, then `N^{13/12}/(2·10¹⁶) ≤ t` for
`N ≥ 3·10⁸` (`detection_lower`). For the value oracle the bound is `N^{13/12}/(4·10¹⁶) ≤ t`
(`detection_lower_std`).

**Proof.**
1. A detector for graphs is a detector for the total function `triDetect N`, after dropping the
   diagonal bits by index restriction. So `detCost N ≤ t` (`detCost_le_of_decides`).
2. The finder (`exists_finder`) makes `q ≤ 10¹¹·detCost N + 1200` value queries. Simulated with
   `2q` XOR queries, it satisfies the hypothesis of Theorem 1.1, so
   `N^{13/12}/50000 ≤ 2q`. Hence `N^{13/12}/(2·10¹⁶) ≤ detCost N` (`detCost_lower`).

The constants are far from optimal: they come from the characterization of query complexity by
the adversary bound (`2¹⁵·72`) and from amplification inside the finder.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-- **A correct detection output**: `true` exactly when the graph contains a triangle. -/
def IsDetectOut {N : ℕ} (G : SimpleGraph (Fin N)) (b : Bool) : Prop :=
  b = true ↔ ¬ G.CliqueFree 3

noncomputable instance {N : ℕ} (G : SimpleGraph (Fin N)) : DecidablePred (IsDetectOut G) :=
  Classical.decPred _

/-- **A graph detector bounds the detection cost**: an XOR algorithm that is correct with
probability at least `2/3` on every `N`-vertex graph after `t` queries gives `detCost N ≤ t`. -/
theorem detCost_le_of_decides {N : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    detCost N ≤ t := by
  sorry

/-- **The detection cost is `Ω(N^{13/12})`**: `N^{13/12}/(2·10¹⁶) ≤ detCost N` for
`N ≥ 3·10⁸`. -/
theorem detCost_lower {N : ℕ} (hN : 300000000 ≤ N) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ detCost N := by
  sorry

/-- **Triangle detection**, XOR oracle on `Sym2 (Fin N)`. For `N ≥ 3·10⁸`, an algorithm making
`t` queries that outputs whether the graph contains a triangle, correctly with probability at
least `2/3` on every `N`-vertex graph, has `N^{13/12}/(2·10¹⁶) ≤ t`. -/
theorem detection_lower {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t := by
  sorry

/-- **Triangle detection**, value oracle: `N^{13/12}/(4·10¹⁶) ≤ t`. -/
theorem detection_lower_std {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ successProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 40000000000000000 ≤ t := by
  sorry

end QuantumQueryProblems.Triangle.Lower
