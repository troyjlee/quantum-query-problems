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

/-- Equivalent predicates have the same good mass. -/
private lemma goodProb_congr_pred {H O : Type} [Fintype H] (rd : H → O)
    (G G' : O → Prop) [DecidablePred G] [DecidablePred G'] (h : ∀ y, G y ↔ G' y)
    (ψ : H → ℂ) : goodProb rd G ψ = goodProb rd G' ψ := by
  classical
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  exact Finset.sum_congr rfl fun x _ => by simp only [h]

/-- Dropping the diagonal pairs: off-diagonal pairs are kept, diagonal pairs are known zeros. -/
private def dropDiag (N : ℕ) : Sym2 (Fin N) → Option (Sym2 (Fin N)) := fun e =>
  if e.IsDiag then none else some e

/-- Padding the diagonal with zeros reads the adjacency bits of `graphOf x`. -/
private lemma padRead_dropDiag {N : ℕ} (x : Sym2 (Fin N) → Bool) :
    padRead (dropDiag N) x = adjRead (graphOf x) := by
  funext e
  by_cases he : e.IsDiag
  · have : e ∉ (graphOf x).edgeSet := fun hm => SimpleGraph.not_isDiag_of_mem_edgeSet _ hm he
    simp [padRead, dropDiag, he, adjRead, this]
  · simp [padRead, dropDiag, he, adjRead, graphOf, SimpleGraph.edgeSet_fromEdgeSet]

/-- A detection output is correct exactly when it equals `triDetect`. -/
private lemma isDetectOut_graphOf_iff {N : ℕ} (x : Sym2 (Fin N) → Bool) (b : Bool) :
    IsDetectOut (graphOf x) b ↔ b = triDetect N x := by
  classical
  unfold IsDetectOut triDetect
  cases b <;> simp

/-- **A graph detector bounds the detection cost**: an XOR algorithm that is correct with
probability at least `2/3` on every `N`-vertex graph after `t` queries gives `detCost N ≤ t`. -/
theorem detCost_le_of_decides {N : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    detCost N ≤ t := by
  have hB : XorComputesWithErrorOn (A.restrictIdx (dropDiag N)) t id (triDetect N) (1 / 3) := by
    intro x
    have hx := hA (graphOf x)
    have key : qProb (A.restrictIdx (dropDiag N)).readout
        (xorState (A.restrictIdx (dropDiag N)) (id x) t) (triDetect N x)
        = xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) (graphOf x) := by
      rw [← goodProb_eq]
      have h1 := xorSuccessProbOn_restrictIdx A (dropDiag N) t id
        (fun x b => b = triDetect N x) x
      simp only [xorSuccessProbOn, id, padRead_dropDiag] at h1 ⊢
      rw [h1]
      exact goodProb_congr_pred _ _ _ (fun b => (isDetectOut_graphOf_iff x b).symm) _
    rw [key]
    linarith
  unfold detCost xorQQueryOn
  exact Nat.sInf_le (mem_xorQueryCounts hB)

/-- **The detection cost is `Ω(N^{13/12})`**: `N^{13/12}/(2·10¹⁶) ≤ detCost N` for
`N ≥ 3·10⁸`. -/
theorem detCost_lower {N : ℕ} (hN : 300000000 ≤ N) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ detCost N := by
  obtain ⟨W, _, _, A, q, hq, hA⟩ := exists_finder (N := N) (by omega)
  have h := theorem_1_1 hN (A.simToXor q) (2 * q) fun G hG => by
    rw [xorSuccessProbOn_simToXor]
    exact hA G hG
  push_cast at h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hP : (N : ℝ) ≤ (N : ℝ) ^ ((13 : ℝ) / 12) :=
    Real.self_le_rpow_of_one_le hN1 (by norm_num)
  have hN' : (300000000 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- **Triangle detection**, XOR oracle on `Sym2 (Fin N)`. For `N ≥ 3·10⁸`, an algorithm making
`t` queries that outputs whether the graph contains a triangle, correctly with probability at
least `2/3` on every `N`-vertex graph, has `N^{13/12}/(2·10¹⁶) ≤ t`. -/
theorem detection_lower {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t := by
  exact (detCost_lower hN).trans (by exact_mod_cast detCost_le_of_decides A t hA)

/-- **Triangle detection**, value oracle: `N^{13/12}/(4·10¹⁶) ≤ t`. -/
theorem detection_lower_std {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ successProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 40000000000000000 ≤ t := by
  have h := detection_lower hN (A.simToXor t) (2 * t) fun G => by
    rw [xorSuccessProbOn_simToXor]
    exact hA G
  push_cast at h
  linarith

end QuantumQueryProblems.Triangle.Lower
