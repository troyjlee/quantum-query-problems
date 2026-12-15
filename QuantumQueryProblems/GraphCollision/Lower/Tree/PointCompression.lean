import QuantumQueryProblems.GraphCollision.Lower.Tree.PointMean
import QuantumQueryProblems.GraphCollision.Lower.Tree.CoinRange

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Orthogonal orientation terms of an interior point query
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

def pointCompression (p r s : ℝ) (a : A) (e : D.edges) :=
  (D.positiveMat p r s e)ᵀ * (D.readOp (.inl a) e * D.positiveMat p r s e)

theorem point_invariant (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (a : A) (e : D.edges) (ha : ¬ D.Hit a e.1.2) :
    D.positiveMat p r s e * D.pointCompression p r s a e =
      D.readOp (.inl a) e * D.positiveMat p r s e := by
  let U := D.positiveMat p r s e
  let P := D.readOp (.inl a) e
  let M := LinearMap.ker (Matrix.mulVecLin (U * Uᵀ - 1))
  have he (j : D.Row e) : (fun x => U x j) ∈ M := by
    change (U * Uᵀ - 1) *ᵥ (fun x => U x j) = 0
    have hu : Uᵀ * U = 1 := D.positiveMat_iso hp hp' hr hr' hs hs' e
    funext x
    change ((U * Uᵀ - (1 : Matrix (StringIdx A X Y) (StringIdx A X Y) ℝ)) * U) x j = 0
    rw [Matrix.sub_mul,Matrix.mul_assoc,hu,Matrix.mul_one,Matrix.one_mul,sub_self,Matrix.zero_apply]
  change U * (Uᵀ * (P * U)) = P * U
  rw [← Matrix.mul_assoc,← sub_eq_zero]
  rw [show U * Uᵀ * (P * U) - P * U = (U * Uᵀ - 1) * (P * U) by
    rw [Matrix.sub_mul,Matrix.one_mul]]
  ext x j
  have hm : (fun x => (P * U) x j) ∈ M :=
    D.query_point_mem hp hp' hr hr' hs hs' j a ha fun _ _ _ i _ _ => he i
  change (U * Uᵀ - 1) *ᵥ (fun x => (P * U) x j) = 0 at hm
  exact congrFun hm x

theorem point_assigned (p r s : ℝ) (a : A) (e : D.edges) (ha : ¬ D.Hit a e.1.2)
    (t : Path X) (ht : t ∈ D.paths a) (j : (D.positive e).Sector a t) (x : StringIdx A X Y) :
    (D.readOp (.inl a) e * D.positiveMat p r s e) x j.1 =
      if x (.inl a) then D.positiveMat p r s e x j.1 else 0 := by
  simp only [readOp,bitDiag,diagonal_mul,posRead,Sum.elim_inl,ite_eq_right ha,D.neg_point]
  by_cases hz : D.positiveMat p r s e x j.1 = 0
  · simp [hz]
  have hf : Rule.Fits (D.req a t) x := by
    rw [positiveMat,Rule.column_word] at hz
    exact fun g b hg => (D.positive e).hidden_support j.1 hz g b (.inr ⟨a,t,j.2,hg⟩)
  have he : ∃ u, D.Eligible a (raw x).2 u := ⟨t,(D.fits_point x a ht).mp hf⟩
  have hx : a ∈ (raw x).1 ↔ x (.inl a) = true := by simp [raw]
  simp [ha,D.neg_point,he,hx,ite_mul]

theorem point_partition (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (a : A) (e : D.edges) (ha : ¬ D.Hit a e.1.2) :
    (1 - p) • D.pointCompression p r s a e =
      ∑ t ∈ D.paths a,
        let U := (D.positive e).sectorOp a t p (bias r s)
          (bias_nonneg hr hs) (bias_le_one hr' hs')
        U * Uᵀ := by
  let m (x : StringIdx A X Y) := D.posRead e (raw x) (.inl a)
  have hm (x : StringIdx A X Y) (hx : m x = true) : x (.inl a) = true := by
    simp only [m,posRead,Sum.elim_inl,ite_eq_right ha,D.neg_point] at hx
    exact (mem_filter.mp hx.1).2
  exact (D.positive e).sector_partition a (D.readOp (.inl a) e) (D.pointCompression p r s a e)
    hp hp' (bias_nonneg hr hs) (bias_le_one hr' hs') m rfl hm
    (D.point_invariant hp hp' hr hr' hs hs' a e ha)
    (D.paths a) (fun _ ht => ht.1) (D.point_assigned p r s a e ha)

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
