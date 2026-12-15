import QuantumQueryProblems.GraphCollision.Lower.Tree.PointCompression

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Point-query movement at one level of the planted tree
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section


variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem physical_commutator (P : Matrix I I ℝ) (U : Matrix I J ℝ) (Q B M : Matrix J J ℝ)
    (hu : Uᵀ * U = 1) (hq : U * Q = P * U) :
    ‖(P * (U * B * Uᵀ) - U * B * Uᵀ * P) * U * M‖ ≤ ‖(Q * B - B * Q) * M‖ := by
  have he : (P * (U * B * Uᵀ) - U * B * Uᵀ * P) * U * M =
      U * ((Q * B - B * Q) * M) := by
    have hb : U * B * Uᵀ * U = U * B := by rw [Matrix.mul_assoc,hu,Matrix.mul_one]
    rw [Matrix.sub_mul,Matrix.mul_assoc,hb,Matrix.mul_assoc (U * B * Uᵀ),
      ← hq,← Matrix.mul_assoc (U * B * Uᵀ),hb,
      ← Matrix.mul_assoc P,← hq,← Matrix.mul_assoc U (Q * B - B * Q),Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left
    (norm_nonneg _) (norm_le_one_of_transpose_mul hu))

theorem partition_commutator (Q B M : Matrix J J ℝ) (L : Finset T) (A : T → Matrix J J ℝ)
    {c d : ℝ} (hc : 1 / 2 ≤ c) (he : c • Q = ∑ t ∈ L, A t)
    (hb : ∀ t ∈ L, ‖(A t * B - B * A t) * M‖ ≤ d) :
    ‖(Q * B - B * Q) * M‖ ≤ 2 * L.card * d := by
  have h : c * ‖(Q * B - B * Q) * M‖ ≤ L.card * d := by
    rw [← Real.norm_of_nonneg (by linarith : 0 ≤ c),← norm_smul,
      ← Matrix.smul_mul,smul_sub,← Matrix.smul_mul,← Matrix.mul_smul,he,
      Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib,Matrix.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hb
  nlinarith [mul_le_mul_of_nonneg_right hc (norm_nonneg ((Q * B - B * Q) * M))]

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

theorem point_movement (reg : D.Regular z d)
    (hp : 0 ≤ p) (hp₂ : p ≤ 1 / 2) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (hi : 0 < h i)
    (a : A) (e : D.edges) (ha : ¬ D.Hit a e.1.2) :
    ‖(D.readOp (.inl a) e * D.levelOp p r s h i e -
      D.levelOp p r s h i e * D.readOp (.inl a) e) * D.positiveMat p r s e *
      diagonal (fun j => 1 + (D.count e j i : ℝ) / h i)‖ ≤
        100 * (z : ℝ) ^ k * (1 + (k : ℝ) + k * z * r + d * s) * √p / h i := by
  have hp' : p ≤ 1 := by linarith
  let w (j : D.Row e) := (D.count e j i : ℝ)
  let U (t : Path X) := (D.positive e).sectorOp a t p (bias r s)
    (bias_nonneg hr hs) (bias_le_one hr' hs')
  let b := (1 + (k : ℝ)) + ((k : ℝ) + (k * z * r + d * s)) + 1
  refine (physical_commutator (D.readOp (.inl a) e) (D.positiveMat p r s e)
    (D.pointCompression p r s a e) (cut w (h i)) (rise w (h i))
    (D.positiveMat_iso hp hp' hr hr' hs hs' e)
    (D.point_invariant hp hp' hr hr' hs hs' a e ha)).trans ?_
  have hb (t : Path X) (_ht : t ∈ D.paths a) :
      ‖(U t * (U t)ᵀ * cut w (h i) - cut w (h i) * (U t * (U t)ᵀ)) * rise w (h i)‖ ≤
        12 * (√p * b) / h i :=
    (D.positive e).sectorOp_commutator a t _ _ _ hp hp' w (fun j => Nat.cast_nonneg _)
      (show 0 ≤ b by unfold b; positivity) hi (D.pointMap_moment reg hr hr' hs hs' e a t i)
  have he := D.point_partition hp hp' hr hr' hs hs' a e ha
  refine (partition_commutator _ _ _ _ (fun t => U t * (U t)ᵀ)
    (by linarith : 1 / 2 ≤ 1 - p) he hb).trans ?_
  rw [reg.card_paths,Nat.cast_pow,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hi.le
  calc
    _ = (z : ℝ) ^ k * (24 * b) * √p := by ring
    _ ≤ (z : ℝ) ^ k * (100 * (1 + (k : ℝ) + k * z * r + d * s)) * √p := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      unfold b
      linarith [show (0 : ℝ) ≤ k * z * r by positivity,show (0 : ℝ) ≤ d * s by positivity,
        Nat.cast_nonneg (α := ℝ) k]
    _ = _ := by ring

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
