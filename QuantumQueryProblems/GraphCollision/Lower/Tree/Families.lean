import QuantumQueryProblems.GraphCollision.Lower.Tree.Blocks

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Stacked contractions from orthogonality of their input columns

The internal index space may depend on the edge. Cross-block orthogonality is
required only when the second column has nonzero weight. This accommodates
the deleted subtrees of the corrected product basis.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype E] [DecidableEq E] {F : E → Type} [∀ e, Fintype (F e)] [∀ e, DecidableEq (F e)]

private def combine (R : ∀ e, Matrix J (F e) ℝ) (w : ∀ e, F e → ℝ) :
    Matrix J (Σ e, F e) ℝ :=
  of fun x t => R t.1 x t.2 * w t.1 t.2

private theorem combine_gram (R : ∀ e, Matrix J (F e) ℝ) (w : ∀ e, F e → ℝ)
    (hr : ∀ e, (R e)ᵀ * R e = 1)
    (hc : ∀ e f, e ≠ f → ∀ i j, w e i ≠ 0 → w f j ≠ 0 → ((R e)ᵀ * R f) i j = 0) :
    (combine R w)ᵀ * combine R w = diagonal (fun t => w t.1 t.2 ^ 2) := by
  ext ⟨e,i⟩ ⟨f,j⟩
  have hmul : ((combine R w)ᵀ * combine R w) ⟨e,i⟩ ⟨f,j⟩ =
      ((R e)ᵀ * R f) i j * (w e i * w f j) := by
    rw [mul_apply, mul_apply, sum_mul]
    exact sum_congr rfl fun x _ => by simp only [combine, of_apply, transpose_apply]; ring
  rw [hmul]
  by_cases he : e = f
  · subst f
    rw [hr]
    by_cases hi : i = j
    · subst j
      simp [sq]
    have hne : (Sigma.mk e i : Σ x, F x) ≠ ⟨e,j⟩ := fun h =>
      hi (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    rw [diagonal_apply_ne _ hne, one_apply_ne hi, zero_mul]
  have hne : (Sigma.mk e i : Σ x, F x) ≠ ⟨f,j⟩ := fun h => he (congrArg Sigma.fst h)
  rw [diagonal_apply_ne _ hne]
  by_cases hi : w e i = 0
  · simp [hi]
  by_cases hj : w f j = 0
  · simp [hj]
  rw [hc _ _ he _ _ hi hj, zero_mul]

private theorem combine_norm (R : ∀ e, Matrix J (F e) ℝ) (w : ∀ e, F e → ℝ)
    (hr : ∀ e, (R e)ᵀ * R e = 1)
    (hc : ∀ e f, e ≠ f → ∀ i j, w e i ≠ 0 → w f j ≠ 0 → ((R e)ᵀ * R f) i j = 0)
    (hw : ∀ e i, |w e i| ≤ 1) : ‖combine R w‖ ≤ 1 := by
  have hh := l2_opNorm_conjTranspose_mul_self (combine R w)
  rw [conjTranspose_eq_transpose_of_trivial, combine_gram _ _ hr hc, l2_opNorm_diagonal] at hh
  have hl : ‖fun t : Σ e, F e => w t.1 t.2 ^ 2‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (hw t.1 t.2) (n := 2)
  nlinarith

theorem stack_orthogonal (X : E → Prop) (L : ∀ e, Matrix I (F e) ℝ)
    (R : ∀ e, Matrix J (F e) ℝ) (w : ∀ e, F e → ℝ)
    (hl : ∀ e, ‖L e‖ ≤ 1) (hr : ∀ e, (R e)ᵀ * R e = 1)
    (hc : ∀ e f, X e → X f → e ≠ f → ∀ i j, w f j ≠ 0 → ((R e)ᵀ * R f) i j = 0)
    (hw : ∀ e i, |w e i| ≤ 1) :
    ‖stack (onlyOn X (fun e => L e * diagonal (w e) * (R e)ᵀ))‖ ≤ 1 := by
  classical
  let W (e : E) (i : F e) := if X e then w e i else 0
  have hW : ∀ e i, |W e i| ≤ 1 := by
    intro e i
    unfold W
    split
    · exact hw _ _
    norm_num
  have hR : ‖(combine R W)ᵀ‖ ≤ 1 := by
    rw [transpose_norm]
    refine combine_norm R W hr ?_ hW
    intro e f hef i j he hf
    simp only [W, ne_eq, ite_eq_right_iff, not_imp] at he hf
    exact hc _ _ he.1 hf.1 hef i j hf.2
  refine op_bound _ zero_le_one fun x => ?_
  have hfinal := (mul_vec_sq (combine R W)ᵀ x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hR 2)
      (sum_nonneg fun _ _ => sq_nonneg _))
  apply le_trans _ hfinal
  rw [stack_sq, Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  by_cases he : X e
  · simp only [onlyOn, ite_eq_left he]
    have heq : (L e * diagonal (w e) * (R e)ᵀ) *ᵥ x =
        L e *ᵥ (fun i => ((combine R W)ᵀ *ᵥ x) ⟨e,i⟩) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec]
      refine congrArg (L e *ᵥ ·) ?_
      funext i
      rw [← mulVec_mulVec, mulVec_diagonal]
      simp only [mulVec, dotProduct, transpose_apply, combine, of_apply, W, ite_eq_left he]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [heq]
    exact (mul_vec_sq (L e) _).trans
      (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hl e)))
  simp only [onlyOn, ite_eq_right he, zero_mulVec, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_const_zero]
  exact sum_nonneg fun _ _ => sq_nonneg _

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
