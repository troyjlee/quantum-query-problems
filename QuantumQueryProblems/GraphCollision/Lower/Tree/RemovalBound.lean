import QuantumQueryProblems.GraphCollision.Lower.Tree.Discount
import QuantumQueryProblems.GraphCollision.Lower.Tree.RemovalCount

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Denominator at another deleted point, the point-removal term

The excitation and its positive row weight determine the support exactly.
The stack norm first incurs the square root of the multiplicity of this
support. The queried point is absent throughout, giving the further factor √p.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges}

theorem blockOne_basis (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (w : D.Weight) (e : D.edges) :
    D.blockOne p r s w e * D.negativeMat p r s * (D.negativeMat p r s)ᵀ =
      D.blockOne p r s w e := by
  have he : (D.excited p r s e)ᵀ * D.negativeMat p r s * (D.negativeMat p r s)ᵀ =
      (D.excited p r s e)ᵀ := by
    ext i x
    rw [mul_apply]
    simp only [D.excited_pair hp hp' hr hr' hs hs', one_apply, ite_mul, one_mul,
      zero_mul, transpose_apply, D.excited_extend]
    simp
  unfold blockOne plantOne
  rw [transpose_smul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (_ • _),
    Matrix.smul_mul, Matrix.smul_mul, he]

theorem blockOne_read (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (w : D.Weight) (e : D.edges) (x : StringIdx A X Y) (j : D.Col)
    (hne : (D.blockOne p r s w e * D.negativeMat p r s) x j ≠ 0) :
    ∃ i : D.Row e, w e i ≠ 0 ∧ D.extend i = j := by
  rw [blockOne, plantOne, transpose_smul, Matrix.mul_assoc, Matrix.smul_mul, mul_apply] at hne
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hne
  rw [mul_diagonal, Matrix.smul_apply, D.excited_pair hp hp' hr hr' hs hs'] at hi
  refine ⟨i,right_ne_zero_of_mul (left_ne_zero_of_mul hi),?_⟩
  exact by_contra fun h => hi (by simp [one_apply_ne h])

theorem blockOne_norm (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (e : D.edges) :
    ‖D.blockOne p r s (D.weights h) e‖ ≤ 1 := by
  have ht : ‖(D.plantOne p r s e)ᵀ‖ ≤ 1 := by
    rw [transpose_norm, plantOne, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.sqrt_le_iff]; constructor <;>
      nlinarith)).trans (norm_le_one_of_transpose_mul (D.excited_iso hp hp' hr hr' hs hs' e))
  refine (norm_mul_mul_le (norm_le_one_of_transpose_mul
    (D.positiveMat_iso hp hp' hr hr' hs hs' e)) ht).trans ?_
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_of_nonneg (D.weights_nonneg _ _ _)]
  exact D.weights_le_one _ _ _

theorem removal_le (reg : D.Regular z d) (sp : D.Sparse z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (hh : 0 < h (Fin.last k))
    (hnum : (z : ℝ) ^ k * ((2 * h (Fin.last k) + 1) *
      (2 * (d : ℝ) ^ 2 / Fintype.card Y)) * p ≤ 1) (u : A) :
    ‖stack (onlyOn (fun e : D.edges => e.1.1 ≠ u ∧ D.Hit u e.1.2)
      (D.blockOne p r s (D.weights h))) * D.negMarks.P (.inl u)‖ ≤ 1 := by
  let B := onlyOn (fun e : D.edges => e.1.1 ≠ u ∧ D.Hit u e.1.2) (D.blockOne p r s (D.weights h))
  let U := D.negativeMat p r s
  have hb : ∀ e, B e * U * Uᵀ = B e := by
    intro e
    dsimp only [B, onlyOn, U]
    split
    · exact D.blockOne_basis hp hp' hr hr' hs hs' _ _
    simp
  have hm : ∀ e x j, (B e * U) x j ≠ 0 → j ∈ D.removalSupport u h e := by
    intro e x j hx
    by_cases he : e.1.1 ≠ u ∧ D.Hit u e.1.2
    · rw [D.mem_removalSupport]
      simp only [B, onlyOn, ite_eq_left he] at hx
      exact ⟨he.1,he.2,D.blockOne_read hp hp' hr hr' hs hs' _ _ _ _ hx⟩
    exact (hx (by simp [B,onlyOn,he])).elim
  let n := (z : ℝ) ^ k * ((2 * h (Fin.last k) + 1) * (2 * (d : ℝ) ^ 2 / Fintype.card Y))
  have hn : 0 ≤ n := by unfold n; positivity
  have hnorm : ‖stack B‖ ≤ √n := by
    refine stack_count B U (D.negativeMat_iso hp hp' hr hr' hs hs') hb _ hm
      (b := 1) (Real.sqrt_nonneg _) ?_ ?_
    · intro e
      dsimp only [B, onlyOn]
      split
      · exact D.blockOne_norm hp hp' hr hr' hs hs' h _
      simp
    intro j
    rw [one_pow, mul_one, Real.sq_sqrt hn]
    exact D.removal_count reg sp u h hh j
  have hspan : stack B * U * Uᵀ = stack B := by
    rw [stack_mul, stack_mul]
    exact congrArg stack (funext hb)
  have hnone : ∀ x j, (stack B * U) x j ≠ 0 → j.1.1 u = none := by
    rintro ⟨e,x⟩ j hj
    obtain ⟨hne,hu,i,_,rfl⟩ := (D.mem_removalSupport _ _ _ _).mp (hm e x j hj)
    rw [D.extend_off i hne.symm, D.absent_on i hu]
  refine (D.negative_discount hp hp' hr hr' hs hs' u _ hspan hnone).trans
    ((mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)).trans ?_)
  rw [← Real.sqrt_mul hn, Real.sqrt_le_iff]
  exact ⟨zero_le_one, by simpa using hnum⟩

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
