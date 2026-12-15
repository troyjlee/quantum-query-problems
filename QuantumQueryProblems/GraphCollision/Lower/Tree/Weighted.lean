import QuantumQueryProblems.GraphCollision.Lower.Tree.Blocks

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Weighted norm of a family of blocks

We use a decreasing factor on the input in place of a hard truncation.
If a block reads a distinguished item and removes it, its output count
is one less than its input count. A query estimate weighted by the output
count can therefore absorb all the possible choices of distinguished item.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {E I J K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

lemma stack_weighted (A : E → Matrix I J ℝ) (S : E → Finset J)
    (hs : ∀ e i j, A e i j ≠ 0 → j ∈ S e) (w : J → ℝ)
    (hw : ∀ j, 0 < w j) {b c : ℝ} (hc : 0 ≤ c) (hb : ∀ e, ‖A e * diagonal w‖ ≤ b)
    (hn : ∀ j, ((univ.filter fun e => j ∈ S e).card : ℝ) * b ^ 2 ≤ c ^ 2 * w j ^ 2) :
    ‖stack A‖ ≤ c := by
  refine op_bound _ hc fun x => ?_
  let y (j : J) := x j / w j
  have hx : x = (diagonal w) *ᵥ y := by
    funext j
    rw [mulVec_diagonal]
    exact (mul_div_cancel₀ _ (hw j).ne').symm
  rw [stack_sq]
  calc
    _ ≤ ∑ e, b ^ 2 * ∑ j ∈ S e, y j ^ 2 := by
      refine sum_le_sum fun e _ => ?_
      conv => lhs; rw [hx]
      simp_rw [mulVec_mulVec]
      refine (block_energy _ (S e) ?_ y).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb e) 2)
          (sum_nonneg fun _ _ => sq_nonneg _))
      intro i j h
      rw [mul_diagonal] at h
      exact hs _ _ _ (left_ne_zero_of_mul h)
    _ = ∑ j, (((univ.filter fun e => j ∈ S e).card : ℝ) * b ^ 2) * y j ^ 2 := by
      have he (e : E) : ∑ j ∈ S e, y j ^ 2 = ∑ j, if j ∈ S e then y j ^ 2 else 0 := by
        rw [← sum_filter]
        simp
      simp_rw [he, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← nsmul_eq_mul, ← sum_const, sum_mul, sum_filter]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (hn j) (sq_nonneg _)).trans_eq ?_
      unfold y
      have := hw j
      field_simp

lemma norm_diag_le {w : J → ℝ} (hw : ∀ j, |w j| ≤ 1) :
    ‖diagonal w‖ ≤ 1 := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by simpa using hw j)

lemma diag_mono (A : Matrix I J ℝ) {w u : J → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i, |u i| ≤ w i) :
    ‖A * diagonal u‖ ≤ ‖A * diagonal w‖ := by
  have he : diagonal u = diagonal w * diagonal (fun i => u i / w i) := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => (mul_div_cancel₀ _ (hw i).ne').symm)
  rw [he, ← Matrix.mul_assoc]
  refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_diag_le ?_))
  intro i
  rw [abs_div, abs_of_pos (hw i), div_le_iff₀ (hw i), one_mul]
  exact h _

/-- A block reads only entries with the given weight relation. -/
lemma move_diag (A : Matrix I J ℝ) (u : I → ℝ) (w : J → ℝ)
    (h : ∀ i j, A i j ≠ 0 → w j = u i) :
    A * diagonal w = diagonal u * A := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hz : A i j = 0
  · simp [hz]
  rw [h i j hz, mul_comm]

def weight (h : ℝ) (n : ℕ) := 1 + ((n - 1 : ℕ) : ℝ) / h

lemma weight_pos {h : ℝ} (hh : 1 ≤ h) (n : ℕ) : 0 < weight h n := by
  unfold weight
  positivity

lemma weight_dom {h : ℝ} (hh : 1 ≤ h) (n : ℕ) : (n : ℝ) ≤ h * weight h n ^ 2 := by
  have hp := zero_lt_one.trans_le hh
  have h₁ : 1 ≤ weight h n := le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide : 2 ≠ 0)) hp.le)
  rw [weight, mul_add, mul_one, mul_div_cancel₀ _ hp.ne']
  cases n <;> simp <;> linarith

/-- A weighted norm estimate with an arbitrary common input isometry. -/
lemma stack_items (A : E → Matrix I J ℝ) (U : Matrix J K ℝ) (hU : Uᵀ * U = 1)
    (h : ∀ e, A e * U * Uᵀ = A e) (S : E → Finset K)
    (hs : ∀ e i j, (A e * U) i j ≠ 0 → j ∈ S e)
    (n : K → ℕ) {H b D : ℝ} (hH : 1 ≤ H) (hD : 0 ≤ D)
    (hb : ∀ e, ‖A e * U * diagonal (fun j => weight H (n j))‖ ≤ b)
    (hn : ∀ j, ((univ.filter fun e => j ∈ S e).card : ℝ) ≤ D * n j) :
    ‖stack A‖ ≤ √(D * H * b ^ 2) := by
  refine (stack_change A U hU h).trans
    (stack_weighted _ S hs _ (fun j => weight_pos hH (n j)) (by positivity) hb ?_)
  intro j
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ ≤ D * (H * weight H (n j) ^ 2) * b ^ 2 :=
      mul_le_mul_of_nonneg_right ((hn j).trans
        (mul_le_mul_of_nonneg_left (weight_dom hH _) hD)) (sq_nonneg _)
    _ = _ := by ring

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
