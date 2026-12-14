import QuantumQueryProblems.ImageSize.Lower.Finite

set_option linter.style.header false

/-! # Correction costs at the interpolation nodes

The low signed orders admit a Gaussian majorant centered at the chosen
change. Its growth is small enough to be absorbed by the decay of the
interpolation weights. The higher orders decay geometrically even before
multiplication by the weights.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Real

noncomputable section

variable {m k h j : ℕ}

private theorem layer_pos (m h j : ℕ) : 0 ≤ layerBudget m h j := by
  unfold layerBudget
  positivity

private theorem layer_sq (m h j : ℕ) :
    layerBudget m h (j + 1) ^ 2 * (((m - h : ℕ) : ℝ) + j + 1) =
      layerBudget m h j ^ 2 * (66 ^ 2 * (j + 1 : ℝ)) := by
  let n := m - h
  have hp (i : ℕ) : 0 < ((n + i).choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (show i ≤ n + i by omega)
  have he : ((n : ℝ) + j + 1) * ((n + j).choose j : ℝ) =
      ((n + (j + 1)).choose (j + 1) : ℝ) * (j + 1 : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + j) j
  unfold layerBudget
  rw [pow_succ (66 : ℝ) j, div_pow, div_pow, sq_sqrt (by positivity),
    sq_sqrt (by positivity), div_mul_eq_mul_div]
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [div_eq_div_iff (hp (j + 1)).ne' (hp j).ne']
  change ((1 / 5000 : ℝ) * (66 ^ j * 66)) ^ 2 * ((n : ℝ) + j + 1) *
    ((n + j).choose j : ℝ) = _
  rw [mul_assoc _ ((n : ℝ) + j + 1), he]
  unfold n
  ring

private theorem choose_step (x : ℝ) (j : ℕ) :
    (j + 1 : ℝ) * |Ring.choose x (j + 1)| = |Ring.choose x j| * |x - j| := by
  have he := Ring.choose_smul_choose x (Nat.le_succ j)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_succ, show j.succ - j = 1 by omega,
    Ring.choose_one_right] at he
  simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ j + 1 by positivity)] using congrArg abs he


private def weightedLayer (m h : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  |Ring.choose x j| * layerBudget m h j

private theorem weighted_sq (m h : ℕ) (x : ℝ) (j : ℕ) :
    weightedLayer m h x (j + 1) ^ 2 * (j + 1 : ℝ) * (((m - h : ℕ) : ℝ) + j + 1) =
      weightedLayer m h x j ^ 2 * (66 ^ 2 * (x - j) ^ 2) := by
  apply mul_left_cancel₀ (by positivity : (j + 1 : ℝ) ≠ 0)
  unfold weightedLayer
  calc
    _ = ((j + 1 : ℝ) * |Ring.choose x (j+1)|) ^ 2 *
        (layerBudget m h (j+1) ^ 2 * (((m - h : ℕ) : ℝ) + j + 1)) := by ring
    _ = _ := by rw [choose_step, layer_sq, mul_pow, sq_abs (x - j)]; ring

private theorem reserve (hm : 2 ^ 50 * (k + 1) ≤ m)
    (hh : h ≤ 2 * (k + 1)) :
    2 ^ 49 * (k + 1 : ℝ) ≤ ((m - h : ℕ) : ℝ) := by
  exact_mod_cast (show 2 ^ 49 * (k + 1) ≤ m - h by omega)

private theorem layer_step (hm : 2 ^ 50 * (k + 1) ≤ m)
    (hh : h ≤ 2 * (k + 1)) (hj : j < h) :
    layerBudget m h (j + 1) ≤ layerBudget m h j * (1 / 256) := by
  have hl := reserve hm hh
  have hj' : (j : ℝ) + 1 ≤ 2 * (k + 1 : ℝ) := by
    exact_mod_cast (show j + 1 ≤ 2 * (k + 1) by omega)
  have hh' : 66 ^ 2 * (j + 1 : ℝ) ≤ (1 / 256 : ℝ) ^ 2 *
      (((m - h : ℕ) : ℝ) + j + 1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  apply (pow_le_pow_iff_left₀ (layer_pos ..)
    (mul_nonneg (layer_pos ..) (by norm_num)) (by decide : 2 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show 0 < ((m - h : ℕ) : ℝ) + j + 1 by positivity)
  rw [layer_sq, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh' (sq_nonneg _)

private theorem layer_bound (hm : 2 ^ 50 * (k + 1) ≤ m)
    (hh : h ≤ 2 * (k + 1)) (hj : j ≤ h) :
    layerBudget m h j ≤ (1 / 5000) * (1 / 256) ^ j := by
  induction j with
  | zero => simp [layerBudget]
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num))
    exact layer_step hm hh hj

private theorem high_layer (hm : 2 ^ 50 * (k + 1) ≤ m)
    (hh : h ≤ 2 * (k + 1)) :
    2 ^ (k + h) * ∑ j ∈ Ico (k / 2 + 1) (h + 1), layerBudget m h j ≤ 2 / 5000 := by
  have hp : (2 : ℝ) ^ (k + h) * (1 / 256) ^ (k / 2 + 1) ≤ 1 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul,
      show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hg := geom_sum_Ico_le_of_lt_one (m := k / 2 + 1) (n := h + 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 256) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 1 / 5000))) (by positivity)).trans ?_
  · rw [mul_sum]
    exact sum_le_sum fun j hj => layer_bound hm hh (Nat.le_of_lt_succ (mem_Ico.mp hj).2)
  · rw [show (1 - 1 / 256 : ℝ) = 255 / 256 by norm_num]
    linarith only [hp]


private def penalty (x : ℝ) (k : ℕ) := x ^ 2 / (1024 * (k + 1 : ℝ))

private theorem ratio_sq (hm : 2 ^ 50 * (k + 1) ≤ m)
    (hh : h ≤ 2 * (k + 1)) (hj : j ≤ k) {i : ℕ} (hi : i < j) (x : ℝ) :
    16 * 66 ^ 2 * (x - (i : ℝ)) ^ 2 ≤
      (penalty x k + j) * (((m - h : ℕ) : ℝ) + i + 1) := by
  have hp : 0 ≤ penalty x k := by unfold penalty; positivity
  have hx : penalty x k * (1024 * (k + 1 : ℝ)) = x ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  have hi' : (i : ℝ) ^ 2 ≤ (j : ℝ) * (k + 1) := by
    exact_mod_cast (show i ^ 2 ≤ j * (k + 1) by rw [sq]; exact Nat.mul_le_mul hi.le (by omega))
  have hres : 2 ^ 49 * (k + 1 : ℝ) ≤ ((m - h : ℕ) : ℝ) + i + 1 := by
    linarith [reserve hm hh, Nat.cast_nonneg (α := ℝ) i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hres (add_nonneg hp (Nat.cast_nonneg _)))
  linarith only [hx, hi', sq_nonneg (x + (i : ℝ)), sq_nonneg x, sq_nonneg (i : ℝ)]

private theorem factorial_bound (hm : 2 ^ 50 * (k + 1) ≤ m)
    (hh : h ≤ 2 * (k + 1)) (hj : j ≤ k) (x : ℝ) {i : ℕ} (hi : i ≤ j) :
    weightedLayer m h x i ^ 2 * (i.factorial : ℝ) * 16 ^ i ≤
      (1 / 5000 : ℝ) ^ 2 * (penalty x k + j) ^ i := by
  induction i with
  | zero => simp [weightedLayer, layerBudget]
  | succ i ih =>
    let n := ((m - h : ℕ) : ℝ) + i + 1
    have hn : 0 < n := by unfold n; positivity
    have hp : 0 ≤ penalty x k + j := by unfold penalty; positivity
    have hstep := mul_le_mul_of_nonneg_left (ratio_sq hm hh hj hi x)
      (show 0 ≤ weightedLayer m h x i ^ 2 * (i.factorial : ℝ) * 16 ^ i by positivity)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (16 : ℝ) i,
      pow_succ (penalty x k + j) i]
    apply le_of_mul_le_mul_right _ hn
    have hr := mul_le_mul_of_nonneg_right (ih (by omega)) (mul_nonneg hp hn.le)
    have he := congrArg (fun y : ℝ => y * i.factorial * 16 ^ i * 16) (weighted_sq m h x i)
    dsimp [n] at hr he ⊢
    linarith only [hstep, hr, he]

private theorem weighted_bound (hm : 2 ^ 50 * (k + 1) ≤ m)
    (hh : h ≤ 2 * (k + 1)) (hj : j ≤ k) (x : ℝ) :
    weightedLayer m h x j ≤ (1 / 5000) * exp (penalty x k) * (1 / 2) ^ j := by
  let z := penalty x k
  have hz : 0 ≤ z := by unfold z penalty; positivity
  have hp : 0 ≤ weightedLayer m h x j := mul_nonneg (abs_nonneg _) (layer_pos ..)
  have h₁ : weightedLayer m h x j ^ 2 * 16 ^ j ≤ (1 / 5000 : ℝ) ^ 2 * exp (z + j) := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < j.factorial by positivity)
    have he := (div_le_iff₀ (by positivity : (0 : ℝ) < j.factorial)).mp
      (Real.pow_div_factorial_le_exp (z + j) (by positivity) j)
    rw [mul_assoc ((1 / 5000 : ℝ) ^ 2), mul_right_comm]
    exact (factorial_bound hm hh hj x le_rfl).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h₂ : exp (z + j) ≤ exp z ^ 2 * 4 ^ j := by
    rw [exp_add, show exp (j : ℝ) = exp 1 ^ j by rw [← exp_nat_mul, mul_one]]
    exact mul_le_mul (le_self_pow₀ (one_le_exp_iff.mpr hz) (by decide))
      (pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_three]) j)
      (by positivity) (by positivity)
  apply (pow_le_pow_iff_left₀ hp (by positivity) (by decide : 2 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 16 ^ j by positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq ?_))
  rw [mul_pow, mul_pow, pow_right_comm ((1 : ℝ) / 2) j 2, mul_assoc _ _ (16 ^ j),
    ← mul_pow _ (16 : ℝ) j, show ((1 : ℝ) / 2) ^ 2 * 16 = 4 by norm_num, mul_assoc]

/-- Uniform weighted correction bound. The exponential factor depends only
on the displacement from the change and can be summed against the node weights. -/
theorem correction_weighted (hm : 2 ^ 50 * (k + 1) ≤ m)
    (hh : h ≤ 2 * (k + 1)) :
    correctionBudget m k (k / 2) h ≤
      1 / 1000 * exp (((h : ℝ) - k) ^ 2 / (1024 * (k + 1 : ℝ))) := by
  let z := penalty ((h : ℝ) - k) k
  have hz : 1 ≤ exp z := one_le_exp_iff.mpr (by unfold z penalty; positivity)
  have h₀ : layerBudget m h 0 = 1 / 5000 := by simp [layerBudget]
  have h₁ : ∑ j ∈ Ico 1 (k / 2 + 1),
      |Ring.choose ((h : ℝ) - k) j| * layerBudget m h j ≤ 1 / 5000 * exp z := by
    have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := k / 2 + 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hg' : ∑ j ∈ Ico 1 (k / 2 + 1), (1 / 2 : ℝ) ^ j ≤ 1 := by
      exact hg.trans (by norm_num)
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity) hg')
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    exact weighted_bound hm hh (by have := (mem_Ico.mp hj).2; omega) _
  change correctionBudget m k (k / 2) h ≤ 1 / 1000 * exp z
  unfold correctionBudget
  linarith only [h₀, h₁, high_layer hm hh, hz]

end
end QuantumQueryProblems.ImageSize.Lower
