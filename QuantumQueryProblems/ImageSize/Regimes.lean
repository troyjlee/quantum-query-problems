import QuantumQueryProblems.ImageSize.Tight

set_option linter.style.header false
set_option exponentiation.threshold 2048

/-! # Threshold examples at constant error -/

namespace QuantumQueryProblems.ImageSize

open Real Surjectivity.SmallError

noncomputable section

variable {N R t : ℕ}

/-- In the first half of the profile the scale at error 1/3 is
the square root of N times the fourth root of R(t+1). -/
theorem threshold_first_half (hN : 2 * R ≤ N) (ht : 2 * (t + 1) ≤ R) :
    slackTerm N R (t + 1) / 2 ^ 346 ≤ (approxDegree N R (threshold t) (1 / 3) : ℝ) ∧
    (approxDegree N R (threshold t) (1 / 3) : ℝ) ≤ 2 ^ 17 * slackTerm N R (t + 1) := by
  have hc : Changes R (threshold t) t := ⟨by omega, by simp [threshold]⟩
  have hn : 0 < N := by omega
  have hl := Lower.constant_lower hN hc
  rw [jump, Nat.add_zero, min_eq_left (show t + 1 ≤ R - (t + 1) by omega)] at hl
  have hr : R * (t + 1) ≤ 16 * ((R - (t + 1)) * (t + 1)) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : err (2 * (t + 1)) ≤ 1 / 3 := by
    exact (err_anti (by omega : 1 ≤ 2 * (t + 1))).trans (by norm_num [err])
  have hu := (Nat.cast_le.mpr (threshold_upper_missing N R
    (Nat.lt_succ_self t) he)).trans (Upper.cost_le hn _ (by omega))
  have hr' : (R + 1 + (t + 1)) * (t + 1) ≤ 16 * (R * (t + 1)) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · linarith only [hl, slack_compare N hr]
  · linarith only [hu, slack_compare N hr']

private theorem scale_eighth (R : ℕ) :
    slackTerm (2 * R) R (R.sqrt + 1) ^ 8 =
      16 * (R : ℝ) ^ 6 * ((R.sqrt : ℝ) + 1) ^ 2 := by
  rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, slack_fourth]
  push_cast
  ring

private theorem exponent_eighth (R : ℕ) :
    ((R : ℝ) ^ (7 / 8 : ℝ)) ^ 8 = (R : ℝ) ^ 7 := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem sqrt_scale (hR : 16 ≤ R) :
    (R : ℝ) ^ (7 / 8 : ℝ) ≤ slackTerm (2 * R) R (R.sqrt + 1) ∧
    slackTerm (2 * R) R (R.sqrt + 1) ≤ 2 * (R : ℝ) ^ (7 / 8 : ℝ) := by
  have hs : 4 ≤ R.sqrt := Nat.le_sqrt.mpr hR
  have hl : (R : ℝ) ≤ ((R.sqrt : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' R).le
  have hu : ((R.sqrt : ℝ) + 1) ^ 2 ≤ 4 * R := by
    have hm : (R.sqrt : ℝ) ^ 2 ≤ R := by exact_mod_cast Nat.sqrt_le' R
    have hh : (4 : ℝ) ≤ R.sqrt := by exact_mod_cast hs
    nlinarith
  have hp : 0 ≤ slackTerm (2 * R) R (R.sqrt + 1) := by unfold slackTerm; positivity
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) hp (by decide : 8 ≠ 0)).mp
    rw [exponent_eighth, scale_eighth]
    linarith only [mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ (R : ℝ) ^ 6 by positivity),
      show (0 : ℝ) ≤ (R : ℝ) ^ 7 by positivity]
  · apply (pow_le_pow_iff_left₀ hp (by positivity) (by decide : 8 ≠ 0)).mp
    rw [mul_pow, exponent_eighth, scale_eighth]
    linarith only [mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ (R : ℝ) ^ 6 by positivity),
      show (0 : ℝ) ≤ (R : ℝ) ^ 7 by positivity]

/-- For lists of length 2R, deciding whether at most ⌊√R⌋ labels are absent
has approximate degree of order R^(7/8). No promise is imposed. -/
theorem sqrt_threshold_tight (hR : 16 ≤ R) :
    (R : ℝ) ^ (7 / 8 : ℝ) / 2 ^ 346 ≤
      (approxDegree (2 * R) R (threshold R.sqrt) (1 / 3) : ℝ) ∧
    (approxDegree (2 * R) R (threshold R.sqrt) (1 / 3) : ℝ) ≤
      2 ^ 18 * (R : ℝ) ^ (7 / 8 : ℝ) := by
  have hs : 4 ≤ R.sqrt := Nat.le_sqrt.mpr hR
  have hh : 2 * (R.sqrt + 1) ≤ R := by nlinarith [Nat.sqrt_le' R]
  obtain ⟨hl, hu⟩ := threshold_first_half le_rfl hh
  obtain ⟨hx, hy⟩ := sqrt_scale hR
  constructor
  · exact (div_le_div_of_nonneg_right hx (by positivity)).trans hl
  · linarith only [hu, hy]

end
end QuantumQueryProblems.ImageSize
