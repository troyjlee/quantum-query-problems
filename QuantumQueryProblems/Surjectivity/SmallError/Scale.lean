import QuantumQueryProblems.Surjectivity.Basic

set_option linter.style.header false

/-! # The three terms in the smaller-error estimate, Section 7 -/

namespace QuantumQueryProblems.Surjectivity

open Real

noncomputable section

namespace SmallError

/-- The contribution inherited from element distinctness. -/
def alphabetTerm (R k : ℕ) : ℝ := (R : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)

/-- The contribution of u labels of slack at accuracy index k. -/
def slackTerm (N u k : ℕ) : ℝ := √(N : ℝ) * ((u : ℝ) * k) ^ (1 / 4 : ℝ)

/-- The contribution of the OR restriction. -/
def accuracyTerm (N k : ℕ) : ℝ := √((N : ℝ) * k)

end SmallError

open SmallError

/-- The scale at error 3^(-k). For other errors k is the capped integer
part of the base-three logarithm of the reciprocal error. -/
def errorScale (N R k : ℕ) : ℝ :=
  alphabetTerm R k + slackTerm N (min (N - R) R) k + accuracyTerm N k

namespace SmallError

/-- Cubing removes both powers in the alphabet term. -/
theorem alphabet_cube (R k : ℕ) :
    alphabetTerm R k ^ 3 = (R : ℝ) ^ 2 * k := by
  unfold alphabetTerm
  rw [mul_pow, ← rpow_mul_natCast (by positivity), ← rpow_mul_natCast (by positivity)]
  norm_num

/-- Taking the fourth power removes all roots in the slack term. -/
theorem slack_fourth (N u k : ℕ) :
    slackTerm N u k ^ 4 = (N : ℝ) ^ 2 * u * k := by
  have h : (√(N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_sqrt (by positivity)]
  unfold slackTerm
  rw [mul_pow, h, ← rpow_mul_natCast (by positivity)]
  norm_num
  ring

/-- Squaring removes the root in the accuracy term. -/
theorem accuracy_sq (N k : ℕ) : accuracyTerm N k ^ 2 = (N : ℝ) * k :=
  sq_sqrt (by positivity)

/-- Nonnegativity of the scale. -/
theorem scale_nonneg (N R k : ℕ) : 0 ≤ errorScale N R k := by
  unfold errorScale alphabetTerm slackTerm accuracyTerm
  positivity

/-- Above the saturation threshold the scale already includes N. -/
theorem scale_saturates (N R : ℕ) : (N : ℝ) ≤ errorScale N R N := by
  have h : accuracyTerm N N = (N : ℝ) := sqrt_mul_self (by positivity)
  rw [errorScale, h]
  exact le_add_of_nonneg_left (by unfold alphabetTerm slackTerm; positivity)

/-- The final term is enough for the middle term when slack is at most 2k. -/
theorem slack_small {u k : ℕ} (N : ℕ) (hu : u ≤ 2 * k) :
    slackTerm N u k ≤ 2 * accuracyTerm N k := by
  apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
    (by unfold accuracyTerm; positivity) (by decide : 4 ≠ 0)).mp
  rw [slack_fourth, mul_pow, show accuracyTerm N k ^ 4 = ((N : ℝ) * k) ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, accuracy_sq]]
  have h : (u : ℝ) ≤ 16 * k := by exact_mod_cast (show u ≤ 16 * k by omega)
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (N : ℝ) ^ 2 * k by positivity)]

end SmallError
end
end QuantumQueryProblems.Surjectivity
