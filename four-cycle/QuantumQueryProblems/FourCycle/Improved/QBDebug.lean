import QuantumQueryProblems.FourCycle.Improved.Pair

/-!
# Scalar absorption utilities

This module began as a throwaway diagnostic file used to bisect elaboration
timeouts during the development of `QueryBound.lean`; since file deletion is
not available in this environment, it is repurposed as the public home of the
small scalar lemmas shared by the resolvent-scale absorption arguments: the
bridge between the `c / R²` and `c * R⁻²` spellings of the resolvent scale,
and the absorption estimate `c R⁻² ≤ 1/2` for `2 c ≤ R²`, which covers the
constants `4` (from `8 ≤ R²`) and `48` (from `96 ≤ R²`) used by the
first- and second-difference family bounds.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace QuantumQueryProblems.FourCycle.Improved

/-- Bridge between the two spellings of the resolvent scale: `c / R² = c R⁻²`. -/
lemma div_eq_inv_pow_two {R : ℝ} (hR : R ≠ 0) (c : ℝ) :
    c / R ^ 2 = c * (R⁻¹ : ℝ) ^ 2 := by
  field_simp

/-- **Absorption of an inverse square**: if `2 c ≤ R²` then `c R⁻² ≤ 1/2`.
In particular `4 R⁻² ≤ 1/2` when `8 ≤ R²` and `48 R⁻² ≤ 1/2` when `96 ≤ R²`. -/
lemma inv_pow_two_le_half {R : ℝ} (hR : 0 < R) {c : ℝ} (h : 2 * c ≤ R ^ 2) :
    c * (R⁻¹ : ℝ) ^ 2 ≤ 1 / 2 := by
  have ht : 0 ≤ (R⁻¹ : ℝ) ^ 2 := sq_nonneg _
  have hc : c ≤ R ^ 2 / 2 := by linarith
  have h1 : c * (R⁻¹ : ℝ) ^ 2 ≤ (R ^ 2 / 2) * (R⁻¹ : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hc ht
  have h2 : (R ^ 2 / 2) * (R⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    field_simp
  linarith

end QuantumQueryProblems.FourCycle.Improved
