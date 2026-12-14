import QuantumQueryProblems.Surjectivity.Lower.Correction
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false

/-! # Quantitative bounds for the corrected measures -/

namespace QuantumQueryProblems.Surjectivity.Lower.Correction

open Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {P D : NL} {t : ℝ}

private theorem spread_mass {x : ℕ} (hx : 3 ≤ x) :
    spread x 1 = fixed x 1 := by
  have h : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ : (x : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (x : ℝ) - 2 ≠ 0 := by linarith
  simp only [spread_apply, fixed_apply, Pi.one_apply, mul_one]
  field_simp
  ring

private theorem fixed_mass (ht : 0 ≤ t) {x : ℕ} (hx : 3 ≤ x) :
    fixed x 1 ≤ 2 * growth (2 * t) x := by
  have h : (3 : ℝ) ≤ x := by exact_mod_cast hx
  simp only [fixed_apply, Pi.one_apply, mul_one]
  apply le_trans (b := (2 : ℝ))
  · rw [div_le_iff₀ (by linarith : 0 < (x : ℝ) - 2)]
    linarith
  · exact le_mul_of_one_le_right (by norm_num) (growth_ge (by positivity) _)

/-- The common normalization is at most 14. The atom at zero therefore
survives with constant probability. -/
theorem mass_bounds (ht : 0 ≤ t) (hP : Above 3 P) (hD : Above 3 D)
    (h₁ : P (growth (2 * t)) ≤ 3) (h₂ : D (growth (2 * t)) ≤ 3) :
    1 ≤ right P D 1 ∧ right P D 1 ≤ 14 := by
  constructor
  · have h := right_pos hP hD present (by intro i; unfold present; split <;> norm_num)
    rw [right_present hP hD] at h
    linarith
  · have hp := hP.mono (f := fun x => fixed x 1)
      (g := fun x => 2 * growth (2 * t) x) (fun _ hx => fixed_mass ht hx)
    have hd := hD.mono (f := fun x => spread x 1)
      (g := fun x => 2 * growth (2 * t) x)
      (fun _ hx => (spread_mass hx).le.trans (fixed_mass ht hx))
    rw [escale] at hp hd
    simp only [right_apply, Pi.one_apply]
    linarith

private theorem spread_tilted (ht : 0 ≤ t) {x : ℕ} (hx : 3 ≤ x) :
    spread x (tilted t) ≤ 10 * growth (2 * t) x := by
  have h : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ : 0 < (x : ℝ) - 1 := by linarith
  have h₂ : 0 < (x : ℝ) - 2 := by linarith
  have hu : 2 / (((x : ℝ) - 1) * (x - 2)) * (x : ℝ) ^ 2 ≤ 9 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((x : ℝ) - 3)]
  have hv : 2 / ((x : ℝ) - 1) ≤ 1 := by rw [div_le_iff₀ h₁]; linarith
  have he : exp (2 * t) ≤ exp (2 * t * x) := by
    rw [exp_le_exp]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  simp only [spread_apply, tilted, growth, Nat.cast_one, one_pow, one_mul, mul_one]
  linarith [mul_le_mul_of_nonneg_right hu (exp_pos (2 * t * x)).le,
    mul_le_mul_of_nonneg_right hv (exp_pos (2 * t)).le]

private theorem fixed_tilted (ht : 0 ≤ t) {x : ℕ} (hx : 3 ≤ x) :
    fixed x (tilted t) ≤ 8 * growth (2 * t) x := by
  have h : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hu : 2 / ((x : ℝ) - 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < (x : ℝ) - 2)]
    linarith
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show (2 : ℝ) ≤ x by linarith) (show 0 ≤ 2 * t by positivity))
  simp only [fixed_apply, tilted, growth, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right hu (exp_pos (2 * t * 2)).le]

private theorem kernel_bounds (ht : 0 ≤ t) (hP : Above 3 P) (he : P (growth (2 * t)) ≤ 3) :
    P (fun x => spread x (tilted t)) ≤ 30 ∧ P (fun x => fixed x (tilted t)) ≤ 24 := by
  have hs := hP.mono (f := fun x => spread x (tilted t))
    (g := fun x => 10 * growth (2 * t) x) fun _ hx => spread_tilted ht hx
  have hf := hP.mono (f := fun x => fixed x (tilted t))
    (g := fun x => 8 * growth (2 * t) x) fun _ hx => fixed_tilted ht hx
  rw [escale] at hs hf
  constructor <;> linarith

/-- The unnormalized measures already satisfy the required uniform tilted
second-moment bound. -/
theorem tilt_bounds (ht : 0 ≤ t) (ht' : 4 * t ≤ 1) (hP : Above 3 P) (hD : Above 3 D)
    (h₁ : P (growth (2 * t)) ≤ 3) (h₂ : D (growth (2 * t)) ≤ 3) :
    left P D (tilted t) ≤ 128 ∧ right P D (tilted t) ≤ 128 := by
  obtain ⟨hp, hp'⟩ := kernel_bounds ht hP h₁
  obtain ⟨hd, hd'⟩ := kernel_bounds ht hD h₂
  have hv : tilted t 1 ≤ 3 := by
    simp only [tilted, Nat.cast_one, one_pow, one_mul, mul_one]
    exact (exp_le_exp.mpr (by linarith : 2 * t ≤ 1)).trans exp_one_lt_three.le
  have hw : tilted t 2 ≤ 12 := by
    have hh := (exp_le_exp.mpr (by linarith : 2 * t * 2 ≤ 1)).trans exp_one_lt_three.le
    norm_num [tilted]
    linarith
  have hz : tilted t 0 = 0 := by simp [tilted]
  rw [left_apply, right_apply, hz]
  constructor <;> linarith

end
end QuantumQueryProblems.Surjectivity.Lower.Correction
