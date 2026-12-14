import QuantumQueryProblems.Surjectivity.Lower.CorrectionBounds

set_option linter.style.header false

/-! # Construction of the two count laws by transport and normalization -/

namespace QuantumQueryProblems.Surjectivity.Lower

open Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
open Correction

noncomputable section

private def normalize (w : ℝ) (E : NL) : NL := w⁻¹ • E

private theorem normalize_apply (w : ℝ) (E : NL) (f : ℕ → ℝ) :
    normalize w E f = w⁻¹ * E f := rfl

/-- The interpolation grid and the correction at 1 and 2 give laws
matching through degree b. One is supported on positive counts. The
other puts mass at least 1/16 at zero. Both have a uniform bound on
their exponentially tilted second moment. -/
theorem exists_count_laws {b : ℕ} {t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hbt : 132 * t * b ≤ 1) : ∃ μ ν : NL, CountLaws b t 128 (1 / 16) μ ν := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ht' : 4 * t ≤ 1 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hb')]
  obtain ⟨P, D, hP, hD, ep, ed, hm⟩ := transport 3 11 b (by decide) (by decide) hb
    (by positivity : 0 < 2 * t) (by push_cast; linarith)
    (show Above 0 (atom 0) from fun _ hf => hf _ le_rfl)
  have hg : exp (11 * (1 / ((11 : ℕ) : ℝ))) * atom 0 (growth (2 * t)) ≤ 3 := by
    norm_num [growth]
    exact exp_one_lt_three.le
  have hp := ep.trans hg
  have hd := ed.trans hg
  have hmatch := matched hP hD hm
  let w := right P D 1
  obtain ⟨hw₁, hw₂⟩ := mass_bounds ht.le hP hD hp hd
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one hw₁
  have heq : left P D 1 = w := by
    change left P D (fun _ => 1) = right P D (fun _ => 1)
    simpa only [pow_zero] using hmatch 0 (Nat.zero_le _)
  obtain ⟨h₁, h₂⟩ := tilt_bounds ht.le ht' hP hD hp hd
  refine ⟨normalize w (left P D), normalize w (right P D), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun f hf => mul_nonneg (inv_nonneg.mpr hw.le) ((left_above hP hD).pos f hf)
  · exact fun f hf => mul_nonneg (inv_nonneg.mpr hw.le) (right_pos hP hD f hf)
  · rw [normalize_apply, heq, inv_mul_cancel₀ hw.ne']
  · exact inv_mul_cancel₀ hw.ne'
  · intro k hk
    rw [normalize_apply, normalize_apply, hmatch k (by omega)]
  · have hpres : left P D present = left P D 1 := by
      apply (left_above hP hD).eq
      intro x hx
      simp [present, show 0 < x from hx]
    rw [normalize_apply, hpres, heq, inv_mul_cancel₀ hw.ne']
  · rw [normalize_apply, right_present hP hD]
    change 1 / 16 ≤ 1 - w⁻¹ * (w - 1)
    change w ≤ 14 at hw₂
    field_simp
    linarith
  · rw [normalize_apply, inv_mul_le_iff₀ hw]
    change 1 ≤ w at hw₁
    linarith
  · rw [normalize_apply, inv_mul_le_iff₀ hw]
    change 1 ≤ w at hw₁
    linarith

end
end QuantumQueryProblems.Surjectivity.Lower
