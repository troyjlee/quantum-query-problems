import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.SamplerBudget

set_option linter.style.header false

/-! Public tuning for a requested root error, using half-accuracy below it. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

/-- Maximum number of nontrivial floor-half stages from the public length. -/
def samplerDepth (N : ℕ) : ℕ := Nat.log 2 N + 1

/-- Divide the overall failure allowance between the three risks at each stage:
verification, concentration, and overflow. -/
noncomputable def samplerAllowance (N : ℕ) (η : ℝ) : ℝ :=
  η / (3 * (samplerDepth N : ℝ))

theorem samplerAllowance_pos (N : ℕ) {η : ℝ} (hη : 0 < η) :
    0 < samplerAllowance N η := by
  unfold samplerAllowance samplerDepth
  positivity

/-- A common positive moment and repetition parameter. The extra one covers
the cases when all size and accuracy inputs are tiny. -/
noncomputable def samplerMoment (d N : ℕ) (η : ℝ) : ℕ :=
  Nat.clog 2 (max d ⌈(samplerAllowance N η)⁻¹⌉₊) + 1

theorem samplerMoment_pos (d N : ℕ) (η : ℝ) :
    0 < samplerMoment d N η :=
  Nat.succ_pos _

private theorem max_le_two_pow_moment (d N : ℕ) (η : ℝ) :
    max d ⌈(samplerAllowance N η)⁻¹⌉₊ ≤ 2 ^ samplerMoment d N η := by
  unfold samplerMoment
  calc
    _ ≤ 2 ^ Nat.clog 2 (max d ⌈(samplerAllowance N η)⁻¹⌉₊) :=
      Nat.le_pow_clog (by decide) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)

theorem dimension_le_two_pow_samplerMoment (d N : ℕ) (η : ℝ) :
    d ≤ 2 ^ samplerMoment d N η :=
  (le_max_left _ _).trans (max_le_two_pow_moment d N η)

theorem samplerMoment_failure_le (d N : ℕ) {η : ℝ} (hη : 0 < η) :
    (1 / 2 : ℝ) ^ samplerMoment d N η ≤ samplerAllowance N η := by
  let δ := samplerAllowance N η
  let p := samplerMoment d N η
  have hp : (⌈δ⁻¹⌉₊ : ℝ) ≤ (2 : ℝ) ^ p := by
    exact_mod_cast (le_max_right d ⌈δ⁻¹⌉₊).trans (max_le_two_pow_moment d N η)
  have hd : 0 < δ := samplerAllowance_pos N hη
  have h : δ⁻¹ ≤ (2 : ℝ) ^ p := (Nat.le_ceil _).trans hp
  change (1 / 2 : ℝ) ^ p ≤ δ
  rw [one_div, inv_pow]
  exact inv_le_of_inv_le₀ hd h

theorem samplerMoment_squared_failure_le (d N : ℕ) {η : ℝ} (hη : 0 < η) :
    (1 / 2 : ℝ) ^ (2 * samplerMoment d N η) ≤ samplerAllowance N η := by
  apply le_trans _ (samplerMoment_failure_le d N hη)
  rw [two_mul, pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

noncomputable def samplerAccuracy (N : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  if n = N then ε else 1 / 2

theorem samplerAccuracy_pos (N n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < samplerAccuracy N ε n := by
  unfold samplerAccuracy
  split <;> positivity

theorem samplerAccuracy_le_half (N n : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    samplerAccuracy N ε n ≤ 1 / 2 := by
  unfold samplerAccuracy
  split
  · exact hε
  · rfl

noncomputable def tunedSamplerPlan (d N : ℕ) (ε η : ℝ) : SamplerPlan where
  bottom := max 1 d
  multiplier n := 64 * (samplerMoment d N η : ℝ) / (samplerAccuracy N ε n) ^ 2
  overflow _ := samplerAllowance N η
  repeats _ := samplerMoment d N η
  repeats_pos _ := samplerMoment_pos d N η

theorem tunedSamplerPlan_multiplier_pos (d N n : ℕ) {ε η : ℝ} (hε : 0 < ε) :
    0 < (tunedSamplerPlan d N ε η).multiplier n := by
  have ha := samplerAccuracy_pos N n hε
  have hp : (0 : ℝ) < samplerMoment d N η := by
    exact_mod_cast samplerMoment_pos d N η
  change 0 < 64 * (samplerMoment d N η : ℝ) / (samplerAccuracy N ε n) ^ 2
  positivity

theorem tunedSamplerPlan_concentration (d N n : ℕ) (ε η : ℝ) :
    16 * (samplerMoment d N η : ℝ) * ((tunedSamplerPlan d N ε η).multiplier n)⁻¹
      ≤ (samplerAccuracy N ε n / 2) ^ 2 := by
  have hp : (0 : ℝ) < samplerMoment d N η := by
    exact_mod_cast samplerMoment_pos d N η
  apply le_of_eq
  simp only [tunedSamplerPlan, inv_div]
  field_simp [hp.ne']
  ring

theorem tunedSamplerPlan_multiplier_le (d N n : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) :
    (tunedSamplerPlan d N ε η).multiplier n ≤ 64 * (samplerMoment d N η : ℝ) / ε ^ 2 := by
  change 64 * (samplerMoment d N η : ℝ) / (samplerAccuracy N ε n) ^ 2 ≤ _
  unfold samplerAccuracy
  split
  · rfl
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hε.le hhalf 2)

theorem tunedSamplerPlan_budget_le (d N : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) (hη : 0 < η) :
    (tunedSamplerPlan d N ε η).budget d N ≤ samplerDepth N * max (max 1 d)
      (294913 * samplerMoment d N η *
        ((N * (⌈(9 * (64 * (samplerMoment d N η : ℝ) / ε ^ 2) * (d : ℝ) + 1) /
          samplerAllowance N η⌉₊ + 1)).sqrt + 1)) := by
  exact (tunedSamplerPlan d N ε η).budget_le_sqrt d N (samplerMoment d N η)
    (64 * (samplerMoment d N η : ℝ) / ε ^ 2) (samplerAllowance N η)
    (samplerMoment_pos _ _ _) (by positivity) (samplerAllowance_pos _ hη)
    (fun n _ => tunedSamplerPlan_multiplier_le d N n hε hhalf)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
