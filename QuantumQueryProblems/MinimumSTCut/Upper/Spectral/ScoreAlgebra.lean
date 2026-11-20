import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.EnergyScore

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-!
# Finite leverage bounds for singular and nonsingular sketches
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Matrix
open scoped Matrix ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite leverage upper bounds are exactly pointwise energy domination.
This includes test vectors with zero sketch energy. -/
theorem energyRatioScore_le_ofReal_iff (H : Matrix V V ℝ) (hH : H.PosSemidef)
    (w : ℝ) (b : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    energyRatioScore H w b ≤ ENNReal.ofReal c ↔
      ∀ x, w * (b ⬝ᵥ x) ^ 2 ≤ c * (x ⬝ᵥ H *ᵥ x) := by
  unfold energyRatioScore
  rw [iSup_le_iff]
  refine forall_congr' fun x => ?_
  have hden : 0 ≤ x ⬝ᵥ H *ᵥ x := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg x
  rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hc,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hden)]

/-- Increasing the reference energy decreases the singular leverage ratio. -/
theorem energyRatioScore_antitone (H K : Matrix V V ℝ) (w : ℝ) (b : V → ℝ)
    (hHK : ∀ x, x ⬝ᵥ H *ᵥ x ≤ x ⬝ᵥ K *ᵥ x) :
    energyRatioScore K w b ≤ energyRatioScore H w b := by
  unfold energyRatioScore
  apply iSup_mono
  intro x
  exact ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal (hHK x))

theorem clippedEnergyScore_antitone (H K : Matrix V V ℝ) (w : ℝ) (b : V → ℝ)
    (hHK : ∀ x, x ⬝ᵥ H *ᵥ x ≤ x ⬝ᵥ K *ᵥ x) :
    clippedEnergyScore K w b ≤ clippedEnergyScore H w b :=
  min_le_min_left _ (energyRatioScore_antitone H K w b hHK)

/-- Adding a record makes its own leverage at most one. -/
theorem energyRatioScore_add_record_le_one (H : Matrix V V ℝ) (hH : H.PosSemidef)
    {w : ℝ} (hw : 0 ≤ w) (b : V → ℝ) :
    energyRatioScore (H + weightedRankOne w b) w b ≤ 1 := by
  rw [← ENNReal.ofReal_one, energyRatioScore_le_ofReal_iff _ (hH.add
    (weightedRankOne_posSemidef hw _)) _ _ zero_le_one]
  intro x
  rw [one_mul, add_mulVec, dotProduct_add, weightedRankOne_energy]
  exact le_add_of_nonneg_left (by simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg x)

/-- A clipped out-of-sample score is at most twice the score after insertion,
even when insertion introduces a new range direction. -/
theorem clippedEnergyScore_le_two_mul_add_record
    (H : Matrix V V ℝ) (hH : H.PosSemidef) {w : ℝ} (hw : 0 ≤ w) (b : V → ℝ) :
    clippedEnergyScore H w b ≤ 2 * energyRatioScore (H + weightedRankOne w b) w b := by
  let R := energyRatioScore (H + weightedRankOne w b) w b
  have hR : R ≤ 1 := energyRatioScore_add_record_le_one H hH hw b
  have hRf : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hR
  let c := R.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hRc : ENNReal.ofReal c = R := ENNReal.ofReal_toReal hRf
  have htwoc : ENNReal.ofReal (2 * c) = 2 * R := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), hRc]
    norm_num
  change clippedEnergyScore H w b ≤ 2 * R
  rw [← htwoc]
  by_cases h : 1 ≤ 2 * c
  · exact (min_le_left _ _).trans (by simpa using ENNReal.ofReal_le_ofReal h)
  refine (min_le_right _ _).trans ?_
  rw [energyRatioScore_le_ofReal_iff H hH _ _ (by positivity)]
  have htest := (energyRatioScore_le_ofReal_iff _ (hH.add
    (weightedRankOne_posSemidef hw _)) _ _ hc).mp (le_of_eq hRc.symm)
  intro x
  have hx := htest x
  rw [add_mulVec, dotProduct_add, weightedRankOne_energy] at hx
  have hh : 0 ≤ w * (b ⬝ᵥ x) ^ 2 := by positivity
  have hsmall := mul_le_mul_of_nonneg_right (show c ≤ (1 / 2 : ℝ) by linarith) hh
  nlinarith only [hx, hsmall]

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
