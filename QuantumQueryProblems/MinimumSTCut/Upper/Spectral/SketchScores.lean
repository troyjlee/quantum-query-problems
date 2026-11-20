import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.Whitening
import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.HalfSample

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Sketch leverage bounds, including directions outside the child range
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Matrix Finset
open scoped Matrix ENNReal BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem energyRatioScore_smul_pos (H : Matrix V V ℝ) (w : ℝ) (b : V → ℝ) {a : ℝ}
    (ha : 0 < a) :
    energyRatioScore (a • H) w b = (ENNReal.ofReal a)⁻¹ * energyRatioScore H w b := by
  unfold energyRatioScore
  rw [ENNReal.mul_iSup]
  congr 1
  funext x
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ENNReal.ofReal_mul ha.le, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr ha))) (Or.inl ENNReal.ofReal_ne_top),
    div_eq_mul_inv]
  ac_rfl

/-- The score available from a half-accurate child sketch. -/
noncomputable def sketchScore (H : Matrix V V ℝ) (w : ℝ) (b : V → ℝ) : ℝ :=
  (min 1 (ENNReal.ofReal (3 / 2) * energyRatioScore H w b)).toReal

theorem sketchScore_nonneg (H : Matrix V V ℝ) (w : ℝ) (b : V → ℝ) :
    0 ≤ sketchScore H w b := ENNReal.toReal_nonneg

theorem sketchScore_le_one (H : Matrix V V ℝ) (w : ℝ) (b : V → ℝ) :
    sketchScore H w b ≤ 1 := by
  change (min (1 : ℝ≥0∞) _).toReal ≤ _
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left (1 : ℝ≥0∞)
    (ENNReal.ofReal (3 / 2) * energyRatioScore H w b))

theorem sketchScore_zero_weight (H : Matrix V V ℝ) (b : V → ℝ) :
    sketchScore H 0 b = 0 := by simp [sketchScore]

/-- Score comparisons needed simultaneously for the leverage and count bounds. -/
theorem sketchScore_bounds (P C H : Matrix V V ℝ) (w : ℝ) (b : V → ℝ)
    (hs : EnergySandwich (1 / 2) C H)
    (hCP : ∀ x, x ⬝ᵥ C *ᵥ x ≤ x ⬝ᵥ P *ᵥ x) :
    (clippedEnergyScore P w b).toReal ≤ sketchScore H w b ∧
      sketchScore H w b ≤ 3 * (clippedEnergyScore C w b).toReal := by
  let c := energyRatioScore C w b
  let h := energyRatioScore H w b
  let p := energyRatioScore P w b
  let a := ENNReal.ofReal (3 / 2)
  have ha0 : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hch : a⁻¹ * c ≤ h := by
    have h0 := energyRatioScore_antitone H ((3 / 2 : ℝ) • C) w b (fun x => by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 := (hs x).2
      linarith only [h1])
    rwa [energyRatioScore_smul_pos C w b (by norm_num)] at h0
  have hhc : h ≤ (ENNReal.ofReal (1 / 2))⁻¹ * c := by
    have h0 := energyRatioScore_antitone ((1 / 2 : ℝ) • C) H w b (fun x => by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 := (hs x).1
      linarith only [h1])
    rwa [energyRatioScore_smul_pos C w b (by norm_num)] at h0
  have hpc : p ≤ c := energyRatioScore_antitone C P w b hCP
  constructor
  · change (min 1 p).toReal ≤ (min 1 (a * h)).toReal
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    apply min_le_min_left
    refine hpc.trans ?_
    have hh : a * (a⁻¹ * c) ≤ a * h := by gcongr
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul] using hh
  · change (min 1 (a * h)).toReal ≤ 3 * (min 1 c).toReal
    have ht : min 1 (a * h) ≤ 3 * min 1 c := by
      by_cases h1 : 1 ≤ c
      · rw [min_eq_left h1]
        exact (min_le_left _ _).trans (by norm_num)
      · rw [min_eq_right (le_of_not_ge h1)]
        have hh : a * h ≤ a * ((ENNReal.ofReal (1 / 2))⁻¹ * c) := by gcongr
        refine (min_le_right _ _).trans (hh.trans_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
        change ENNReal.ofReal (3 / 2) * ENNReal.ofReal ((1 / 2 : ℝ)⁻¹) * c = _
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        norm_num
    have hfin : (3 : ℝ≥0∞) * min 1 c ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using ENNReal.toReal_mono hfin ht

/-- A subset of nonnegative weighted records has no larger energy than the full list. -/
theorem sampleGram_energy_le_full {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : I → V) (x : V → ℝ) :
    x ⬝ᵥ sampleGram S w s t *ᵥ x ≤ x ⬝ᵥ recordGram w (fun i => incidence (s i) (t i)) *ᵥ x := by
  simp only [sampleGram, recordGram_energy]
  apply Finset.sum_le_sum
  intro i _
  split
  · rfl
  · simpa using mul_nonneg (hw i) (sq_nonneg (incidence (s i) (t i) ⬝ᵥ x))

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
