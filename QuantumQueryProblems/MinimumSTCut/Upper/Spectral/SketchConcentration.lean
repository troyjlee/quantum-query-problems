import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.Overflow
import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.GraphConcentration

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Matrix Finset
open scoped Matrix ENNReal BigOperators Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ownRecordScore_le_one {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s t : Fin n → V) (i : Fin n) :
    energyRatioScore (recordGram w (fun j => incidence (s j) (t j))) (w i)
        (incidence (s i) (t i)) ≤ 1 := by
  rw [← ENNReal.ofReal_one, energyRatioScore_le_ofReal_iff _
    (recordGram_posSemidef _ hw _) _ _ zero_le_one]
  intro x
  rw [one_mul, recordGram_energy]
  exact Finset.single_le_sum (f := fun j => w j * (incidence (s j) (t j) ⬝ᵥ x) ^ 2)
    (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (mem_univ i)

private theorem ownRecordScore_toReal_pos {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s t : Fin n → V) (i : Fin n) (hp : 0 < w i) (hne : s i ≠ t i) :
    0 < (energyRatioScore (recordGram w (fun j => incidence (s j) (t j))) (w i)
        (incidence (s i) (t i))).toReal := by
  let G := recordGram w (fun j => incidence (s j) (t j))
  let b := incidence (s i) (t i)
  let R := energyRatioScore G (w i) b
  have hf : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ownRecordScore_le_one w hw s t i)
  change 0 < R.toReal
  rw [ENNReal.toReal_pos_iff]
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr hf⟩
  intro h
  have hbound : R ≤ ENNReal.ofReal 0 := by simp [h]
  have hx := (energyRatioScore_le_ofReal_iff G (recordGram_posSemidef _ hw _)
    (w i) b (le_rfl : (0 : ℝ) ≤ 0)).mp hbound (Pi.single (s i) 1)
  have hh : b ⬝ᵥ Pi.single (s i) 1 = 1 := by simp [b, incidence, Pi.single_eq_of_ne hne]
  rw [hh, one_pow, mul_one, zero_mul] at hx
  exact hp.not_ge hx

/-- Conditional spectral failure bound for the actual rounded sketch scores.
The conditioning is on a fixed accurate child sketch, before fresh draws. -/
theorem sketchBernoulli_sandwich_tail {n L : ℕ} [NeZero L]
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : Fin n → V)
    (hends : ∀ i, 0 < w i → s i ≠ t i)
    (S : Finset (Fin n)) (H : Matrix V V ℝ)
    (hH : EnergySandwich (1 / 2) (sampleGram S w s t) H)
    {α : ℝ} (hα : 0 < α) {p : ℕ} (hp : 0 < p) (hdim : Fintype.card V ≤ 2 ^ p)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hover : 16 * (p : ℝ) * α⁻¹ ≤ (a / 2) ^ 2) :
    (𝔼 coin : Fin n → Fin L,
      if EnergySandwich a (recordGram w (fun i => incidence (s i) (t i)))
          (recordGram (fun i =>
            bernoulliCoefficient (w i) (sketchNumerators L α w s t H i) (coin i))
            (fun i => incidence (s i) (t i))) then (0 : ℝ) else 1) ≤
      (1 / 2 : ℝ) ^ (2 * p) := by
  let G := recordGram w (fun i => incidence (s i) (t i))
  let u (i : Fin n) := sketchScore H (w i) (incidence (s i) (t i))
  let k := sketchNumerators L α w s t H
  let ell (i : Fin n) := (energyRatioScore G (w i) (incidence (s i) (t i))).toReal
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne _)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hEll (i : Fin n) : ell i ≤ u i := by
    have h := (sketchScore_bounds G (sampleGram S w s t) H (w i) (incidence (s i) (t i)) hH
      (sampleGram_energy_le_full S w hw s t)).1
    have hg : energyRatioScore G (w i) (incidence (s i) (t i)) ≤ 1 :=
      ownRecordScore_le_one w hw s t i
    rw [clippedEnergyScore, min_eq_right hg] at h
    exact h
  have hq (i : Fin n) : min 1 (α * ell i) ≤ (k i : ℝ) / L :=
    (min_le_min_left _ (mul_le_mul_of_nonneg_left (hEll i) hα.le)).trans
      (le_roundedProbability hL α (u i))
  refine bernoulliIncidenceGram_sandwich_tail s t w hw k (fun i => roundedNumerator_le L α (u i))
    ?_ (inv_nonneg.mpr hα.le) ?_ hp hdim ha ha1 hover
  · intro i hi
    have hn := hq i
    rw [hi, Nat.cast_zero, zero_div] at hn
    by_contra hne
    have hwpos : 0 < w i := (hw i).lt_of_ne (Ne.symm hne)
    have hp' : 0 < ell i := ownRecordScore_toReal_pos w hw s t i hwpos (hends i hwpos)
    exact (lt_min zero_lt_one (mul_pos hα hp')).not_ge hn
  · intro i hi
    have hminor : (k i : ℝ) / L < 1 :=
      (div_lt_one hL').mpr (by exact_mod_cast hi)
    have hq' : α * ell i ≤ (k i : ℝ) / L := by
      by_cases ht : α * ell i ≤ 1
      · simpa only [min_eq_right ht] using hq i
      · have h := hq i
        rw [min_eq_left (le_of_not_ge ht)] at h
        exact False.elim (hminor.not_ge h)
    by_cases hz : k i = 0
    · rw [hz, Nat.cast_zero, zero_div, div_zero]
      exact inv_nonneg.mpr hα.le
    have hkpos : (0 : ℝ) < k i := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply (div_le_iff₀ (div_pos hkpos hL')).mpr
    apply (le_inv_mul_iff₀ hα).mpr
    exact hq'

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
