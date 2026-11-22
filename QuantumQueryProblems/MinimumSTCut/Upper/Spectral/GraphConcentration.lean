import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.Whitening
import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.DyadicSampling

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Weighted graph sampling concentration in original coordinates

The exact graph may be disconnected. Deterministically kept records are
removed from the centered sum, and zero-weight records may have zero retention.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem recordGram_add_weight {I : Type*} [Fintype I] (w z : I → ℝ) (b : I → V → ℝ) :
    recordGram (fun i => w i + z i) b = recordGram w b + recordGram z b := by
  simp only [recordGram, weightedRankOne, add_smul, Finset.sum_add_distrib]

private theorem norm_one_le_one : ‖(1 : Matrix V V ℝ)‖ ≤ 1 := by
  apply QuantumQueryComplexity.l2_opNorm_le_of_forall_dotProduct _ zero_le_one
  intro x y
  have hx := QuantumQueryComplexity.dotProduct_self_nonneg x
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ x y
  simp only [one_mulVec, one_mul]
  rw [← Real.sqrt_mul hx]
  apply Real.abs_le_sqrt
  simpa only [dotProduct, pow_two] using h

/-- A positive sub-sum of a normalized positive Gram sum has norm at most one. -/
theorem norm_recordGram_le_one_of_complement {I : Type*} [Fintype I]
    (w z : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) (b : I → V → ℝ)
    (hsum : recordGram (fun i => w i + z i) b = 1) :
    ‖recordGram w b‖ ≤ 1 := by
  rw [recordGram_add_weight] at hsum
  have hdom : (1 - recordGram w b).PosSemidef := by
    rw [← hsum, add_sub_cancel_left]
    exact recordGram_posSemidef z hz b
  exact (norm_le_of_psd_domination (recordGram_posSemidef w hw b) hdom).trans norm_one_le_one

open scoped Classical in
/-- Independent Bernoulli reweighting preserves the full quadratic-form sandwich
except with probability at most `2^(-2p)`, when each non-deterministic row's
original leverage divided by its sampling probability is at most `u`. -/
theorem bernoulliIncidenceGram_sandwich_tail {n L : ℕ} [NeZero L]
    (s t : Fin n → V) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (k : Fin n → ℕ) (hk : ∀ i, k i ≤ L) (hz : ∀ i, k i = 0 → w i = 0)
    {u : ℝ} (hu : 0 ≤ u)
    (hcap : ∀ i, k i < L →
      (energyRatioScore (recordGram w (fun j => incidence (s j) (t j))) (w i)
        (incidence (s i) (t i))).toReal / ((k i : ℝ) / (L : ℝ)) ≤ u)
    {p : ℕ} (hp : 0 < p) (hdim : Fintype.card V ≤ 2 ^ p)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hover : 16 * (p : ℝ) * u ≤ (a / 2) ^ 2) :
    (𝔼 coin : Fin n → Fin L,
      if EnergySandwich a (recordGram w (fun i => incidence (s i) (t i)))
          (recordGram (fun i => bernoulliCoefficient (w i) (k i) (coin i))
            (fun i => incidence (s i) (t i))) then (0 : ℝ) else 1) ≤
      (1 / 2 : ℝ) ^ (2 * p) := by
  let r := componentRoot w s t
  let b (i : Fin n) := groundedIncidence r (s i) (t i)
  let G := groundedGram w s t
  have hG : G.PosDef := groundedGram_posDef w hw s t
  obtain ⟨Q⟩ := whitening_exists G hG
  let c (i : Fin n) := Q.transform *ᵥ b i
  let rwgt (i : Fin n) := if k i = L then 0 else w i
  let dwgt (i : Fin n) := if k i = L then w i else 0
  have hwgt (i : Fin n) : rwgt i + dwgt i = w i := by
    by_cases h : k i = L <;> simp [rwgt, dwgt, h]
  have hrw (i : Fin n) : 0 ≤ rwgt i := by
    by_cases h : k i = L <;> simp [rwgt, h, hw i]
  have hdw (i : Fin n) : 0 ≤ dwgt i := by
    by_cases h : k i = L <;> simp [dwgt, h, hw i]
  have hone : recordGram w c = 1 := Q.gram_eq_one w b
  have hnorm : ‖recordGram rwgt c‖ ≤ 1 :=
    norm_recordGram_le_one_of_complement rwgt dwgt hrw hdw c (by simp only [hwgt, hone])
  have hscore (i : Fin n) :
      (energyRatioScore (recordGram w (fun j => incidence (s j) (t j))) (w i)
        (incidence (s i) (t i))).toReal = w i * (c i ⬝ᵥ c i) := by
    rcases (hw i).eq_or_lt with hzero | hpos
    · simp [← hzero]
    · rw [energyRatioScore_eq_grounded w hw s t (w i) (recordsConnected_endpoint s t i hpos)]
      change (energyRatioScore G (w i) (b i)).toReal = _
      rw [Q.score_eq hG (hw i), ENNReal.toReal_ofReal (mul_nonneg (hw i)
        (QuantumQueryComplexity.dotProduct_self_nonneg (c i)))]
  have hc (i : Fin n) : (rwgt i / ((k i : ℝ) / (L : ℝ))) * (c i ⬝ᵥ c i) ≤ u := by
    by_cases hi : k i = L
    · simpa [rwgt, hi] using hu
    · have h := hcap i (lt_of_le_of_ne (hk i) hi)
      rw [hscore i] at h
      simpa only [rwgt, hi, ite_false, div_eq_mul_inv, mul_right_comm (w i)] using h
  have hdim' : Fintype.card (Grounded r) ≤ 2 ^ p :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hdim
  refine le_trans ?_ (bernoulliRankOneSum_tail c rwgt k hk
    (fun i hi => by simp [rwgt, hz i hi]) hrw hu hc hnorm hp hdim' ha ha1 hover)
  apply Finset.expect_le_expect
  intro coin _
  let ww (i : Fin n) := bernoulliCoefficient (w i) (k i) (coin i)
  let wr (i : Fin n) := bernoulliCoefficient (rwgt i) (k i) (coin i)
  have hww (i : Fin n) : ww i = wr i + dwgt i := by
    by_cases h : k i = L
    · have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
      simp [ww, wr, bernoulliCoefficient, rwgt, dwgt, h, (coin i).isLt, hL]
    · simp [ww, wr, rwgt, dwgt, h]
  have hs : ∀ i, ww i ≠ 0 → 0 < w i := by
    intro i hi
    refine lt_of_le_of_ne (hw i) ?_
    intro h
    apply hi
    simp [ww, bernoulliCoefficient, ← h]
  have hsplit :
      Q.transform * recordGram ww b * Q.transform - 1 =
        recordGram wr c - recordGram rwgt c := by
    have hh := recordGram_congr Q.transform ww b
    rw [Q.symmetric] at hh
    rw [hh]
    change recordGram ww c - 1 = _
    have hww' : recordGram ww c = recordGram wr c + recordGram dwgt c := by
      rw [← recordGram_add_weight]
      rw [show ww = (fun i => wr i + dwgt i) from funext hww]
    have hone' : recordGram rwgt c + recordGram dwgt c = 1 := by
      rw [← recordGram_add_weight]
      simp only [hwgt, hone]
    rw [hww', ← hone']
    abel
  change _ ≤ (if a ≤ ‖bernoulliRankOneSum c rwgt k coin - recordGram rwgt c‖
    then (1 : ℝ) else 0)
  by_cases hm : a ≤ ‖bernoulliRankOneSum c rwgt k coin - recordGram rwgt c‖
  · simp only [hm, ite_true]
    split <;> norm_num
  · have ha' : ‖Q.transform * recordGram ww b * Q.transform - 1‖ ≤ a := by
      rw [hsplit]
      exact (lt_of_not_ge hm).le
    have hgood := energySandwich_of_grounded w ww hw s t hs a (Q.energySandwich_of_norm ha')
    simp [hm, hgood, ww]

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
