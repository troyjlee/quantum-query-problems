import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.Grounding
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Uniform fixed-cardinality half samples

The expectation is a finite sum divided by the number of subsets. It
is taken unconditionally, before any choice or success of a child sketch.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped Matrix BigOperators ENNReal

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Double counting: inserting a marked absent record and erasing a
marked present record are inverse operations. -/
theorem sum_insert_marked_pairs {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    (P : Finset I) (s : ℕ) (f : Finset I → I → R) :
    (∑ S ∈ P.powersetCard s, ∑ i ∈ P \ S, f (insert i S) i) =
      ∑ T ∈ P.powersetCard (s + 1), ∑ i ∈ T, f T i := by
  rw [sum_sigma', sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨insert a.2 a.1, a.2⟩)
    (fun a _ => ⟨a.1.erase a.2, a.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h
    obtain ⟨⟨hS, hcard⟩, ⟨hi, hni⟩⟩ := h
    simp only [mem_sigma, mem_powersetCard, mem_insert, true_or, and_true]
    exact ⟨insert_subset hi hS, by rw [card_insert_of_notMem hni, hcard]⟩
  · rintro ⟨T, i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    obtain ⟨⟨hT, hcard⟩, hi⟩ := h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff]
    exact ⟨⟨(erase_subset _ _).trans hT, by rw [card_erase_of_mem hi, hcard]; omega⟩,
      ⟨hT hi, notMem_erase _ _⟩⟩
  · rintro ⟨S, i⟩ h
    have hi := (mem_sdiff.mp (mem_sigma.mp h).2).2
    simp only [erase_insert hi]
  · rintro ⟨T, i⟩ h
    have hi := (mem_sigma.mp h).2
    simp only [insert_erase hi]

/-- The Laplacian of a masked list, retaining the original index type. -/
def sampleGram (S : Finset I) (w : I → ℝ) (s t : I → V) : Matrix V V ℝ :=
  recordGram (fun i => if i ∈ S then w i else 0) (fun i => incidence (s i) (t i))

/-- Real clipped leverage score of any original record with respect to a sample. -/
noncomputable def sampleLeverage (S : Finset I) (w : I → ℝ) (s t : I → V) (i : I) : ℝ :=
  (clippedEnergyScore (sampleGram S w s t) (w i) (incidence (s i) (t i))).toReal

theorem sampleGram_posSemidef (S : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : I → V) :
    (sampleGram S w s t).PosSemidef :=
  recordGram_posSemidef _ (fun i => by split <;> first | exact hw i | exact le_rfl) _

theorem sampleGram_insert_of_notMem {S : Finset I} {i : I} (hi : i ∉ S)
    (w : I → ℝ) (s t : I → V) :
    sampleGram (insert i S) w s t
      = sampleGram S w s t + weightedRankOne (w i) (incidence (s i) (t i)) := by
  classical
  unfold sampleGram recordGram
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
  simp only [mem_insert, true_or, ite_true, hi, ite_false, weightedRankOne_zero_weight, add_zero]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [(mem_erase.mp hj).1]

private theorem energyRatioScore_sampleGram_le_one {S : Finset I} {i : I} (hi : i ∈ S)
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (s t : I → V) :
    energyRatioScore (sampleGram S w s t) (w i) (incidence (s i) (t i)) ≤ 1 := by
  rw [← ENNReal.ofReal_one, energyRatioScore_le_ofReal_iff _ (sampleGram_posSemidef S w hw s t)
    _ _ zero_le_one]
  intro x
  rw [one_mul, sampleGram, recordGram_energy]
  have h := Finset.single_le_sum
    (f := fun j => (if j ∈ S then w j else 0) * (incidence (s j) (t j) ⬝ᵥ x) ^ 2)
    (fun j _ => mul_nonneg (by split <;> first | exact hw j | exact le_rfl) (sq_nonneg _))
    (mem_univ i)
  simpa [hi] using h

/-- Included records contribute at most the ambient dimension in total. -/
theorem sum_sampleLeverage_le_card (S : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : I → V) :
    (∑ i ∈ S, sampleLeverage S w s t i) ≤ (Fintype.card V : ℝ) := by
  let wS (i : I) : ℝ := if i ∈ S then w i else 0
  let H := sampleGram S w s t
  let R (i : I) := energyRatioScore H (wS i) (incidence (s i) (t i))
  have hR (i : I) : R i ≤ 1 := by
    by_cases hi : i ∈ S
    · simpa [R, wS, H, hi] using energyRatioScore_sampleGram_le_one hi w hw s t
    · simp [R, wS, hi]
  have hdim : Fintype.card (Grounded (componentRoot wS s t)) ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hsum : (∑ i, R i) = Fintype.card (Grounded (componentRoot wS s t)) :=
    sum_energyRatioScore_incidence (w := wS)
      (fun i => by unfold wS; split <;> first | exact hw i | exact le_rfl) s t
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hR a)),
    ENNReal.toReal_natCast] at hreal
  calc
    _ = ∑ i ∈ S, (R i).toReal := by
      apply sum_congr rfl
      intro i hi
      simp [sampleLeverage, clippedEnergyScore, R, wS, H, hi, min_eq_right
        (energyRatioScore_sampleGram_le_one hi w hw s t)]
    _ = ∑ i, (R i).toReal := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      simp [R, wS, hi]
    _ ≤ _ := hreal.le.trans (by exact_mod_cast hdim)

/-- The real clipped form of the add-one estimate for a masked sample. -/
theorem sampleLeverage_le_two_mul_insert {S : Finset I} {i : I} (hi : i ∉ S)
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (s t : I → V) :
    sampleLeverage S w s t i ≤ 2 * sampleLeverage (insert i S) w s t i := by
  let R := energyRatioScore (sampleGram (insert i S) w s t) (w i) (incidence (s i) (t i))
  have hR : R ≤ 1 := energyRatioScore_sampleGram_le_one (mem_insert_self _ _) w hw s t
  have h := clippedEnergyScore_le_two_mul_add_record (sampleGram S w s t)
    (sampleGram_posSemidef S w hw s t) (hw i) (incidence (s i) (t i))
  rw [← sampleGram_insert_of_notMem hi w s t] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top hR)) h
  change sampleLeverage S w s t i ≤ 2 * (min 1 R).toReal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, min_eq_right hR, sampleLeverage] using h'

/-- A uniformly random floor-half child has expected total parent leverage
at most three times the ambient dimension. No conditioning on child success. -/
theorem halfSample_expectedLeverage_le (P : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s t : I → V) :
    (∑ S ∈ P.powersetCard (P.card / 2), ∑ i ∈ P, sampleLeverage S w s t i) /
      ((P.powersetCard (P.card / 2)).card : ℝ) ≤ 3 * (Fintype.card V : ℝ) := by
  let k := P.card / 2
  let A := P.powersetCard k
  let B := P.powersetCard (k + 1)
  let d := (Fintype.card V : ℝ)
  let g (S : Finset I) (i : I) := sampleLeverage S w s t i
  have hA : 0 < (A.card : ℝ) := by
    have : 0 < A.card := by
      change 0 < (P.powersetCard k).card
      rw [card_powersetCard]
      exact Nat.choose_pos (by dsimp [k]; omega)
    exact_mod_cast this
  have hBA : B.card ≤ A.card := by
    change (P.powersetCard (k + 1)).card ≤ (P.powersetCard k).card
    rw [card_powersetCard, card_powersetCard]
    have h := Nat.choose_succ_right_eq P.card k
    have hk : P.card - k ≤ k + 1 := by dsimp [k]; omega
    exact Nat.le_of_mul_le_mul_right (h.le.trans (Nat.mul_le_mul_left _ hk)) (by omega)
  have hsplit : (∑ S ∈ A, ∑ i ∈ P, g S i) =
      (∑ S ∈ A, ∑ i ∈ P \ S, g S i) + ∑ S ∈ A, ∑ i ∈ S, g S i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S hS
    have hsub : S ⊆ P := (mem_powersetCard.mp hS).1
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hsub]
  have hinside (F : Finset (Finset I)) : (∑ S ∈ F, ∑ i ∈ S, g S i) ≤ F.card * d := by
    calc
      _ ≤ ∑ _S ∈ F, d := Finset.sum_le_sum fun S _ => sum_sampleLeverage_le_card S w hw s t
      _ = _ := by simp [nsmul_eq_mul]
  have houtside : (∑ S ∈ A, ∑ i ∈ P \ S, g S i) ≤ 2 * (A.card * d) := by
    calc
      _ ≤ ∑ S ∈ A, ∑ i ∈ P \ S, 2 * g (insert i S) i := by
        apply sum_le_sum
        intro S _
        exact sum_le_sum fun i hi => sampleLeverage_le_two_mul_insert (mem_sdiff.mp hi).2 w hw s t
      _ = 2 * (∑ T ∈ B, ∑ i ∈ T, g T i) := by
        simp only [← mul_sum]
        rw [sum_insert_marked_pairs P k g]
      _ ≤ 2 * (B.card * d) := mul_le_mul_of_nonneg_left (hinside B) (by norm_num)
      _ ≤ _ := by gcongr
  change (∑ S ∈ A, ∑ i ∈ P, g S i) / (A.card : ℝ) ≤ 3 * d
  rw [div_le_iff₀ hA, hsplit]
  linarith only [hinside A, houtside]

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
