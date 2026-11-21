import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.SketchScores
import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.UpwardRounding

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# Unconditional overflow bound for sketch-derived sampling

For each possible child set, the history may have an arbitrary finite
probability law depending on that child. Fresh coin tuples are independent.
The good-child indicator is dropped before averaging over uniform child sets.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Matrix Finset
open scoped Matrix ENNReal BigOperators Classical

variable {V Z : Type*} [Fintype V] [DecidableEq V] [Fintype Z]

/-- Uniform child law lives on this exact fixed-cardinality support. -/
def halfChildren (n : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard (n / 2)

theorem halfChildren_nonempty (n : ℕ) : (halfChildren n).Nonempty := by
  apply Finset.card_pos.mp
  simpa [halfChildren, card_powersetCard] using (Nat.choose_pos (by omega : n / 2 ≤ n))

noncomputable def sketchNumerators {n : ℕ} (L : ℕ) (α : ℝ)
    (w : Fin n → ℝ) (s t : Fin n → V) (H : Matrix V V ℝ) (i : Fin n) : ℕ :=
  roundedNumerator L α (sketchScore H (w i) (incidence (s i) (t i)))

/-- Hard cap independent of child history; at the full-size cap exact reads
can be used instead of bounded enumeration. -/
noncomputable def sampleCap (n d : ℕ) (α δ : ℝ) : ℕ :=
  min n ⌈(9 * α * (d : ℝ) + 1) / δ⌉₊

private theorem expected_half_score_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s t : Fin n → V) :
    (𝔼 S ∈ halfChildren n, ∑ i, sampleLeverage S w s t i) ≤
      3 * (Fintype.card V : ℝ) := by
  rw [Finset.expect_eq_sum_div_card]
  simpa only [halfChildren, Finset.card_univ, Fintype.card_fin] using
    halfSample_expectedLeverage_le (univ : Finset (Fin n)) w hw s t

private theorem sampleLeverage_nonnegative {n : ℕ} (S : Finset (Fin n))
    (w : Fin n → ℝ) (s t : Fin n → V) (i : Fin n) : 0 ≤ sampleLeverage S w s t i :=
  ENNReal.toReal_nonneg

/-- Total fresh mark count on good child histories, with bad histories replaced
by zero. The parent is fixed, but the child history law may depend on its set. -/
theorem expected_good_mark_count_le {n L : ℕ} [NeZero L] (hLn : n ≤ L)
    {α : ℝ} (hα : 0 ≤ α) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : Fin n → V)
    (H : Finset (Fin n) → Z → Matrix V V ℝ)
    (history : Finset (Fin n) → Z → ℝ) (hn : ∀ S z, 0 ≤ history S z)
    (hone : ∀ S, ∑ z, history S z = 1) :
    (𝔼 S ∈ halfChildren n, ∑ z, history S z *
      𝔼 coin : Fin n → Fin L, if EnergySandwich (1 / 2) (sampleGram S w s t) (H S z)
        then (freshMarkCount (sketchNumerators L α w s t (H S z)) coin : ℝ) else 0)
      ≤ 9 * α * (Fintype.card V : ℝ) + 1 := by
  let c (S : Finset (Fin n)) := ∑ i, sampleLeverage S w s t i
  have hh (S : Finset (Fin n)) (z : Z) :
      (𝔼 coin : Fin n → Fin L, if EnergySandwich (1 / 2) (sampleGram S w s t) (H S z)
        then (freshMarkCount (sketchNumerators L α w s t (H S z)) coin : ℝ) else 0)
      ≤ (3 * α) * c S + 1 := by
    by_cases h : EnergySandwich (1 / 2) (sampleGram S w s t) (H S z)
    · simp only [h, ite_true]
      have hr := expect_roundedFreshMarkCount (L := L) hLn hα
        (fun i => sketchScore (H S z) (w i) (incidence (s i) (t i)))
        (fun i => sketchScore_nonneg ..)
      refine hr.trans ?_
      have hsum : (∑ i, sketchScore (H S z) (w i) (incidence (s i) (t i))) ≤
          3 * c S := by
        dsimp only [c]
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          (sketchScore_bounds _ _ _ _ _ h (sampleGram_energy_le_full S w hw s t)).2
      have hmul := mul_le_mul_of_nonneg_left hsum hα
      nlinarith only [hmul]
    · simp only [h, ite_false, Finset.expect_const_zero]
      have hz : 0 ≤ c S := Finset.sum_nonneg fun i _ => sampleLeverage_nonnegative S w s t i
      positivity
  have hhist (S : Finset (Fin n)) :
      (∑ z, history S z * 𝔼 coin : Fin n → Fin L,
        if EnergySandwich (1 / 2) (sampleGram S w s t) (H S z)
          then (freshMarkCount (sketchNumerators L α w s t (H S z)) coin : ℝ) else 0)
        ≤ (3 * α) * c S + 1 := by
    calc
      _ ≤ ∑ z, history S z * ((3 * α) * c S + 1) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hh S z) (hn S z)
      _ = _ := by rw [← Finset.sum_mul, hone, one_mul]
  calc
    _ ≤ (Finset.expect (halfChildren n) (fun S => (3 * α) * c S + 1)) :=
      Finset.expect_le_expect (s := halfChildren n) fun S _ => hhist S
    _ = (3 * α) * (𝔼 S ∈ halfChildren n, c S) + 1 := by
      rw [Finset.expect_add_distrib (halfChildren n) (fun S => (3 * α) * c S) (fun _ => 1),
        ← Finset.mul_expect, Finset.expect_const (halfChildren_nonempty n)]
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_left (expected_half_score_le w hw s t)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hα)
      nlinarith only [hmul]

/-- The actual hard count cap fails together with child success with
probability at most the allocated error. -/
theorem good_overflow_probability_le {n L : ℕ} [NeZero L] (hLn : n ≤ L)
    {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : Fin n → V)
    (H : Finset (Fin n) → Z → Matrix V V ℝ)
    (history : Finset (Fin n) → Z → ℝ) (hn : ∀ S z, 0 ≤ history S z)
    (hone : ∀ S, ∑ z, history S z = 1) :
    (𝔼 S ∈ halfChildren n, ∑ z, history S z *
      𝔼 coin : Fin n → Fin L,
        if EnergySandwich (1 / 2) (sampleGram S w s t) (H S z) ∧
          sampleCap n (Fintype.card V) α δ <
            freshMarkCount (sketchNumerators L α w s t (H S z)) coin then (1 : ℝ) else 0) ≤ δ := by
  let M := 9 * α * (Fintype.card V : ℝ) + 1
  let K := sampleCap n (Fintype.card V) α δ
  have hM : 0 < M := by dsimp [M]; positivity
  have hKn : K ≤ n := min_le_left _ _
  change (𝔼 S ∈ halfChildren n, ∑ z, history S z *
      𝔼 coin : Fin n → Fin L,
        if EnergySandwich (1 / 2) (sampleGram S w s t) (H S z) ∧
          K < freshMarkCount (sketchNumerators L α w s t (H S z)) coin then (1 : ℝ) else 0) ≤ δ
  by_cases hK : K = n
  · have hno (S : Finset (Fin n)) (z : Z) (coin : Fin n → Fin L) :
        ¬ K < freshMarkCount (sketchNumerators L α w s t (H S z)) coin := by
      rw [hK]
      exact Nat.not_lt_of_ge (freshMarkCount_le _ _)
    simp [hno, hδ.le]
  · have hceil : K = ⌈M / δ⌉₊ := by
      change min n ⌈M / δ⌉₊ = _
      change min n ⌈M / δ⌉₊ ≠ n at hK
      by_cases h : ⌈M / δ⌉₊ ≤ n
      · exact min_eq_right h
      · exact False.elim (hK (min_eq_left (by omega)))
    have hKL : M / δ ≤ (K : ℝ) := by rw [hceil]; exact Nat.le_ceil _
    have hKpos : 0 < (K : ℝ) := (div_pos hM hδ).trans_le hKL
    have hpt (S : Finset (Fin n)) (z : Z) (coin : Fin n → Fin L) :
        (if EnergySandwich (1 / 2) (sampleGram S w s t) (H S z) ∧
          K < freshMarkCount (sketchNumerators L α w s t (H S z)) coin then (1 : ℝ) else 0)
        ≤ (if EnergySandwich (1 / 2) (sampleGram S w s t) (H S z)
            then (freshMarkCount (sketchNumerators L α w s t (H S z)) coin : ℝ) else 0) / K := by
      split
      · rename_i h
        rw [ite_eq_left h.1]
        exact (le_div_iff₀ hKpos).mpr (by simpa only [one_mul] using
          (show (K : ℝ) ≤ freshMarkCount (sketchNumerators L α w s t (H S z)) coin by
            exact_mod_cast h.2.le))
      · exact div_nonneg (by split <;> positivity) hKpos.le
    calc
      _ ≤ (𝔼 S ∈ halfChildren n, ∑ z, history S z *
        𝔼 coin : Fin n → Fin L,
          (if EnergySandwich (1 / 2) (sampleGram S w s t) (H S z)
            then (freshMarkCount (sketchNumerators L α w s t (H S z)) coin : ℝ) else 0) / K) := by
        apply Finset.expect_le_expect
        intro S _
        apply Finset.sum_le_sum
        intro z _
        exact mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun coin _ => hpt S z coin)
          (hn S z)
      _ = (𝔼 S ∈ halfChildren n, ∑ z, history S z *
        𝔼 coin : Fin n → Fin L, if EnergySandwich (1 / 2) (sampleGram S w s t) (H S z)
          then (freshMarkCount (sketchNumerators L α w s t (H S z)) coin : ℝ) else 0) / K := by
        simp only [div_eq_mul_inv, Finset.expect_mul, Finset.sum_mul, mul_assoc]
      _ ≤ M / K := div_le_div_of_nonneg_right
        (expected_good_mark_count_le hLn hα w hw s t H history hn hone) hKpos.le
      _ ≤ δ := by
        rw [div_le_iff₀ hKpos, mul_comm]
        exact (div_le_iff₀ hδ).mp hKL

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
