import QuantumQueryProblems.ImageSize.Lower.General

set_option linter.style.header false
set_option exponentiation.threshold 2048

/-! # Tight approximate degree for all Boolean functions of image size

For lists of length N at least twice the number R of labels,
the degree is determined by the largest change cost. The estimate includes
constant profiles, smaller errors, and exact representation.
-/

namespace QuantumQueryProblems.ImageSize

open Finset Real Surjectivity.SmallError

noncomputable section

variable {N R t k : ℕ} {g : ℕ → Bool} {ε : ℝ}

/-- Maximum cost over consecutive changes at indices below R.
Inserting zero makes the empty maximum zero. -/
def profileScale (N R : ℕ) (g : ℕ → Bool) (k : ℕ) : ℝ :=
  (insert 0 (((range R).filter (fun t => t + 1 < R ∧ g t ≠ g (t + 1))).image
    (changeScale N R k))).max'
    (by exact ⟨0, mem_insert_self ..⟩)

/-- Every change of the profile contributes to the maximum. -/
theorem change_le_scale (N k : ℕ) (hc : Changes R g t) :
    changeScale N R k t ≤ profileScale N R g k := by
  unfold profileScale
  apply le_max'
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨t, ?_, rfl⟩
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_succ_lt hc.1), hc.1, hc.2⟩

/-- Bound the maximum by controlling each individual change. -/
theorem profileScale_le {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ i, Changes R g i → changeScale N R k i ≤ B) :
    profileScale N R g k ≤ B := by
  unfold profileScale
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact hB
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  exact hh i (mem_filter.mp hi).2

/-- The largest cost is bounded by the degree, for any accuracy including zero. -/
theorem profile_lower_bound (hN : 2 * R ≤ N) (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) (g : ℕ → Bool) :
    profileScale N R g (accuracyIndex N ε) / 2 ^ 347 ≤ (approxDegree N R g ε : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  apply profileScale_le (by positivity)
  intro i hi
  have hb := lower_from_constant hN hi he he' (by positivity : (0 : ℝ) ≤ 2 ^ 345)
    (fun _ hc => Lower.constant_lower hN hc)
  linarith only [hb, Nat.cast_nonneg (α := ℝ) (approxDegree N R g ε)]

/-- Two-sided estimate on the original list model for all Boolean profiles
and all errors in [0,1/3]. The scale is zero if the profile is constant. -/
theorem profile_tight (hN : 2 * R ≤ N) (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) (g : ℕ → Bool) :
    let S := profileScale N R g (accuracyIndex N ε)
    S / 2 ^ 347 ≤ (approxDegree N R g ε : ℝ) ∧ (approxDegree N R g ε : ℝ) ≤ 2 ^ 19 * S := by
  intro S
  refine ⟨profile_lower_bound hN he he' g, ?_⟩
  have hs : 0 ≤ S := le_max' _ _ (mem_insert_self ..)
  by_cases hn : 0 < N
  · by_cases hg : ∃ t, Changes R g t
    · obtain ⟨i, hi, hu⟩ := profile_upper_bound hn he he' hg
      exact hu.trans (mul_le_mul_of_nonneg_left (change_le_scale N _ hi) (by positivity))
    rw [degree_zero hn he hg, Nat.cast_zero]
    positivity
  have h := exact_bound N R g he
  rw [show approxDegree N R g ε = 0 by omega, Nat.cast_zero]
  positivity

private theorem threshold_change_iff (R t i : ℕ) :
    Changes R (threshold t) i ↔ i = t ∧ t + 1 < R := by
  unfold Changes threshold
  by_cases h : i ≤ t <;> by_cases h' : i + 1 ≤ t <;> simp [h, h'] <;> omega

/-- A threshold has just one change whenever both output values occur. -/
theorem threshold_scale (N k : ℕ) (ht : t + 1 < R) :
    profileScale N R (threshold t) k = changeScale N R k t := by
  have hc := (threshold_change_iff R t t).mpr ⟨rfl, ht⟩
  refine le_antisymm (profileScale_le ((jump_nonneg ..).trans (jump_le_change ..)) ?_)
    (change_le_scale N k hc)
  intro i hi
  rw [((threshold_change_iff R t i).mp hi).1]

/-- Tight degree of the predicate allowing at most t missing labels, without
a gap or any relation between t and the error exponent. -/
theorem threshold_all_errors (hN : 2 * R ≤ N) (ht : t + 1 < R)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) :
    let S := changeScale N R (accuracyIndex N ε) t
    S / 2 ^ 347 ≤ (approxDegree N R (threshold t) ε : ℝ) ∧
    (approxDegree N R (threshold t) ε : ℝ) ≤ 2 ^ 19 * S := by
  simpa only [threshold_scale N _ ht] using profile_tight hN he he' (threshold t)

end
end QuantumQueryProblems.ImageSize
