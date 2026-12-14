import QuantumQueryProblems.ImageSize.Upper.Ends

set_option linter.style.header false

/-! # Upper bounds from a constant middle interval -/

namespace QuantumQueryProblems.ImageSize

open Finset Surjectivity.Upper Surjectivity.SmallError
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R t k B C : ℕ} {ε : ℝ} {g : ℕ → Bool}

private theorem bit_diff (a b : Bool) :
    |QuantumQueryComplexity.bit a - QuantumQueryComplexity.bit b| ≤ 1 := by
  cases a <;> cases b <;> norm_num [QuantumQueryComplexity.bit]

private theorem two_errors (hk : 0 < k) (hB : k ≤ B) (hC : k ≤ C) :
    err (2 * B) + err (2 * C) ≤ err k := by
  have h : err (k + 1) = err k * (1 / 3) := by rw [err, err, pow_succ]
  linarith [err_anti (show k + 1 ≤ 2 * B by omega), err_anti (show k + 1 ≤ 2 * C by omega),
    show 0 ≤ err k by unfold err; positivity]

/-- The two ends cost the larger of their degrees. The profile may be
arbitrary outside the interval B ≤ h ≤ R-C. -/
theorem profile_upper (N : ℕ) (hk : 0 < k) (hB : k ≤ B) (hC : k ≤ C)
    (he : err k ≤ ε) (c : Bool) (hg : ∀ i, B ≤ i → i + C ≤ R → g i = c) :
    approxDegree N R g ε ≤ max (Upper.cost N (R + 1) B) (Upper.cost N 2 C) := by
  let b := QuantumQueryComplexity.bit
  let u (i : ℕ) := if i < B then b (g i) - b c else 0
  let w (j : ℕ) := if B ≤ R - j then b (g (R - j)) - b c else 0
  have hu (i : ℕ) : |u i| ≤ 1 := by
    unfold u
    split
    · exact bit_diff _ _
    · norm_num
  have hw (j : ℕ) : |w j| ≤ 1 := by
    unfold w
    split
    · exact bit_diff _ _
    · norm_num
  have hz (j : ℕ) (hj : C ≤ j) : w j = 0 := by
    unfold w
    split
    next h => rw [hg _ h (by omega), sub_self]
    · rfl
  obtain ⟨p, hp, ep⟩ := Upper.few_missing N R (hk.trans_le hB) u hu
    (fun i hi => ite_eq_right (not_lt.mpr hi))
  obtain ⟨q, hq, eq⟩ := Upper.few_present N R (hk.trans_le hC) w hw hz
  apply approxDegree_le (((Low.const _ (b c)).add (hp.mono (le_max_left _ _))).add
    (hq.mono (le_max_right _ _)))
  intro x
  have hsum := missing_add_image x
  have hi : R - (univ.image x).card = missing x := by omega
  have hsplit : b c + u (missing x) + w (univ.image x).card =
      QuantumQueryComplexity.bit (profile g x) := by
    unfold u w b profile
    rw [hi]
    rcases lt_or_ge (missing x) B with h | h
    · rw [ite_eq_left h, ite_eq_right (not_le.mpr h)]
      ring
    · rw [ite_eq_right (not_lt.mpr h), ite_eq_left h]
      ring
  rw [← hsplit, show b c + p x + q x - (b c + u (missing x) + w (univ.image x).card) =
    (p x - u (missing x)) + (q x - w (univ.image x).card) by ring]
  exact (abs_add_le ..).trans ((add_le_add (ep x) (eq x)).trans
    ((two_errors hk hB hC).trans he))

/-- Degree for a threshold when the number of allowed missing labels is small. -/
theorem threshold_upper_missing (N R : ℕ) (ht : t < B) (he : err (2 * B) ≤ ε) :
    approxDegree N R (threshold t) ε ≤ Upper.cost N (R + 1) B := by
  let u := fun i => QuantumQueryComplexity.bit (threshold t i)
  have hu (i : ℕ) : |u i| ≤ 1 := by
    simpa [u, QuantumQueryComplexity.bit] using bit_diff (threshold t i) false
  obtain ⟨f, hf, ha⟩ := Upper.few_missing N R (by omega : 0 < B) u hu
    (fun i hi => by simp [u, threshold, QuantumQueryComplexity.bit, show ¬i ≤ t by omega])
  exact approxDegree_le hf (fun x => (ha x).trans he)

/-- Complementary bound for a threshold with few required present labels. -/
theorem threshold_upper_present (N : ℕ) (ht : t < R) (hb : R - t ≤ B)
    (he : err (2 * B) ≤ ε) :
    approxDegree N R (threshold t) ε ≤ Upper.cost N 2 B := by
  let u := fun i : ℕ => if i < R - t then (1 : ℝ) else 0
  have hu (i : ℕ) : |u i| ≤ 1 := by unfold u; split <;> norm_num
  obtain ⟨f, hf, ha⟩ := Upper.few_present N R (by omega : 0 < B) u hu
    (fun i hi => ite_eq_right (by omega))
  apply approxDegree_le ((Low.const _ 1).sub hf)
  intro x
  have hsum := missing_add_image x
  have hv : QuantumQueryComplexity.bit (profile (threshold t) x) =
      1 - u (univ.image x).card := by
    by_cases h : missing x ≤ t
    · simp [QuantumQueryComplexity.bit, profile, threshold, u, h,
        show ¬(univ.image x).card < R - t by omega]
    · simp [QuantumQueryComplexity.bit, profile, threshold, u, h,
        show (univ.image x).card < R - t by omega]
  rw [hv, sub_sub_sub_cancel_left, abs_sub_comm]
  exact (ha x).trans he

end
end QuantumQueryProblems.ImageSize
