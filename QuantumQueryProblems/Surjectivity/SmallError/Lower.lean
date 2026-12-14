import QuantumQueryProblems.Surjectivity.SmallError.ManyLabels
import QuantumQueryProblems.Surjectivity.SmallError.Zero

set_option linter.style.header false

/-! # The uniform lower bound at powers of one third -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R k : ℕ}

private theorem positive_degree (hR : 2 ≤ R) (hN : R ≤ N) :
    1 ≤ approxDegree N R (1 / 3) := by
  have h := or_lower hR hN
  by_contra! h₀
  rw [show approxDegree N R (1 / 3) = 0 by omega] at h
  norm_num at h
  linarith [Nat.cast_nonneg (α := ℝ) (N - R)]

private theorem by_zeros (hR : 2 ≤ R) (hn : 2 * R ≤ N) (hk : 0 < k) (hkN : k ≤ N) :
    accuracyTerm N k ≤ 16 * (approxDegree N R (err k) : ℝ) := by
  let j := min k (N - R + 1)
  let m := (N - R + 1) / j
  have hj : 0 < j := by omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hj).mpr (by rw [one_mul]; omega)
  have hfit : j * m ≤ N - R + 1 := Nat.mul_div_le _ _
  have hdeg := zero_blocks hR (by omega) hj (min_le_left _ _) hm hfit
  have hn' : N ≤ 4 * (j * m) := by
    have h := (Nat.div_lt_iff_lt_mul hj).mp (show (N - R + 1) / j < m + 1 by omega)
    rw [mul_comm, Nat.mul_add, mul_one] at h
    have h' : j ≤ j * m := Nat.le_mul_of_pos_right j hm
    omega
  have h₁ : (N : ℝ) ≤ 4 * (j * (m : ℝ)) := by exact_mod_cast hn'
  have h₂ : (k : ℝ) ≤ 2 * j := by exact_mod_cast (show k ≤ 2 * j by omega)
  have h₃ : (j : ℝ) * √((m : ℝ) / 32) ≤ approxDegree N R (err k) := by
    apply (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg (α := ℝ) j)).trans
    exact_mod_cast hdeg
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0 : ℝ) ≤ 16))
  apply (pow_le_pow_iff_left₀ (by unfold accuracyTerm; positivity) (by positivity)
    (by decide : 2 ≠ 0)).mp
  rw [accuracy_sq, mul_pow, mul_pow, sq_sqrt (by positivity)]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans (le_of_eq (by ring))

private theorem by_pairs (hR : 2 ≤ R) (hN : R ≤ N) (hn : N ≤ 2 * R)
    (hk : 0 < k) (hr : R ≤ 2 * k) (hkN : k ≤ N) :
    accuracyTerm N k ≤ 16 * (approxDegree N R (err k) : ℝ) := by
  have hn' : N ≤ 8 * approxDegree N R (err k) := by
    by_cases hh : R = 2
    · have h : 1 ≤ approxDegree N R (err k) := by
        apply (positive_degree hR hN).trans
        apply approxDegree_antitone N R (by unfold err; positivity)
        simpa [err] using err_anti (show 1 ≤ k from hk)
      omega
    let j := (R - 1) / 2
    have hj : 0 < j := by omega
    have h := surj_blocks (v := 0) (r := 2) hj (by omega : j ≤ k)
      (by omega : j * 2 < R) (by simpa using hN : j * 0 + R ≤ N)
    have h' : j ≤ j * approxDegree (2 + 0) 2 (1 / 3) :=
      Nat.le_mul_of_pos_right _ (positive_degree le_rfl le_rfl)
    omega
  have h : accuracyTerm N k ≤ (N : ℝ) := by
    rw [accuracyTerm, sqrt_le_left (by positivity), sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkN) (by positivity)
  exact h.trans (by exact_mod_cast (show N ≤ 16 * approxDegree N R (err k) by omega))

private theorem few_labels (hR : 2 ≤ R) (hN : R ≤ N) (hk : 0 < k)
    (hkN : k ≤ N) (hr : R ≤ 2 * k) :
    errorScale N R k ≤ 2 ^ 49 * (approxDegree N R (err k) : ℝ) := by
  have hor : accuracyTerm N k ≤ 16 * (approxDegree N R (err k) : ℝ) := by
    rcases le_total (2 * R) N with h | h
    · exact by_zeros hR h hk hkN
    · exact by_pairs hR hN h hk hr hkN
  have h₁ : alphabetTerm R k ≤ 2 * (k : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by unfold alphabetTerm; positivity) (by positivity)
      (by decide : 3 ≠ 0)).mp
    rw [alphabet_cube]
    have h : (R : ℝ) ≤ 2 * k := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
      (Nat.cast_nonneg (α := ℝ) k), show 0 ≤ (k : ℝ) ^ 3 by positivity]
  have h₂ : (k : ℝ) ≤ accuracyTerm N k := by
    rw [accuracyTerm, Real.le_sqrt (by positivity) (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (by positivity)
  unfold errorScale
  linarith [slack_small N ((min_le_right (N - R) R).trans hr),
    Nat.cast_nonneg (α := ℝ) (approxDegree N R (err k))]

/-- Section 7. The lower bound holds simultaneously for all integer
accuracy parameters between one and the length of the list. -/
theorem discrete_lower (hR : 2 ≤ R) (hN : R ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    errorScale N R k / 2 ^ 49 ≤ (approxDegree N R (err k) : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  rcases lt_or_ge (2 * k) R with h | h
  · exact many_labels hN hk h
  · exact few_labels hR hN hk hkN h

end
end QuantumQueryProblems.Surjectivity.SmallError
