import QuantumQueryProblems.Surjectivity.SmallError.Blocks
import QuantumQueryProblems.Surjectivity.SmallError.Scale

set_option linter.style.header false

/-! # Lower bound when the alphabet accommodates every block -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R k m r u w : ℕ}

private theorem alphabet_block (h : R ≤ 2 * k * r) :
    alphabetTerm R k ≤ 2 * k * (r : ℝ) ^ (2 / 3 : ℝ) := by
  apply (pow_le_pow_iff_left₀ (by unfold alphabetTerm; positivity) (by positivity)
    (by decide : 3 ≠ 0)).mp
  have h' : (R : ℝ) ≤ 2 * k * r := by exact_mod_cast h
  have he : ((r : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (r : ℝ) ^ 2 := by
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  rw [alphabet_cube, mul_pow, he]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' 2)
    (Nat.cast_nonneg (α := ℝ) k)).trans
  linarith [show 0 ≤ (k : ℝ) ^ 3 * (r : ℝ) ^ 2 by positivity]

private theorem slack_block (hN : N ≤ 2 * k * m) (hu : u ≤ 2 * k * w) :
    slackTerm N u k ≤ 2 * k * (√(m : ℝ) * (w : ℝ) ^ (1 / 4 : ℝ)) := by
  apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity) (by positivity)
    (by decide : 4 ≠ 0)).mp
  have he : (√(m : ℝ) * (w : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (m : ℝ) ^ 2 * w := by
    simpa [slackTerm] using slack_fourth m w 1
  have hn : (N : ℝ) ≤ 2 * k * m := by exact_mod_cast hN
  have hw : (u : ℝ) ≤ 2 * k * w := by exact_mod_cast hu
  rw [slack_fourth, mul_pow, he]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hn 2) hw (by positivity) (by positivity))
    (Nat.cast_nonneg (α := ℝ) k)).trans
  linarith [show 0 ≤ (k : ℝ) ^ 4 * (m : ℝ) ^ 2 * w by positivity]

private theorem root_block (hr : 2 ≤ r) (hm : r ≤ m) : √(m : ℝ) ≤ scale m r := by
  unfold scale
  by_cases h : r = m
  · subst m
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ r by omega)) (by norm_num)
  · apply le_add_of_nonneg_of_le (by positivity)
    apply le_mul_of_one_le_right (by positivity)
    exact one_le_rpow (by exact_mod_cast (show 1 ≤ min (m - r) r by omega)) (by norm_num)

private theorem accuracy_block (hr : 2 ≤ r) (hm : r ≤ m) (hN : N ≤ 2 * k * m) :
    accuracyTerm N k ≤ 2 * k * scale m r := by
  apply le_trans (b := 2 * k * √(m : ℝ))
  · apply (pow_le_pow_iff_left₀ (by unfold accuracyTerm; positivity) (by positivity)
      (by decide : 2 ≠ 0)).mp
    rw [accuracy_sq, mul_pow, sq_sqrt (by positivity)]
    have h : (N : ℝ) ≤ 4 * k * m := by
      exact_mod_cast hN.trans (by rw [mul_assoc, mul_assoc]; omega : 2 * k * m ≤ 4 * k * m)
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]
  · exact mul_le_mul_of_nonneg_left (root_block hr hm) (by positivity)

/-- If 2k < R, use all k blocks. Each block has floor((R-1)/k) labels
and floor((N-R)/k) extra positions. -/
theorem many_labels (hN : R ≤ N) (hk : 0 < k) (hr : 2 * k < R) :
    errorScale N R k ≤ 2 ^ 49 * (approxDegree N R (err k) : ℝ) := by
  let r := (R - 1) / k
  let v := (N - R) / k
  let m := r + v
  have hr₂ : 2 ≤ r := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have h₁ : k * r ≤ R - 1 := Nat.mul_div_le _ _
  have h₂ : k * v ≤ N - R := Nat.mul_div_le _ _
  have h₃ : R ≤ k * r + k := by
    have h := (Nat.div_lt_iff_lt_mul hk).mp (show (R - 1) / k < r + 1 by omega)
    rw [mul_comm, Nat.mul_add, mul_one] at h
    omega
  have h₄ : N - R < k * v + k := by
    have h := (Nat.div_lt_iff_lt_mul hk).mp (show (N - R) / k < v + 1 by omega)
    rwa [mul_comm, Nat.mul_add, mul_one] at h
  have h₅ : 2 * k ≤ k * r := by simpa [mul_comm] using Nat.mul_le_mul_left k hr₂
  have hR' : R ≤ 2 * k * r := by rw [mul_assoc]; omega
  have hn : N ≤ 2 * k * m := by unfold m; rw [mul_assoc, Nat.mul_add]; omega
  have hdeg := surj_blocks hk le_rfl (by omega : k * r < R) (by omega : k * v + R ≤ N)
  have hmain : (k : ℝ) * scale m r ≤ 2 ^ 46 * (approxDegree N R (err k) : ℝ) := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 46)).mp
      (approxDegree_lower hr₂ (Nat.le_add_right r v))
    have h' : (k : ℝ) * approxDegree m r (1 / 3) ≤ approxDegree N R (err k) := by
      exact_mod_cast hdeg
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]
  have ha : alphabetTerm R k ≤ 2 * k * scale m r :=
    (alphabet_block hR').trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hc := accuracy_block hr₂ (Nat.le_add_right r v) hn
  have hb : slackTerm N (min (N - R) R) k ≤ 4 * k * scale m r := by
    by_cases hv : v = 0
    · have h : min (N - R) R ≤ 2 * k := by rw [hv, mul_zero] at h₄; omega
      linarith [slack_small N h]
    have hv' : k ≤ k * v := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hv)
    have hu : min (N - R) R ≤ 2 * k * min (m - r) r := by
      rw [show m - r = v from Nat.add_sub_cancel_left r v]
      rcases le_total v r with h | h
      · rw [min_eq_left h, mul_assoc]
        omega
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans hR'
    have h := slack_block hn hu
    unfold scale
    linarith [show 0 ≤ (k : ℝ) * (r : ℝ) ^ (2 / 3 : ℝ) by positivity,
      show 0 ≤ (k : ℝ) * (√(m : ℝ) * ((min (m - r) r : ℕ) : ℝ) ^ (1 / 4 : ℝ)) by positivity]
  unfold errorScale
  linarith

end
end QuantumQueryProblems.Surjectivity.SmallError
