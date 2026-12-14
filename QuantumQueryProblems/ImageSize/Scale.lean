import QuantumQueryProblems.ImageSize.Threshold

set_option linter.style.header false

/-! # Scales for individual changes of an image-size profile -/

namespace QuantumQueryProblems.ImageSize

open Finset Surjectivity.SmallError

noncomputable section

variable {N R t k : ℕ} {g : ℕ → Bool}

/-- Contribution of a change from t missing labels to t+1. The list
length and accuracy enter as in the small-error surjectivity scale. -/
def jump (N R k t : ℕ) : ℝ :=
  let r := R - (t + 1)
  slackTerm N r (min (t + 1 + k) r)

/-- Total scale for one change, including the accuracy term from OR. -/
def changeScale (N R k t : ℕ) : ℝ := accuracyTerm N k + jump N R k t

theorem jump_nonneg (N R k t : ℕ) : 0 ≤ jump N R k t := by
  unfold jump slackTerm
  positivity

theorem accuracy_le_change (N R k t : ℕ) : accuracyTerm N k ≤ changeScale N R k t :=
  le_add_of_nonneg_right (jump_nonneg ..)

theorem jump_le_change (N R k t : ℕ) : jump N R k t ≤ changeScale N R k t :=
  le_add_of_nonneg_left (by unfold accuracyTerm; positivity)

/-- Comparison of scales via the product inside the fourth root. -/
theorem slack_compare {u v r s : ℕ} (N : ℕ) (h : u * v ≤ 16 * (r * s)) :
    slackTerm N u v ≤ 2 * slackTerm N r s := by
  apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
    (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
  rw [slack_fourth, mul_pow, slack_fourth]
  have hp : (u : ℝ) * v ≤ 16 * ((r : ℝ) * s) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (N : ℝ))]

private theorem product16 {u v r s : ℕ} (h : u ≤ 8 * r) (h' : v ≤ 2 * s) :
    u * v ≤ 16 * (r * s) := by
  exact (Nat.mul_le_mul h h').trans (by apply le_of_eq; ring)

/-- The small-missing-label cost for the last change in the first half. -/
theorem early_cost (hN : 0 < N) (ht : t < R / 2) (k : ℕ) :
    (Upper.cost N (R + 1) (t + 1 + k) : ℝ) ≤ 2 ^ 17 * changeScale N R k t := by
  let r := R - (t + 1)
  have hr : t + 1 ≤ r := by unfold r; omega
  have hs : slackTerm N (R + 1 + (t + 1 + k)) (t + 1 + k) ≤
      2 * changeScale N R k t := by
    by_cases h : k ≤ r
    · apply le_trans _ (mul_le_mul_of_nonneg_left (jump_le_change N R k t) (by norm_num))
      apply slack_compare
      apply product16 <;> unfold r at * <;> omega
    · apply le_trans _ (mul_le_mul_of_nonneg_left (accuracy_le_change N R k t) (by norm_num))
      rw [← slack_self]
      apply slack_compare
      apply product16 <;> unfold r at * <;> omega
  linarith [Upper.cost_le hN (R + 1) (by omega : 0 < t + 1 + k)]

/-- The few-present-label cost for the first change in the second half. -/
theorem late_cost (hN : 0 < N) (ht : R / 2 ≤ t) (ht' : t + 1 < R) (hk : 0 < k) :
    (Upper.cost N 2 (R - t + k) : ℝ) ≤ 2 ^ 19 * changeScale N R k t := by
  let r := R - (t + 1)
  have hr : 1 ≤ r := by unfold r; omega
  have he : R - t = r + 1 := by unfold r; omega
  have hj : jump N R k t = accuracyTerm N r := by
    change slackTerm N r (min (t + 1 + k) r) = accuracyTerm N r
    rw [min_eq_right (show r ≤ t + 1 + k by unfold r; omega), slack_self]
  have hs : accuracyTerm N (R - t + k) ≤ 2 * changeScale N R k t := by
    have hh : R - t + k ≤ 4 * (r + k) := by omega
    have hh' : ((R - t + k : ℕ) : ℝ) ≤ 4 * ((r : ℝ) + k) := by exact_mod_cast hh
    rw [changeScale, hj]
    apply (pow_le_pow_iff_left₀ (by unfold accuracyTerm; positivity)
      (by unfold accuracyTerm; positivity) (by decide : 2 ≠ 0)).mp
    rw [accuracy_sq, mul_pow, add_sq, accuracy_sq, accuracy_sq]
    linarith [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) N),
      show 0 ≤ accuracyTerm N k * accuracyTerm N r by unfold accuracyTerm; positivity]
  have ha := slack_small N (by omega : 2 + (R - t + k) ≤ 2 * (R - t + k))
  linarith [Upper.cost_le hN 2 (by omega : 0 < R - t + k),
    show 0 ≤ changeScale N R k t from
      (jump_nonneg ..).trans (jump_le_change ..)]

/-- No change between consecutive indices means equality across the interval. -/
theorem constant_interval {a b : ℕ} (hab : a ≤ b)
    (hg : ∀ i, a ≤ i → i < b → g i = g (i + 1)) : g a = g b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b h ih =>
    exact (ih (fun i hi hi' => hg i hi (by omega))).trans (hg b h (by omega))

/-- The largest change scale is attained whenever there is at least one change. -/
theorem largest_change (N k : ℕ) (hg : ∃ t, Changes R g t) :
    ∃ t, Changes R g t ∧ ∀ i, Changes R g i → changeScale N R k i ≤ changeScale N R k t := by
  classical
  let s := (range R).filter (Changes R g)
  have hm (i : ℕ) : i ∈ s ↔ Changes R g i :=
    ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_succ_lt h.1), h⟩⟩
  obtain ⟨t, ht⟩ := hg
  obtain ⟨i, hi, hi'⟩ := s.exists_max_image (changeScale N R k) ⟨t, (hm t).mpr ht⟩
  exact ⟨i, (hm i).mp hi, fun j h => hi' j ((hm j).mpr h)⟩

end
end QuantumQueryProblems.ImageSize
