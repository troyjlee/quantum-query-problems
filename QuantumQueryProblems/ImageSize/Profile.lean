import QuantumQueryProblems.ImageSize.Scale

set_option linter.style.header false

/-! # The maximum over changes bounds the degree from above -/

namespace QuantumQueryProblems.ImageSize

open Finset Surjectivity.SmallError Surjectivity.Upper
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R t k C : ℕ} {ε : ℝ} {g : ℕ → Bool}

/-- If the profile is constant whenever at least C labels are present,
the few-present-label polynomial alone suffices. -/
theorem tail_upper (N : ℕ) (hC : 0 < C) (he : err (2 * C) ≤ ε)
    (c : Bool) (hg : ∀ i, i + C ≤ R → g i = c) :
    approxDegree N R g ε ≤ Upper.cost N 2 C := by
  let b := QuantumQueryComplexity.bit
  let w (j : ℕ) := if j < C then b (g (R - j)) - b c else 0
  have hw (j : ℕ) : |w j| ≤ 1 := by
    unfold w
    split
    · unfold b
      cases g (R - j) <;> cases c <;> norm_num [QuantumQueryComplexity.bit]
    · norm_num
  obtain ⟨p, hp, ha⟩ := Upper.few_present N R hC w hw
    (fun j hj => ite_eq_right (not_lt.mpr hj))
  apply approxDegree_le ((Low.const _ (b c)).add hp)
  intro x
  have hx := missing_add_image x
  have hs : QuantumQueryComplexity.bit (profile g x) = b c + w (univ.image x).card := by
    unfold profile b w
    split
    · rw [show R - (univ.image x).card = missing x by omega]
      ring
    · rw [hg _ (by omega), add_zero]
  rw [hs, add_sub_add_left_eq_sub]
  exact (ha x).trans he

private theorem late_choice (hN : 0 < N) (hk : 1 ≤ k)
    (hm : ∀ i, Changes R g i → changeScale N R k i ≤ changeScale N R k t) :
    ∃ C, k + 1 ≤ C ∧ (Upper.cost N 2 C : ℝ) ≤ 2 ^ 19 * changeScale N R k t ∧
      ∀ i, R / 2 ≤ i → i + C ≤ R → g i = g (R / 2) := by
  classical
  let s := (range R).filter (fun i => R / 2 ≤ i ∧ Changes R g i)
  by_cases h : s.Nonempty
  · let p := s.min' h
    obtain ⟨_, hp, hc⟩ := mem_filter.mp (s.min'_mem h)
    have hp' : p + 1 < R := hc.1
    refine ⟨R - p + k, by omega, (late_cost hN hp hp' hk).trans
      (mul_le_mul_of_nonneg_left (hm p hc) (by positivity)), fun i hi hi' => ?_⟩
    symm
    apply constant_interval hi
    intro j hj hj'
    by_contra hne
    have he : p ≤ j := s.min'_le j
      (mem_filter.mpr ⟨mem_range.mpr (by omega), hj, by omega, hne⟩)
    omega
  refine ⟨k + 1, le_rfl, ?_, fun i hi hi' => ?_⟩
  · have ha : accuracyTerm N (k + 1) ≤ 2 * accuracyTerm N k := by
      rw [← slack_self, ← slack_self N k]
      apply slack_compare
      have hs := Nat.mul_le_mul (show k + 1 ≤ 2 * k by omega)
        (show k + 1 ≤ 2 * k by omega)
      nlinarith
    have hu := Upper.cost_le hN 2 (by omega : 0 < k + 1)
    have hh := slack_small N (by omega : 2 + (k + 1) ≤ 2 * (k + 1))
    linarith [accuracy_le_change N R k t, (jump_nonneg N R k t).trans
      (jump_le_change N R k t)]
  · symm
    apply constant_interval hi
    intro j hj hj'
    by_contra hne
    exact h ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), hj, by omega, hne⟩⟩

private theorem upper_at_max (hN : 0 < N) (hk : 1 ≤ k) (he : err (k + 1) ≤ ε)
    (hm : ∀ i, Changes R g i → changeScale N R k i ≤ changeScale N R k t) :
    (approxDegree N R g ε : ℝ) ≤ 2 ^ 19 * changeScale N R k t := by
  classical
  obtain ⟨C, hc, hcost, hright⟩ := late_choice hN hk hm
  let s := (range (R / 2)).filter (Changes R g)
  by_cases h : s.Nonempty
  · let p := s.max' h
    obtain ⟨hp, hpc⟩ := mem_filter.mp (s.max'_mem h)
    have hp' : p < R / 2 := mem_range.mp hp
    have hleft : (Upper.cost N (R + 1) (p + 1 + k) : ℝ) ≤ 2 ^ 19 * changeScale N R k t := by
      linarith [early_cost hN hp' k, hm p hpc, (jump_nonneg N R k t).trans
        (jump_le_change N R k t)]
    have hflat (i : ℕ) (hi : p + 1 + k ≤ i) (hi' : i + C ≤ R) : g i = g (R / 2) := by
      rcases le_total (R / 2) i with hl | hl
      · exact hright i hl hi'
      apply constant_interval hl
      intro j hj hj'
      by_contra hn
      have hle : j ≤ p := s.le_max' j
        (mem_filter.mpr ⟨mem_range.mpr hj', by omega, hn⟩)
      omega
    have hu := profile_upper N (by omega : 0 < k + 1)
      (by omega : k + 1 ≤ p + 1 + k) hc he _ hflat
    apply (Nat.cast_le.mpr hu).trans
    rw [Nat.cast_max]
    exact max_le hleft hcost
  have hflat (i : ℕ) (hi : i + C ≤ R) : g i = g (R / 2) := by
    rcases le_total (R / 2) i with hl | hl
    · exact hright i hl hi
    apply constant_interval hl
    intro j hj hj'
    by_contra hn
    exact h ⟨j, mem_filter.mpr ⟨mem_range.mpr hj', by omega, hn⟩⟩
  exact (Nat.cast_le.mpr (tail_upper N (by omega : 0 < C)
    ((err_anti (by omega : k + 1 ≤ 2 * C)).trans he) _ hflat)).trans hcost

/-- The general upper bound for every nonconstant profile and all errors.
Any maximizer of the change scale can be used. -/
theorem upper_at_largest_change (hN : 0 < N) (he : 0 ≤ ε) (he' : ε ≤ 1 / 3)
    (hm : ∀ i, Changes R g i →
      changeScale N R (accuracyIndex N ε) i ≤ changeScale N R (accuracyIndex N ε) t) :
    (approxDegree N R g ε : ℝ) ≤ 2 ^ 19 * changeScale N R (accuracyIndex N ε) t := by
  obtain ⟨hk, _, _, hs | hs⟩ := accuracy_bracket hN he he'
  · rw [hs]
    have ha : accuracyTerm N N = (N : ℝ) := Real.sqrt_mul_self (by positivity)
    have hh := accuracy_le_change N R N t
    rw [ha] at hh
    linarith [show (approxDegree N R g ε : ℝ) ≤ N from Nat.cast_le.mpr (exact_bound N R g he),
      Nat.cast_nonneg (α := ℝ) N]
  · exact upper_at_max hN hk hs hm

/-- The upper bound is witnessed by an actual change of the profile. -/
theorem profile_upper_bound (hN : 0 < N) (he : 0 ≤ ε) (he' : ε ≤ 1 / 3)
    (hg : ∃ t, Changes R g t) :
    ∃ t, Changes R g t ∧ (approxDegree N R g ε : ℝ) ≤
      2 ^ 19 * changeScale N R (accuracyIndex N ε) t := by
  obtain ⟨t, ht, hm⟩ := largest_change N (accuracyIndex N ε) hg
  exact ⟨t, ht, upper_at_largest_change hN he he' hm⟩

/-- Without a change a single constant is exact on all nonempty lists. -/
theorem degree_zero (hN : 0 < N) (he : 0 ≤ ε) (hg : ¬∃ t, Changes R g t) :
    approxDegree N R g ε = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply approxDegree_le (Low.const 0 (QuantumQueryComplexity.bit (g 0)))
  intro x
  have hx := missing_lt x hN
  have heq : g 0 = g (missing x) := by
    apply constant_interval (Nat.zero_le _)
    intro j _ hj
    by_contra hn
    exact hg ⟨j, by omega, hn⟩
  simpa only [profile, heq, sub_self, abs_zero] using he

end
end QuantumQueryProblems.ImageSize
