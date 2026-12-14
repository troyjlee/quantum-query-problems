import QuantumQueryProblems.ImageSize.Upper.Layer

set_option linter.style.header false

/-! # Recovering a function from approximate powers of a geometric grid -/

namespace QuantumQueryProblems.ImageSize.Upper

open Real Finset Surjectivity.SmallError
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {B d : ℕ} {ι α : Type} {v : ι → α → ℝ} {s : α → ℕ}

private theorem coeff_error (B : ℕ) :
    (3 : ℝ) ^ (136 * B) * err (140 * B) = err (4 * B) := by
  rw [err, err, show 140 * B = 136 * B + 4 * B by omega, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

private theorem sum_error (B : ℕ) :
    (B : ℝ) * (err (4 * B) + err (4 * B)) ≤ err (2 * B) := by
  have hg (n : ℕ) : (n : ℝ) ≤ 3 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := n)]
  have h : (B : ℝ) * 2 ≤ 3 ^ (2 * B) := by simpa [mul_comm] using hg (2 * B)
  rw [← two_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h (by unfold err; positivity : 0 ≤ err (4 * B))).trans
  rw [err, err, show 4 * B = 2 * B + 2 * B by omega, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

/-- A uniform approximation to the first 88B powers suffices for any
bounded target that vanishes from index B onwards. -/
theorem recover (hB : 0 < B) (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1)
    (hz : ∀ i ≥ B, u i = 0)
    (hp : Surjectivity.Upper.Powers v (fun x => node B (s x)) d (88 * B) (err (140 * B))) :
    ∃ f, Low v d f ∧ ∀ x, |f x - u (s x)| ≤ err (2 * B) := by
  have hi (i : Fin B) :
      ∃ p, Low v d p ∧ ∀ x, |p x - (if s x = i.val then 1 else 0)| ≤
        err (4 * B) + err (4 * B) := by
    obtain ⟨q, hq, he⟩ := layer hB i.isLt.le
    obtain ⟨p, hlow, ha⟩ := hq.apply_powers hp (by unfold err; positivity)
    refine ⟨p, hlow, fun x => ?_⟩
    have h := ha x
    rw [coeff_error] at h
    exact (abs_sub_le _ _ _).trans (add_le_add h (he (s x)))
  choose p hlow he using hi
  refine ⟨_, Low.sum (s := univ) (p := fun i x => u i.val * p i x)
    (fun i _ => (hlow i).scale _), fun x => ?_⟩
  have eid : u (s x) = ∑ i : Fin B, u i.val * (if s x = i.val then 1 else 0) := by
    by_cases hs : s x < B
    · rw [sum_eq_single (⟨s x, hs⟩ : Fin B)]
      · simp
      · intro i _ hne
        have hn : s x ≠ i.val := fun h => hne (Fin.ext h.symm)
        simp [hn]
      · simp
    · rw [hz _ (by omega), eq_comm]
      apply sum_eq_zero
      intro i _
      have hn : s x ≠ i.val := by omega
      simp [hn]
  rw [eid, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ _i : Fin B, (err (4 * B) + err (4 * B)))
  · apply sum_le_sum
    intro i _
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu _)).trans (he i x)
  · simpa [mul_add] using sum_error B

end
end QuantumQueryProblems.ImageSize.Upper
