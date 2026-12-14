import QuantumQueryProblems.ImageSize.Lower.Parameters
import QuantumQueryProblems.ImageSize.Lower.WeightedNodes

set_option linter.style.header false
set_option exponentiation.threshold 4096

/-! # The constant-error lower bound for every change of a Boolean profile -/

namespace QuantumQueryProblems.ImageSize

open Real Surjectivity.SmallError

noncomputable section

variable {N R t m k a : ℕ} {g : ℕ → Bool}

namespace Lower

/-- A change at index a+k can be studied with m experimental labels after a
labels have been fixed absent. The center k may be zero. -/
theorem shifted_lower (hN : 2 * R ≤ N) (hR : m + a + 1 ≤ R)
    (hm : 2 ^ 50 * (k + 1) ≤ m) (hs : 2048 * m ≤ N)
    (hc : g (a + k) ≠ g (a + (k + 1))) :
    slackTerm N m (k + 1) / 2 ^ 325 < (approxDegree N R g (1 / 3) : ℝ) := by
  by_contra! hd
  let l := R - (m + a + 1)
  have hr : R = m + (l + a) + 1 := by unfold l; omega
  have hl : N / 2 + l < N := by unfold l; omega
  obtain ⟨b, hb, hsize, hd', hcomp⟩ := block_parameters hm hs hd
  obtain ⟨q, nodes, hq, hu, _, hcard, hn, hw, hw', hcorr⟩ :=
    exists_weighted_nodes k (fun h => g (a + h)) hc
  exact (lt_irrefl _) (profile_from_nodes (g := g) hr hl hm hb hsize hd' hcomp
    hq hu hcard.le hn hw hw' hcorr)

private theorem small_range (hN : 2 * R ≤ N) (hc : Changes R g t)
    (hr : R - (t + 1) < 2 ^ 60) :
    jump N R 0 t ≤ 2 ^ 345 * (approxDegree N R g (1 / 3) : ℝ) := by
  have ht := hc.1
  have ha := accuracy_lower hN hc (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num [err] : (1 : ℝ) / 3 ≤ err 1) le_rfl (by omega)
  let r := R - (t + 1)
  have h : jump N R 0 t ≤ 2 ^ 30 * accuracyTerm N 1 := by
    change slackTerm N r (min (t + 1 + 0) r) ≤ _
    rw [← slack_self]
    apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
      (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
    rw [slack_fourth, mul_pow, slack_fourth]
    have hx : (r : ℝ) * (min (t + 1 + 0) r : ℕ) ≤ 2 ^ 60 * (2 : ℝ) ^ 60 := by
      exact_mod_cast Nat.mul_le_mul hr.le ((min_le_right _ r).trans hr.le)
    simp only [Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (N : ℝ))]
  linarith only [ha, h, Nat.cast_nonneg (α := ℝ) (approxDegree N R g (1 / 3))]

private theorem shift_size {r : ℕ} (hr : 2 ^ 60 ≤ r) (t : ℕ) :
    ∃ m k : ℕ, k ≤ t ∧ 1024 * m ≤ r ∧ 2 ^ 50 * (k + 1) ≤ m ∧
      r ≤ 2 ^ 11 * m ∧ min (t + 1) r ≤ 2 ^ 62 * (k + 1) := by
  let m := r / 1024
  let k := min t (m / 2 ^ 50 - 1)
  refine ⟨m, k, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [k, m] <;> omega

private theorem shift_compare {r : ℕ} (hr : r ≤ 2 ^ 11 * m)
    (ht : min (t + 1) r ≤ 2 ^ 62 * (k + 1)) (N : ℕ) :
    slackTerm N r (min (t + 1) r) ≤ 2 ^ 20 * slackTerm N m (k + 1) := by
  apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
    (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
  rw [slack_fourth, mul_pow, slack_fourth]
  have hx : (r : ℝ) * (min (t + 1) r : ℕ) ≤
      2 ^ 11 * (m : ℝ) * (2 ^ 62 * ((k + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_le_mul hr ht
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (N : ℝ)),
    show (0 : ℝ) ≤ (N : ℝ) ^ 2 * m * ((k + 1 : ℕ) : ℝ) by positivity]

/-- Each change has the predicted cost at error 1/3. For a short remaining
range the two-label restriction suffices. Otherwise shift the change close
enough to zero to absorb the weighted correction terms. -/
theorem constant_lower (hN : 2 * R ≤ N) (hc : Changes R g t) :
    jump N R 0 t ≤ 2 ^ 345 * (approxDegree N R g (1 / 3) : ℝ) := by
  rcases lt_or_ge (R - (t + 1)) (2 ^ 60) with hr | hr
  · exact small_range hN hc hr
  obtain ⟨m, k, hk, hm, hm', hr', ht⟩ := shift_size hr t
  let a := t - k
  have ha : a + k = t := by unfold a; omega
  have hg : g (a + k) ≠ g (a + (k + 1)) := by rw [← Nat.add_assoc, ha]; exact hc.2
  have hs := shifted_lower hN (by omega : m + a + 1 ≤ R) hm' (by omega) hg
  unfold jump
  rw [Nat.add_zero]
  linarith only [hs, shift_compare hr' ht N]

end Lower

end
end QuantumQueryProblems.ImageSize
