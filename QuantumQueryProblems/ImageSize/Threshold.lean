import QuantumQueryProblems.ImageSize.Upper

set_option linter.style.header false

/-! # A tight range for thresholds at smaller errors

Once the accuracy index reaches the allowed number of missing labels, a
surjectivity restriction and the layer construction have the same order.
The result includes exact approximation.
-/

namespace QuantumQueryProblems.ImageSize

open Surjectivity.SmallError

noncomputable section

variable {N R t k : ℕ} {ε : ℝ}

/-- Base-three accuracy index capped by the length, also defined at zero error. -/
def accuracyIndex (N : ℕ) (ε : ℝ) : ℕ :=
  if ε = 0 then N else Surjectivity.errorIndex N ε

/-- The small-error scale √N · ((R+1+k)k)^(1/4). -/
def accuracyScale (N R k : ℕ) : ℝ := slackTerm N (R + 1 + k) k

theorem accuracy_bracket (hn : 1 ≤ N) (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) :
    let k := accuracyIndex N ε
    1 ≤ k ∧ k ≤ N ∧ ε ≤ err k ∧ (k = N ∨ err (k + 1) ≤ ε) := by
  rcases he.eq_or_lt with hz | hp
  · subst ε
    simp [accuracyIndex, hn, err]
  · simp only [accuracyIndex, ite_eq_right hp.ne']
    exact bracket hn hp he'

private theorem scale_le (hN : 2 * R ≤ N) (ht : t + 1 < R) (htk : t ≤ k)
    (hk : 1 ≤ k) :
    accuracyScale N R k ≤ 2 * Surjectivity.errorScale N (R - t) k := by
  have h₀ : 0 ≤ alphabetTerm (R - t) k := by unfold alphabetTerm; positivity
  have h₁ : 0 ≤ slackTerm N (R - t) k := by unfold slackTerm; positivity
  have h₂ : 0 ≤ accuracyTerm N k := by unfold accuracyTerm; positivity
  have h : accuracyScale N R k ≤ 2 * slackTerm N (max (R - t) k) k := by
    unfold accuracyScale
    apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
      (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
    rw [slack_fourth, mul_pow, slack_fourth]
    have hr : ((R + 1 + k : ℕ) : ℝ) ≤ 16 * (max (R - t) k : ℕ) := by
      exact_mod_cast (show R + 1 + k ≤ 16 * max (R - t) k by omega)
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ (N : ℝ) ^ 2 * k by positivity)]
  unfold Surjectivity.errorScale
  rw [min_eq_right (show R - t ≤ N - (R - t) by omega)]
  rcases le_total (R - t) k with hh | hh
  · rw [max_eq_right hh, slack_self] at h
    linarith
  · rw [max_eq_left hh] at h
    linarith

private theorem next_scale (N R : ℕ) (hk : 1 ≤ k) :
    slackTerm N (R + 1 + (k + 1)) (k + 1) ≤ 2 * accuracyScale N R k := by
  unfold accuracyScale
  apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
    (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
  rw [slack_fourth, mul_pow, slack_fourth]
  have ha : ((R + 1 + (k + 1) : ℕ) : ℝ) ≤ 8 * ((R + 1 + k : ℕ) : ℝ) := by
    exact_mod_cast (show R + 1 + (k + 1) ≤ 8 * (R + 1 + k) by omega)
  have hb : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show k + 1 ≤ 2 * k by omega)
  have h := mul_le_mul (mul_le_mul_of_nonneg_left ha (sq_nonneg (N : ℝ))) hb
    (by positivity) (by positivity)
  linarith

/-- For every choice of t and every accuracy level k with t ≤ k ≤ N,
the two degree bounds match at error 3^(−k). -/
theorem threshold_grid_tight (hN : 2 * R ≤ N) (ht : t + 1 < R)
    (hk : 1 ≤ k) (hkN : k ≤ N) (htk : t ≤ k) :
    accuracyScale N R k / 2 ^ 50 ≤ (approxDegree N R (threshold t) (err k) : ℝ) ∧
    (approxDegree N R (threshold t) (err k) : ℝ) ≤ 2 ^ 17 * accuracyScale N R k := by
  have hn : 0 < N := by omega
  have he : 0 ≤ err k := by unfold err; positivity
  have hl := (discrete_lower (by omega : 2 ≤ R - t) (by omega : R - t ≤ N) hk hkN).trans
    (Nat.cast_le.mpr (threshold_lower hn (by omega : t < R) he))
  have hu := (Nat.cast_le.mpr (threshold_upper_missing N R
    (show t < k + 1 by omega) (err_anti (by omega : k ≤ 2 * (k + 1))))).trans
      (Upper.cost_le hn _ (by omega))
  constructor
  · linarith [scale_le hN ht htk hk]
  · linarith [next_scale N R hk]

/-- Tight degree bounds at every error whose capped base-three accuracy
index reaches the threshold. The constants do not depend on any parameter. -/
theorem threshold_tight (hN : 2 * R ≤ N) (ht : t + 1 < R)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) (htk : t ≤ accuracyIndex N ε) :
    let k := accuracyIndex N ε
    accuracyScale N R k / 2 ^ 50 ≤ (approxDegree N R (threshold t) ε : ℝ) ∧
    (approxDegree N R (threshold t) ε : ℝ) ≤ 2 ^ 17 * accuracyScale N R k := by
  intro k
  have hn : 0 < N := by omega
  obtain ⟨hk, hkN, hlo, hhi⟩ := accuracy_bracket hn he he'
  refine ⟨(threshold_grid_tight hN ht hk hkN htk).1.trans
    (Nat.cast_le.mpr (approxDegree_antitone N R (threshold t) he hlo)), ?_⟩
  rcases hhi with hs | hs
  · have heq : k = N := hs
    rw [heq]
    have hscale : (N : ℝ) ≤ accuracyScale N R N := by
      apply (pow_le_pow_iff_left₀ (by positivity)
        (by unfold accuracyScale slackTerm; positivity) (by decide : 4 ≠ 0)).mp
      rw [accuracyScale, slack_fourth]
      have hm : (N : ℝ) ≤ ((R + 1 + N : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (N : ℝ) ^ 3 by positivity)]
    have h := (Nat.cast_le.mpr (exact_bound N R (threshold t) he) :
      (approxDegree N R (threshold t) ε : ℝ) ≤ N)
    linarith [Nat.cast_nonneg (α := ℝ) N]
  · have hu := (Nat.cast_le.mpr (threshold_upper_missing N R
      (show t < k + 1 by omega) ((err_anti (by omega : k + 1 ≤ 2 * (k + 1))).trans hs))).trans
        (Upper.cost_le hn _ (by omega))
    linarith [next_scale N R hk]

end
end QuantumQueryProblems.ImageSize
