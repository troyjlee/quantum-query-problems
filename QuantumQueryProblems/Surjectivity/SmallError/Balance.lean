import QuantumQueryProblems.Surjectivity.SmallError.Finite
import QuantumQueryProblems.Surjectivity.SmallError.Scale

set_option linter.style.header false

/-! # Degree arithmetic at the parameter B -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R B k : ℕ}

/-- The square of the target expression at B is N√(Bk). -/
theorem slack_sq (N B k : ℕ) :
    slackTerm N B k ^ 2 = (N : ℝ) * (√(B : ℝ) * √(k : ℝ)) := by
  apply (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp
  rw [← pow_mul, show 2 * 2 = 4 by decide, slack_fourth, mul_pow, mul_pow,
    sq_sqrt (by positivity), sq_sqrt (by positivity), mul_assoc]

/-- At u = k the slack contribution agrees with the accuracy contribution. -/
theorem slack_self (N k : ℕ) : slackTerm N k k = accuracyTerm N k := by
  apply (sq_eq_sq₀ (by unfold slackTerm; positivity) (by unfold accuracyTerm; positivity)).mp
  rw [slack_sq, ← pow_two, sq_sqrt (by positivity), accuracy_sq]

private theorem inner_degree (N : ℕ) (hk : 1 ≤ k) (hb : k ≤ B) :
    64 * √(N : ℝ) * √(budget B k : ℝ) ≤ 320 * slackTerm N B k := by
  have h := (budget_bounds hk hb).2
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold slackTerm; positivity)
    (by decide : 2 ≠ 0)).mp
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
    mul_pow, slack_sq]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)]

/-- Algebraic control of the two truncation terms. The constraint on B³
is exactly what makes the target degree at most B. -/
theorem truncation_degree (hk : 1 ≤ k) (hb : k ≤ B) (hbN : B ≤ N)
    (hbig : N ^ 2 * k ≤ B ^ 3) :
    (N : ℝ) * budget B k / B + budget B k ≤ 50 * slackTerm N B k := by
  let X := slackTerm N B k
  let L := √(B : ℝ) * √(k : ℝ)
  have hX : 0 ≤ X := by unfold X slackTerm; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hb' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have h₁ : X ≤ B := by
    apply (pow_le_pow_iff_left₀ hX hb'.le (by decide : 4 ≠ 0)).mp
    unfold X
    rw [slack_fourth]
    have h : (N : ℝ) ^ 2 * k ≤ (B : ℝ) ^ 3 := by exact_mod_cast hbig
    linarith [mul_le_mul_of_nonneg_right h hb'.le]
  have h₂ : L ≤ N := by
    apply (pow_le_pow_iff_left₀ hL (Nat.cast_nonneg N) (by decide : 2 ≠ 0)).mp
    unfold L
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sq]
    exact_mod_cast Nat.mul_le_mul hbN (hb.trans hbN)
  have he : X ^ 2 = N * L := slack_sq N B k
  have h₃ : L ≤ X := by
    apply (pow_le_pow_iff_left₀ hL hX (by decide : 2 ≠ 0)).mp
    rw [he, sq]
    exact mul_le_mul_of_nonneg_right h₂ hL
  have h₄ : (budget B k : ℝ) ≤ 25 * L := by
    unfold L
    rw [← mul_assoc]
    exact (budget_bounds hk hb).2
  have h₅ : (N : ℝ) * budget B k / B ≤ 25 * X := by
    rw [div_le_iff₀ hb']
    linarith [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left h₁ hX]
  change _ ≤ 50 * X
  linarith

/-- The finite small-alphabet estimate after bounding the filter degree. -/
theorem balanced_small (hn : 0 < N) (hk : 1 ≤ k) (hb : k ≤ B) (hr : R ≤ B) :
    (approxDegree N R (err k) : ℝ) ≤ 320 * slackTerm N B k :=
  (finite_small hn hk hb hr).trans (inner_degree N hk hb)

/-- Section 8. When B covers the slack and B³ ≥ N²k, both degree
contributions are O(√N (Bk)^(1/4)). -/
theorem balanced_large (hn : 0 < N) (hN : R ≤ N) (hk : 1 ≤ k) (hb : k ≤ B)
    (hbN : B ≤ N) (hs : N - R ≤ B) (hbig : N ^ 2 * k ≤ B ^ 3) :
    (approxDegree N R (err k) : ℝ) ≤ 2 ^ 13 * slackTerm N B k := by
  have h := finite_large hn hN hk hb hs
  dsimp only at h
  linarith [truncation_degree hk hb hbN hbig, inner_degree N hk hb,
    show 0 ≤ slackTerm N B k by unfold slackTerm; positivity]

end
end QuantumQueryProblems.Surjectivity.SmallError
