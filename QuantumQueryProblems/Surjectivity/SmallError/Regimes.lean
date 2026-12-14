import QuantumQueryProblems.Surjectivity.SmallError.Tight

set_option linter.style.header false

/-! # Which terms dominate the smaller-error scale -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R k : ℕ} {ε : ℝ}

private theorem max_alphabet (R k : ℕ) : alphabetTerm R k ≤ (max R k : ℕ) := by
  apply (pow_le_pow_iff_left₀ (by unfold alphabetTerm; positivity)
    (by positivity) (by decide : 3 ≠ 0)).mp
  rw [alphabet_cube, pow_succ ((max R k : ℕ) : ℝ) 2]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (le_max_left R k)) 2)
    (Nat.cast_le.mpr (le_max_right R k)) (by positivity) (by positivity)

/-- For R ≤ N/2 the last two terms suffice. The first term is at most
the larger of the two. -/
theorem small_scale (h : 2 * R ≤ N) (k : ℕ) :
    let S := slackTerm N R k + accuracyTerm N k
    S ≤ errorScale N R k ∧ errorScale N R k ≤ 2 * S := by
  intro S
  have he := slack_self N k
  have h₁ : alphabetTerm R k ≤ slackTerm N (max R k) k := by
    apply (pow_le_pow_iff_left₀ (by unfold alphabetTerm; positivity)
      (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
    rw [pow_succ, alphabet_cube, slack_fourth, mul_right_comm _ ((max R k : ℕ) : ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (show R ≤ N by omega)) 2)
      (by positivity)) (max_alphabet R k) (by unfold alphabetTerm; positivity) (by positivity)
  have ha : 0 ≤ alphabetTerm R k := by unfold alphabetTerm; positivity
  have hb : 0 ≤ slackTerm N R k := by unfold slackTerm; positivity
  have hc : 0 ≤ accuracyTerm N k := by unfold accuracyTerm; positivity
  unfold S errorScale
  rw [min_eq_right (show R ≤ N - R by omega)]
  rcases le_total R k with h' | h'
  · rw [max_eq_right h', he] at h₁
    constructor <;> linarith
  · rw [max_eq_left h'] at h₁
    constructor <;> linarith

/-- Comparing u to the transition value N^(2/3) k^(1/3) compares the
slack contribution with that value. -/
theorem below_transition {u : ℕ} (h : (u : ℝ) ≤ alphabetTerm N k) :
    slackTerm N u k ≤ alphabetTerm N k := by
  apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
    (by unfold alphabetTerm; positivity) (by decide : 4 ≠ 0)).mp
  rw [slack_fourth, pow_succ (alphabetTerm N k) 3, alphabet_cube, mul_right_comm _ (u : ℝ)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem accuracy_le (hkN : k ≤ N) : accuracyTerm N k ≤ alphabetTerm N k := by
  rw [← slack_self]
  exact below_transition (alphabet_bounds hkN).1

/-- For R ≥ N/2 the accuracy term is absorbed by the alphabet term.
Replacing R by N in that term costs at most a factor of two. -/
theorem large_scale (hN : R ≤ N) (hr : N ≤ 2 * R) (hkN : k ≤ N) :
    let S := alphabetTerm N k + slackTerm N (N - R) k
    S ≤ 2 * errorScale N R k ∧ errorScale N R k ≤ 2 * S := by
  intro S
  have ha : alphabetTerm R k ≤ alphabetTerm N k := by
    unfold alphabetTerm
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr hN) (by norm_num)) (by positivity)
  have hb : 0 ≤ slackTerm N (N - R) k := by unfold slackTerm; positivity
  have hc : 0 ≤ accuracyTerm N k := by unfold accuracyTerm; positivity
  unfold S errorScale
  rw [min_eq_left (show N - R ≤ R by omega)]
  constructor <;> linarith [accuracy_le hkN, alphabet_mono hr k]

/-- For an alphabet within N^(2/3) k^(1/3) of N, the degree has order
N^(2/3) k^(1/3). This includes the square case at every positive error
up through 1/3. -/
theorem near_square (hR : 2 ≤ R) (hN : R ≤ N) (hr : N ≤ 2 * R)
    (he : 0 < ε) (he' : ε ≤ 1 / 3)
    (hs : ((N - R : ℕ) : ℝ) ≤ alphabetTerm N (errorIndex N ε)) :
    let A := alphabetTerm N (errorIndex N ε)
    A / 2 ^ 50 ≤ (approxDegree N R ε : ℝ) ∧ (approxDegree N R ε : ℝ) ≤ 2 ^ 18 * A := by
  intro A
  have hkN : errorIndex N ε ≤ N := min_le_left _ _
  obtain ⟨hl, hu⟩ := approxDegree_small_error hR hN he he'
  obtain ⟨h₁, h₂⟩ := large_scale hN hr hkN
  have hb : 0 ≤ slackTerm N (N - R) (errorIndex N ε) := by unfold slackTerm; positivity
  unfold A
  constructor <;> linarith [below_transition hs]

end
end QuantumQueryProblems.Surjectivity.SmallError
