import QuantumQueryProblems.Surjectivity.SmallError.Balance

set_option linter.style.header false

/-! # Choosing the geometric grid for every range size -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R k : ℕ}

/-- The crossover parameter lies between the error index and the list length. -/
theorem alphabet_bounds (hkN : k ≤ N) :
    (k : ℝ) ≤ alphabetTerm N k ∧ alphabetTerm N k ≤ N := by
  have ha : 0 ≤ alphabetTerm N k := by unfold alphabetTerm; positivity
  have h := pow_le_pow_left₀ (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hkN) 2
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) ha (by decide : 3 ≠ 0)).mp
    rw [alphabet_cube, pow_succ (k : ℝ) 2]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · apply (pow_le_pow_iff_left₀ ha (by positivity) (by decide : 3 ≠ 0)).mp
    rw [alphabet_cube, pow_succ (N : ℝ) 2]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkN) (by positivity)

/-- Enlarging the alphabet by a factor of two increases the first term by at most two. -/
theorem alphabet_mono (h : N ≤ 2 * R) (k : ℕ) :
    alphabetTerm N k ≤ 2 * alphabetTerm R k := by
  apply (pow_le_pow_iff_left₀ (by unfold alphabetTerm; positivity)
    (by unfold alphabetTerm; positivity) (by decide : 3 ≠ 0)).mp
  rw [alphabet_cube, mul_pow, alphabet_cube]
  have he := pow_le_pow_left₀ (by positivity) (show (N : ℝ) ≤ 2 * R by exact_mod_cast h) 2
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) k),
    show 0 ≤ (R : ℝ) ^ 2 * k by positivity]

private theorem rounding (hk : 1 ≤ k) (hkN : k ≤ N) :
    slackTerm N ⌈alphabetTerm N k⌉₊ k ≤ 2 * alphabetTerm N k := by
  let a := alphabetTerm N k
  have h : 1 ≤ a := (show 1 ≤ (k : ℝ) by exact_mod_cast hk).trans (alphabet_bounds hkN).1
  have he : a ^ 3 = (N : ℝ) ^ 2 * k := alphabet_cube N k
  have hc : (⌈a⌉₊ : ℝ) ≤ 16 * a := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a by linarith)]
  change slackTerm N ⌈a⌉₊ k ≤ 2 * a
  apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity) (by positivity)
    (by decide : 4 ≠ 0)).mp
  rw [slack_fourth, mul_pow]
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ a ^ 3 by positivity),
    congrArg (fun z : ℝ => z * (⌈a⌉₊ : ℝ)) he]

private theorem small_case (hn : 0 < N) (hk : 1 ≤ k) (h : 2 * R ≤ N) :
    (approxDegree N R (err k) : ℝ) ≤ 2 ^ 15 * errorScale N R k := by
  have hu := balanced_small hn hk (le_max_right R k) (le_max_left R k)
  have he := slack_self N k
  unfold errorScale
  rw [min_eq_right (show R ≤ N - R by omega)]
  have ha : 0 ≤ alphabetTerm R k := by unfold alphabetTerm; positivity
  have hb : 0 ≤ slackTerm N R k := by unfold slackTerm; positivity
  have hc : 0 ≤ accuracyTerm N k := by unfold accuracyTerm; positivity
  rcases le_total R k with h' | h'
  · rw [max_eq_right h', he] at hu
    linarith
  · rw [max_eq_left h'] at hu
    linarith

private theorem large_case (hn : 0 < N) (hN : R ≤ N) (hk : 1 ≤ k)
    (hkN : k ≤ N) (h : N ≤ 2 * R) :
    (approxDegree N R (err k) : ℝ) ≤ 2 ^ 15 * errorScale N R k := by
  let B := max (N - R) ⌈alphabetTerm N k⌉₊
  have hs : N - R ≤ B := le_max_left _ _
  have h₁ : alphabetTerm N k ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hb : k ≤ B := Nat.cast_le (α := ℝ) |>.mp ((alphabet_bounds hkN).1.trans h₁)
  have hbN : B ≤ N := max_le (Nat.sub_le _ _) (Nat.ceil_le.mpr (alphabet_bounds hkN).2)
  have hbig : N ^ 2 * k ≤ B ^ 3 := by
    have he := pow_le_pow_left₀ (by unfold alphabetTerm; positivity) h₁ 3
    rw [alphabet_cube] at he
    exact_mod_cast he
  have hu := balanced_large hn hN hk hb hbN hs hbig
  have ha : 0 ≤ alphabetTerm R k := by unfold alphabetTerm; positivity
  have hb' : 0 ≤ slackTerm N (N - R) k := by unfold slackTerm; positivity
  have hc : 0 ≤ accuracyTerm N k := by unfold accuracyTerm; positivity
  unfold errorScale
  rw [min_eq_left (show N - R ≤ R by omega)]
  unfold B at hu
  rcases le_total (N - R) ⌈alphabetTerm N k⌉₊ with h' | h'
  · rw [max_eq_right h'] at hu
    linarith [rounding hk hkN, alphabet_mono h k]
  · rw [max_eq_left h'] at hu
    linarith

/-- Section 8. Uniform upper bound on the minimum degree for accuracy 3^(-k). -/
theorem discrete_upper (hR : 2 ≤ R) (hN : R ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    (approxDegree N R (err k) : ℝ) ≤ 2 ^ 15 * errorScale N R k := by
  have hn := (show 0 < 2 by decide).trans_le (hR.trans hN)
  rcases le_total (2 * R) N with h | h
  · exact small_case hn hk h
  · exact large_case hn hN hk hkN h

end
end QuantumQueryProblems.Surjectivity.SmallError
