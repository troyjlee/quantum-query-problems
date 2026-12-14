import QuantumQueryProblems.Surjectivity.SmallError.Outer

set_option linter.style.header false

/-! # Finite degree bounds from the two subset sums -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

open Upper

variable {N R k B u n : ℕ} {t : ℝ}

private theorem full_error (hu : u ≤ B) (ht : 0 ≤ t) (htb : t * B ≤ n) :
    exp (-((48 * n : ℕ) : ℝ) + t * u) ≤ exp (-40 * n) := by
  rw [exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) ht, Nat.cast_nonneg (α := ℝ) n]

/-- Cutoff for the number of selected labels in the large alphabet case. -/
def subsetLimit (N B n : ℕ) : ℕ := ⌈128 * ((N : ℝ) * n / B + n)⌉₊

private theorem cutoff_budget (N B : ℕ) (hn : 1 ≤ n) :
    (subsetLimit N B n : ℝ) ≤ 129 * ((N : ℝ) * n / B + n) := by
  have h : (subsetLimit N B n : ℝ) < 128 * ((N : ℝ) * n / B + n) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn, show 0 ≤ (N : ℝ) * n / B by positivity]

private theorem trunc_error (N : ℕ) (hb : 0 < B) (htb : t * B ≤ n) :
    exp (4 * t * N - (subsetLimit N B n : ℝ) / 2) ≤ exp (-40 * n) := by
  have h : 128 * ((N : ℝ) * n / B + n) ≤ (subsetLimit N B n : ℝ) := Nat.le_ceil _
  have h₁ : t * N ≤ (N : ℝ) * n / B := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left htb (Nat.cast_nonneg (α := ℝ) N)]
  rw [exp_le_exp]
  linarith [show 0 ≤ (N : ℝ) * n / B by positivity, Nat.cast_nonneg (α := ℝ) n]

/-- On small alphabets all subsets may be retained. The inner origin
filter is the only source of degree in the list variables. -/
theorem finite_small (hN : 0 < N) (hk : 1 ≤ k) (hb : k ≤ B) (hr : R ≤ B) :
    let n := budget B k
    (approxDegree N R (err k) : ℝ) ≤ 64 * √(N : ℝ) * √(n : ℝ) := by
  intro n
  have hn : 1 ≤ n := hk.trans (budget_bounds hk hb).1
  obtain ⟨d, q, hq, hd, h₀, he⟩ := integer_filter (show 0 < 48 * n by omega) hN
  apply le_trans _ (hd.trans (Upper.filter_cost N n))
  apply Nat.cast_le.mpr
  apply recover hk hb
  intro j hj
  obtain ⟨t, ht, _, htb, htj⟩ := sample (show 0 < B by omega) j hj
  refine ⟨_, total_low hq t, fun x => ?_⟩
  have h := (small_error x ht h₀ he).trans (full_error hr ht htb)
  rw [htj] at h
  exact h.trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

/-- When the slack is at most B, the multiplicity weights and the size
cutoff add at most 129(Nn/B+n) to the degree. -/
theorem finite_large (hn : 0 < N) (hN : R ≤ N) (hk : 1 ≤ k) (hb : k ≤ B)
    (hs : N - R ≤ B) :
    let n := budget B k
    (approxDegree N R (err k) : ℝ) ≤
      129 * ((N : ℝ) * n / B + n) + 64 * √(N : ℝ) * √(n : ℝ) := by
  intro n
  have hn' : 1 ≤ n := hk.trans (budget_bounds hk hb).1
  obtain ⟨d, q, hq, hd, h₀, he⟩ := integer_filter (show 0 < 48 * n by omega) hn
  have hb' (j : ℕ) (hj : j ≤ N) : |q j| ≤ 1 := by
    by_cases hj' : j = 0
    · simp [hj', h₀]
    exact (he j (by omega) hj).trans (exp_le_one_iff.mpr (by simp))
  have hdeg : approxDegree N R (err k) ≤ subsetLimit N B n + d := by
    apply recover hk hb
    intro j hj
    obtain ⟨t, ht, ht', htb, htj⟩ := sample (show 0 < B by omega) j hj
    refine ⟨_, large_low hq t (subsetLimit N B n), fun x => ?_⟩
    have h := large_error x ht ht' h₀ he
    rw [← Nat.cast_sub hN, htj] at h
    have hl := h.trans (full_error hs ht htb)
    have hc := (cutoff_error x hN ht hb' (subsetLimit N B n)).trans
      (trunc_error N (by omega) htb)
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hc hl)
  apply (Nat.cast_le (α := ℝ) |>.mpr hdeg).trans
  rw [Nat.cast_add]
  exact add_le_add (cutoff_budget N B hn') (hd.trans (Upper.filter_cost N n))

end
end QuantumQueryProblems.Surjectivity.SmallError
