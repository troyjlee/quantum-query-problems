import QuantumQueryProblems.Surjectivity.Upper.Outer
import QuantumQueryProblems.Surjectivity.Upper.Weights

set_option linter.style.header false

/-! # Explicit degree costs for the two alphabet regimes -/

namespace QuantumQueryProblems.Surjectivity.Upper

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R k u : ℕ} {t : ℝ}

/-- The degree bound for the inner filter at error parameter 48k. -/
theorem filter_cost (n k : ℕ) :
    9 * √(n : ℝ) * √((48 * k : ℕ) : ℝ) ≤ 64 * √(n : ℝ) * √(k : ℝ) := by
  have h : √(48 : ℝ) ≤ 7 := by rw [sqrt_le_iff]; norm_num
  push_cast
  rw [sqrt_mul (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right h
    (show 0 ≤ √(n : ℝ) * √(k : ℝ) by positivity),
    show 0 ≤ √(n : ℝ) * √(k : ℝ) by positivity]

private theorem filter_error (ht : 0 ≤ t) (htk : t * k ≤ 8) (hu : u ≤ k ^ 2) :
    exp (-((48 * k : ℕ) : ℝ) + t * u) ≤ exp (-40 * k) := by
  rw [exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show (u : ℝ) ≤ (k : ℝ) ^ 2 by exact_mod_cast hu) ht,
    mul_le_mul_of_nonneg_right htk (Nat.cast_nonneg (α := ℝ) k)]

/-- For R ≤ k² the constant weights give degree at most 64√(Nk). -/
theorem small_upper (hn : 0 < N) (hk : 0 < k) (hr : R ≤ k ^ 2) :
    (approxDegree N R (1 / 3) : ℝ) ≤ 64 * √(N : ℝ) * √(k : ℝ) := by
  obtain ⟨d, q, hq, hd, h₀, hb⟩ := integer_filter (show 0 < 48 * k by positivity) hn
  apply le_trans _ (hd.trans (filter_cost N k))
  apply Nat.cast_le.mpr
  apply outer hk
  intro j hj
  obtain ⟨t, ht, _, htk, he⟩ := sampling hk j hj
  refine ⟨_, total_low hq t, fun x => ?_⟩
  have h := (small_error x ht h₀ hb).trans (filter_error ht htk hr)
  rw [he, ← pow_mul, Nat.mul_comm, pow_mul] at h
  exact h.trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

/-- Degree cutoff used with the multiplicity correction. -/
def cutoff (N k : ℕ) : ℕ := ⌈128 * ((N : ℝ) / k + k)⌉₊

private theorem cutoff_cost (N : ℕ) (hk : 0 < k) :
    (cutoff N k : ℝ) ≤ 129 * ((N : ℝ) / k + k) := by
  have h : (cutoff N k : ℝ) < 128 * ((N : ℝ) / k + k) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith [show 1 ≤ (k : ℝ) by exact_mod_cast hk, show 0 ≤ (N : ℝ) / k by positivity]

private theorem cutoff_exp (N : ℕ) (hk : 0 < k) (htk : t * k ≤ 8) :
    exp (4 * t * N - (cutoff N k : ℝ) / 2) ≤ exp (-40 * k) := by
  have h : 128 * ((N : ℝ) / k + k) ≤ (cutoff N k : ℝ) := Nat.le_ceil _
  have h₁ : t * N ≤ 8 * ((N : ℝ) / k) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right htk (Nat.cast_nonneg (α := ℝ) N)]
  rw [exp_le_exp]
  linarith [show 0 ≤ (N : ℝ) / k by positivity, Nat.cast_nonneg (α := ℝ) k]

/-- For N-R ≤ k² the truncated construction costs a further
129(N/k+k) degrees. -/
theorem large_upper (hn : 0 < N) (hN : R ≤ N) (hk : 0 < k) (hs : N - R ≤ k ^ 2) :
    (approxDegree N R (1 / 3) : ℝ) ≤
      129 * ((N : ℝ) / k + k) + 64 * √(N : ℝ) * √(k : ℝ) := by
  obtain ⟨d, q, hq, hd, h₀, hb⟩ := integer_filter (show 0 < 48 * k by positivity) hn
  have hb' (j : ℕ) (hj : j ≤ N) : |q j| ≤ 1 := by
    by_cases hj' : j = 0
    · simp [hj', h₀]
    exact (hb j (by omega) hj).trans (exp_le_one_iff.mpr (by simp))
  have hdeg : approxDegree N R (1 / 3) ≤ cutoff N k + d := by
    apply outer hk
    intro j hj
    obtain ⟨t, ht, ht', htk, he⟩ := sampling hk j hj
    refine ⟨_, large_low hq t (cutoff N k), fun x => ?_⟩
    have h := large_error x ht ht' h₀ hb
    rw [← Nat.cast_sub hN, he, ← pow_mul, Nat.mul_comm j, pow_mul] at h
    have hl := h.trans (filter_error ht htk hs)
    have hc := (cutoff_error x hN ht hb' (cutoff N k)).trans (cutoff_exp N hk htk)
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hc hl)
  apply (Nat.cast_le (α := ℝ) |>.mpr hdeg).trans
  rw [Nat.cast_add]
  exact add_le_add (cutoff_cost N hk) (hd.trans (filter_cost N k))

end
end QuantumQueryProblems.Surjectivity.Upper
