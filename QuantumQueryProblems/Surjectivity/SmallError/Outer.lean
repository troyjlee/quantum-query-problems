import QuantumQueryProblems.Surjectivity.SmallError.Filter

set_option linter.style.header false

/-! # Controlling both sources of approximation error -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

open Upper

variable {N R k B n d : ℕ}

/-- The parameter for the j-th sample. This bound is uniform in the
number of missing labels. -/
theorem sample (hb : 0 < B) (j : ℕ) (hj : j ≤ n) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * B ≤ n ∧
      ∀ h : ℕ, (1 - t) ^ h = node B h ^ j := by
  obtain ⟨h₁, h₂⟩ := node_mem B j
  refine ⟨1 - node B j, sub_nonneg.mpr h₂, sub_le_self _ h₁, ?_, ?_⟩
  · have h : 1 - node B j ≤ (j : ℝ) / B := by
      unfold node
      linarith [add_one_le_exp (-((j : ℝ) / B))]
    exact ((le_div_iff₀ (by positivity)).mp h).trans (Nat.cast_le.mpr hj)
  · intro h
    rw [sub_sub_cancel, node_pow]

private theorem amplified_error (n : ℕ) :
    (8 : ℝ) ^ n * (2 * exp (-40 * n)) ≤ 2 * err (2 * n) := by
  have he : 8 * exp (-40) ≤ (1 / 3 : ℝ) ^ 2 := by
    have h : 72 ≤ exp 40 := by
      have h₁ : 9 ≤ exp 8 := by linarith [add_one_le_exp 8]
      have h₂ : (9 : ℝ) ^ 2 ≤ exp (8 + 8) := by
        rw [exp_add, ← sq]
        exact pow_le_pow_left₀ (by norm_num) h₁ 2
      linarith [exp_le_exp.mpr (by norm_num : (8 : ℝ) + 8 ≤ 40)]
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith
  rw [mul_comm (-40 : ℝ), exp_nat_mul, mul_left_comm, ← mul_pow, err, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he n) (by norm_num)

private theorem error_budget (hk : 1 ≤ k) (hn : k ≤ n) :
    (8 : ℝ) ^ n * (2 * exp (-40 * n)) + err (2 * k) ≤ err k := by
  have h : err (k + k) ≤ err (k + 1) := err_anti (by omega)
  rw [show err (k + 1) = err k * (1 / 3) by rw [err, err, pow_succ],
    ← two_mul] at h
  linarith [amplified_error n, err_anti (show 2 * k ≤ 2 * n by omega)]

/-- Combining estimates of powers on the geometric grid gives error
3^(-k) on lists. The degree in the list indicators is unchanged. -/
theorem recover (hk : 1 ≤ k) (hb : k ≤ B)
    (h : Powers ind (fun x : Fin N → Fin R => node B (missing x))
      d (budget B k) (2 * exp (-40 * (budget B k : ℝ)))) :
    approxDegree N R (err k) ≤ d := by
  obtain ⟨Q, hQ, h₁, hz⟩ := geometric_filter hk hb
  obtain ⟨p, hp, he⟩ := hQ.apply_powers h (by positivity)
  apply approxDegree_le hp
  intro x
  have hbit : |Q (node B (missing x)) - QuantumQueryComplexity.bit (surjFun x)| ≤
      err (2 * k) := by
    by_cases h₀ : missing x = 0
    · rw [h₀, node_zero, h₁, (missing_zero x).mp h₀]
      change |(1 : ℝ) - 1| ≤ _
      rw [sub_self, abs_zero]
      unfold err
      positivity
    · rw [Bool.eq_false_iff.mpr (mt (missing_zero x).mpr h₀)]
      change |Q (node B (missing x)) - 0| ≤ _
      rw [sub_zero]
      exact hz _ (Nat.pos_of_ne_zero h₀)
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (he x) hbit).trans (error_budget hk (budget_bounds hk hb).1))

end
end QuantumQueryProblems.Surjectivity.SmallError
