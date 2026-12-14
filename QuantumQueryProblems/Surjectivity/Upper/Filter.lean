import QuantumQueryProblems.Surjectivity.Upper.Zeros
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false

/-! # An exponentially accurate polynomial for the origin on an integer grid -/

namespace QuantumQueryProblems.Surjectivity.Upper

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {M N : ℕ}

private theorem damping (hm : 0 < M) (h : M ≤ N) :
    ∃ g : ℕ → ℝ, Low arg (M * order N M) g ∧ g 0 = 1 ∧
      ∀ j, M ≤ j → j ≤ N → |g j| ≤ exp (-(M : ℝ)) := by
  let d := order N M
  let a : ℝ := 1 + (M : ℝ) / N
  let b := cheb d a
  have hn : 0 < (N : ℝ) := by exact_mod_cast (hm.trans_le h)
  have h₁ : 4 ≤ (d : ℝ) ^ 2 * ((M : ℝ) / N) := by
    rw [← mul_div_assoc, le_div_iff₀ hn]
    exact (order_bounds hm h).2.2
  have hb : 5 ≤ b := by
    have h₂ := cheb_growth d (show 0 ≤ (M : ℝ) / N by positivity)
    unfold b a
    linarith
  have hb' : 0 < b := by linarith
  let g (j : ℕ) := b⁻¹ * cheb d (a - (1 / (N : ℝ)) * j)
  have hg : Low arg d g :=
    (cheb_low ((Low.const 1 a).sub ((Low.coord arg ()).scale (1 / (N : ℝ)))) d).scale b⁻¹
  refine ⟨_, power_low hg M, ?_, ?_⟩
  · have he : g 0 = 1 := by
      simp only [g, Nat.cast_zero, mul_zero, sub_zero]
      exact inv_mul_cancel₀ hb'.ne'
    simp [he]
  · intro j hj hj'
    have h₂ : (M : ℝ) / N ≤ 1 / (N : ℝ) * j := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hj) hn.le
    have h₃ : 1 / (N : ℝ) * j ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn, one_mul]
      exact_mod_cast hj'
    have hx : |a - 1 / (N : ℝ) * j| ≤ 1 := by
      unfold a
      rw [abs_le]
      constructor <;> linarith [show 0 ≤ (M : ℝ) / N by positivity]
    have he : |g j| ≤ exp (-1) := by
      unfold g
      rw [abs_mul, abs_of_pos (inv_pos.mpr hb'), exp_neg]
      apply (mul_le_of_le_one_right (by positivity) (cheb_unit d hx)).trans
      exact (inv_le_inv₀ hb' (exp_pos 1)).mpr (by linarith [exp_one_lt_three])
    rw [abs_pow, show -(M : ℝ) = M * (-1 : ℝ) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) he M

/-- Section 5. A polynomial equal to one at zero and at most exp(-M)
in absolute value on 1 through N. Its degree is at most 9√(NM). -/
theorem integer_filter (hm : 0 < M) (hn : 0 < N) :
    ∃ (d : ℕ) (q : ℕ → ℝ), Low arg d q ∧ (d : ℝ) ≤ 9 * √(N : ℝ) * √(M : ℝ) ∧
      q 0 = 1 ∧ ∀ j, 0 < j → j ≤ N → |q j| ≤ exp (-(M : ℝ)) := by
  by_cases h : M ≤ N
  · obtain ⟨d, f, hf, hd, h₀, hz, hb⟩ := initial_zeros h
    obtain ⟨g, hg, hg₀, hgb⟩ := damping hm h
    refine ⟨_, _, hf.mul hg, ?_, by simp [h₀, hg₀], ?_⟩
    · have h₁ := mul_le_mul_of_nonneg_right (order_bounds hm h).2.1 (sqrt_nonneg (M : ℝ))
      rw [mul_assoc, ← pow_two, sq_sqrt (by positivity)] at h₁
      push_cast
      linarith
    · intro j hj hj'
      by_cases h' : j ≤ M
      · rw [hz j hj h', zero_mul, abs_zero]
        exact (exp_pos _).le
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb j hj')).trans (hgb j (by omega) hj')
  · obtain ⟨d, f, hf, hd, h₀, hz, _⟩ := initial_zeros (le_refl N)
    refine ⟨d, f, hf, hd.trans ?_, h₀, ?_⟩
    · have h' : √(N : ℝ) ≤ √(M : ℝ) :=
        sqrt_le_sqrt (by exact_mod_cast (le_of_not_ge h))
      gcongr
      norm_num
    · intro j hj hj'
      rw [hz j hj hj', abs_zero]
      exact (exp_pos _).le

end
end QuantumQueryProblems.Surjectivity.Upper
