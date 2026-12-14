import QuantumQueryProblems.Surjectivity.SmallError.Filter

set_option linter.style.header false

/-! # The outer polynomial and its coefficient norm, equation (8) -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

open Polynomial

variable {n k B : ℕ} {A : ℝ} {f : ℝ → ℝ}

/-- Collect like powers. The triangle inequality bounds the coefficient
norm by the cost of the original finite expansion. -/
theorem Expansion.polynomial (h : Expansion n A f) :
    ∃ Q : ℝ[X], Q.natDegree ≤ n ∧
      (∑ j ∈ range (Q.natDegree + 1), |Q.coeff j|) ≤ A ∧ ∀ y, Q.eval y = f y := by
  classical
  obtain ⟨I, inst, e, c, he, hc, hf⟩ := h
  let p (i : I) := monomial (e i) (c i)
  let Q := ∑ i, p i
  refine ⟨Q, natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_monomial_le _).trans (he i)), ?_, ?_⟩
  · apply le_trans _ hc
    apply le_trans (b := ∑ j ∈ range (Q.natDegree + 1), ∑ i, |(p i).coeff j|)
    · apply sum_le_sum
      intro j _
      unfold Q
      rw [finsetSum_coeff]
      exact abs_sum_le_sum_abs _ _
    · rw [sum_comm]
      apply sum_le_sum
      intro i _
      have h₁ (j : ℕ) : |(p i).coeff j| = if e i = j then |c i| else 0 := by
        unfold p
        rw [coeff_monomial]
        split <;> simp
      simp only [h₁, sum_ite_eq]
      split
      · exact le_rfl
      · exact abs_nonneg _
  · intro y
    simp only [Q, p, eval_finsetSum, eval_monomial, hf]

/-- Section 8, equation (8). The geometric-grid polynomial has degree
at most 25√(Bk), error at most exp(-2k), and coefficient sum at most
exp(175√(Bk)), simultaneously for all positive integer grid indices. -/
theorem outer_polynomial (hk : 1 ≤ k) (hb : k ≤ B) :
    ∃ Q : ℝ[X], Q.eval 1 = 1 ∧
      (∀ h : ℕ, 0 < h → |Q.eval (exp (-((h : ℝ) / B)))| ≤ exp (-2 * k)) ∧
      (Q.natDegree : ℝ) ≤ 25 * √((B : ℝ) * k) ∧
      (∑ j ∈ range (Q.natDegree + 1), |Q.coeff j|) ≤ exp (175 * √((B : ℝ) * k)) := by
  obtain ⟨f, hf, h₁, hz⟩ := geometric_filter hk hb
  obtain ⟨Q, hd, hc, he⟩ := hf.polynomial
  have hsize := (budget_bounds hk hb).2
  refine ⟨Q, (he 1).trans h₁, ?_, ?_, ?_⟩
  · intro h hh
    rw [he]
    apply (hz h hh).trans
    have h₀ : 1 / 3 ≤ exp (-1) := by
      rw [one_div, exp_neg]
      exact (inv_le_inv₀ (by norm_num) (exp_pos _)).mpr exp_one_lt_three.le
    apply (pow_le_pow_left₀ (by norm_num) h₀ (2 * k)).trans
    rw [← exp_nat_mul]
    push_cast
    exact le_of_eq (by congr 1; ring)
  · rw [sqrt_mul (by positivity), ← mul_assoc]
    exact (Nat.cast_le.mpr hd).trans hsize
  · apply hc.trans
    have hh : 8 ≤ exp 7 := by linarith [add_one_le_exp 7]
    apply (pow_le_pow_left₀ (by norm_num) hh (budget B k)).trans
    rw [← exp_nat_mul, exp_le_exp, sqrt_mul (by positivity)]
    linarith

end
end QuantumQueryProblems.Surjectivity.SmallError
