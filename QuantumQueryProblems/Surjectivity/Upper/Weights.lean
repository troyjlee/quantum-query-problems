import QuantumQueryProblems.Surjectivity.Upper.SubsetDegree

set_option linter.style.header false

/-! # The two choices of weights in the generating function -/

namespace QuantumQueryProblems.Surjectivity.Upper

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R M J : ℕ} {q : ℕ → ℝ} {t : ℝ}

/-- The weight for a large alphabet. Singletons have zero weight. -/
def weight (t : ℝ) (j : ℕ) : ℝ := t * (j - 1 : ℝ)

/-- The small-alphabet construction only pays for the number of labels. -/
theorem small_error (x : Fin N → Fin R) (ht : 0 ≤ t)
    (hq : q 0 = 1) (hb : ∀ j, 0 < j → j ≤ N → |q j| ≤ exp (-(M : ℝ))) :
    |total (occ x) (fun _ => -t) q univ 0 - (1 - t) ^ missing x| ≤
      exp (-(M : ℝ) + t * R) := by
  have h : 1 + |-t| ≤ exp t := by
    rw [abs_neg, abs_of_nonneg ht, add_comm]
    exact add_one_le_exp _
  have hz : |1 + -t| ≤ exp t := by
    apply (abs_add_le _ _).trans
    simpa using h
  have he := total_error (occ x) (fun _ => -t) (fun _ => t) hq hb hz
    (fun _ _ => h) univ 0 (by simp [sum_occ])
  simpa [constant_eq, sub_eq_add_neg, mul_comm] using he

private theorem occ_sum_real (x : Fin N → Fin R) : ∑ i, (occ x i : ℝ) = N := by
  exact_mod_cast sum_occ x

/-- For a large alphabet the exponent only pays for N-R. Each missing
label cancels one unit of excess multiplicity. -/
theorem large_error (x : Fin N → Fin R) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : q 0 = 1) (hb : ∀ j, 0 < j → j ≤ N → |q j| ≤ exp (-(M : ℝ))) :
    |total (occ x) (weight t) q univ 0 - (1 - t) ^ missing x| ≤
      exp (-(M : ℝ) + t * ((N : ℝ) - R)) := by
  have hz : |1 + weight t 0| ≤ exp (weight t 0) := by
    rw [abs_of_nonneg (by simp [weight]; linarith), add_comm]
    exact add_one_le_exp _
  have hw (j : ℕ) (hj : 0 < j) : 1 + |weight t j| ≤ exp (weight t j) := by
    have h : 1 ≤ (j : ℝ) := by exact_mod_cast hj
    rw [weight, abs_of_nonneg (mul_nonneg ht (sub_nonneg.mpr h)), add_comm]
    exact add_one_le_exp _
  have he := total_error (occ x) (weight t) (weight t) hq hb hz hw univ 0 (by simp [sum_occ])
  have hs : ∑ i, weight t (occ x i) = t * ((N : ℝ) - R) := by
    simp [weight, ← mul_sum, sum_sub_distrib, occ_sum_real]
  rw [hs, constant_eq, show 1 + weight t 0 = 1 - t by simp [weight, sub_eq_add_neg]] at he
  exact he

private theorem truncation_cost (x : Fin N → Fin R) (hN : R ≤ N) (ht : 0 ≤ t) :
    ∑ i, 2 * |weight t (occ x i)| ≤ 4 * t * N := by
  calc
    _ ≤ ∑ i, 2 * t * ((occ x i : ℝ) + 1) := by
      apply sum_le_sum
      intro i _
      rw [weight, abs_mul, abs_of_nonneg ht, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (occ x i)]
    _ = 2 * t * ((N : ℝ) + R) := by simp [← mul_sum, sum_add_distrib, occ_sum_real]
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left (show (R : ℝ) ≤ N by exact_mod_cast hN) ht]

private theorem half_exp (J : ℕ) : exp ((J : ℝ) / 2) ≤ 2 ^ J := by
  have h : exp (1 / 2) ≤ 2 := by
    apply (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by decide : 2 ≠ 0)).mp
    rw [sq, ← exp_add]
    norm_num
    linarith [exp_one_lt_three]
  rw [show (J : ℝ) / 2 = J * (1 / 2 : ℝ) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h J

/-- Bound on the change caused by the degree cutoff in Section 6. -/
theorem cutoff_error (x : Fin N → Fin R) (hN : R ≤ N) (ht : 0 ≤ t)
    (hb : ∀ j ≤ N, |q j| ≤ 1) (J : ℕ) :
    |truncated (occ x) (weight t) q univ J - total (occ x) (weight t) q univ 0| ≤
      exp (4 * t * N - J / 2) := by
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_left _ (exp_pos ((J : ℝ) / 2))
  rw [← exp_add, show (J : ℝ) / 2 + (4 * t * N - J / 2) = 4 * t * N by ring]
  exact (mul_le_mul_of_nonneg_right (half_exp J) (abs_nonneg _)).trans
    ((truncation_error _ _ _ J (sum_occ x).le hb).trans
      (exp_le_exp.mpr (truncation_cost x hN ht)))

/-- The multiplicity correction increases the degree by at most J. -/
theorem large_low {d : ℕ} (hq : Low arg d q) (t : ℝ) (J : ℕ) :
    Low ind (J + d) (fun x : Fin N → Fin R => truncated (occ x) (weight t) q univ J) := by
  have hw : Low arg 1 (weight t) := ((Low.coord arg ()).sub (.const 1 1)).scale t
  simpa using truncated_low (N := N) (R := R) hq hw J

end
end QuantumQueryProblems.Surjectivity.Upper
