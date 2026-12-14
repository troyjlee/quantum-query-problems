import QuantumQueryProblems.Surjectivity.Upper.Filter

set_option linter.style.header false

/-! # Cancellation of missing labels in the subset sum -/

namespace QuantumQueryProblems.Surjectivity.Upper

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {ι : Type} {N M : ℕ} {q : ℕ → ℝ}

/-- Section 6, with an offset r to support induction on the labels. -/
def total (a : ι → ℕ) (w q : ℕ → ℝ) (s : Finset ι) (r : ℕ) : ℝ :=
  ∑ I ∈ s.powerset, (∏ i ∈ I, w (a i)) * q (r + ∑ i ∈ I, a i)

/-- The exact contribution of the subsets of missing labels. -/
def constantTerm (a : ι → ℕ) (w : ℕ → ℝ) (s : Finset ι) (r : ℕ) : ℝ :=
  if r = 0 then ∏ i ∈ s, if a i = 0 then 1 + w 0 else 1 else 0

private theorem total_insert [DecidableEq ι] (a : ι → ℕ) (w q : ℕ → ℝ) (s : Finset ι)
    (r : ℕ) {i : ι} (hi : i ∉ s) :
    total a w q (insert i s) r = total a w q s r + w (a i) * total a w q s (r + a i) := by
  unfold total
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro I hI
  have hi' : i ∉ I := fun h => hi (mem_powerset.mp hI h)
  rw [prod_insert hi', sum_insert hi', add_assoc, mul_assoc]

private theorem constant_insert [DecidableEq ι] (a : ι → ℕ) (w : ℕ → ℝ) (s : Finset ι)
    (r : ℕ) {i : ι} (hi : i ∉ s) :
    constantTerm a w (insert i s) r =
      constantTerm a w s r + w (a i) * constantTerm a w s (r + a i) := by
  by_cases hr : r = 0 <;> by_cases hz : a i = 0 <;>
    simp [constantTerm, prod_insert hi, hr, hz, Nat.add_eq_zero_iff, add_mul]

/-- Bound the full sum. When a count vanishes, both terms use the same
offset, so the factor is |1+w(0)|. This allows a negative cost at zero. -/
theorem total_error (a : ι → ℕ) (w cost : ℕ → ℝ) (hq : q 0 = 1)
    (hb : ∀ j, 0 < j → j ≤ N → |q j| ≤ exp (-(M : ℝ)))
    (hz : |1 + w 0| ≤ exp (cost 0))
    (hw : ∀ j, 0 < j → 1 + |w j| ≤ exp (cost j))
    (s : Finset ι) (r : ℕ) (ha : r + ∑ i ∈ s, a i ≤ N) :
    |total a w q s r - constantTerm a w s r| ≤
      exp (-(M : ℝ) + ∑ i ∈ s, cost (a i)) := by
  classical
  induction s using Finset.induction generalizing r with
  | empty =>
    by_cases hr : r = 0
    · simp [total, constantTerm, hr, hq, (exp_pos _).le]
    · simpa [total, constantTerm, hr] using hb r (by omega) (by simpa using ha)
  | @insert i s hi ih =>
    rw [sum_insert hi] at ha
    have h₁ := ih r (by omega)
    have h₂ := ih (r + a i) (by omega)
    rw [total_insert _ _ _ _ _ hi, constant_insert _ _ _ _ hi, sum_insert hi,
      add_left_comm (-(M : ℝ)), exp_add, add_sub_add_comm, ← mul_sub]
    by_cases h : a i = 0
    · rw [h, add_zero, ← one_add_mul, abs_mul]
      exact mul_le_mul hz h₁ (abs_nonneg _) (exp_pos _).le
    · apply (abs_add_le _ _).trans
      rw [abs_mul]
      apply (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))).trans
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_right (hw _ (by omega)) (exp_pos _).le

/-- Restrict to subsets of size at most J to cap the degree of the weights. -/
def truncated (a : ι → ℕ) (w q : ℕ → ℝ) (s : Finset ι) (J : ℕ) : ℝ :=
  ∑ I ∈ s.powerset with I.card ≤ J, (∏ i ∈ I, w (a i)) * q (∑ i ∈ I, a i)

/-- A second product expansion, with doubled absolute weights, bounds the
discarded subsets. The degree cutoff costs a factor 2^(-J). -/
theorem truncation_error (a : ι → ℕ) (w : ℕ → ℝ) (s : Finset ι) (J : ℕ)
    (ha : ∑ i ∈ s, a i ≤ N) (hb : ∀ j ≤ N, |q j| ≤ 1) :
    (2 : ℝ) ^ J * |total a w q s 0 - truncated a w q s J| ≤
      exp (∑ i ∈ s, 2 * |w (a i)|) := by
  let F (I : Finset ι) := (∏ i ∈ I, w (a i)) * q (∑ i ∈ I, a i)
  let G (I : Finset ι) := ∏ i ∈ I, 2 * |w (a i)|
  have he : total a w q s 0 - truncated a w q s J =
      ∑ I ∈ s.powerset with ¬I.card ≤ J, F I := by
    simp only [total, truncated, zero_add]
    rw [← sum_filter_add_sum_filter_not s.powerset (fun I => I.card ≤ J) F, add_sub_cancel_left]
  rw [he]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [mul_sum]
  apply le_trans (b := ∑ I ∈ s.powerset, G I)
  · apply le_trans (b := ∑ I ∈ s.powerset with ¬I.card ≤ J, G I)
    · apply sum_le_sum
      intro I hI
      obtain ⟨hi, hj⟩ := mem_filter.mp hI
      have hs := mem_powerset.mp hi
      have hq := hb (∑ i ∈ I, a i) ((sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => Nat.zero_le _)).trans ha)
      have hpow : (2 : ℝ) ^ J ≤ 2 ^ I.card := pow_le_pow_right₀ (by norm_num) (by omega)
      simp only [F, G, abs_mul, abs_prod, prod_mul_distrib, prod_const]
      exact mul_le_mul hpow (mul_le_of_le_one_right (by positivity) hq)
        (by positivity) (by positivity)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        prod_nonneg fun _ _ => by positivity)
  · unfold G
    rw [← prod_one_add, exp_sum]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    rw [add_comm]
    exact add_one_le_exp _

end
end QuantumQueryProblems.Surjectivity.Upper
