import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Taylor coefficients on the interval of the signed mixture

The extremal derivative theorem and the Chebyshev recurrence give a factor
of `j!` in the denominator. Passing from derivatives to coefficients gives
another such factor. Both are needed for truncation at order proportional
to the location of a change.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Polynomial Polynomial.Chebyshev Real

noncomputable section

private lemma endpoint_nonneg (d j : ℕ) :
    0 ≤ (derivative^[j] (T ℝ (d : ℤ))).eval 1 := by
  have h := eval_iterate_derivative_le_of_forall_abs_le_one
    (P := (0 : ℝ[X])) (n := d) (k := j) (x := 1) le_rfl (by simp) (by simp)
  simpa only [iterate_derivative_zero, eval_zero] using h

private lemma endpoint_factorial (d j : ℕ) :
    (j.factorial : ℝ) * (derivative^[j] (T ℝ (d : ℤ))).eval 1 ≤ ((d : ℝ) ^ 2) ^ j := by
  induction j with
  | zero => simp [T_eval_one]
  | succ j ih =>
    have step := iterate_derivative_T_eval_one_recurrence (R := ℝ) (d : ℤ) j
    push_cast at step
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    calc
      _ ≤ (j.factorial : ℝ) * ((2 * j + 1) *
          (derivative^[j + 1] (T ℝ (d : ℤ))).eval 1) := by
        rw [← mul_assoc, mul_comm (j.factorial : ℝ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j])
            (by positivity)) (endpoint_nonneg d (j + 1))
      _ = ((d : ℝ) ^ 2 - j ^ 2) *
          ((j.factorial : ℝ) * (derivative^[j] (T ℝ (d : ℤ))).eval 1) := by
        rw [step]
        ring
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2) ^ j :=
        mul_le_mul (sub_le_self _ (sq_nonneg _)) ih
          (mul_nonneg (by positivity) (endpoint_nonneg d j)) (sq_nonneg _)
      _ = _ := mul_comm _ _

private lemma derivative_affine (p : ℝ[X]) (a c : ℝ) (j : ℕ) :
    derivative^[j] (p.comp (C a * X + C c)) =
      C (a ^ j) * (derivative^[j] p).comp (C a * X + C c) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp,
      Function.iterate_succ_apply', pow_succ, map_mul]
    simp [mul_assoc]

private lemma derivative_zero (p : ℝ[X]) (j : ℕ) :
    (derivative^[j] p).eval 0 = (j.factorial : ℝ) * p.coeff j := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

private lemma endpoint_bound {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) (j : ℕ) :
    (j.factorial : ℝ) * |(derivative^[j] P).eval 1| ≤ ((d : ℝ) ^ 2) ^ j := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (endpoint_factorial d j)
  apply abs_le'.mpr
  refine ⟨eval_iterate_derivative_le_of_forall_abs_le_one
    le_rfl (degree_le_of_natDegree_le hP) hb, ?_⟩
  have h := eval_iterate_derivative_le_of_forall_abs_le_one
    (n := d) (k := j) (P := -P) (x := 1) le_rfl
    (degree_le_of_natDegree_le (by rw [natDegree_neg]; exact hP)) (by simpa using hb)
  simpa only [iterate_derivative_neg, eval_neg] using h

/-- Coefficient bound on the interval used by the signed laws. In particular
the estimate remains valid for a constant polynomial and for order zero. -/
theorem coeff_factorial {p : ℝ[X]} {d : ℕ} {M : ℝ} (hd : p.natDegree ≤ d)
    (hM : 0 < M) (hb : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), |p.eval z| ≤ M) (j : ℕ) :
    |p.coeff j| * (j.factorial : ℝ) ^ 2 ≤ M * (128 * (d : ℝ) ^ 2) ^ j := by
  let a : ℝ := -(1 / 128)
  let c : ℝ := 1 / 128
  let P := C M⁻¹ * p.comp (C a * X + C c)
  have hp : P.natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    exact (Nat.mul_le_mul hd natDegree_linear_le).trans (by simp)
  have hP (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |P.eval x| ≤ 1 := by
    have hh : a * x + c ∈ Set.Icc (0 : ℝ) (1 / 64) := by
      unfold a c
      constructor <;> linarith [hx.1, hx.2]
    simp only [P, eval_mul, eval_C, eval_comp, eval_X, eval_add, abs_mul,
      abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM, mul_one]
    exact hb _ hh
  have h := endpoint_bound hp hP j
  have hac : a * 1 + c = 0 := by unfold a c; ring
  have haa : |a| = 1 / 128 := by unfold a; rw [abs_neg, abs_of_pos (by norm_num)]
  unfold P at h
  rw [iterate_derivative_C_mul, derivative_affine, eval_mul,
    eval_C, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_X, eval_C, eval_C,
    hac, derivative_zero, abs_mul, abs_mul, abs_pow, haa, abs_of_pos (inv_pos.mpr hM),
    abs_mul, abs_of_nonneg (show 0 ≤ (j.factorial : ℝ) by positivity),
    div_pow, one_pow] at h
  rw [mul_pow]
  field_simp at h
  nlinarith only [h]

private lemma power_factorial (j : ℕ) : (j : ℝ) ^ j ≤ 3 ^ j * (j.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (j : ℝ) (by positivity) j
  apply (div_le_iff₀ (by positivity : 0 < (j.factorial : ℝ))).mp
  refine h.trans ?_
  rw [← mul_one (j : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _

/-- A power bound for each positive Taylor order on `[0,1/64]`. -/
theorem coeff_interval {p : ℝ[X]} {d : ℕ} {M : ℝ} (hd : p.natDegree ≤ d)
    (hM : 0 < M) (hb : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), |p.eval z| ≤ M)
    {j : ℕ} (hj : 0 < j) :
    |p.coeff j| ≤ M * (1152 * (d : ℝ) ^ 2 / (j : ℝ) ^ 2) ^ j := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), pow_right_comm (j : ℝ)]
  calc
    _ ≤ |p.coeff j| * (3 ^ j * (j.factorial : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (power_factorial j) 2) (abs_nonneg _)
    _ = (|p.coeff j| * (j.factorial : ℝ) ^ 2) * ((3 : ℝ) ^ 2) ^ j := by
      rw [mul_pow, pow_right_comm (3 : ℝ) j 2, mul_comm _ ((j.factorial : ℝ) ^ 2), mul_assoc]
    _ ≤ (M * (128 * (d : ℝ) ^ 2) ^ j) * ((3 : ℝ) ^ 2) ^ j :=
      mul_le_mul_of_nonneg_right (coeff_factorial hd hM hb j) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; ring

end
end QuantumQueryProblems.ImageSize.Lower
