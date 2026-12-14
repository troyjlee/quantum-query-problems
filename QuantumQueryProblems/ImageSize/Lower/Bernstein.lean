import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-! # Bernstein coefficients and Taylor coefficients

The linear substitution `p ↦ (1 + X)^M p(X/(1 + X))` sends the Bernstein basis
to scaled monomials. A finite sum defines this map without rational functions.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Polynomial

noncomputable section

variable {M s j : ℕ}

/-- Polynomial version of the substitution used to extract Bernstein coefficients. -/
def bernsteinLift (M : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := ∑ j ∈ range (M + 1), p.coeff j • (X ^ j * (1 + X) ^ (M - j))
  map_add' p q := by simp only [coeff_add, add_smul, sum_add_distrib]
  map_smul' a p := by simp only [coeff_smul, RingHom.id_apply, smul_sum, smul_assoc]

/-- Monomials transform into a monomial times a power of `1 + X`. -/
theorem bernsteinLift_X_pow (hj : j ≤ M) :
    bernsteinLift M (X ^ j) = X ^ j * (1 + X) ^ (M - j) := by
  simp only [bernsteinLift, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp
  · intro i _ hi
    simp [hi]

private theorem bernsteinLift_basic (hs : s ≤ M) :
    bernsteinLift M (X ^ s * (1 - X) ^ (M - s)) = X ^ s := by
  rw [show (1 : ℝ[X]) - X = -X + 1 by ring, add_pow, mul_sum, map_sum]
  conv_rhs =>
    rw [← mul_one (X ^ s : ℝ[X]), ← one_pow (M - s) (M := ℝ[X]),
      show (1 : ℝ[X]) = -X + (1 + X) by ring, add_pow, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  have hx : (X : ℝ[X]) ^ s * ((-X) ^ i * 1 ^ (M - s - i) *
      ((M - s).choose i : ℝ[X])) =
      ((-1 : ℝ) ^ i * ((M - s).choose i : ℝ)) • (X ^ (s + i) : ℝ[X]) := by
    rw [smul_eq_C_mul, map_mul, map_pow, map_neg, map_one, C_eq_natCast, pow_add,
      one_pow, neg_pow]
    ring
  rw [hx, map_smul, bernsteinLift_X_pow (by omega), smul_eq_C_mul, map_mul, map_pow,
    map_neg, map_one, C_eq_natCast, neg_pow, pow_add,
    show M - (s + i) = M - s - i by omega]
  ring

/-- A Bernstein basis vector becomes just a scaled monomial. -/
theorem bernsteinLift_basis (hs : s ≤ M) :
    bernsteinLift M (bernsteinPolynomial ℝ M s) =
      (M.choose s : ℝ) • (X ^ s : ℝ[X]) := by
  rw [bernsteinPolynomial, mul_assoc, ← C_eq_natCast, ← smul_eq_C_mul, map_smul,
    bernsteinLift_basic hs]

/-- Degree-`M` Bernstein coefficient of a real polynomial. -/
def bernsteinCoeff (M s : ℕ) (p : ℝ[X]) : ℝ :=
  (bernsteinLift M p).coeff s / (M.choose s : ℝ)

/-- Extract a coefficient from an arbitrary expansion in the Bernstein basis. -/
theorem bernsteinCoeff_sum (hs : s ≤ M) (a : ℕ → ℝ) :
    bernsteinCoeff M s (∑ i ∈ range (M + 1), a i • bernsteinPolynomial ℝ M i) = a s := by
  have hp : 0 < (M.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  rw [bernsteinCoeff, map_sum, finsetSum_coeff, sum_eq_single_of_mem s
    (mem_range.mpr (by omega))]
  · rw [map_smul, bernsteinLift_basis hs, coeff_smul, coeff_smul, coeff_X_pow]
    simp [smul_eq_mul, hp.ne']
  · intro i hi hne
    rw [map_smul, bernsteinLift_basis (Nat.le_of_lt_succ (mem_range.mp hi)), coeff_smul,
      coeff_smul, coeff_X_pow, ite_eq_right (Ne.symm hne)]
    simp

/-- Taylor-to-Bernstein conversion. The ratio of binomial coefficients equals
the falling factorial ratio `(s)_j / (M)_j`. -/
theorem bernsteinCoeff_eq_sum (hs : s ≤ M) (p : ℝ[X]) :
    bernsteinCoeff M s p =
      ∑ j ∈ range (M + 1), p.coeff j * ((s.choose j : ℝ) / (M.choose j : ℝ)) := by
  have hM : 0 < (M.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  simp only [bernsteinCoeff, bernsteinLift, LinearMap.coe_mk, AddHom.coe_mk,
    finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_X_pow_mul', coeff_one_add_X_pow]
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← div_eq_mul_inv]
  by_cases h : i ≤ s
  · have hiM : 0 < (M.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (h.trans hs)
    have hmul : (M.choose s : ℝ) * s.choose i = M.choose i * (M - i).choose (s - i) := by
      exact_mod_cast Nat.choose_mul (n := M) h
    rw [ite_eq_left h]
    field_simp
    linear_combination -p.coeff i * hmul
  · simp [h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]


/-- The same conversion factor expressed in falling factorials. -/
theorem choose_ratio_eq_descFactorial (s M j : ℕ) :
    (s.choose j : ℝ) / (M.choose j : ℝ) =
      (s.descFactorial j : ℝ) / (M.descFactorial j : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]

/-- Removing the same number of successes and trials can only decrease the ratio. -/
theorem shifted_ratio_le {i : ℕ} (hs : s ≤ M) :
    ((s - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ) ≤ (s : ℝ) / M := by
  by_cases hi : i < s
  · have hMi : (i : ℝ) < M := by exact_mod_cast hi.trans_le hs
    have hM : 0 < (M : ℝ) := lt_of_le_of_lt (by positivity) hMi
    have hs' : (s : ℝ) ≤ M := by exact_mod_cast hs
    rw [Nat.cast_sub hi.le, Nat.cast_sub (hi.le.trans hs),
      div_le_div_iff₀ (sub_pos.mpr hMi) hM]
    linarith [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) i)]
  rw [Nat.sub_eq_zero_of_le (by omega : s ≤ i), Nat.cast_zero, zero_div]
  positivity

/-- The conversion factor is bounded by a power of the sampling fraction. -/
theorem choose_ratio_le_pow (hs : s ≤ M) (j : ℕ) :
    (s.choose j : ℝ) / (M.choose j : ℝ) ≤ ((s : ℝ) / M) ^ j := by
  rw [choose_ratio_eq_descFactorial]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      ← div_mul_div_comm, pow_succ']
    exact mul_le_mul (shifted_ratio_le hs) ih (by positivity) (by positivity)

/-- The first `q` Taylor terms of the Bernstein coefficient, as a polynomial
in the layer number. -/
def bernsteinPart (M q : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range q, C (p.coeff j / (M.descFactorial j : ℝ)) * descPochhammer ℝ j

/-- The truncated expression has degree strictly below `q` when `q` is positive. -/
theorem natDegree_bernsteinPart_le (M q : ℕ) (p : ℝ[X]) :
    (bernsteinPart M q p).natDegree ≤ q - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  have := mem_range.mp hi
  refine (natDegree_C_mul_le ..).trans ?_
  rw [descPochhammer_natDegree]
  omega

/-- Evaluating the truncated polynomial gives the finite initial sum of the
Taylor-to-Bernstein formula. -/
theorem eval_bernsteinPart (M q s : ℕ) (p : ℝ[X]) :
    (bernsteinPart M q p).eval (s : ℝ) =
      ∑ j ∈ range q, p.coeff j * ((s.choose j : ℝ) / (M.choose j : ℝ)) := by
  simp only [bernsteinPart, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
  apply sum_congr rfl
  intro i _
  rw [choose_ratio_eq_descFactorial]
  ring

/-- Uniform estimate for truncating a Bernstein coefficient at Taylor order `q`. -/
theorem abs_bernsteinCoeff_sub_part_le {q : ℕ} (hs : s ≤ M) (hq : q ≤ M + 1) (p : ℝ[X]) :
    |bernsteinCoeff M s p - (bernsteinPart M q p).eval (s : ℝ)| ≤
      ∑ j ∈ Ico q (M + 1), |p.coeff j| * ((s : ℝ) / M) ^ j := by
  rw [bernsteinCoeff_eq_sum hs, eval_bernsteinPart, ← sum_range_add_sum_Ico _ hq,
    add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s.choose i : ℝ) / (M.choose i : ℝ))]
  exact mul_le_mul_of_nonneg_left (choose_ratio_le_pow hs i) (abs_nonneg _)

end
end QuantumQueryProblems.ImageSize.Lower
