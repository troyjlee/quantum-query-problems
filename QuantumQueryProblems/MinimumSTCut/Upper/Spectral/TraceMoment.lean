import QuantumQueryComplexity.Spectral
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Finite sign averages and trace-moment algebra

The average below is the exact uniform average over independent signs of a finite list of
matrices. It uses no measure-theoretic or asymptotic assumptions. This module proves the
noncommutative telescoping identity and the elementary finite averaging infrastructure;
it does not assert the higher-moment concentration inequality.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact average of a test function on a sum with independent uniform signs. -/
noncomputable def signAverage : List (Matrix V V ℝ) → (Matrix V V ℝ → ℝ) → ℝ
  | [], f => f 0
  | A :: As, f => (signAverage As (fun S => f (S + A)) +
      signAverage As (fun S => f (S - A))) / 2

@[simp] theorem signAverage_nil (f : Matrix V V ℝ → ℝ) : signAverage [] f = f 0 := rfl

@[simp] theorem signAverage_cons (A : Matrix V V ℝ) (As : List (Matrix V V ℝ))
    (f : Matrix V V ℝ → ℝ) :
    signAverage (A :: As) f =
      (signAverage As (fun S => f (S + A)) + signAverage As (fun S => f (S - A))) / 2 := rfl

theorem signAverage_congr (As : List (Matrix V V ℝ))
    {f g : Matrix V V ℝ → ℝ} (h : ∀ S, f S = g S) : signAverage As f = signAverage As g := by
  congr 1
  funext S
  exact h S

@[simp] theorem signAverage_const (As : List (Matrix V V ℝ)) (c : ℝ) :
    signAverage As (fun _ => c) = c := by
  induction As with
  | nil => rfl
  | cons A As ih => simp only [signAverage_cons, ih]; ring

theorem signAverage_add (As : List (Matrix V V ℝ)) (f g : Matrix V V ℝ → ℝ) :
    signAverage As (fun S => f S + g S) = signAverage As f + signAverage As g := by
  induction As generalizing f g with
  | nil => rfl
  | cons A As ih => simp only [signAverage_cons, ih]; ring

theorem signAverage_mul (As : List (Matrix V V ℝ)) (c : ℝ) (f : Matrix V V ℝ → ℝ) :
    signAverage As (fun S => c * f S) = c * signAverage As f := by
  induction As generalizing f with
  | nil => rfl
  | cons A As ih => simp only [signAverage_cons, ih]; ring

theorem signAverage_sub (As : List (Matrix V V ℝ)) (f g : Matrix V V ℝ → ℝ) :
    signAverage As (fun S => f S - g S) = signAverage As f - signAverage As g := by
  have hfun : (fun S => f S - g S) = (fun S => f S + (-1 : ℝ) * g S) := by
    funext S
    ring
  rw [hfun, signAverage_add, signAverage_mul]
  ring

theorem signAverage_nonneg (As : List (Matrix V V ℝ)) {f : Matrix V V ℝ → ℝ}
    (hf : ∀ S, 0 ≤ f S) : 0 ≤ signAverage As f := by
  induction As generalizing f with
  | nil => exact hf 0
  | cons A As ih =>
    exact div_nonneg (add_nonneg (ih fun _ => hf _) (ih fun _ => hf _)) (by norm_num)

theorem signAverage_mono (As : List (Matrix V V ℝ)) {f g : Matrix V V ℝ → ℝ}
    (hfg : ∀ S, f S ≤ g S) : signAverage As f ≤ signAverage As g := by
  have h := signAverage_nonneg As (f := fun S => g S - f S) (fun S => sub_nonneg.mpr (hfg S))
  rw [signAverage_sub] at h
  exact sub_nonneg.mp h

/-- Global sign reversal preserves the finite average. -/
theorem signAverage_neg (As : List (Matrix V V ℝ)) (f : Matrix V V ℝ → ℝ) :
    signAverage As (fun S => f (-S)) = signAverage As f := by
  induction As generalizing f with
  | nil => simp
  | cons A As ih =>
    rw [signAverage_cons, signAverage_cons]
    have hplus : signAverage As (fun S => f (-(S + A))) =
        signAverage As (fun S => f (S - A)) := by
      rw [← ih (fun S => f (S - A))]
      apply signAverage_congr
      intro S
      congr 1
      abel
    have hminus : signAverage As (fun S => f (-(S - A))) =
        signAverage As (fun S => f (S + A)) := by
      rw [← ih (fun S => f (S + A))]
      apply signAverage_congr
      intro S
      congr 1
      abel
    rw [hplus, hminus, add_comm]

/-- Noncommutative difference-of-powers identity: no commutation hypothesis is needed. -/
theorem pow_sub_pow_telescope (A B : Matrix V V ℝ) (r : ℕ) :
    A ^ r - B ^ r = ∑ j : Fin r, A ^ j.val * (A - B) * B ^ (r - 1 - j.val) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero,
      Fin.val_succ]
    have hsum : (∑ i : Fin r, A ^ (i.val + 1) * (A - B) * B ^ (r - (i.val + 1))) =
        A * (∑ i : Fin r, A ^ i.val * (A - B) * B ^ (r - 1 - i.val)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show r - (i.val + 1) = r - 1 - i.val by omega, pow_succ']
      simp only [mul_assoc]
    rw [hsum, ← ih, pow_succ']
    noncomm_ring
    rw [← pow_succ B r, ← pow_succ' B r]

/-- The exact one-coordinate sign identity underlying the trace recurrence. -/
theorem trace_sign_difference (S A : Matrix V V ℝ) (r : ℕ) :
    (Matrix.trace (A * (S + A) ^ r) - Matrix.trace (A * (S - A) ^ r)) / 2 =
      ∑ j : Fin r, Matrix.trace (A * (S + A) ^ j.val * A * (S - A) ^ (r - 1 - j.val)) := by
  rw [← Matrix.trace_sub, ← mul_sub, pow_sub_pow_telescope, mul_sum, Matrix.trace_sum,
    sum_div]
  apply sum_congr rfl
  intro j _
  have hsub : S + A - (S - A) = (2 : ℝ) • A := by module
  rw [hsub]
  simp only [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc]
  ring

/-- Finite sign averaging commutes with any finite sum of real test functions. -/
theorem signAverage_sum {I : Type*} (As : List (Matrix V V ℝ))
    (is : Finset I) (f : I → Matrix V V ℝ → ℝ) :
    signAverage As (fun S => ∑ i ∈ is, f i S) = ∑ i ∈ is, signAverage As (f i) := by
  classical
  induction is using Finset.induction_on with
  | empty => simp
  | @insert i is hi ih => simp only [sum_insert hi, signAverage_add, ih]

/-- A linear trace statistic has zero mean under independent uniform signs. -/
theorem signAverage_trace_mul (As : List (Matrix V V ℝ)) (B : Matrix V V ℝ) :
    signAverage As (fun S => Matrix.trace (B * S)) = 0 := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [signAverage_cons, mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub,
      signAverage_add, signAverage_sub, signAverage_const, ih]
    ring

/-- The second-moment base case is an equality, even without symmetry of the summands. -/
theorem signAverage_trace_sq (As : List (Matrix V V ℝ)) :
    signAverage As (fun S => Matrix.trace (S ^ 2)) =
      (As.map fun A => Matrix.trace (A ^ 2)).sum := by
  induction As with
  | nil => simp
  | cons A As ih =>
    rw [signAverage_cons, ← signAverage_add]
    have hpoly (S : Matrix V V ℝ) :
        Matrix.trace ((S + A) ^ 2) + Matrix.trace ((S - A) ^ 2) =
          2 * (Matrix.trace (S ^ 2) + Matrix.trace (A ^ 2)) := by
      rw [← Matrix.trace_add]
      have hmat : (S + A) ^ 2 + (S - A) ^ 2 = (2 : ℝ) • (S ^ 2 + A ^ 2) := by
        simp only [two_smul]
        noncomm_ring
      rw [hmat, Matrix.trace_smul, Matrix.trace_add]
      rfl
    rw [signAverage_congr As hpoly, signAverage_mul, signAverage_add, signAverage_const, ih]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- Any even statistic has the same average at opposite fixed shifts. -/
theorem signAverage_even_shift (As : List (Matrix V V ℝ)) (A : Matrix V V ℝ)
    (f : Matrix V V ℝ → ℝ) (heven : ∀ X, f (-X) = f X) :
    signAverage As (fun S => f (S + A)) = signAverage As (fun S => f (S - A)) := by
  rw [← signAverage_neg As (fun S => f (S + A))]
  apply signAverage_congr
  intro S
  have h : -S + A = -(S - A) := by abel
  rw [h, heven]

/-- The even-power traces used on the two sides of a conditioned sign step have equal means. -/
theorem signAverage_trace_even_shift (As : List (Matrix V V ℝ))
    (A B : Matrix V V ℝ) (p : ℕ) :
    signAverage As (fun S => Matrix.trace (B * (S + A) ^ (2 * p))) =
      signAverage As (fun S => Matrix.trace (B * (S - A) ^ (2 * p))) := by
  apply signAverage_even_shift As A (fun X => Matrix.trace (B * X ^ (2 * p)))
  intro X
  rw [neg_pow, show (-1 : Matrix V V ℝ) ^ (2 * p) = 1 by
    rw [pow_mul]; simp, one_mul]

/-- Average form of the exact one-coordinate telescoping identity. -/
theorem signAverage_trace_sign_difference (As : List (Matrix V V ℝ))
    (A : Matrix V V ℝ) (r : ℕ) :
    (signAverage As (fun S => Matrix.trace (A * (S + A) ^ r)) -
      signAverage As (fun S => Matrix.trace (A * (S - A) ^ r))) / 2 =
      ∑ j : Fin r, signAverage As (fun S =>
        Matrix.trace (A * (S + A) ^ j.val * A * (S - A) ^ (r - 1 - j.val))) := by
  have h := signAverage_congr As (fun S => trace_sign_difference S A r)
  simp only [div_eq_mul_inv, mul_comm _ (2⁻¹ : ℝ), signAverage_mul,
    signAverage_sub, signAverage_sum] at h
  simpa [div_eq_mul_inv, mul_comm] using h

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
