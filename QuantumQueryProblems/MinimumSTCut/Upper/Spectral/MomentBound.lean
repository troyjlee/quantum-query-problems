import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.MomentRecurrence
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Spectral-variance domination for the finite trace moment
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Matrix
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Congruence preserves positive semidefiniteness, and then taking the trace
compares the mixed trace to a scalar times the even-power trace. -/
theorem trace_mul_even_le_of_posSemidef (B S : Matrix V V ℝ) (v : ℝ)
    (hB : (v • (1 : Matrix V V ℝ) - B).PosSemidef)
    (hS : Sᵀ = S) (p : ℕ) :
    trace (B * S ^ (2 * p)) ≤ v * trace (S ^ (2 * p)) := by
  have h := (hB.conjTranspose_mul_mul_same (S ^ p)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, transpose_pow, hS,
    mul_sub, sub_mul, trace_sub] at h
  rw [mul_smul_comm, mul_one, smul_mul_assoc, ← pow_add, trace_smul,
    trace_mul_cycle (S ^ p) B (S ^ p), trace_mul_comm (S ^ p * S ^ p) B, ← pow_add,
    show p + p = 2 * p by omega, smul_eq_mul] at h
  exact sub_nonneg.mp h

theorem trace_even_nonneg (S : Matrix V V ℝ) (hS : Sᵀ = S) (p : ℕ) :
    0 ≤ trace (S ^ (2 * p)) := by
  have h : (S ^ p)ᴴ * S ^ p = S ^ (2 * p) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_pow, hS, ← pow_add]
    rw [show p + p = 2 * p by omega]
  rw [← h]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- If the matrix variance is bounded above by `v I`, a scalar `c ≥ 2p`
can be used at every step of the trace-moment recursion. -/
theorem signAverage_trace_even_bound_aux (As : List (Matrix V V ℝ))
    (hAs : ∀ A ∈ As, Aᵀ = A) {v : ℝ} (hv : 0 ≤ v)
    (hV : (v • (1 : Matrix V V ℝ) - signVariance As).PosSemidef)
    (p : ℕ) (c : ℝ) (hc : (2 : ℝ) * p ≤ c) :
    signAverage As (fun S => trace (S ^ (2 * p))) ≤
      (Fintype.card V : ℝ) * (c * v) ^ p := by
  induction p with
  | zero => simp [trace_one]
  | succ p ih =>
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hc' : 2 * (p : ℝ) ≤ c := by push_cast at hc; linarith only [hc]
    have hc'' : ((2 * p + 1 : ℕ) : ℝ) ≤ c := by
      push_cast at hc ⊢
      linarith only [hc]
    have hcompare := signAverage_mono_symmetric As hAs
      (f := fun S => trace (signVariance As * S ^ (2 * p)))
      (g := fun S => v * trace (S ^ (2 * p))) (fun S hS =>
        trace_mul_even_le_of_posSemidef (signVariance As) S v hV hS p)
    rw [signAverage_mul] at hcompare
    have hnonneg : 0 ≤ signAverage As (fun S => trace (S ^ (2 * p))) := by
      rw [← signAverage_const As 0]
      exact signAverage_mono_symmetric As hAs (fun S hS => trace_even_nonneg S hS p)
    calc
      _ ≤ ((2 * p + 1 : ℕ) : ℝ) *
          signAverage As (fun S => trace (signVariance As * S ^ (2 * p))) :=
        signAverage_trace_moment_le As hAs p
      _ ≤ ((2 * p + 1 : ℕ) : ℝ) * (v *
          signAverage As (fun S => trace (S ^ (2 * p)))) :=
        mul_le_mul_of_nonneg_left hcompare (Nat.cast_nonneg _)
      _ ≤ c * (v * signAverage As (fun S => trace (S ^ (2 * p)))) :=
        mul_le_mul_of_nonneg_right hc'' (mul_nonneg hv hnonneg)
      _ = (c * v) * signAverage As (fun S => trace (S ^ (2 * p))) :=
        (mul_assoc _ _ _).symm
      _ ≤ (c * v) * ((Fintype.card V : ℝ) * (c * v) ^ p) :=
        mul_le_mul_of_nonneg_left (ih hc') (mul_nonneg (hp.trans (by linarith only [hc', hp])) hv)
      _ = _ := by rw [pow_succ']; ring

/-- Finite real-symmetric Rademacher trace moment with dimension and
variance factors, proved without diagonalization. -/
theorem signAverage_trace_even_bound (As : List (Matrix V V ℝ))
    (hAs : ∀ A ∈ As, Aᵀ = A) {v : ℝ} (hv : 0 ≤ v)
    (hV : (v • (1 : Matrix V V ℝ) - signVariance As).PosSemidef)
    (p : ℕ) :
    signAverage As (fun S => trace (S ^ (2 * p))) ≤
      (Fintype.card V : ℝ) * ((2 * (p : ℝ)) * v) ^ p :=
  signAverage_trace_even_bound_aux As hAs hv hV p (2 * (p : ℝ)) le_rfl

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
