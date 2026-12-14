import QuantumQueryProblems.Surjectivity.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

set_option linter.style.header false

/-! # Chebyshev recurrence for the inner and outer approximants -/

namespace QuantumQueryProblems.Surjectivity.Upper

open Real Finset Polynomial.Chebyshev QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {ι α : Type} {v : ι → α → ℝ} {f : α → ℝ} {d : ℕ}

/-- The real Chebyshev polynomial of the first kind at a natural index. -/
def cheb (k : ℕ) (x : ℝ) : ℝ := (T ℝ k).eval x

@[simp] theorem cheb_zero (x : ℝ) : cheb 0 x = 1 := by simp [cheb]

@[simp] theorem cheb_one (x : ℝ) : cheb 1 x = x := by simp [cheb]

@[simp] theorem cheb_at_one (k : ℕ) : cheb k 1 = 1 := by
  simp [cheb]

/-- Three-term recurrence in natural indices. -/
theorem cheb_step (k : ℕ) (x : ℝ) :
    cheb (k + 2) x = 2 * x * cheb (k + 1) x - cheb k x := by
  unfold cheb
  push_cast
  rw [T_add_two]
  simp

/-- Interval bound used for the zeros and the two filters. -/
theorem cheb_unit (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |cheb k x| ≤ 1 :=
  abs_eval_T_real_le_one _ hx

/-- The first differences grow by at least 2u at the point 1+u. -/
private theorem cheb_diff (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (2 * (k : ℝ) + 1) * u ≤ cheb (k + 1) (1 + u) - cheb k (1 + u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 1 ≤ cheb (k + 1) (1 + u) :=
      one_le_eval_T_real _ (by linarith : (1 : ℝ) ≤ 1 + u)
    rw [cheb_step]
    push_cast
    linarith [mul_le_mul_of_nonneg_left h hu]

/-- Growth just beyond one. -/
theorem cheb_growth (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    1 + (k : ℝ) ^ 2 * u ≤ cheb k (1 + u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    linarith [cheb_diff k hu]

/-- Evaluating the recurrence at an affine function costs degree k. -/
theorem cheb_low (hf : Low v 1 f) (k : ℕ) : Low v k (fun x => cheb k (f x)) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa using Low.const (v := v) 0 1
  | one => simpa using hf
  | more k ih ih' =>
    simp_rw [cheb_step]
    exact (((hf.scale 2).mul ih').mono (by omega)).sub (ih.mono (by omega))

/-- Degree bound for a power of a function in indicator coordinates. -/
theorem power_low (hf : Low v d f) (k : ℕ) :
    Low v (k * d) (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using Low.const (v := v) 0 1
  | succ k ih =>
    simp_rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

end
end QuantumQueryProblems.Surjectivity.Upper
