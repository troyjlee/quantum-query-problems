import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.MomentBound
import QuantumQueryComplexity.SchurMultiplier

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Operator norm moments for finite sign averages

The trace bound itself did not use diagonalization. To connect it to the existing
operator norm API we use the pinned spectral theorem, obtaining all positive integral
moments, not just dyadic moments.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem trace_pow_eq_sum_eigenvalues_pow (S : Matrix V V ℝ) (hS : S.IsHermitian) (r : ℕ) :
    trace (S ^ r) = ∑ j, hS.eigenvalues j ^ r := by
  let U := hS.eigenvectorUnitary
  let D := diagonal hS.eigenvalues
  have heq : S = Unitary.conjStarAlgAut ℝ _ U D := by
    simpa only [D, U, RCLike.ofReal_real_eq_id, Function.id_comp] using hS.spectral_theorem
  calc
    trace (S ^ r) = trace (Unitary.conjStarAlgAut ℝ _ U (D ^ r)) := by
      rw [map_pow, ← heq]
    _ = trace (D ^ r) := by
      rw [Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc,
        Unitary.coe_star_mul_self, one_mul]
    _ = _ := by simp [D, diagonal_pow, trace]

/-- One even spectral moment dominates the corresponding operator norm power. -/
theorem norm_even_le_trace_even (S : Matrix V V ℝ) (hS : Sᵀ = S) {p : ℕ} (hp : 0 < p) :
    ‖S‖ ^ (2 * p) ≤ trace (S ^ (2 * p)) := by
  have hH : S.IsHermitian := by
    change Sᴴ = S
    rwa [conjTranspose_eq_transpose_of_trivial]
  cases isEmpty_or_nonempty V with
  | inl hv =>
    have hs : S = 0 := Subsingleton.elim _ _
    rw [hs, norm_zero, zero_pow (by omega : 2 * p ≠ 0), zero_pow (by omega : 2 * p ≠ 0)]
    simp
  | inr hv =>
    obtain ⟨j, hj⟩ := QuantumQueryComplexity.exists_abs_eigenvalues_eq_norm hH
    rw [trace_pow_eq_sum_eigenvalues_pow S hH, ← hj, pow_mul, sq_abs, ← pow_mul]
    exact Finset.single_le_sum (f := fun i => hH.eigenvalues i ^ (2 * p))
      (fun i _ => by rw [pow_mul]; positivity) (Finset.mem_univ j)

theorem signVariance_transpose (As : List (Matrix V V ℝ)) (hAs : ∀ A ∈ As, Aᵀ = A) :
    (signVariance As)ᵀ = signVariance As := by
  induction As with
  | nil => simp
  | cons A As ih =>
    rw [signVariance_cons, transpose_add, transpose_pow, hAs A (by simp),
      ih (fun A hA => hAs A (by simp [hA]))]

/-- Operator-norm form of the finite Rademacher moment inequality. -/
theorem signAverage_norm_even_bound (As : List (Matrix V V ℝ))
    (hAs : ∀ A ∈ As, Aᵀ = A) {p : ℕ} (hp : 0 < p) :
    signAverage As (fun S => ‖S‖ ^ (2 * p)) ≤
      (Fintype.card V : ℝ) * ((2 * (p : ℝ)) * ‖signVariance As‖) ^ p := by
  have hVs := signVariance_transpose As hAs
  have hH : (signVariance As).IsHermitian := by
    change (signVariance As)ᴴ = signVariance As
    rwa [conjTranspose_eq_transpose_of_trivial]
  have hV : (‖signVariance As‖ • (1 : Matrix V V ℝ) - signVariance As).PosSemidef := by
    simpa only [norm_neg, sub_eq_add_neg, add_comm] using
      QuantumQueryComplexity.posSemidef_add_norm_smul_one hH.neg
  exact (signAverage_mono_symmetric As hAs (fun S hS => norm_even_le_trace_even S hS hp)).trans
    (signAverage_trace_even_bound As hAs (norm_nonneg _) hV p)

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
