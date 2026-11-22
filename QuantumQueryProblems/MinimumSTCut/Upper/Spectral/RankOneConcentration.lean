import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.Symmetrization
import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.RankOneVariance

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private theorem add_pow_le_midpoint {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (x + y) ^ p ≤ (2 : ℝ) ^ p * ((x ^ p + y ^ p) / 2) := by
  have h := (convexOn_pow p : ConvexOn ℝ _ _).2 hx hy
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h
  have hp := mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
  rw [show (1 / 2 : ℝ) * x + 1 / 2 * y = (1 / 2) * (x + y) by ring,
    ← mul_pow, show (2 : ℝ) * (1 / 2 * (x + y)) = x + y by ring,
    show (1 / 2 : ℝ) * x ^ p + 1 / 2 * y ^ p = (x ^ p + y ^ p) / 2 by ring] at hp
  exact hp

private theorem add_two_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (x + y + 2) ^ p ≤ (4 : ℝ) ^ p * ((x ^ p + y ^ p + 2) / 4) := by
  rw [show x + y + 2 = (x + 1) + (y + 1) by ring]
  refine (add_pow_le_midpoint (by positivity) (by positivity) p).trans ?_
  have hx1 := add_pow_le_midpoint hx (zero_le_one' ℝ) p
  have hy1 := add_pow_le_midpoint hy (zero_le_one' ℝ) p
  simp only [one_pow] at hx1 hy1
  calc
    _ ≤ (2 : ℝ) ^ p * (((2 : ℝ) ^ p * ((x ^ p + 1) / 2) +
        (2 : ℝ) ^ p * ((y ^ p + 1) / 2)) / 2) := by
      gcongr
    _ = _ := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

private theorem expect_pow_le_sqrt_double {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    (f : Ξ → ℝ) (p : ℕ) :
    (𝔼 w, f w ^ p) ≤ Real.sqrt (𝔼 w, f w ^ (2 * p)) := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq univ (fun w => f w ^ p) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const,
    ← pow_mul, show p * 2 = 2 * p by omega] at h
  exact Real.le_sqrt_of_sq_le h

/-- The centered moment satisfies a quadratic self-bound thanks to positivity
and common rank-one directions in each independent coordinate. -/
theorem rankOne_centered_moment_recurrence {n : ℕ}
    (b : Fin n → V → ℝ) (c : Fin n → Ω → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ i w, 0 ≤ c i w) (hcap : ∀ i w, c i w * (b i ⬝ᵥ b i) ≤ u)
    {p : ℕ} (hp : 0 < p) (hdim : Fintype.card V ≤ 2 ^ p)
    (T : (Fin n → Ω) → Matrix V V ℝ)
    (hT : ∀ w, T w = ∑ i, weightedRankOne (c i (w i)) (b i))
    (μ : Matrix V V ℝ) (hμ : μ = 𝔼 w, T w) (hμnorm : ‖μ‖ ≤ 1) :
    let M := 𝔼 w, ‖T w - μ‖ ^ (2 * p)
    M ≤ (16 * (p : ℝ) * u) ^ p * max 1 (Real.sqrt M) := by
  let M := 𝔼 w, ‖T w - μ‖ ^ (2 * p)
  let x (w : Fin n → Ω) := ‖T w - μ‖
  let D (w z : Fin n → Ω) :=
    ∑ i, (weightedRankOne (c i (w i)) (b i) - weightedRankOne (c i (z i)) (b i)) ^ 2
  have hx w : 0 ≤ x w := norm_nonneg _
  have hnorm w : ‖T w‖ ≤ x w + 1 := by
    calc
      ‖T w‖ = ‖(T w - μ) + μ‖ := by rw [sub_add_cancel]
      _ ≤ x w + ‖μ‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right hμnorm _
  have hvariance (w z : Fin n → Ω) : ‖D w z‖ ≤ u * (x w + x z + 2) := by
    have h := rankOne_diff_variance_norm_le b (fun i => c i (w i)) (fun i => c i (z i))
      hu (fun i => hc _ _) (fun i => hc _ _) (fun i => hcap _ _) (fun i => hcap _ _)
    rw [← hT w, ← hT z] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hnorm w, hnorm z]) hu)
  have hsymm : M ≤ (Fintype.card V : ℝ) *
      𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, (2 * (p : ℝ) * ‖D w z‖) ^ p := by
    unfold M
    simp only [hT, hμ]
    exact centered_sum_moment_le_variance (fun i w => weightedRankOne (c i w) (b i))
      (fun i w => weightedRankOne_transpose _ _) hp
  have hcoeff : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
  have hsharp : (𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, (2 * (p : ℝ) * ‖D w z‖) ^ p) ≤
      (2 * (p : ℝ) * u) ^ p *
      𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, (x w + x z + 2) ^ p := by
    simp only [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro w _
    apply Finset.expect_le_expect
    intro z _
    rw [← mul_pow, mul_assoc]
    simpa only [mul_assoc] using
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hvariance w z) hcoeff) p
  have hacc : (𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, (x w ^ p + x z ^ p + 2) / 4) =
      (2 * (𝔼 w, x w ^ p) + 2) / 4 := by
    simp_rw [div_eq_mul_inv, ← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const]
    ring
  have hamp :
      (𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, (x w + x z + 2) ^ p) ≤
        (4 : ℝ) ^ p * max 1 (Real.sqrt M) := by
    calc
      _ ≤ (4 : ℝ) ^ p *
          𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, (x w ^ p + x z ^ p + 2) / 4 := by
        simp only [Finset.mul_expect]
        apply Finset.expect_le_expect
        intro w _
        exact Finset.expect_le_expect fun z _ => add_two_pow_le (hx w) (hx z) p
      _ = (4 : ℝ) ^ p * ((2 * (𝔼 w, x w ^ p) + 2) / 4) := by rw [hacc]
      _ ≤ _ := by
        have hcs : (𝔼 w, x w ^ p) ≤ Real.sqrt M := expect_pow_le_sqrt_double x p
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hcs, le_max_left (1 : ℝ) (Real.sqrt M),
          le_max_right (1 : ℝ) (Real.sqrt M)]
  have hdim' : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast hdim
  change M ≤ _
  calc
    M ≤ (Fintype.card V : ℝ) *
        𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, (2 * (p : ℝ) * ‖D w z‖) ^ p := hsymm
    _ ≤ (Fintype.card V : ℝ) * ((2 * (p : ℝ) * u) ^ p *
          ((4 : ℝ) ^ p * max 1 (Real.sqrt M))) := by
      gcongr
      exact hsharp.trans (mul_le_mul_of_nonneg_left hamp (by positivity))
    _ ≤ (2 : ℝ) ^ p * ((2 * (p : ℝ) * u) ^ p *
          ((4 : ℝ) ^ p * max 1 (Real.sqrt M))) := by gcongr
    _ = (16 * (p : ℝ) * u) ^ p * max 1 (Real.sqrt M) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
      rw [show (2 : ℝ) * (2 * (p : ℝ) * u) * 4 = 16 * (p : ℝ) * u by ring]

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
