import QuantumQueryProblems.MinimumSTCut.Upper.Gain
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.BigOperators

set_option linter.style.header false

/-!
# Spectral polarization without invertibility

Restrict the sandwich to the two-dimensional span of the vectors in the gain
test. Subtracting the expansions at opposite parameters cancels the diagonal
errors; a nonpositive discriminant gives the sharp mixed-energy bound even in a
degenerate span.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset

/-- A two-vector compression of the spectral sandwich, with diagonal reference
energies `A, C`, diagonal errors `e, f`, and mixed error `b`.
This formulation requires neither a matrix inverse nor positive definiteness. -/
theorem polarization_sq {ε A C e f b p : ℚ}
    (hs : ∀ t : ℚ, |e * (t * t) + 2 * b * t + f| ≤
      ε * (A * (t * t) + 2 * p * t + C)) :
    b ^ 2 ≤ ε ^ 2 * A * C := by
  have hpoly (t : ℚ) : |2 * b * t| ≤ ε * (A * (t * t) + C) := by
    have h1 := hs t
    have h2 := hs (-t)
    have hsum := abs_sub (e * (t * t) + 2 * b * t + f)
      (e * ((-t) * (-t)) + 2 * b * (-t) + f)
    have hsub : (e * (t * t) + 2 * b * t + f) -
        (e * ((-t) * (-t)) + 2 * b * (-t) + f) = 2 * (2 * b * t) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 2 by norm_num)] at hsum
    linarith only [hsum, h1, h2]
  have hd := discrim_le_zero (a := ε * A) (b := -(2 * b)) (c := ε * C) fun t => by
    have hh := le_of_abs_le (hpoly t)
    linarith only [hh]
  unfold discrim at hd
  nlinarith only [hd]

private theorem sum_sq_weighted_real {ι : Type} (layers : Finset ι)
    (err U V : ι → ℝ) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hU : ∀ h, 0 ≤ U h) (hV : ∀ h, 0 ≤ V h)
    (hErr : ∀ h ∈ layers, K * (err h) ^ 2 ≤ a ^ 2 * U h * V h) :
    K * (∑ h ∈ layers, err h) ^ 2 ≤ a ^ 2 * (∑ h ∈ layers, U h) * (∑ h ∈ layers, V h) := by
  have hh (h : ι) (hm : h ∈ layers) :
      √K * |err h| ≤ a * (√(U h) * √(V h)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt hK, mul_pow, mul_pow, Real.sq_sqrt (hU h),
      Real.sq_sqrt (hV h), ← mul_assoc]
    exact hErr h hm
  have hs : √K * |∑ h ∈ layers, err h| ≤
      a * (√(∑ h ∈ layers, U h) * √(∑ h ∈ layers, V h)) := by
    calc
      _ ≤ √K * ∑ h ∈ layers, |err h| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
      _ ≤ a * ∑ h ∈ layers, √(U h) * √(V h) := by
        rw [mul_sum, mul_sum]
        exact sum_le_sum hh
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le layers hU hV) ha
  apply (sq_le_sq₀ (by positivity) (by positivity)).mpr at hs
  rw [mul_pow, sq_abs, Real.sq_sqrt hK, mul_pow, mul_pow,
    Real.sq_sqrt (sum_nonneg fun h _ => hU h), Real.sq_sqrt (sum_nonneg fun h _ => hV h),
    ← mul_assoc] at hs
  exact hs

/-- Weighted Cauchy–Schwarz for accumulating layer errors, stated over the
rational quantities used by the acceptance predicate. -/
theorem sum_sq_weighted {ι : Type} (layers : Finset ι)
    (err U V : ι → ℚ) {K a : ℚ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hU : ∀ h, 0 ≤ U h) (hV : ∀ h, 0 ≤ V h)
    (hErr : ∀ h ∈ layers, K * (err h) ^ 2 ≤ a ^ 2 * U h * V h) :
    K * (∑ h ∈ layers, err h) ^ 2 ≤ a ^ 2 * (∑ h ∈ layers, U h) * (∑ h ∈ layers, V h) := by
  have hR := sum_sq_weighted_real layers (fun h => (err h : ℝ)) (fun h => (U h : ℝ))
    (fun h => (V h : ℝ)) (K := (K : ℝ)) (a := (a : ℝ)) (by exact_mod_cast hK)
    (by exact_mod_cast ha) (fun h => by exact_mod_cast hU h)
    (fun h => by exact_mod_cast hV h) (fun h hm => by exact_mod_cast hErr h hm)
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact hR

/-- Assemble the scalar error hypothesis of the rational gain filter from
per-layer two-vector sandwiches and energy bounds. -/
theorem gainError_of_layer_sandwich {ι : Type} (layers : Finset ι)
    (ε A B e f err p C D h : ι → ℚ) {K g ghat : ℚ} (hK : 0 ≤ K)
    (hD : ∀ i, 0 ≤ D i) (hC : ∀ i, 0 ≤ C i) (hh : ∀ i, 0 ≤ h i)
    (hEnergy : ∀ i ∈ layers, 0 ≤ A i ∧ A i ≤ D i ∧ 0 ≤ B i ∧ B i ≤ 4 * C i + D i)
    (hAcc : ∀ i ∈ layers, K * ε i ^ 2 ≤ sweepAccuracy ^ 2 * h i)
    (hSandwich : ∀ i ∈ layers, ∀ t : ℚ,
      |e i * (t * t) + 2 * err i * t + f i| ≤ ε i *
        (A i * (t * t) + 2 * p i * t + B i))
    (hGain : ghat - g = ∑ i ∈ layers, err i) :
    GainError K g ghat (∑ i ∈ layers, C i) (∑ i ∈ layers, D i)
      (∑ i ∈ layers, h i * D i) := by
  have hLocal i (hi : i ∈ layers) :
      K * (err i) ^ 2 ≤ sweepAccuracy ^ 2 * (h i * D i) * (4 * C i + D i) := by
    obtain ⟨hA, hDA, hB, hDB⟩ := hEnergy i hi
    have hOne : ε i ^ 2 * A i * B i ≤ ε i ^ 2 * D i * (4 * C i + D i) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hDA (sq_nonneg _)) hDB hB
      exact mul_nonneg (sq_nonneg _) (hD i)
    calc
      _ ≤ K * (ε i ^ 2 * A i * B i) :=
        mul_le_mul_of_nonneg_left (polarization_sq (hSandwich i hi)) hK
      _ ≤ K * (ε i ^ 2 * D i * (4 * C i + D i)) := mul_le_mul_of_nonneg_left hOne hK
      _ = K * ε i ^ 2 * D i * (4 * C i + D i) := by ring
      _ ≤ sweepAccuracy ^ 2 * h i * D i * (4 * C i + D i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAcc i hi) (hD i))
          (by linarith [hC i, hD i])
      _ = _ := by ring
  have hMain := sum_sq_weighted layers err (fun i => h i * D i)
    (fun i => 4 * C i + D i) hK (show 0 ≤ sweepAccuracy by norm_num [sweepAccuracy])
    (fun i => mul_nonneg (hh i) (hD i)) (fun i => by linarith [hC i, hD i]) hLocal
  unfold GainError
  rw [hGain]
  simpa only [sum_add_distrib, ← mul_sum] using hMain

end QuantumQueryProblems.MinimumSTCut.Upper
