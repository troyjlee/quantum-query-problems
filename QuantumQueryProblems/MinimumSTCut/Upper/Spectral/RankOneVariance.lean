import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.EnergyScore
import Mathlib.Analysis.Matrix.PosDef

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem weightedRankOne_transpose (w : ℝ) (b : V → ℝ) :
    (weightedRankOne w b)ᵀ = weightedRankOne w b := by
  ext i j
  simp only [transpose_apply, weightedRankOne_apply]
  ring

theorem weightedRankOne_sub (a b : ℝ) (x : V → ℝ) :
    weightedRankOne a x - weightedRankOne b x = weightedRankOne (a - b) x := by
  simp only [weightedRankOne, sub_smul]

theorem weightedRankOne_sq (w : ℝ) (b : V → ℝ) :
    (weightedRankOne w b) ^ 2 = weightedRankOne (w ^ 2 * (b ⬝ᵥ b)) b := by
  rw [pow_two, weightedRankOne, smul_mul_smul, vecMulVec_mul_vecMulVec]
  ext i j
  simp [weightedRankOne, Matrix.vecMulVec, smul_eq_mul, pow_two, mul_assoc, mul_left_comm]

private theorem weightedRankOne_diff_dominated {a b u : ℝ} (x : V → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a * (x ⬝ᵥ x) ≤ u) (hb' : b * (x ⬝ᵥ x) ≤ u) :
    (u • (weightedRankOne a x + weightedRankOne b x) -
      (weightedRankOne a x - weightedRankOne b x) ^ 2).PosSemidef := by
  have hdot : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have ha'' := mul_le_mul_of_nonneg_right ha' ha
  have hb'' := mul_le_mul_of_nonneg_right hb' hb
  have hcross := mul_nonneg (mul_nonneg ha hb) hdot
  have h : 0 ≤ u * (a + b) - (a - b) ^ 2 * (x ⬝ᵥ x) := by
    nlinarith only [ha'', hb'', hcross]
  rw [weightedRankOne_sub, weightedRankOne_sq]
  have heq : u • (weightedRankOne a x + weightedRankOne b x) -
      weightedRankOne ((a - b) ^ 2 * (x ⬝ᵥ x)) x =
      weightedRankOne (u * (a + b) - (a - b) ^ 2 * (x ⬝ᵥ x)) x := by
    simp [weightedRankOne, ← add_smul, smul_smul, sub_smul]
  rw [heq]
  exact weightedRankOne_posSemidef h x

/-- The real operator norm is monotone under PSD domination
on positive semidefinite matrices. -/
theorem norm_le_of_psd_domination {A B : Matrix V V ℝ} (hA : A.PosSemidef)
    (hDom : (B - A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  apply QuantumQueryComplexity.norm_le_of_forall_abs_eigenvalues_le hA.1 (norm_nonneg B)
  intro i
  let x : V → ℝ := hA.1.eigenvectorBasis i
  have hx : Real.sqrt (x ⬝ᵥ x) = 1 := by
    rw [← QuantumQueryComplexity.norm_toLp_eq]
    exact hA.1.eigenvectorBasis.orthonormal.1 i
  have hquad : hA.1.eigenvalues i = x ⬝ᵥ A *ᵥ x := by
    simpa [x] using hA.1.eigenvalues_eq i
  have h := hDom.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h
  rw [abs_of_nonneg (hA.eigenvalues_nonneg i), hquad]
  exact (sub_nonneg.mp h).trans ((le_abs_self _).trans (by
    simpa only [hx, mul_one] using QuantumQueryComplexity.abs_dotProduct_mulVec_le B x x))

/-- Independent copies of one rank-one record have a common direction.
The squared differences are therefore dominated by the sum of the original samples
times the maximal individual leverage bound. -/
theorem rankOne_diff_variance_norm_le {I : Type*} [Fintype I] (b : I → V → ℝ)
    (c d : I → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hc' : ∀ i, c i * (b i ⬝ᵥ b i) ≤ u)
    (hd' : ∀ i, d i * (b i ⬝ᵥ b i) ≤ u) :
    ‖∑ i, (weightedRankOne (c i) (b i) - weightedRankOne (d i) (b i)) ^ 2‖ ≤
      u * (‖∑ i, weightedRankOne (c i) (b i)‖ + ‖∑ i, weightedRankOne (d i) (b i)‖) := by
  let C (i : I) := weightedRankOne (c i) (b i)
  let D (i : I) := weightedRankOne (d i) (b i)
  change ‖∑ i, (C i - D i) ^ 2‖ ≤ u * (‖∑ i, C i‖ + ‖∑ i, D i‖)
  have hVar : (∑ i, (C i - D i) ^ 2).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro i _
    have hi : (C i - D i)ᴴ = C i - D i := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_sub]
      simp only [C, D, weightedRankOne_transpose]
    simpa only [hi, ← pow_two] using Matrix.posSemidef_conjTranspose_mul_self (C i - D i)
  have hDom : (u • ((∑ i, C i) + ∑ i, D i) - ∑ i, (C i - D i) ^ 2).PosSemidef := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Matrix.posSemidef_sum _ (fun i _ =>
      weightedRankOne_diff_dominated (b i) (hc i) (hd i) (hc' i) (hd' i))
  calc
    _ ≤ ‖u • ((∑ i, C i) + ∑ i, D i)‖ :=
      norm_le_of_psd_domination hVar hDom
    _ = u * ‖(∑ i, C i) + ∑ i, D i‖ := by rw [norm_smul, Real.norm_of_nonneg hu]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_add_le _ _) hu

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
