import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.Grounding
import Mathlib.Analysis.Matrix.PosDef

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Whitening the positive definite grounded range
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Analytic normalizer. It need not be computed by the sampler. -/
structure Whitening (G : Matrix V V ℝ) where
  transform : Matrix V V ℝ
  inverse : Matrix V V ℝ
  symmetric : transformᵀ = transform
  inv_left : inverse * transform = 1
  inv_right : transform * inverse = 1
  normalize : transform * G * transform = 1

/-- Build the analytic normalizer with the pinned spectral theorem. -/
theorem whitening_exists (G : Matrix V V ℝ) (hG : G.PosDef) :
    Nonempty (Whitening G) := by
  let evals := hG.1.eigenvalues
  let r (i : V) := Real.sqrt (evals i)
  let E := Unitary.conjStarAlgAut ℝ _ hG.1.eigenvectorUnitary
  let D := diagonal r
  let C := diagonal (fun i => (r i)⁻¹)
  have hr (i : V) : 0 < r i := Real.sqrt_pos.mpr (hG.eigenvalues_pos i)
  have hr2 (i : V) : r i * r i = evals i :=
    Real.mul_self_sqrt (hG.eigenvalues_pos i).le
  have hG' : G = E (diagonal evals) := by
    simpa only [E, evals, RCLike.ofReal_real_eq_id, Function.id_comp] using hG.1.spectral_theorem
  have hCD : C * D = 1 := by
    change diagonal (fun i => (r i)⁻¹) * diagonal r = 1
    rw [diagonal_mul_diagonal, show (fun i => (r i)⁻¹ * r i) = (fun _ : V => 1) by
      funext i; exact inv_mul_cancel₀ (hr i).ne', diagonal_one]
  have hDC : D * C = 1 := by
    change diagonal r * diagonal (fun i => (r i)⁻¹) = 1
    rw [diagonal_mul_diagonal, show (fun i => r i * (r i)⁻¹) = (fun _ : V => 1) by
      funext i; exact mul_inv_cancel₀ (hr i).ne', diagonal_one]
  have hC : C * diagonal evals * C = 1 := by
    have hsq : diagonal evals = D * D := by
      change diagonal evals = diagonal r * diagonal r
      rw [diagonal_mul_diagonal]
      simp only [hr2]
    rw [hsq, ← mul_assoc, hCD, one_mul, hDC]
  refine ⟨⟨E C, E D, ?_, ?_, ?_, ?_⟩⟩
  · rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, ← map_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      show Cᵀ = C from diagonal_transpose _]
  · rw [← map_mul, hDC, map_one]
  · rw [← map_mul, hCD, map_one]
  · rw [hG', ← map_mul, ← map_mul, hC, map_one]

theorem Whitening.inv_eq {G : Matrix V V ℝ} (Q : Whitening G) :
    G⁻¹ = Q.transform * Q.transform := by
  have h : G * (Q.transform * Q.transform) = 1 := by
    calc
      _ = (Q.inverse * (Q.transform * G * Q.transform)) * Q.transform := by
        rw [← mul_assoc Q.inverse (Q.transform * G) Q.transform,
          ← mul_assoc Q.inverse Q.transform G, Q.inv_left, one_mul]
        simp only [mul_assoc]
      _ = 1 := by rw [Q.normalize, mul_one, Q.inv_left]
  have h1 := G.nonsing_inv_mul (Matrix.isUnit_det_of_right_inverse h)
  calc
    _ = G⁻¹ * (G * (Q.transform * Q.transform)) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem Whitening.score_eq {G : Matrix V V ℝ} (Q : Whitening G) (hG : G.PosDef)
    {w : ℝ} (hw : 0 ≤ w) (b : V → ℝ) :
    energyRatioScore G w b =
      ENNReal.ofReal (w * ((Q.transform *ᵥ b) ⬝ᵥ (Q.transform *ᵥ b))) := by
  rw [energyRatioScore_eq_inv G hG hw, Q.inv_eq, ← mulVec_mulVec]
  rw [← Q.symmetric, dotProduct_transpose_mulVec]
  rw [Q.symmetric]

/-- Congruence of a weighted record sum transforms only the incidence vectors. -/
theorem recordGram_congr {I : Type*} [Fintype I] (Q : Matrix V V ℝ) (w : I → ℝ)
    (b : I → V → ℝ) :
    Q * recordGram w b * Qᵀ = recordGram w (fun i => Q *ᵥ b i) := by
  simp only [recordGram, Finset.mul_sum, Finset.sum_mul, weightedRankOne,
    mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem Whitening.gram_eq_one {I : Type*} [Fintype I] (w : I → ℝ) (b : I → V → ℝ)
    (Q : Whitening (recordGram w b)) :
    recordGram w (fun i => Q.transform *ᵥ b i) = 1 := by
  rw [← recordGram_congr, Q.symmetric, Q.normalize]

/-- Form of the desired spectral sandwich as a bound on every potential. -/
def EnergySandwich (a : ℝ) (G H : Matrix V V ℝ) : Prop :=
  ∀ x, (1 - a) * (x ⬝ᵥ G *ᵥ x) ≤ x ⬝ᵥ H *ᵥ x ∧
    x ⬝ᵥ H *ᵥ x ≤ (1 + a) * (x ⬝ᵥ G *ᵥ x)

theorem Whitening.energy_transport {G : Matrix V V ℝ} (Q : Whitening G)
    (H : Matrix V V ℝ) (x : V → ℝ) :
    let y := Q.inverse *ᵥ x
    y ⬝ᵥ (Q.transform * H * Q.transform) *ᵥ y = x ⬝ᵥ H *ᵥ x := by
  dsimp only
  have hy : Q.transform *ᵥ Q.inverse *ᵥ x = x := by
    rw [mulVec_mulVec, Q.inv_right, one_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hy]
  conv_lhs => rw [← Q.symmetric]
  rw [dotProduct_transpose_mulVec, hy, dotProduct_comm]

/-- An operator-norm estimate on the normalized space implies the
multiplicative sandwich in the original (grounded) coordinates. -/
theorem Whitening.energySandwich_of_norm {G H : Matrix V V ℝ} (Q : Whitening G) {a : ℝ}
    (h : ‖Q.transform * H * Q.transform - 1‖ ≤ a) : EnergySandwich a G H := by
  intro x
  let y := Q.inverse *ᵥ x
  have hG := Q.energy_transport G x
  dsimp only at hG
  rw [Q.normalize, one_mulVec] at hG
  have hH := Q.energy_transport H x
  dsimp only at hH
  have hy : 0 ≤ y ⬝ᵥ y := QuantumQueryComplexity.dotProduct_self_nonneg _
  have habs := QuantumQueryComplexity.abs_dotProduct_mulVec_le
    (Q.transform * H * Q.transform - 1) y y
  rw [Matrix.sub_mulVec, dotProduct_sub, one_mulVec] at habs
  have hform :
      |y ⬝ᵥ (Q.transform * H * Q.transform) *ᵥ y - y ⬝ᵥ y| ≤ a * (y ⬝ᵥ y) := by
    calc
      _ ≤ ‖Q.transform * H * Q.transform - 1‖ * Real.sqrt (y ⬝ᵥ y) *
          Real.sqrt (y ⬝ᵥ y) := habs
      _ = ‖Q.transform * H * Q.transform - 1‖ * (y ⬝ᵥ y) := by
        rw [mul_assoc, Real.mul_self_sqrt hy]
      _ ≤ _ := mul_le_mul_of_nonneg_right h hy
  change y ⬝ᵥ y = _ at hG
  change y ⬝ᵥ (Q.transform * H * Q.transform) *ᵥ y = _ at hH
  rw [hH, hG] at hform
  have hh := abs_le.mp hform
  constructor <;> nlinarith only [hh.1, hh.2]

/-- A reweighted sample uses only original record directions. Grounding at
the original components therefore preserves its energies as well. -/
theorem recordGram_ground_energy_of_support {I : Type*} [Fintype I]
    (w w' : I → ℝ) (s t : I → V)
    (hsupport : ∀ i, w' i ≠ 0 → 0 < w i) (x : V → ℝ) :
    let r := componentRoot w s t
    let b := fun i => groundedIncidence r (s i) (t i)
    groundPotential r x ⬝ᵥ recordGram w' b *ᵥ groundPotential r x =
      x ⬝ᵥ recordGram w' (fun i => incidence (s i) (t i)) *ᵥ x := by
  dsimp only
  simp only [recordGram_energy, groundedIncidence_dot, incidence_dot, liftGrounded_groundPotential]
  apply sum_congr rfl
  intro i _
  by_cases hi : w' i = 0
  · simp [hi]
  · rw [componentRoot_eq (recordsConnected_endpoint s t i (hsupport i hi))]
    ring

/-- Pass a grounded sandwich back to *every* original potential, including
potentials in the ambient kernel of the input Laplacian. -/
theorem energySandwich_of_grounded {I : Type*} [Fintype I]
    (w w' : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : I → V)
    (hsupport : ∀ i, w' i ≠ 0 → 0 < w i) (a : ℝ)
    (h : EnergySandwich a (groundedGram w s t)
      (recordGram w' (fun i => groundedIncidence (componentRoot w s t) (s i) (t i)))) :
    EnergySandwich a (recordGram w (fun i => incidence (s i) (t i)))
      (recordGram w' (fun i => incidence (s i) (t i))) := by
  intro x
  have hh := h (groundPotential (componentRoot w s t) x)
  rwa [groundedGram_ground_energy w hw s t x,
    recordGram_ground_energy_of_support w w' s t hsupport x]
    at hh

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
