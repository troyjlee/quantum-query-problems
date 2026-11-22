import QuantumQueryComplexity.Spectral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Weighted rank-one records and singular energy-ratio scores

A record is represented without encoding a square root of its weight. Zero weights and zero
incidences include padded blanks. The energy-ratio definition is meaningful for singular
sketches: a positive record extending the sketch's range has infinite untruncated score and
clipped score one. This is an analytic interface, not yet a rational grounded-solve algorithm.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Matrix
open scoped Matrix ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Gram contribution of a weighted incidence record, including zero records. -/
def weightedRankOne (w : ℝ) (b : V → ℝ) : Matrix V V ℝ := w • Matrix.vecMulVec b b

@[simp] theorem weightedRankOne_apply (w : ℝ) (b : V → ℝ) (i j : V) :
    weightedRankOne w b i j = w * b i * b j := by
  simp [weightedRankOne, Matrix.vecMulVec, mul_assoc]

@[simp] theorem weightedRankOne_zero_weight (b : V → ℝ) : weightedRankOne 0 b = 0 := by
  simp [weightedRankOne]

@[simp] theorem weightedRankOne_zero_incidence (w : ℝ) :
    weightedRankOne w (0 : V → ℝ) = 0 := by
  ext i j
  simp

/-- The record energy is exactly its weighted squared incidence difference. -/
theorem weightedRankOne_energy (w : ℝ) (b x : V → ℝ) :
    x ⬝ᵥ (weightedRankOne w b) *ᵥ x = w * (b ⬝ᵥ x) ^ 2 := by
  rw [weightedRankOne, Matrix.smul_mulVec, dotProduct_smul, Matrix.vecMulVec_mulVec,
    dotProduct_smul]
  simp only [smul_eq_mul, op_smul_eq_mul, smul_eq_mul]
  rw [dotProduct_comm x b]
  ring

theorem weightedRankOne_posSemidef {w : ℝ} (hw : 0 ≤ w) (b : V → ℝ) :
    (weightedRankOne w b).PosSemidef := by
  have h : (Matrix.vecMulVec b b).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star b
  exact h.smul hw

/-- Analytic leverage score as a supremum of energy ratios, including singular sketches. -/
noncomputable def energyRatioScore (H : Matrix V V ℝ) (w : ℝ) (b : V → ℝ) : ℝ≥0∞ :=
  ⨆ x : V → ℝ, ENNReal.ofReal (w * (b ⬝ᵥ x) ^ 2) / ENNReal.ofReal (x ⬝ᵥ H *ᵥ x)

/-- Saturation used when a record extends the child's range. -/
noncomputable def clippedEnergyScore (H : Matrix V V ℝ) (w : ℝ) (b : V → ℝ) : ℝ≥0∞ :=
  min 1 (energyRatioScore H w b)

@[simp] theorem energyRatioScore_zero_weight (H : Matrix V V ℝ) (b : V → ℝ) :
    energyRatioScore H 0 b = 0 := by simp [energyRatioScore]

@[simp] theorem energyRatioScore_zero_incidence (H : Matrix V V ℝ) (w : ℝ) :
    energyRatioScore H w 0 = 0 := by simp [energyRatioScore]

/-- A positive record with nonzero energy on a kernel vector cannot have finite leverage. -/
theorem energyRatioScore_eq_top_of_kernel (H : Matrix V V ℝ) {w : ℝ} (hw : 0 < w)
    (b x : V → ℝ) (hx : H *ᵥ x = 0) (hbx : b ⬝ᵥ x ≠ 0) :
    energyRatioScore H w b = ⊤ := by
  apply top_unique
  have hnum : ENNReal.ofReal (w * (b ⬝ᵥ x) ^ 2) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hw (sq_pos_of_ne_zero hbx)))
  have hden : ENNReal.ofReal (x ⬝ᵥ H *ᵥ x) = 0 := by simp [hx]
  have hratio : ENNReal.ofReal (w * (b ⬝ᵥ x) ^ 2) /
      ENNReal.ofReal (x ⬝ᵥ H *ᵥ x) = ⊤ := ENNReal.div_eq_top.mpr (Or.inl ⟨hnum, hden⟩)
  rw [← hratio]
  exact le_iSup (fun x : V → ℝ =>
    ENNReal.ofReal (w * (b ⬝ᵥ x) ^ 2) / ENNReal.ofReal (x ⬝ᵥ H *ᵥ x)) x

theorem clippedEnergyScore_eq_one_of_kernel (H : Matrix V V ℝ) {w : ℝ} (hw : 0 < w)
    (b x : V → ℝ) (hx : H *ᵥ x = 0) (hbx : b ⬝ᵥ x ≠ 0) :
    clippedEnergyScore H w b = 1 := by
  simp [clippedEnergyScore, energyRatioScore_eq_top_of_kernel H hw b x hx hbx]

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
