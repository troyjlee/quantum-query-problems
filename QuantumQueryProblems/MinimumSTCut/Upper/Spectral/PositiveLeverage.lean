import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.ScoreAlgebra
import Mathlib.Basic.ENNReal.BigOperators

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact inverse formula and leverage trace identity on a grounded space
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped Matrix ENNReal BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a positive definite ground space the singular-ratio interface agrees
with the ordinary inverse, attained by the solution of the linear system. -/
theorem energyRatioScore_eq_inv (G : Matrix V V ℝ) (hG : G.PosDef)
    {w : ℝ} (hw : 0 ≤ w) (b : V → ℝ) :
    energyRatioScore G w b = ENNReal.ofReal (w * (b ⬝ᵥ G⁻¹ *ᵥ b)) := by
  by_cases hb : b = 0
  · simp [hb]
  let y := G⁻¹ *ᵥ b
  have hGy : G *ᵥ y = b := by
    rw [show y = G⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      G.mul_nonsing_inv (G.isUnit_iff_isUnit_det.mp hG.isUnit), one_mulVec]
  have hy : y ≠ 0 := by
    intro h
    rw [h, mulVec_zero] at hGy
    exact hb hGy.symm
  have hd : 0 < b ⬝ᵥ y := by
    simpa only [star_trivial, hGy, dotProduct_comm y b] using hG.dotProduct_mulVec_pos hy
  apply le_antisymm
  · rw [energyRatioScore_le_ofReal_iff G hG.posSemidef w b (mul_nonneg hw hd.le)]
    intro x
    have h := hG.star_dotProduct_mulVec_mul_le x y
    simp only [star_trivial, hGy, dotProduct_comm x b, dotProduct_comm y b, ← pow_two] at h
    exact (mul_le_mul_of_nonneg_left h hw).trans_eq (by ring)
  · unfold energyRatioScore
    refine le_trans ?_ (le_iSup _ y)
    rw [hGy, dotProduct_comm y b, ← ENNReal.ofReal_div_of_pos hd, pow_two, ← mul_assoc,
      mul_div_assoc, div_self hd.ne', mul_one]

/-- The positive definite Gram matrix of a public ground space. -/
def recordGram {I : Type*} [Fintype I] (w : I → ℝ) (b : I → V → ℝ) : Matrix V V ℝ :=
  ∑ i, weightedRankOne (w i) (b i)

theorem recordGram_posSemidef {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (b : I → V → ℝ) : (recordGram w b).PosSemidef := by
  unfold recordGram
  exact Matrix.posSemidef_sum _ fun i _ => weightedRankOne_posSemidef (hw i) _

theorem recordGram_energy {I : Type*} [Fintype I] (w : I → ℝ) (b : I → V → ℝ)
    (x : V → ℝ) :
    x ⬝ᵥ recordGram w b *ᵥ x = ∑ i, w i * (b i ⬝ᵥ x) ^ 2 := by
  simp [recordGram, sum_mulVec, dotProduct_sum, weightedRankOne_energy]

private theorem trace_mul_weightedRankOne (G : Matrix V V ℝ) (w : ℝ) (b : V → ℝ) :
    trace (G * weightedRankOne w b) = w * (b ⬝ᵥ G *ᵥ b) := by
  rw [weightedRankOne, mul_smul_comm, trace_smul, trace_mul_comm G, vecMulVec_mul,
    trace_vecMulVec, dotProduct_comm b, ← dotProduct_mulVec]
  rfl

/-- The grounded scores sum to the dimension of the ground space. -/
theorem sum_energyRatioScore_recordGram {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (b : I → V → ℝ)
    (hG : (recordGram w b).PosDef) :
    ∑ i, energyRatioScore (recordGram w b) (w i) (b i) = Fintype.card V := by
  let G := recordGram w b
  have h := G.nonsing_inv_mul (G.isUnit_iff_isUnit_det.mp hG.isUnit)
  have heq := congrArg Matrix.trace h
  have hG' : G = ∑ i, weightedRankOne (w i) (b i) := rfl
  rw [hG', mul_sum, trace_sum] at heq
  simp only [trace_mul_weightedRankOne, trace_one] at heq
  change (∑ i, energyRatioScore G (w i) (b i)) = _
  simp only [energyRatioScore_eq_inv G hG (hw _)]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · simp only [hG', heq, ENNReal.ofReal_natCast]
  · intro i _
    exact mul_nonneg (hw i)
      (by simpa only [star_trivial] using hG.inv.posSemidef.dotProduct_mulVec_nonneg (b i))

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
