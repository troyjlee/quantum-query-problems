import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.SamplerEvents

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! Decode a finite spectral sketch to rational records for the cut sweep. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral
open Finset Matrix
open scoped Matrix BigOperators

variable {ι σ V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype V] [DecidableEq V]

/-- Blank records can be ignored even if present after an exact read. -/
def positiveSketch {L : ℕ} (w : σ → ℚ) (R : SketchCode ι σ L) :
    SketchCode ι σ L := R.filter (fun r => 0 < w r.1.2)

def rationalSketchWeight {L : ℕ} (w : σ → ℚ) (r : (ι × σ) × Fin (L + 1)) : ℚ :=
  w r.1.2 / ((r.2.val : ℚ) / L)

theorem rationalSketchWeight_nonneg {L : ℕ} (w : σ → ℚ)
    (hw : ∀ v, 0 ≤ w v) (r : (ι × σ) × Fin (L + 1)) :
    0 ≤ rationalSketchWeight w r := by
  unfold rationalSketchWeight
  exact div_nonneg (hw _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem positiveSketch_loopless {L : ℕ} (w : σ → ℚ) (s t : σ → V)
    (he : ∀ a, 0 < w a → s a ≠ t a) (R : SketchCode ι σ L)
    (r : (ι × σ) × Fin (L + 1)) (hr : r ∈ positiveSketch w R) :
    s r.1.2 ≠ t r.1.2 :=
  he _ (mem_filter.mp hr).2

def rationalSketchEnergy {L : ℕ} (w : σ → ℚ) (s t : σ → V)
    (R : SketchCode ι σ L) (y : V → ℚ) : ℚ :=
  ∑ r ∈ positiveSketch w R, rationalSketchWeight w r * (y (s r.1.2) - y (t r.1.2)) ^ 2

def rationalInputEnergy {n : ℕ} (x : ι → σ) (φ : Fin n ↪ ι) (w : σ → ℚ)
    (s t : σ → V) (y : V → ℚ) : ℚ :=
  ∑ i, w (x (φ i)) * (y (s (x (φ i))) - y (t (x (φ i)))) ^ 2

theorem decodeSketch_energy_rational {L : ℕ} (w : σ → ℚ) (hw : ∀ v, 0 ≤ w v)
    (s t : σ → V) (R : SketchCode ι σ L) (y : V → ℚ) :
    (fun u => (y u : ℝ)) ⬝ᵥ (decodeSketch L (fun v => (w v : ℝ)) s t R) *ᵥ
      (fun u => (y u : ℝ)) = (rationalSketchEnergy w s t R y : ℝ) := by
  unfold decodeSketch rationalSketchEnergy rationalSketchWeight positiveSketch
  simp only [sum_mulVec, dotProduct_sum, weightedRankOne_energy, incidence_dot, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_sub]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  · rfl
  · rename_i hr
    have hz : w r.1.2 = 0 := le_antisymm (le_of_not_gt hr) (hw _)
    simp [hz]

theorem inputGram_energy_rational {n : ℕ} (x : ι → σ) (φ : Fin n ↪ ι)
    (w : σ → ℚ) (s t : σ → V) (y : V → ℚ) :
    (fun u => (y u : ℝ)) ⬝ᵥ (inputGram x φ (fun v => (w v : ℝ)) s t) *ᵥ
      (fun u => (y u : ℝ)) = (rationalInputEnergy x φ w s t y : ℝ) := by
  simp only [inputGram, rationalInputEnergy, recordGram_energy, incidence_dot, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_sub]

/-- Spectral correctness yields the rational absolute-error form used by the
deterministic cut proof, with zero-weight records removed. -/
theorem goodSketch_rationalEnergy {n L : ℕ} (x : ι → σ) (φ : Fin n ↪ ι)
    (w : σ → ℚ) (hw : ∀ a, 0 ≤ w a) (s t : σ → V) (a : ℚ)
    (R : SketchCode ι σ L) (hR : GoodSketch x φ (fun v => (w v : ℝ)) s t a (some R))
    (y : V → ℚ) :
    |rationalSketchEnergy w s t R y - rationalInputEnergy x φ w s t y| ≤
      a * rationalInputEnergy x φ w s t y := by
  have h := hR (fun u => (y u : ℝ))
  rw [decodeSketch_energy_rational w hw, inputGram_energy_rational] at h
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hl : -((a : ℝ) * (rationalInputEnergy x φ w s t y : ℝ)) ≤
        (rationalSketchEnergy w s t R y : ℝ) - (rationalInputEnergy x φ w s t y : ℝ) := by
      linarith only [h.1]
    exact_mod_cast hl
  · have hu : (rationalSketchEnergy w s t R y : ℝ) - (rationalInputEnergy x φ w s t y : ℝ) ≤
        (a : ℝ) * (rationalInputEnergy x φ w s t y : ℝ) := by
      linarith only [h.2]
    exact_mod_cast hu

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
