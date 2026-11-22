import QuantumQueryProblems.MinimumSTCut.Upper.HalvingBudget
import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.RecursiveSampler

set_option linter.style.header false

/-! Explicit square-root hard budget for the finite recursive sampler. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open QuantumQueryComplexity
open QuantumQueryProblems.MinimumSTCut.Upper

theorem SamplerPlan.cap_le_uniform (P : SamplerPlan) (d n : ℕ) (α δ : ℝ)
    (hα₀ : 0 ≤ α) (hα : P.multiplier n ≤ α)
    (hδ₀ : 0 < δ) (hδ : δ ≤ P.overflow n) :
    P.cap d n ≤ min n ⌈(9 * α * (d : ℝ) + 1) / δ⌉₊ := by
  unfold SamplerPlan.cap sampleCap
  apply min_le_min_left
  apply Nat.ceil_mono
  have hA : 9 * P.multiplier n * (d : ℝ) + 1 ≤ 9 * α * (d : ℝ) + 1 := by
    gcongr
  have hB : 0 ≤ 9 * α * (d : ℝ) + 1 := by positivity
  calc
    _ ≤ (9 * α * (d : ℝ) + 1) / P.overflow n :=
      div_le_div_of_nonneg_right hA (hδ₀.le.trans hδ)
    _ ≤ _ := div_le_div_of_nonneg_left hB hδ₀ hδ

theorem SamplerPlan.budget_le_sqrt (P : SamplerPlan) (d N S : ℕ) (α δ : ℝ)
    (hS : 1 ≤ S) (hα₀ : 0 ≤ α) (hδ₀ : 0 < δ)
    (hα : ∀ n ≤ N, P.multiplier n ≤ α)
    (hδ : ∀ n ≤ N, δ ≤ P.overflow n)
    (hrep : ∀ n ≤ N, P.repeats n ≤ S) :
    P.budget d N ≤ (Nat.log 2 N + 1) * max P.bottom
      (294913 * S * ((N * (⌈(9 * α * (d : ℝ) + 1) / δ⌉₊ + 1)).sqrt + 1)) := by
  refine checked_halving_budget_le_sqrt (P.budget d) (P.cap d) P.repeats P.bottom N _ S hS
    (fun n hn => P.cap_le_uniform d n α δ hα₀ (hα n hn) hδ₀ (hδ n hn))
    (fun n hn => ⟨P.repeats_pos n, hrep n hn⟩) ?_ ?_
  · intro n _ hh
    rw [SamplerPlan.budget, dite_eq_left (show P.direct d n from hh)]
  · intro n _ hh
    rw [SamplerPlan.budget, dite_eq_right (show ¬ P.direct d n from hh)]

section Program
variable {ι σ V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype V] [DecidableEq V]

theorem recursiveSampler_budget_le_sqrt {L : ℕ} [NeZero L] (P : SamplerPlan)
    (w : σ → ℝ) (s t : σ → V) (N S : ℕ) (φ : Fin N ↪ ι) (α δ : ℝ)
    (hS : 1 ≤ S) (hα₀ : 0 ≤ α) (hδ₀ : 0 < δ)
    (hα : ∀ n ≤ N, P.multiplier n ≤ α)
    (hδ : ∀ n ≤ N, δ ≤ P.overflow n)
    (hrep : ∀ n ≤ N, P.repeats n ≤ S) :
    (recursiveSampler (L := L) P w s t N φ).budget ≤
      (Nat.log 2 N + 1) * max P.bottom
        (294913 * S * ((N * (⌈(9 * α * (Fintype.card V : ℝ) + 1) / δ⌉₊ + 1)).sqrt + 1)) :=
  (recursiveSampler_budget P w s t N φ).trans
    (P.budget_le_sqrt _ N S α δ hS hα₀ hδ₀ hα hδ hrep)

end Program

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
