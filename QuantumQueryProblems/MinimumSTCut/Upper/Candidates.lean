import QuantumQueryProblems.MinimumSTCut.Upper.Atoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Candidate shores from a restricted sketched minimum

The reference minimum must be computed over feasible atom unions; minimizing over all shores
could discard a true optimum even if the sketch is accurate on the legal domain.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Legal (s)-(t) shores for the old atom partition. -/
def Feasible (P : Partition V) (s t : V) (S : Finset V) : Prop :=
  IsSTShore s t S ∧ Respects P S

/-- The sketched objective is minimized only over feasible old-atom unions. -/
def IsSketchMinimum (H : Finset V → ℚ) (P : Partition V) (s t : V) (S : Finset V) : Prop :=
  Feasible P s t S ∧ ∀ T, Feasible P s t T → H S ≤ H T

theorem exists_sketchMinimum (H : Finset V → ℚ) {P : Partition V} {s t : V}
    {S₀ : Finset V} (h₀ : Feasible P s t S₀) : ∃ S, IsSketchMinimum H P s t S := by
  classical
  let candidates := (univ : Finset (Finset V)).filter (Feasible P s t)
  have hne : candidates.Nonempty := ⟨S₀, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
  obtain ⟨S, hS, hv⟩ := exists_mem_eq_inf' hne H
  refine ⟨S, (mem_filter.mp hS).2, fun T hT => ?_⟩
  rw [← hv]
  exact inf'_le H (mem_filter.mpr ⟨mem_univ _, hT⟩)

/-- Accuracy one over 128 is the public constant used for the sweep's gain tests. -/
def sweepAccuracy : ℚ := 1 / 128

/-- Rational near-minimum test (no division or square root in the predicate). -/
def PassesCost (H : Finset V → ℚ) (S Sref : Finset V) : Prop :=
  (1 - sweepAccuracy) * H S ≤ (1 + sweepAccuracy) * H Sref

/-- Cut-cost accuracy only needs to hold for atom unions. -/
def CutAgreement (G : WGraph V) (H : Finset V → ℚ)
    (P : Partition V) (s t : V) : Prop :=
  ∀ S, Feasible P s t S →
    (1 - sweepAccuracy) * cutWeight G S ≤ H S ∧
      H S ≤ (1 + sweepAccuracy) * cutWeight G S

/-- Every globally optimal (s)-(t) shore that is an old-atom union passes the cost test. -/
theorem optimum_passes_cost {G : WGraph V} {H : Finset V → ℚ}
    {P : Partition V} {s t : V} {S Sref : Finset V}
    (hAgree : CutAgreement G H P s t) (href : IsSketchMinimum H P s t Sref)
    (hopt : IsMinSTShore G s t S) (hres : Respects P S) : PassesCost H S Sref := by
  have hS := (hAgree S ⟨hopt.1, hres⟩).2
  have hR := (hAgree Sref href.1).1
  have hm := hopt.2 Sref href.1.1
  change (1 - sweepAccuracy) * H S ≤ (1 + sweepAccuracy) * H Sref
  norm_num [sweepAccuracy] at hS hR ⊢
  linarith

/-- A passing feasible candidate has true cut cost at most twice any bound on an
old-atom optimum. In particular the rule still works if that optimum is zero. -/
theorem candidate_cutWeight_le_two {G : WGraph V} {H : Finset V → ℚ}
    {P : Partition V} {s t : V} {S Sref T : Finset V} {K : ℚ}
    (hAgree : CutAgreement G H P s t) (href : IsSketchMinimum H P s t Sref)
    (hS : Feasible P s t S) (hT : Feasible P s t T)
    (hK : cutWeight G T ≤ K) (hkeep : PassesCost H S Sref) :
    cutWeight G S ≤ 2 * K := by
  have hCK : 0 ≤ K := (cutWeight_nonneg G T).trans hK
  have hlo := (hAgree S hS).1
  have hhi := (hAgree T hT).2
  have hR := href.2 T hT
  unfold PassesCost at hkeep
  norm_num [sweepAccuracy] at hlo hhi hkeep
  linarith

end QuantumQueryProblems.MinimumSTCut.Upper
