import QuantumQueryProblems.MinimumSTCut.Upper.Round

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Exact graph cut algebra for residual spectral layers
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem record_cutUnit_eq (S : Finset V) (x y : V) :
    (indicator S x - indicator S y) ^ 2 = cutUnit S x y := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> norm_num [indicator, cutUnit, hx, hy]

theorem layerForm_cut {E : Type} (all : Finset E) (u v : E → V) (w : E → ℚ) (S : Finset V) :
    layerForm all u v w (indicator S) (indicator S) = shoreRecordWeight all w u v S := by
  unfold layerForm shoreRecordWeight
  apply sum_congr rfl
  intro e _
  rw [mul_assoc, ← sq, record_cutUnit_eq]
  unfold cutUnit
  split_ifs <;> simp

theorem layerVolume_singletons {E : Type} (all : Finset E) (u v : E → V) (w : E → ℚ)
    (Y : Finset V) (hloop : ∀ e ∈ all, u e ≠ v e) :
    layerVolume all u v w Y =
      ∑ x ∈ Y, layerForm all u v w (indicator {x}) (indicator {x}) := by
  classical
  simp only [layerForm_cut, shoreRecordWeight]
  unfold layerVolume
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have h (x : V) :
      (if (u e ∈ ({x} : Finset V) ↔ v e ∈ ({x} : Finset V)) then 0 else w e) =
        (if x = u e then w e else 0) + (if x = v e then w e else 0) := by
    by_cases hu : x = u e
    · subst x
      simp [hloop e he, Ne.symm (hloop e he)]
    · by_cases hv : x = v e
      · subst x
        simp [hloop e he, Ne.symm (hloop e he)]
      · simp [hu, hv, Ne.symm hu, Ne.symm hv]
  simp only [h, sum_add_distrib, sum_ite_eq', indicator]
  by_cases hu : u e ∈ Y <;> by_cases hv : v e ∈ Y <;> simp [hu, hv, ← two_mul, mul_comm]

/-- Exact residual decomposition on an old-atom union: an omitted unbanked
edge cannot cross such a shore. -/
theorem cutWeight_eq_bank_add_residual (G : WGraph V) (B : EdgeBank V)
    (hB : B.ExactFor G) (old : Partition V) (S : Finset V) (hS : Respects old S) :
    cutWeight G S = cutWeight (internalBank B univ) S +
      shoreRecordWeight (residualEdges G B old) G.wPair (fun e => (recordEnds e).1)
        (fun e => (recordEnds e).2) S := by
  classical
  rw [← shoreRecordWeight_eq_cutWeight G S, internalBank_cutWeight_eq G B hB]
  unfold shoreRecordWeight bankedInside residualEdges
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  let x := (recordEnds e).1
  let y := (recordEnds e).2
  by_cases hb : B.record e = none
  · by_cases hP : old.part x = old.part y
    · have hx : x ∈ old.part x := old.mem_part (mem_univ _)
      have hy : y ∈ old.part x := hP.symm ▸ old.mem_part (mem_univ _)
      have hse := (respects_iff_pairwise old S).mp hS _ (old.part_mem.mpr (mem_univ x)) _ hx _ hy
      simp [hb, hP, hse, x, y]
    · simp [hb, hP, x, y]
  · have hsome : (B.record e).isSome := by
      cases h : B.record e with
      | none => exact False.elim (hb h)
      | some a => rfl
    unfold cutUnit
    split_ifs <;> simp_all

/-- Fiber sums for any explicit layer selector. -/
theorem residual_fiber_sum {I : Type} [DecidableEq I]
    (R : Finset (Sym2 V)) (layers : Finset I) (index : Sym2 V → I)
    (hi : ∀ e ∈ R, index e ∈ layers) (f : Sym2 V → ℚ) :
    (∑ i ∈ layers, ∑ e ∈ R.filter (fun e => index e = i), f e) = ∑ e ∈ R, f e :=
  sum_fiberwise_of_maps_to hi f

theorem respects_move {old : Partition V} {S Y : Finset V}
    (hS : Respects old S) (hY : Respects old Y) : Respects old (move S Y) :=
  respects_union (respects_sdiff hS hY) (respects_sdiff hY hS)

end QuantumQueryProblems.MinimumSTCut.Upper
