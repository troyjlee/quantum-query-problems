import QuantumQueryProblems.MinimumSTCut.Upper.CoarseRefinement
import QuantumQueryProblems.MinimumSTCut.Upper.LayerEnergy
import QuantumQueryProblems.MinimumSTCut.Upper.MinorityUnion

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

/-!
# Lower bound on the actual gain of an admissible minority move
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset

variable {V : Type} [DecidableEq V]

/-- Unit cut contribution of one undirected record. -/
def cutUnit (S : Finset V) (x y : V) : ℚ :=
  if (x ∈ S ↔ y ∈ S) then 0 else 1

/-- Incidences from the moved vertices into their old minority side. -/
def intoMinority (Y X : Finset V) (x y : V) : ℚ :=
  (if x ∈ Y ∧ y ∈ X then 1 else 0) + (if y ∈ Y ∧ x ∈ X then 1 else 0)

private theorem move_mem (S Y : Finset V) (x : V) :
    x ∈ move S Y ↔ (x ∈ S ∧ x ∉ Y) ∨ (x ∈ Y ∧ x ∉ S) := by
  simp [move]

/-- Every record contributes at least this much to the actual gain. The source
shore has been oriented so its intersection with the part is the minority. -/
theorem minority_move_pointwise (P S X Y : Finset V) (hX : X = P ∩ S) (hY : Y ⊆ X)
    (x y : V) (bank residual : Bool) (hdisj : ¬ (bank = true ∧ residual = true))
    (hinert : bank = false → residual = false → (x ∈ Y ↔ y ∈ Y)) :
    (if bank = true ∧ x ∈ P ∧ y ∈ P then cutUnit X x y - cutUnit (X \ Y) x y else 0) +
      (if residual = true then incidenceCharge Y x y - 2 * intoMinority Y X x y else 0) -
      2 * outgoingCharge P Y x y ≤
      cutUnit S x y - cutUnit (move S Y) x y := by
  subst X
  have hx := hY (x := x)
  have hy := hY (x := y)
  cases bank <;> cases residual <;>
    by_cases hxp : x ∈ P <;> by_cases hyp : y ∈ P <;>
    by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S <;>
    by_cases hxy : x ∈ Y <;> by_cases hyy : y ∈ Y <;>
    norm_num [cutUnit, intoMinority, incidenceCharge, outgoingCharge, move_mem,
      hxp, hyp, hxs, hys, hxy, hyy] at *

/-- The summed lower gain estimate in record form. A caller identifies its
banked, residual, and inert records with the graph state; the theorem needs
only the two indicators to be disjoint and that omitted records are inert. -/
theorem minority_move_record_lower {E : Type} (all : Finset E)
    (u v : E → V) (w : E → ℚ) (hw : ∀ e ∈ all, 0 ≤ w e)
    (P S X Y : Finset V) (hX : X = P ∩ S) (hY : Y ⊆ X)
    (bank residual : E → Bool)
    (hdisj : ∀ e ∈ all, ¬ (bank e = true ∧ residual e = true))
    (hinert : ∀ e ∈ all, bank e = false → residual e = false → (u e ∈ Y ↔ v e ∈ Y)) :
    let knownGain := ∑ e ∈ all, w e *
      (if bank e = true ∧ u e ∈ P ∧ v e ∈ P
        then cutUnit X (u e) (v e) - cutUnit (X \ Y) (u e) (v e) else 0)
    let D := ∑ e ∈ all, w e * (if residual e = true then incidenceCharge Y (u e) (v e) else 0)
    let I := ∑ e ∈ all, w e * (if residual e = true then intoMinority Y X (u e) (v e) else 0)
    let W := ∑ e ∈ all, w e * outgoingCharge P Y (u e) (v e)
    knownGain + D - 2 * I - 2 * W ≤
      shoreRecordWeight all w u v S - shoreRecordWeight all w u v (move S Y) := by
  dsimp only
  have hp := sum_le_sum (s := all) fun e he => mul_le_mul_of_nonneg_left
    (minority_move_pointwise P S X Y hX hY (u e) (v e) (bank e) (residual e)
      (hdisj e he) (hinert e he)) (hw e he)
  have hf (e : E) : (if residual e = true then incidenceCharge Y (u e) (v e) -
      2 * intoMinority Y X (u e) (v e) else 0) =
      (if residual e = true then incidenceCharge Y (u e) (v e) else 0) -
      2 * (if residual e = true then intoMinority Y X (u e) (v e) else 0) := by
    split_ifs <;> norm_num
  simp only [hf, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at hp
  have hc (S' : Finset V) :
      (∑ e ∈ all, w e * cutUnit S' (u e) (v e)) = shoreRecordWeight all w u v S' := by
    apply sum_congr rfl
    intro e _
    unfold cutUnit
    split_ifs <;> simp
  rw [hc, hc] at hp
  have hfactor (f : E → ℚ) : (∑ e ∈ all, w e * (2 * f e)) =
      2 * ∑ e ∈ all, w e * f e := by
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    ring
  rw [hfactor, hfactor] at hp
  linarith


variable [Fintype V]

/-- Orienting the cut by either terminal leaves its record weight unchanged. -/
theorem shoreRecordWeight_compl {E : Type} (all : Finset E)
    (u v : E → V) (w : E → ℚ) (S : Finset V) :
    shoreRecordWeight all w u v Sᶜ = shoreRecordWeight all w u v S := by
  unfold shoreRecordWeight
  apply sum_congr rfl
  intro e _
  by_cases hu : u e ∈ S <;> by_cases hv : v e ∈ S <;> simp [hu, hv]

theorem move_compl (S Y : Finset V) : move Sᶜ Y = (move S Y)ᶜ := by
  ext v
  simp only [move_mem, mem_compl]
  tauto

theorem shoreRecordWeight_move_gain_compl {E : Type} (all : Finset E)
    (u v : E → V) (w : E → ℚ) (S Y : Finset V) :
    shoreRecordWeight all w u v Sᶜ - shoreRecordWeight all w u v (move Sᶜ Y) =
      shoreRecordWeight all w u v S - shoreRecordWeight all w u v (move S Y) := by
  rw [move_compl, shoreRecordWeight_compl, shoreRecordWeight_compl]

end QuantumQueryProblems.MinimumSTCut.Upper
