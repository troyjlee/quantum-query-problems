import QuantumQueryProblems.MinimumCut.Basic
import Mathlib.Tactic.Linarith

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

/-!
# Bounding the union of all minority pieces

The deletion inequality is only needed on the legal sets (for example unions of old atoms).
The final union can be arbitrarily large; no estimate that assumes a small minority is applied
to the union itself.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [DecidableEq V]

/-- Submodularity on the intersection- and union-closed legal domain. -/
def IsSubmodularOn (legal : Finset V → Prop) (F : Finset V → ℚ) : Prop :=
  ∀ A B, legal A → legal B → F (A ∪ B) + F (A ∩ B) ≤ F A + F B

/-- Adding a minority of a retained shore to an existing legal union cannot raise the
potential, provided deleting the new elements from that minority cannot decrease it. -/
theorem potential_union_le {legal : Finset V → Prop} {F : Finset V → ℚ}
    (hsub : IsSubmodularOn legal F)
    (hdiff : ∀ A B, legal A → legal B → legal (A \ B))
    {X U : Finset V} (hX : legal X) (hU : legal U)
    (hdelete : ∀ Y ⊆ X, legal Y → F X ≤ F (X \ Y)) :
    F (U ∪ X) ≤ F U := by
  have hY : X \ U ⊆ X := sdiff_subset
  have hd := hdelete (X \ U) hY (hdiff X U hX hU)
  have hset : X \ (X \ U) = U ∩ X := by
    ext v
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hset] at hd
  have hs := hsub U X hU hX
  linarith

/-- Finite union of candidate minorities. Crucially, membership in `pieces` is only
required of the summands, not of the accumulated union. -/
theorem potential_biUnion_le_empty {legal : Finset V → Prop} {F : Finset V → ℚ}
    (hsub : IsSubmodularOn legal F) (hempty : legal ∅)
    (hunion : ∀ A B, legal A → legal B → legal (A ∪ B))
    (hdiff : ∀ A B, legal A → legal B → legal (A \ B))
    (pieces : Finset (Finset V)) (hlegal : ∀ X ∈ pieces, legal X)
    (hdelete : ∀ X ∈ pieces, ∀ Y ⊆ X, legal Y → F X ≤ F (X \ Y)) :
    legal (pieces.biUnion id) ∧ F (pieces.biUnion id) ≤ F ∅ := by
  classical
  induction pieces using Finset.induction_on with
  | empty => simpa using hempty
  | @insert X pieces hnot ih =>
    have hX := hlegal X (mem_insert_self X pieces)
    have hXp := hdelete X (mem_insert_self X pieces)
    obtain ⟨hp, hpF⟩ := ih (fun Y hy => hlegal Y (mem_insert_of_mem hy))
      (fun Y hy => hdelete Y (mem_insert_of_mem hy))
    rw [biUnion_insert, id_eq]
    exact ⟨hunion X _ hX hp, union_comm X _ ▸ (potential_union_le hsub hdiff hX hp hXp).trans hpF⟩

private def crossingTerm (w : ℚ) (u v : V) (S : Finset V) : ℚ :=
  if u ∈ S ∧ v ∉ S then w else 0

private theorem crossingTerm_submodular {w : ℚ} (hw : 0 ≤ w)
    (u v : V) (A B : Finset V) :
    crossingTerm w u v (A ∪ B) + crossingTerm w u v (A ∩ B) ≤
      crossingTerm w u v A + crossingTerm w u v B := by
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;> by_cases hvA : v ∈ A <;>
    by_cases hvB : v ∈ B <;>
    simp [crossingTerm, huA, huB, hvA, hvB, hw]

variable [Fintype V]

private theorem cutWeight_as_full_sum (G : WGraph V) (S : Finset V) :
    cutWeight G S = ∑ u, ∑ v, crossingTerm (G.w u v) u v S := by
  have hS : Finset.univ.filter (· ∈ S) = S := by ext; simp
  have houter : cutWeight G S = ∑ u, if u ∈ S then ∑ v ∈ Sᶜ, G.w u v else 0 := by
    unfold cutWeight
    have ho := Finset.sum_filter (s := (Finset.univ : Finset V))
      (p := (· ∈ S)) (f := fun u => ∑ v ∈ Sᶜ, G.w u v)
    rw [hS] at ho
    exact ho
  rw [houter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ S
  · have hSc : Finset.univ.filter (· ∉ S) = Sᶜ := by ext; simp
    have hi := Finset.sum_filter (s := (Finset.univ : Finset V))
      (p := (· ∉ S)) (f := G.w u)
    rw [hSc] at hi
    simpa only [crossingTerm, hu, true_and, ite_true] using hi
  · simp [crossingTerm, hu]

/-- Cut weight is submodular (the pointwise proof does not even need symmetry). -/
theorem cutWeight_submodular (G : WGraph V) (A B : Finset V) :
    cutWeight G (A ∪ B) + cutWeight G (A ∩ B) ≤ cutWeight G A + cutWeight G B := by
  simp only [cutWeight_as_full_sum, ← Finset.sum_add_distrib]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
    crossingTerm_submodular (G.nonneg u v) u v A B

private theorem sum_vertices_modular (f : V → ℚ) (A B : Finset V) :
    (∑ v ∈ A ∪ B, f v) + (∑ v ∈ A ∩ B, f v) =
      (∑ v ∈ A, f v) + (∑ v ∈ B, f v) := by
  exact Finset.sum_union_inter

/-- Explicit submodular potential: a known nonnegative cut plus a signed modular term.
The residual degrees and outside weights need not be stored by the algorithm. -/
def minorityPotential (J : WGraph V) (degree outside : V → ℚ) (S : Finset V) : ℚ :=
  cutWeight J S + (∑ v ∈ S, degree v) / 2 - 2 * (∑ v ∈ S, outside v)

theorem minorityPotential_submodular (J : WGraph V) (degree outside : V → ℚ)
    (legal : Finset V → Prop) :
    IsSubmodularOn legal (minorityPotential J degree outside) := by
  intro A B _ _
  unfold minorityPotential
  linarith [cutWeight_submodular J A B, sum_vertices_modular degree A B,
    sum_vertices_modular outside A B]

/-- The upper and lower gain estimates together give the common potential's
deletion inequality. The linear terms in the potential are taken on vertices,
so every removed vertex contributes exactly once. -/
theorem minorityPotential_delete_of_gain (J : WGraph V) (degree outside : V → ℚ)
    {X Y : Finset V} (hY : Y ⊆ X) {g : ℚ}
    (hupper : g ≤ 3 / 8 * (∑ v ∈ Y, degree v))
    (hlower : cutWeight J X - cutWeight J (X \ Y) +
      7 / 8 * (∑ v ∈ Y, degree v) - 2 * (∑ v ∈ Y, outside v) ≤ g) :
    minorityPotential J degree outside X ≤ minorityPotential J degree outside (X \ Y) := by
  have hd := Finset.sum_sdiff hY (f := degree)
  have hw := Finset.sum_sdiff hY (f := outside)
  unfold minorityPotential
  linarith

/-- The deterministic minority-union checkpoint. Unknown incidence volume on the union
of all retained minorities is at most four times its exterior weight. -/
theorem minorityUnion_volume_le {legal : Finset V → Prop}
    (hempty : legal ∅) (hunion : ∀ A B, legal A → legal B → legal (A ∪ B))
    (hdiff : ∀ A B, legal A → legal B → legal (A \ B))
    (J : WGraph V) (degree outside : V → ℚ)
    (pieces : Finset (Finset V)) (hlegal : ∀ X ∈ pieces, legal X)
    (hdelete : ∀ X ∈ pieces, ∀ Y ⊆ X, legal Y →
      minorityPotential J degree outside X ≤ minorityPotential J degree outside (X \ Y)) :
    (∑ v ∈ pieces.biUnion id, degree v) ≤ 4 * (∑ v ∈ pieces.biUnion id, outside v) := by
  have h := (potential_biUnion_le_empty (minorityPotential_submodular J degree outside legal)
    hempty hunion hdiff pieces hlegal hdelete).2
  have h0 : minorityPotential J degree outside ∅ = 0 := by simp [minorityPotential, cutWeight]
  rw [h0, minorityPotential] at h
  linarith [cutWeight_nonneg J (pieces.biUnion id)]

end QuantumQueryProblems.MinimumSTCut.Upper
