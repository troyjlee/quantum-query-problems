import QuantumQueryProblems.MinimumCut.Contraction
import QuantumQueryProblems.MinimumSTCut.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Legal shores and coarsening of the old atoms
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Partition (V : Type) [Fintype V] [DecidableEq V] :=
  Finpartition (univ : Finset V)

/-- The argument order records the direction in which information is forgotten. -/
def Coarsens (Q P : Partition V) : Prop :=
  ∀ A ∈ P.parts, ∃ B ∈ Q.parts, A ⊆ B

theorem respects_iff_pairwise (P : Partition V) (S : Finset V) :
    Respects P S ↔ ∀ A ∈ P.parts, ∀ u ∈ A, ∀ v ∈ A, (u ∈ S ↔ v ∈ S) := by
  constructor
  · intro h A hA u hu v hv
    rcases h A hA with hAS | hAS
    · exact iff_of_true (hAS hu) (hAS hv)
    · exact iff_of_false (mem_compl.mp (hAS hu)) (mem_compl.mp (hAS hv))
  · intro h A hA
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hA
    by_cases huS : u ∈ S
    · exact Or.inl (fun v hv => (h A hA u hu v hv).mp huS)
    · exact Or.inr (fun v hv => mem_compl.mpr (huS ∘ (h A hA u hu v hv).mpr))

theorem respects_empty (P : Partition V) : Respects P ∅ := by
  intro A _
  exact Or.inr (by simp)

theorem respects_union {P : Partition V} {S T : Finset V}
    (hS : Respects P S) (hT : Respects P T) : Respects P (S ∪ T) := by
  rw [respects_iff_pairwise] at hS hT ⊢
  intro A hA u hu v hv
  simp only [mem_union, hS A hA u hu v hv, hT A hA u hu v hv]

theorem respects_inter {P : Partition V} {S T : Finset V}
    (hS : Respects P S) (hT : Respects P T) : Respects P (S ∩ T) := by
  rw [respects_iff_pairwise] at hS hT ⊢
  intro A hA u hu v hv
  simp only [mem_inter, hS A hA u hu v hv, hT A hA u hu v hv]

theorem respects_sdiff {P : Partition V} {S T : Finset V}
    (hS : Respects P S) (hT : Respects P T) : Respects P (S \ T) := by
  rw [respects_iff_pairwise] at hS hT ⊢
  intro A hA u hu v hv
  simp only [mem_sdiff, hS A hA u hu v hv, hT A hA u hu v hv]

theorem crossingEdges_subset_of_coarsens {P Q : Partition V} (h : Coarsens Q P)
    (G : WGraph V) : crossingEdges G Q ⊆ crossingEdges G P := by
  intro e he
  obtain ⟨hpos, hnot⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hpos, fun ⟨A, hA, hAall⟩ => by
    obtain ⟨B, hB, hAB⟩ := h A hA
    exact hnot ⟨B, hB, fun v hv => hAB (hAall v hv)⟩⟩

/-- Every edge crossing a legal shore also crosses its old atom partition. -/
theorem cutEdges_subset_crossingEdges {P : Partition V} {S : Finset V}
    (hS : Respects P S) (G : WGraph V) : cutEdges G S ⊆ crossingEdges G P := by
  intro e he
  obtain ⟨hepos, u, hu, v, hv, rfl⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hepos, fun ⟨A, hA, hAall⟩ => by
    have huA := hAall u (by simp)
    have hvA := hAall v (by simp)
    exact (mem_compl.mp hv) ((respects_iff_pairwise P S).mp hS A hA u huA v hvA |>.mp hu)⟩

end QuantumQueryProblems.MinimumSTCut.Upper
