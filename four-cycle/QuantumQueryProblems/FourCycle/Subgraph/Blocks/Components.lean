import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Existence
import Mathlib.Combinatorics.SimpleGraph.Sum

set_option linter.style.header false

/-!
# Block transfer: the component that contains a block

Milestone B2 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, second part (item 4 of B2). Graph theory
only: this module imports only Mathlib and `Blocks.Existence`. B4 uses it to reduce a block of a
disconnected pattern to a block of one of its components.

**The component.** A copy of a connected graph lies in a single connected component of `H`
(`exists_component_of_connected`), since walks map to walks; a component is determined by any of
its vertices (`component_eq_of_mem`). A `NoCut` graph with a vertex is connected, so the image of
every block copy lies in a single component `C` (`IsBlock.exists_component`). Nothing is assumed
about the size of `C`: it need not be the largest component.

**The splitting** `H ≃ C ⊔ K` (`componentIso`). For any component `C`, the vertex equivalence
`V ≃ C ⊕ Cᶜ` (`Equiv.Set.sumCompl`) is a graph isomorphism from `H` to the disjoint sum
(`SimpleGraph.Sum`, `⊕g`) of the induced graphs on `C` and on its complement `K`: an edge of `H`
never joins `C` to its complement (`ConnectedComponent.mem_supp_congr_adj`). The induced graph
on `C` is connected (`ConnectedComponent.connected_toSimpleGraph`), and
`|V| = |C| + |K|` (`card_eq_card_supp_add`).

**Restricting the copy.** For any vertex set `A` containing the image of a block copy `c`, the
copy with values in `A` (`copyInduce`) is a block of `H.induce A` (`IsBlock.induce`): a vertex set
`S'` of `A` with a `NoCut` induced graph is, through its image in `V`, a vertex set of `H` with
an isomorphic induced graph (`induceImageIso`), so the arc bound of `c` applies. For a component
the converse holds too (`isBlock_induce_supp_iff`): a vertex set of `H` that contains the image and
has a `NoCut` induced graph is connected, so it lies in the component
(`subset_supp_of_connected`). Hence every block `B` of `H` is a block of the component that
contains it (`BlockIn.exists_component`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open SimpleGraph Function Set
open scoped SimpleGraph

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I}

/-! ## The component of a connected copy -/

/-- **A copy of a connected graph lies in one component.** -/
theorem exists_component_of_connected (hb : B.Connected) (c : B.Copy H) :
    ∃ C : H.ConnectedComponent, ∀ i, c i ∈ C.supp := by
  obtain ⟨i₀⟩ := hb.nonempty
  refine ⟨H.connectedComponentMk (c i₀), fun i => ?_⟩
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact ((hb.preconnected i₀ i).map c.toHom).symm

/-- A component is determined by any of its vertices. -/
theorem component_eq_of_mem {C D : H.ConnectedComponent} {v : V} (hC : v ∈ C.supp)
    (hD : v ∈ D.supp) : C = D :=
  hC.symm.trans hD

/-- A vertex set with a connected induced graph that meets a component lies in it. -/
theorem subset_supp_of_connected {S : Set V} (hS : (H.induce S).Connected)
    (C : H.ConnectedComponent) {v : V} (hv : v ∈ S) (hvC : v ∈ C.supp) : S ⊆ C.supp := by
  intro x hx
  have hr : H.Reachable v x := (hS.preconnected ⟨v, hv⟩ ⟨x, hx⟩).map (Embedding.induce S).toHom
  rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
  rw [← hvC]
  exact ConnectedComponent.sound hr.symm

/-! ## Splitting off a component -/

/-- **`H ≃ C ⊔ K`**: a graph is the disjoint sum of the induced graphs on a component `C` and on
its complement. -/
noncomputable def componentIso (C : H.ConnectedComponent) :
    H ≃g H.induce C.supp ⊕g H.induce C.suppᶜ := by
  classical
  exact
    { toEquiv := (Equiv.Set.sumCompl C.supp).symm
      map_rel_iff' := fun {x y} => by
        by_cases hx : x ∈ C.supp <;> by_cases hy : y ∈ C.supp
        · rw [Equiv.Set.sumCompl_symm_apply_of_mem hx, Equiv.Set.sumCompl_symm_apply_of_mem hy]
          exact Iff.rfl
        · rw [Equiv.Set.sumCompl_symm_apply_of_mem hx, Equiv.Set.sumCompl_symm_apply_of_notMem hy]
          exact ⟨fun h => by simp at h, fun h => (hy ((C.mem_supp_congr_adj h).1 hx)).elim⟩
        · rw [Equiv.Set.sumCompl_symm_apply_of_notMem hx, Equiv.Set.sumCompl_symm_apply_of_mem hy]
          exact ⟨fun h => by simp at h, fun h => (hx ((C.mem_supp_congr_adj h).2 hy)).elim⟩
        · rw [Equiv.Set.sumCompl_symm_apply_of_notMem hx,
            Equiv.Set.sumCompl_symm_apply_of_notMem hy]
          exact Iff.rfl }

theorem componentIso_apply_of_mem (C : H.ConnectedComponent) {x : V} (hx : x ∈ C.supp) :
    componentIso C x = Sum.inl ⟨x, hx⟩ := by
  classical
  exact Equiv.Set.sumCompl_symm_apply_of_mem hx

theorem componentIso_apply_of_notMem (C : H.ConnectedComponent) {x : V} (hx : x ∉ C.supp) :
    componentIso C x = Sum.inr ⟨x, hx⟩ := by
  classical
  exact Equiv.Set.sumCompl_symm_apply_of_notMem hx

/-- The induced graph on a component is connected. -/
theorem connected_induce_supp (C : H.ConnectedComponent) : (H.induce C.supp).Connected :=
  C.connected_toSimpleGraph

/-- `|V| = |C| + |K|`. -/
theorem card_eq_card_supp_add [Finite V] (C : H.ConnectedComponent) :
    Nat.card V = Nat.card C.supp + Nat.card (C.suppᶜ : Set V) := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl C.supp)]

/-! ## Restricting a block copy -/

/-- The induced graph on a vertex set `S'` of `A`, inside `H.induce A`, is the induced graph on
its image in `V`. -/
noncomputable def induceImageIso (A : Set V) (S' : Set A) :
    (H.induce A).induce S' ≃g H.induce (Subtype.val '' S') where
  toEquiv := Equiv.Set.image Subtype.val S' Subtype.val_injective
  map_rel_iff' := Iff.rfl

/-- The induced graph on a vertex set `T ⊆ A` of `V` is the induced graph on its preimage in
`A`, inside `H.induce A`. -/
def inducePreimageIso {A T : Set V} (hT : T ⊆ A) :
    (H.induce A).induce (Subtype.val ⁻¹' T : Set A) ≃g H.induce T where
  toFun a := ⟨a.1.1, a.2⟩
  invFun x := ⟨⟨x.1, hT x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **A block stays a block in every induced subgraph that contains its image.** -/
theorem IsBlock.induce {c : B.Copy H} (hc : IsBlock c) (A : Set V) (hA : ∀ i, c i ∈ A) :
    IsBlock (copyInduce c A hA) := by
  intro S' hS' hn
  rw [card_arcs_congr (induceImageIso A S')]
  exact hc _ (fun i => ⟨_, hS' i, rfl⟩) ((noCut_congr (induceImageIso A S')).1 hn)

/-- **In a component, a copy is a block exactly when it is a block of the whole pattern.** -/
theorem isBlock_induce_supp_iff [Nonempty I] {c : B.Copy H}
    (C : H.ConnectedComponent) (hC : ∀ i, c i ∈ C.supp) :
    IsBlock (copyInduce c C.supp hC) ↔ IsBlock c := by
  refine ⟨fun h S hS hn => ?_, fun h => h.induce _ hC⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
  have : Nonempty S := ⟨⟨c i₀, hS i₀⟩⟩
  have hsub := subset_supp_of_connected hn.connected C (hS i₀) (hC i₀)
  have h' := h (Subtype.val ⁻¹' S) (fun i => hS i)
    ((noCut_congr (inducePreimageIso hsub)).2 hn)
  rwa [card_arcs_congr (inducePreimageIso hsub)] at h'

/-- **The component of a block copy.** The image of a block copy `c` of a nontrivial `NoCut`
graph lies in a component `C`; the induced graph on `C` is connected, and `c`, with values in
`C`, is a block of it. -/
theorem IsBlock.exists_component [Nonempty I] (hb : NoCut B) {c : B.Copy H} (hc : IsBlock c) :
    ∃ (C : H.ConnectedComponent) (hC : ∀ i, c i ∈ C.supp),
      (H.induce C.supp).Connected ∧ IsBlock (copyInduce c C.supp hC) := by
  obtain ⟨C, hC⟩ := exists_component_of_connected hb.connected c
  exact ⟨C, hC, connected_induce_supp C, hc.induce _ hC⟩

/-- **Every block of `H` is a block of a component of `H`**, whose induced graph is connected. -/
theorem BlockIn.exists_component (h : BlockIn B H) :
    ∃ C : H.ConnectedComponent, (H.induce C.supp).Connected ∧ BlockIn B (H.induce C.supp) := by
  obtain ⟨h3, hb, c, hc⟩ := h
  have := nontrivial_of_three_le_card h3
  obtain ⟨C, hC, hconn, hblock⟩ := hc.exists_component hb
  exact ⟨C, hconn, h3, hb, _, hblock⟩

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
