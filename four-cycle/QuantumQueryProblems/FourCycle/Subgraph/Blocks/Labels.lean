import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Attachment
import Mathlib.SetTheory.Cardinal.Finite

set_option linter.style.header false

/-!
# Block transfer: labelled gadgets for an arbitrary block

Milestone B0 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, third part: the version of the transfer for
any block, not only one of maximum edge count, from the prototype `BlockLabels.lean`. Graph theory
only; B3 (`Blocks.Seeded`, `Blocks.LabelledOracle`) turns the label count into a quantum
algorithm.

Without `MostEdges`, a layout need not have an exposed branch, so the gadget keeps only one
branch at every input vertex. For a labelling `ρ : X → I`, `Layout.selectBranch b G ρ` is the
subgraph of `L.attach b G` whose edges have both endpoints in the chosen branches: at the input
vertex `x` only the private copy of the branch `ρ x` remains (the other private branches become
isolated padding), and an edge of `G` between `x` and `y` survives on the root layer, as roots
lie in every branch.

* **Soundness for every labelling** (`Layout.label_backward`): if `H ⊑ selectBranch b G ρ` then
  `B ⊑ G`, for connected finite `H` and nontrivial `NoCut` `B`; the proof is
  `Layout.disjoint_branches` with this `ρ`.
* **Completeness on a fraction** (`Layout.label_forward`, `Layout.label_count`): if `e` is a copy
  of `B` in `G` and `ρ (e i) = i` for every `i`, then `H ⊑ selectBranch b G ρ`; so the labellings
  that work are at least a `1/|I|^{|I|}` fraction of all labellings. The injection sends a
  labelling `σ` to the pair of `fixLabel σ` (overwrite the labels on the image of `e` by the
  preimages, a good labelling) and the original labels `σ ∘ e` on that image; the first
  coordinate alone need not be injective (it is exactly when `I` is a subsingleton). The good
  labellings may depend on the input graph.
* **The statement** (`arbitrary_block_transfer`): for connected `H`, nontrivial `NoCut` `B` and a
  copy `e` with `IsBlock e`, one layout and one root, chosen before the input graph `G`, satisfy
  both properties for every `G` on a finite vertex type. Only the given copy needs to be maximal
  (`layout_of_block`); no exposed branch is required (one may exist) and no condition is put on
  other copies.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open SimpleGraph Function Set
open scoped SimpleGraph

variable {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I}

namespace Layout

variable (L : Layout B H) (b : I) [DecidableEq V] (G : SimpleGraph X) (ρ : X → I)

/-- **The labelled gadget**: keep only the private branch `ρ x` at every input vertex `x`; the
unused vertices of the gadget become isolated padding. -/
def selectBranch : SimpleGraph (X × V) where
  Adj p q := (L.attach b G).Adj p q ∧
    L.OnBranch b (ρ p.1) p.2 ∧ L.OnBranch b (ρ q.1) q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- **Completeness for a labelling that agrees with a copy**: if `ρ` labels the image of a copy
`e` of `B` in `G` by its preimages, the labelled gadget contains `H`. -/
lemma label_forward (e : B.Copy G) (h : ∀ i, ρ (e i) = i) :
    H ⊑ L.selectBranch b G ρ := by
  let f := L.liftCopy b G e
  have hm : ∀ u, L.OnBranch b (ρ (f u).1) (f u).2 := by
    intro u
    exact ⟨u, (h (L.role u)).symm, rfl⟩
  exact ⟨⟨⟨f, fun {u v} huv => ⟨f.toHom.map_rel' huv, hm u, hm v⟩⟩, f.injective⟩⟩

/-- **Soundness for every labelling**: a copy of `H` in a labelled gadget forces a copy of `B` in
the input graph. No exposed branch is needed. -/
lemma label_backward [Finite V] [Nontrivial I] (hc : H.Connected) (hb : NoCut B)
    (h : H ⊑ L.selectBranch b G ρ) : B ⊑ G := by
  obtain ⟨a⟩ := h
  let a' : H.Copy (L.attach b G) :=
    ⟨⟨a, fun {_ _} h => (a.toHom.map_rel' h).1⟩, a.injective⟩
  by_contra hg
  apply L.disjoint_branches b G hc a' ρ
  intro e
  let g := a'.comp e
  obtain ⟨i, hi⟩ := L.has_nonroot b G hg g
  obtain ⟨j, hj⟩ := hb.has_neighbor i
  let x := (g i).1
  have hs : g i ∈ L.side b x (ρ x) :=
    ⟨rfl, (a.toHom.map_rel' (e.toHom.map_rel' hj)).2.1⟩
  exact ⟨x, hb.stays g (L.side_attached b G x (ρ x)) i hs
    (fun he => hi (congrArg Prod.snd he))⟩

/-- **The label count**: on a positive input at least a `1/|I|^{|I|}` fraction of all labellings
work, `|X → I| ≤ |{ρ | H ⊑ selectBranch b G ρ}| · |I|^{|I|}`. The injection remembers the
previous labels on the image of a fixed copy. -/
lemma label_count [Finite I] [Nonempty I] [Finite X] (e : B.Copy G) :
    Nat.card (X → I) ≤
      Nat.card {ρ : X → I // H ⊑ L.selectBranch b G ρ} * Nat.card I ^ Nat.card I := by
  classical
  let fixLabel : (X → I) → (X → I) :=
    fun σ x => if x ∈ Set.range e then invFun e x else σ x
  have hfix : ∀ σ, H ⊑ L.selectBranch b G (fixLabel σ) := by
    intro σ
    apply L.label_forward b G _ e
    intro i
    rw [show fixLabel σ (e i) = invFun e (e i) from ite_eq_left ⟨i, rfl⟩]
    exact Function.leftInverse_invFun e.injective i
  let F : (X → I) → {ρ : X → I // H ⊑ L.selectBranch b G ρ} × (I → I) :=
    fun σ => (⟨fixLabel σ, hfix σ⟩, σ ∘ e)
  have hin : Injective F := by
    intro σ τ he
    funext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx
      exact congrFun (congrArg Prod.snd he) i
    · have h : fixLabel σ x = fixLabel τ x :=
        congrFun (congrArg Subtype.val (congrArg Prod.fst he)) x
      simpa only [fixLabel, ite_eq_right hx] using h
  simpa only [Nat.card_prod, Nat.card_fun] using Nat.card_le_card_of_injective F hin

end Layout

/-- **The labelled transfer for an arbitrary block.** For a connected finite `H`, a nontrivial
`NoCut` `B` and a block copy `e`, a single layout and root, chosen before the input graph, give
for every `G` on a finite vertex type: every labelling is sound, and on a positive input at least
a `1/|I|^{|I|}` fraction of the labellings succeed. -/
theorem arbitrary_block_transfer [Finite V] [Nontrivial I] [Finite I] [Finite X]
    [DecidableEq V] (hc : H.Connected) (hb : NoCut B) (e : B.Copy H) (he : IsBlock e) :
    ∃ (L : Layout B H) (b : I), ∀ G : SimpleGraph X,
      (∀ ρ, H ⊑ L.selectBranch b G ρ → B ⊑ G) ∧
      (B ⊑ G → Nat.card (X → I) ≤
        Nat.card {ρ : X → I // H ⊑ L.selectBranch b G ρ} * Nat.card I ^ Nat.card I) := by
  obtain ⟨L, _⟩ := layout_of_block hb e he
  obtain ⟨b⟩ := (inferInstance : Nonempty I)
  exact ⟨L, b, fun G => ⟨fun ρ => L.label_backward b G ρ hc hb,
    fun ⟨a⟩ => L.label_count b G a⟩⟩

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
