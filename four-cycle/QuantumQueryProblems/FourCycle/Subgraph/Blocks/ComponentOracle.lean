import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Oracle
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Components
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.DisjointSum

set_option linter.style.header false

/-!
# Block transfer: from a pattern to one of its components, at the same query count

Milestone B4a of `four-cycle/BLOCK_TRANSFER_PLAN.md`: the exact query reduction for a pattern
`H ≃ C ⊔ K`. A detector for `H` on `N = N' + |V(K)|` vertices becomes a detector for `C` on `N'`
vertices with the same number of XOR queries, for any finite `K`. No connectivity is assumed,
and nothing about the isomorphism types of `C` and `K`: `K` may be a copy of `C` or contain copies
of `C` (`disjoint_cancel` needs no restriction).

**Appending the fixed graph** (`appendGraph`). For a bijection `e : Fin N' ⊕ Y ≃ Fin N` and an
input `G` on `Fin N'`, `appendGraph K e G` is the disjoint sum `G ⊕g K` relabelled onto `Fin N`
along `e` (`SimpleGraph.map`). The bijection `appendEquiv hN` for `N = N' + |Y|` puts the vertex
`x` of the input at `x` and the vertices of `K` at `N', …, N − 1` (`appendEquiv_inl`,
`appendEquiv_inr`); the theorems below hold for every bijection.

**The addresses** (`adjRead_appendGraph_inl`, `adjRead_appendGraph_inr`,
`adjRead_appendGraph_cross`). Every address of `Fin N` is `s(e p, e q)` for `p, q : Fin N' ⊕ Y`.
An address between two input vertices reads the input, `adjRead G s(x, y)`; an address between two
vertices of `K` reads `1` exactly when the two are adjacent in `K`, whatever the input; and a cross
address reads `0`. So `appendGraph K e` is a local construction (`localConstruction_appendGraph`,
in the sense of `Blocks.Oracle`): the address map and the mask are fixed before the input, the
mask being the read of `appendGraph K e ⊥`.

**The answer** (`answer_appendGraph`). The relabelling is an isomorphism, so the answer for `H`
on `appendGraph K e G` is the answer on `G ⊕g K` (`answer_iso`), which is the answer for `C ⊕g K`
(the pattern isomorphism) and so the answer for `C` on `G` (`disjoint_cancel`). No hypothesis on
isolated vertices is needed, because `e` is a bijection: no vertex is added.

**The detector and the budgets** (`component_detector`, `component_mem_xorQueryCounts`,
`component_cost`). By `LocalConstruction.exists_alg`, every `t`-query XOR algorithm that outputs
`answer H` with probability at least `σ` on every graph on `Fin N` gives a `t`-query XOR algorithm
that outputs `answer C` with probability at least `σ` on every graph on `Fin N'`, for
`N = N' + |Y|`; every attainable budget at error `ε` transfers, and in particular
`Cost H N t → Cost C N' t`.

**A component of the pattern** (`component_cost_supp`, `BlockIn.exists_component_cost`). For a
component `C` of a finite `H`, B2's splitting `componentIso` gives `H ≃ C ⊔ K` with `K` the induced
graph on the complement, so `Cost H N t → Cost (H.induce C.supp) (N − |Cᶜ|) t` whenever
`|Cᶜ| ≤ N`. For a block `B` of `H` (`BlockIn B H`), B2's `BlockIn.exists_component` gives a
component whose induced graph is connected and has `B` as a block; with the reduction, every
budget for `H` on `N ≥ |Cᶜ|` vertices is one for that component on `N − |Cᶜ|` vertices. B4b
composes this with the connected reductions of B1 and B3. Budgets are invariant under
isomorphisms of the pattern (`cost_congr`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity SimpleGraph
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open scoped SimpleGraph

variable {V U Y : Type} {H : SimpleGraph V} {C : SimpleGraph U} {K : SimpleGraph Y}

/-! ## Appending a fixed graph -/

section Append

variable {N' N : ℕ}

/-- **The input beside the fixed graph `K`**, relabelled onto `Fin N` along the bijection `e`. -/
def appendGraph (K : SimpleGraph Y) (e : Fin N' ⊕ Y ≃ Fin N) (G : SimpleGraph (Fin N')) :
    SimpleGraph (Fin N) :=
  (G ⊕g K).map e

/-- **The bijection for `N = N' + |Y|`**: the input on `Fin N'` first, then the vertices of `K`. -/
noncomputable def appendEquiv [Finite Y] (hN : N = N' + Nat.card Y) : Fin N' ⊕ Y ≃ Fin N :=
  ((Equiv.refl (Fin N')).sumCongr (Finite.equivFin Y)).trans
    (finSumFinEquiv.trans (finCongr hN.symm))

/-- The input vertex `x` sits at `x`. -/
theorem appendEquiv_inl [Finite Y] (hN : N = N' + Nat.card Y) (x : Fin N') :
    (appendEquiv (Y := Y) hN (.inl x) : ℕ) = x := by
  simp [appendEquiv]

/-- The vertices of `K` sit at `N', …, N − 1`. -/
theorem appendEquiv_inr [Finite Y] (hN : N = N' + Nat.card Y) (y : Y) :
    N' ≤ (appendEquiv (N' := N') hN (.inr y) : ℕ) := by
  simp [appendEquiv]

variable (K : SimpleGraph Y) (e : Fin N' ⊕ Y ≃ Fin N)

/-- Adjacency in the appended graph is adjacency in the disjoint sum. -/
theorem appendGraph_adj (G : SimpleGraph (Fin N')) (p q : Fin N' ⊕ Y) :
    (appendGraph K e G).Adj (e p) (e q) ↔ (G ⊕g K).Adj p q :=
  (Iso.map e (G ⊕g K)).map_adj_iff

/-- **An address between two input vertices reads the input.** -/
theorem adjRead_appendGraph_inl (G : SimpleGraph (Fin N')) (x y : Fin N') :
    adjRead (appendGraph K e G) s(e (.inl x), e (.inl y)) = adjRead G s(x, y) := by
  rw [Bool.eq_iff_iff, adjRead_eq_true_iff, adjRead_eq_true_iff, appendGraph_adj]
  exact sum_adj_inl

/-- **An address between two vertices of `K` is known**: it reads `1` exactly when they are
adjacent in `K`, whatever the input. -/
theorem adjRead_appendGraph_inr (G : SimpleGraph (Fin N')) (y z : Y) :
    adjRead (appendGraph K e G) s(e (.inr y), e (.inr z)) = true ↔ K.Adj y z := by
  rw [adjRead_eq_true_iff, appendGraph_adj]
  exact sum_adj_inr

/-- **A cross address reads `0`.** -/
theorem adjRead_appendGraph_cross (G : SimpleGraph (Fin N')) (x : Fin N') (y : Y) :
    adjRead (appendGraph K e G) s(e (.inl x), e (.inr y)) = false := by
  rw [← Bool.not_eq_true, adjRead_eq_true_iff, appendGraph_adj]
  exact not_adj_sum_inl_inr x y

/-- One address of the appended graph is a constant or one address of the input. -/
private lemma exists_bit (s : Sym2 (Fin N)) :
    ∃ (o : Option (Sym2 (Fin N'))) (m : Bool), ∀ G : SimpleGraph (Fin N'),
      adjRead (appendGraph K e G) s = xor m (padRead (fun _ => o) (adjRead G) s) := by
  induction s using Sym2.ind with
  | h i j =>
    obtain ⟨p, rfl⟩ := e.surjective i
    obtain ⟨q, rfl⟩ := e.surjective j
    rcases p with x | y <;> rcases q with x' | y'
    · refine ⟨some s(x, x'), false, fun G => ?_⟩
      rw [adjRead_appendGraph_inl, Bool.false_xor]
      rfl
    · refine ⟨none, false, fun G => ?_⟩
      rw [adjRead_appendGraph_cross]
      rfl
    · refine ⟨none, false, fun G => ?_⟩
      rw [Sym2.eq_swap, adjRead_appendGraph_cross]
      rfl
    · refine ⟨none, adjRead (appendGraph K e ⊥) s(e (.inr y), e (.inr y')), fun G => ?_⟩
      simp only [padRead, Bool.xor_false]
      rw [Bool.eq_iff_iff, adjRead_appendGraph_inr, adjRead_appendGraph_inr]

/-- **Appending a fixed graph is a local construction**: every address of `appendGraph K e G` is
a constant or one address of `G`, with the address map and the mask fixed before `G`. -/
theorem localConstruction_appendGraph : LocalConstruction (appendGraph K e) := by
  choose φ m hφ using fun s => exists_bit K e s
  exact ⟨fun s => φ s, m, fun G s => hφ s G⟩

/-- **The appended graph answers for `H` what the input answers for `C`**, when `H ≃ C ⊔ K` and
`K` is finite. -/
theorem answer_appendGraph [Finite Y] (φ : H ≃g C ⊕g K) (G : SimpleGraph (Fin N')) :
    answer H (appendGraph K e G) = answer C G := by
  rw [appendGraph, answer_iso (Iso.map e (G ⊕g K)), Bool.eq_iff_iff, answer_eq_true_iff,
    answer_eq_true_iff, isContained_congr_left φ]
  exact disjoint_cancel C G K

end Append

/-! ## The detector and the budgets -/

/-- **The exact component detector.** For `H ≃ C ⊔ K` with `K` finite and `N = N' + |V(K)|`,
every `t`-query XOR algorithm that outputs `answer H` with probability at least `σ` on every graph
on `Fin N` gives a `t`-query XOR algorithm that outputs `answer C` with probability at least `σ`
on every graph on `Fin N'`. -/
theorem component_detector [Finite Y] (φ : H ≃g C ⊕g K) {N' N : ℕ} (hN : N = N' + Nat.card Y)
    {R : Type} [Fintype R] [DecidableEq R] (A : QAlg (Sym2 (Fin N)) Bool Bool R) (t : ℕ) (σ : ℝ)
    (hA : ∀ G : SimpleGraph (Fin N),
      σ ≤ qProb A.readout (xorState A (adjRead G) t) (answer H G)) :
    ∃ D : QAlg (Sym2 (Fin N')) Bool Bool (QBasis (Sym2 (Fin N)) Bool R),
      ∀ G : SimpleGraph (Fin N'),
        σ ≤ qProb D.readout (xorState D (adjRead G) t) (answer C G) := by
  obtain ⟨D, hD⟩ := (localConstruction_appendGraph K (appendEquiv hN)).exists_alg A
  refine ⟨D, fun G => ?_⟩
  rw [hD t G, ← answer_appendGraph K (appendEquiv hN) φ G]
  exact hA _

/-- **Budgets transfer exactly to a summand**: for `H ≃ C ⊔ K` with `K` finite and
`N = N' + |V(K)|`, every attainable XOR budget for `answer H` on the graphs on `Fin N` is one for
`answer C` on the graphs on `Fin N'`, at the same error. -/
theorem component_mem_xorQueryCounts [Finite Y] (φ : H ≃g C ⊕g K) {N' N : ℕ}
    (hN : N = N' + Nat.card Y) {ε : ℝ} {t : ℕ}
    (ht : t ∈ XorQueryCounts (adjRead (N := N)) (answer H) ε) :
    t ∈ XorQueryCounts (adjRead (N := N')) (answer C) ε :=
  (localConstruction_appendGraph K (appendEquiv hN)).mem_xorQueryCounts
    (answer_appendGraph K (appendEquiv hN) φ) ht

/-- **`Cost H N t → Cost C N' t`** for `H ≃ C ⊔ K`, `K` finite and `N = N' + |V(K)|`. -/
theorem component_cost [Finite Y] (φ : H ≃g C ⊕g K) {N' N t : ℕ} (hN : N = N' + Nat.card Y)
    (ht : Cost H N t) : Cost C N' t :=
  component_mem_xorQueryCounts φ hN ht

/-- **Budgets are invariant under isomorphisms of the pattern.** -/
theorem cost_congr (ψ : H ≃g C) {N t : ℕ} : Cost H N t ↔ Cost C N t := by
  have h : (answer H : SimpleGraph (Fin N) → Bool) = answer C := funext fun G => by
    rw [Bool.eq_iff_iff, answer_eq_true_iff, answer_eq_true_iff]
    exact isContained_congr_left ψ
  unfold Cost
  rw [h]

/-! ## A component of the pattern -/

/-- **From a pattern to one of its components**: for a component `C` of a finite `H` and
`|Cᶜ| ≤ N`, `Cost H N t → Cost (H.induce C.supp) (N − |Cᶜ|) t`. -/
theorem component_cost_supp [Finite V] (C : H.ConnectedComponent) {N t : ℕ}
    (hN : Nat.card (C.suppᶜ : Set V) ≤ N) (ht : Cost H N t) :
    Cost (H.induce C.supp) (N - Nat.card (C.suppᶜ : Set V)) t :=
  component_cost (componentIso C) (by omega) ht

/-- **The component of a block, with the budget reduction.** For a block `B` of a finite `H`,
some component `C` of `H` has a connected induced graph with `B` as a block, `|V| = |C| + |Cᶜ|`,
and every budget for `H` on `N ≥ |Cᶜ|` vertices is one for `H.induce C.supp` on `N − |Cᶜ|`
vertices. -/
theorem BlockIn.exists_component_cost {I : Type} {B : SimpleGraph I} [Finite V]
    (h : BlockIn B H) :
    ∃ C : H.ConnectedComponent, (H.induce C.supp).Connected ∧ BlockIn B (H.induce C.supp) ∧
      Nat.card V = Nat.card C.supp + Nat.card (C.suppᶜ : Set V) ∧
      ∀ ⦃N t : ℕ⦄, Nat.card (C.suppᶜ : Set V) ≤ N → Cost H N t →
        Cost (H.induce C.supp) (N - Nat.card (C.suppᶜ : Set V)) t := by
  obtain ⟨C, hconn, hblock⟩ := h.exists_component
  exact ⟨C, hconn, hblock, card_eq_card_supp_add C, fun _ _ hN ht => component_cost_supp C hN ht⟩

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
