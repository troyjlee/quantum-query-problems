import QuantumQueryProblems.FourCycle.Subgraph.Blocks.ComponentOracle
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.LabelledOracle

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: every block of every finite pattern

Milestone B4b of `four-cycle/BLOCK_TRANSFER_PLAN.md`: the query reduction from a finite pattern
`H` on `h = |V|` vertices, connected or not, to **any** of its blocks `B` (`BlockIn B H`), for
every `n ≥ 1` and every `N ≥ n h`, including `N = n h`. It composes B4a's reduction to a component
(`Blocks.ComponentOracle`) with B3's labelled reduction for a connected pattern
(`Blocks.LabelledOracle`), or with B1's exact reduction (`Blocks.Oracle`) for a block of maximum
edge count.

**The sizes.** B4a's `BlockIn.exists_component_cost` gives a component `C` of `H` whose induced
graph is connected and has `B` as a block, with `h = |C| + k` for the number `k = |Cᶜ|` of
vertices outside `C` (the vertices of `K`), and turns a budget for `H` on `N ≥ k` vertices into
one for `C` on `N' = N − k` vertices. For `n ≥ 1`, `n h ≤ N` gives `k ≤ n k ≤ N` and
`n |C| + k ≤ n |C| + n k = n h ≤ N`, so `n |C| ≤ N'`: the connected reduction applies at size `N'`.
Both inequalities use `n ≥ 1`; at `n = 0` and `N < k` the component reduction has no room
for `K`.

**The padding order** (the plan's B4b). The composed reduction places the input `G` on `Fin n` in
the gadget of `C` on `Fin n × C`, embeds that gadget in `Fin N'` with the remaining `N' − n|C|`
vertices **isolated** (B1's and B3's placement along `f : Fin n × C ↪ Fin N'`, which needs the
pattern `C` to have no isolated vertex: `C` is connected and contains the nontrivial block), and
only then appends the fixed graph `K` (B4a's `appendGraph`): the disjoint sum of the host on
`Fin N'` and `K` has `N' + k = N` vertices, and a bijection relabels it onto `Fin N`, with `K` on
the last `k` vertices. Appending contributes exactly the `k` vertices of `K`; the relabelling, a
bijection, contributes none. Appending needs no hypothesis on isolated vertices of `H`. The padding
step (S0's `answer_map`) needs a pattern without isolated vertices, so it is applied to `C` and
never to `H`, which may have isolated vertices: extra isolated vertices in the host can make such
a pattern contained where it was not (`Test/BlockComponents` shows this for `K₁ ⊔ K₃`).

**The statements.**
* `any_block_cost`: for finite `V` and `I`, `BlockIn B H`, `1 ≤ n` and `n |V| ≤ N`,
  `Cost H N t → Cost B n (overhead |I| · t)`, with B3's `overhead b = 688 · rounds b · 4 b^b`.
  No connectivity of `H`, no maximum edge count. `FiniteTransfer B H` is the plan's section 3
  predicate, stated with `BlockIn`; `finiteTransfer` is `any_block_cost` in that form, and
  `finiteTransfer_of_connected` is B3's `connected_finite_transfer` read through the definition
  (B3 wrote `BlockIn` out because it ran before B2 was merged).
* `maximum_any_block_cost`: the deterministic version, with B1 in place of B3: if moreover no
  induced `NoCut` subgraph of `H` has more arcs than `B` (`MostEdges B H`), then
  `Cost H N t → Cost B n t`, with no overhead. `MostEdges.induce` passes the hypothesis to the
  component.
* `component_maximum_block_cost`: the same deterministic bound under the weaker hypothesis
  `MostEdgesNear B H c`, which compares `B` only with the `NoCut` induced subgraphs in the
  component of the block copy `c`: blocks of other components may have more edges. This is the
  case `c_B = 1` of the working note `block-transfer.tex` (p. 4: a block with the most edges in
  its component). `MostEdges.near` shows it is weaker than `MostEdges`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity SimpleGraph
open scoped SimpleGraph

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I}

/-- **The plan's `FiniteTransfer`** (section 3): every block `B` of `H` gets the budget
`overhead |I| · t` on `n` vertices from every budget `t` for `H` on `N ≥ n |V|` vertices, for
`n ≥ 1`. -/
def FiniteTransfer [Fintype V] [Fintype I] (B : SimpleGraph I) (H : SimpleGraph V) : Prop :=
  BlockIn B H → ∀ ⦃n N t : ℕ⦄, 1 ≤ n → n * Fintype.card V ≤ N →
    Cost H N t → Cost B n (overhead (Fintype.card I) * t)

/-- **B3's connected case in the form of the plan**: `FiniteTransfer B H` for a connected `H`. -/
theorem finiteTransfer_of_connected [Fintype V] [Fintype I] (hc : H.Connected) :
    FiniteTransfer B H :=
  connected_finite_transfer hc

/-- **`MostEdges` passes to induced subgraphs**: an induced `NoCut` subgraph of `H.induce A` is,
through its image in `V`, an induced `NoCut` subgraph of `H` with as many arcs. -/
theorem MostEdges.induce (hm : MostEdges B H) (A : Set V) : MostEdges B (H.induce A) :=
  fun S' hn => by
    rw [card_arcs_congr (induceImageIso A S')]
    exact hm _ ((noCut_congr (induceImageIso A S')).1 hn)

/-- The sizes of the composition: with `|V| = c + k` and `1 ≤ n`, `n |V| ≤ N` gives `k ≤ N` and
`n c ≤ N − k`. -/
private lemma sizes {n N c k : ℕ} (hn : 1 ≤ n) (hN : n * (c + k) ≤ N) :
    k ≤ N ∧ n * c ≤ N - k := by
  have h₁ : n * (c + k) = n * c + n * k := Nat.mul_add n c k
  have h₂ : k ≤ n * k := Nat.le_mul_of_pos_left k hn
  omega

/-- **Every block of every finite pattern.** For finite `V` and `I`, a block `B` of `H`
(`BlockIn B H`: `|I| ≥ 3`, `NoCut B` and a block copy), `1 ≤ n` and `n |V| ≤ N`: if `t` XOR
queries compute `answer H` on all graphs on `Fin N` with error at most `1/3`, then
`overhead |I| · t` XOR queries compute `answer B` on all graphs on `Fin n` with error at most
`1/3`. `H` need not be connected, and `B` need not have the most edges. -/
theorem any_block_cost [Fintype V] [Fintype I] (hB : BlockIn B H) {n N t : ℕ} (hn : 1 ≤ n)
    (hN : n * Fintype.card V ≤ N) (ht : Cost H N t) :
    Cost B n (overhead (Fintype.card I) * t) := by
  classical
  obtain ⟨C, hconn, ⟨h3, hb, e, he⟩, hcard, hcost⟩ := hB.exists_component_cost
  have : Nontrivial I := nontrivial_of_three_le_card h3
  rw [← Nat.card_eq_fintype_card, hcard] at hN
  obtain ⟨hk, hN'⟩ := sizes hn hN
  exact labelled_cost hconn hb e he (by rwa [← Nat.card_eq_fintype_card]) (hcost hk ht)

/-- **`FiniteTransfer B H` for every finite pattern.** -/
theorem finiteTransfer [Fintype V] [Fintype I] : FiniteTransfer B H :=
  fun hB _ _ _ hn hN ht => any_block_cost hB hn hN ht

/-- **Every maximum-edge block of every finite pattern, at the same query count.** For finite
`V`, a block `B` of `H` such that no induced `NoCut` subgraph of `H` has more arcs than `B`
(`MostEdges B H`), `1 ≤ n` and `n |V| ≤ N`: `Cost H N t → Cost B n t`. `H` need not be
connected. -/
theorem maximum_any_block_cost [Fintype V] (hB : BlockIn B H) (hm : MostEdges B H) {n N t : ℕ}
    (hn : 1 ≤ n) (hN : n * Fintype.card V ≤ N) (ht : Cost H N t) : Cost B n t := by
  classical
  obtain ⟨C, hconn, ⟨h3, hb, e, -⟩, hcard, hcost⟩ := hB.exists_component_cost
  have : Nontrivial I := nontrivial_of_three_le_card h3
  rw [← Nat.card_eq_fintype_card, hcard] at hN
  obtain ⟨hk, hN'⟩ := sizes hn hN
  exact exact_cost hconn hb ⟨e⟩ (hm.induce C.supp) (by rwa [← Nat.card_eq_fintype_card])
    (hcost hk ht)

/-- **Most edges within the component of a block copy.** No `NoCut` induced subgraph of `H`
that reaches the image of `c` (that is, lies in the component of `c`) has more arcs than `B`.
Subgraphs in other components are not compared. -/
def MostEdgesNear (B : SimpleGraph I) (H : SimpleGraph V) (c : B.Copy H) : Prop :=
  ∀ S : Set V, NoCut (H.induce S) → (∃ s ∈ S, ∃ i, H.Reachable s (c i)) →
    Nat.card (Arcs (H.induce S)) ≤ Nat.card (Arcs B)

/-- `MostEdges B H` implies `MostEdgesNear B H c` for every copy `c`. -/
theorem MostEdges.near (hm : MostEdges B H) (c : B.Copy H) : MostEdgesNear B H c :=
  fun S hn _ => hm S hn

/-- `MostEdgesNear` gives `MostEdges` for the component that contains the copy. -/
theorem MostEdgesNear.induce_supp {c : B.Copy H} (hm : MostEdgesNear B H c)
    (C : H.ConnectedComponent) (hC : ∀ i, c i ∈ C.supp) [Nonempty I] :
    MostEdges B (H.induce C.supp) := by
  intro S' hn
  rw [card_arcs_congr (induceImageIso C.supp S')]
  by_cases hne : S'.Nonempty
  · obtain ⟨s, hs⟩ := hne
    obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
    refine hm _ ((noCut_congr (induceImageIso C.supp S')).1 hn) ⟨s.1, ⟨s, hs, rfl⟩, i₀, ?_⟩
    have h1 : H.connectedComponentMk s.1 = C := s.2
    have h2 : H.connectedComponentMk (c i₀) = C := hC i₀
    exact SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
  · have hS : (Subtype.val '' S' : Set V) = ∅ := by
      rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
    have : IsEmpty (Arcs (H.induce (Subtype.val '' S'))) := by
      rw [hS]
      exact ⟨fun a => a.1.1.2⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- **The reduction with `c_B = 1`, component form** (`block-transfer.tex`, p. 4). For finite `V`,
a block copy `c` of `B` in `H` (`3 ≤ |I|`, `NoCut B`, `IsBlock c`) such that no `NoCut` induced
subgraph of `H` in the component of `c` has more arcs than `B` (`MostEdgesNear B H c`), `1 ≤ n` and
`n |V| ≤ N`: `Cost H N t → Cost B n t`. Blocks in other components may have more edges. -/
theorem component_maximum_block_cost [Fintype V] (h3 : 3 ≤ Nat.card I) (hb : NoCut B)
    {c : B.Copy H} (hc : IsBlock c) (hm : MostEdgesNear B H c) {n N t : ℕ}
    (hn : 1 ≤ n) (hN : n * Fintype.card V ≤ N) (ht : Cost H N t) : Cost B n t := by
  classical
  have : Nontrivial I := nontrivial_of_three_le_card h3
  obtain ⟨C, hC, hconn, -⟩ := hc.exists_component hb
  have hcard := card_eq_card_supp_add C
  rw [← Nat.card_eq_fintype_card, hcard] at hN
  obtain ⟨hk, hN'⟩ := sizes hn hN
  exact exact_cost hconn hb ⟨copyInduce c C.supp hC⟩ (hm.induce_supp C hC)
    (by rwa [← Nat.card_eq_fintype_card]) (component_cost_supp C hk ht)

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
