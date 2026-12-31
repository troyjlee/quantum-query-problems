import QuantumQueryProblems.FourCycle

/-!
# Statement checks: from a pattern to one of its components

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/BlockComponents.lean

The driver of milestone B4a of `four-cycle/BLOCK_TRANSFER_PLAN.md`
(`Subgraph.Blocks.ComponentOracle`). It is kept apart from `Test/BlockEndpoints.lean` and
`Test/BlockExistence.lean` so that the parallel tracks do not edit the same driver. Each `example`
restates a statement in full and proves it by the library theorem, so that a change of statement
fails this file:

* the definitions, pinned by `rfl`: the appended graph `appendGraph` and the bijection
  `appendEquiv`, with the positions of the input vertices and of the vertices of `K`;
* the addresses: adjacency in the appended graph, an address between input vertices reads the
  input, an address inside `K` is known, a cross address reads `0`; the appended graph is a local
  construction, and it answers for `H` what the input answers for `C`;
* the exact simulation behind the detector (equal output distributions after every number of
  queries), the detector with the success parameter `σ` (also at `t = 0`), the budgets at any
  error and `Cost`, invariance of `Cost` under isomorphisms of the pattern, and the forms for a
  component of `H` and for the component of a block.

The tests cover the cases the plan names, with the reduction applied at exactly
`N = N' + |V(K)|`:
* `K` empty (`N' = N`), both for a direct sum with the empty graph and for the only component of
  a connected pattern (the triangle);
* `K` made of isolated vertices: the triangle with two isolated vertices, both as the direct sum
  `K₃ ⊕ 2K₁` and as a graph on `Fin 5`, where the component of the block found by
  `BlockIn.exists_component_cost` is the triangle's and its complement has exactly two vertices;
* repeated isomorphism types: two disjoint triangles, reduced to one triangle;
* nested isomorphism types: a triangle beside `K₄`, which contains it, reduced to the triangle,
  and, through `Iso.sumComm`, to `K₄`.

A negative control shows why the reduction appends `K` to the input without adding vertices: for
the pattern `K₁ ⊕ K₃` (an isolated vertex beside a triangle), the reduction to `C = K₁` is exact
on the empty input, but one extra isolated vertex in the host would give the answer `true` where
`answer C` is `false`.
-/

open SimpleGraph Function
open scoped SimpleGraph
open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle.Subgraph.Blocks

/-! ## The definitions -/

example {Y : Type} {N' N : ℕ} (K : SimpleGraph Y) (e : Fin N' ⊕ Y ≃ Fin N)
    (G : SimpleGraph (Fin N')) : appendGraph K e G = (G ⊕g K).map e :=
  rfl

example {Y : Type} [Finite Y] {N' N : ℕ} (hN : N = N' + Nat.card Y) :
    appendEquiv hN = ((Equiv.refl (Fin N')).sumCongr (Finite.equivFin Y)).trans
      (finSumFinEquiv.trans (finCongr hN.symm)) :=
  rfl

example {Y : Type} [Finite Y] {N' N : ℕ} (hN : N = N' + Nat.card Y) (x : Fin N') :
    (appendEquiv (Y := Y) hN (.inl x) : ℕ) = x :=
  appendEquiv_inl hN x

example {Y : Type} [Finite Y] {N' N : ℕ} (hN : N = N' + Nat.card Y) (y : Y) :
    N' ≤ (appendEquiv (N' := N') hN (.inr y) : ℕ) :=
  appendEquiv_inr hN y

/-! ## The addresses, locality and the answer -/

example {Y : Type} {N' N : ℕ} (K : SimpleGraph Y) (e : Fin N' ⊕ Y ≃ Fin N)
    (G : SimpleGraph (Fin N')) (p q : Fin N' ⊕ Y) :
    (appendGraph K e G).Adj (e p) (e q) ↔ (G ⊕g K).Adj p q :=
  appendGraph_adj K e G p q

example {Y : Type} {N' N : ℕ} (K : SimpleGraph Y) (e : Fin N' ⊕ Y ≃ Fin N)
    (G : SimpleGraph (Fin N')) (x y : Fin N') :
    adjRead (appendGraph K e G) s(e (.inl x), e (.inl y)) = adjRead G s(x, y) :=
  adjRead_appendGraph_inl K e G x y

example {Y : Type} {N' N : ℕ} (K : SimpleGraph Y) (e : Fin N' ⊕ Y ≃ Fin N)
    (G : SimpleGraph (Fin N')) (y z : Y) :
    adjRead (appendGraph K e G) s(e (.inr y), e (.inr z)) = true ↔ K.Adj y z :=
  adjRead_appendGraph_inr K e G y z

example {Y : Type} {N' N : ℕ} (K : SimpleGraph Y) (e : Fin N' ⊕ Y ≃ Fin N)
    (G : SimpleGraph (Fin N')) (x : Fin N') (y : Y) :
    adjRead (appendGraph K e G) s(e (.inl x), e (.inr y)) = false :=
  adjRead_appendGraph_cross K e G x y

/-- The address inside `K` does not depend on the input. -/
example {Y : Type} {N' N : ℕ} (K : SimpleGraph Y) (e : Fin N' ⊕ Y ≃ Fin N)
    (G G' : SimpleGraph (Fin N')) (y z : Y) :
    adjRead (appendGraph K e G) s(e (.inr y), e (.inr z)) =
      adjRead (appendGraph K e G') s(e (.inr y), e (.inr z)) := by
  rw [Bool.eq_iff_iff, adjRead_appendGraph_inr, adjRead_appendGraph_inr]

example {Y : Type} {N' N : ℕ} (K : SimpleGraph Y) (e : Fin N' ⊕ Y ≃ Fin N) :
    LocalConstruction (appendGraph K e) :=
  localConstruction_appendGraph K e

example {V U Y : Type} {H : SimpleGraph V} {C : SimpleGraph U} {N' N : ℕ} (K : SimpleGraph Y)
    (e : Fin N' ⊕ Y ≃ Fin N) [Finite Y] (φ : H ≃g C ⊕g K) (G : SimpleGraph (Fin N')) :
    answer H (appendGraph K e G) = answer C G :=
  answer_appendGraph K e φ G

/-! ## The detector and the budgets -/

/-- The exact simulation behind the detector: one algorithm, fixed before the number of queries
and the input, with the output distribution of `A` on the appended graph. -/
example {Y : Type} [Finite Y] {N' N : ℕ} (K : SimpleGraph Y) (hN : N = N' + Nat.card Y)
    {R : Type} [Fintype R] [DecidableEq R] (A : QAlg (Sym2 (Fin N)) Bool Bool R) :
    ∃ D : QAlg (Sym2 (Fin N')) Bool Bool (QBasis (Sym2 (Fin N)) Bool R),
      ∀ (t : ℕ) (G : SimpleGraph (Fin N')) (o : Bool),
        qProb D.readout (xorState D (adjRead G) t) o =
          qProb A.readout (xorState A (adjRead (appendGraph K (appendEquiv hN) G)) t) o :=
  (localConstruction_appendGraph K (appendEquiv hN)).exists_alg A

example {V U Y : Type} {H : SimpleGraph V} {C : SimpleGraph U} {K : SimpleGraph Y} [Finite Y]
    (φ : H ≃g C ⊕g K) {N' N : ℕ} (hN : N = N' + Nat.card Y)
    {R : Type} [Fintype R] [DecidableEq R] (A : QAlg (Sym2 (Fin N)) Bool Bool R) (t : ℕ) (σ : ℝ)
    (hA : ∀ G : SimpleGraph (Fin N),
      σ ≤ qProb A.readout (xorState A (adjRead G) t) (answer H G)) :
    ∃ D : QAlg (Sym2 (Fin N')) Bool Bool (QBasis (Sym2 (Fin N)) Bool R),
      ∀ G : SimpleGraph (Fin N'),
        σ ≤ qProb D.readout (xorState D (adjRead G) t) (answer C G) :=
  component_detector φ hN A t σ hA

/-- The detector at `t = 0`. -/
example {V U Y : Type} {H : SimpleGraph V} {C : SimpleGraph U} {K : SimpleGraph Y} [Finite Y]
    (φ : H ≃g C ⊕g K) {N' N : ℕ} (hN : N = N' + Nat.card Y)
    {R : Type} [Fintype R] [DecidableEq R] (A : QAlg (Sym2 (Fin N)) Bool Bool R) (σ : ℝ)
    (hA : ∀ G : SimpleGraph (Fin N),
      σ ≤ qProb A.readout (xorState A (adjRead G) 0) (answer H G)) :
    ∃ D : QAlg (Sym2 (Fin N')) Bool Bool (QBasis (Sym2 (Fin N)) Bool R),
      ∀ G : SimpleGraph (Fin N'),
        σ ≤ qProb D.readout (xorState D (adjRead G) 0) (answer C G) :=
  component_detector φ hN A 0 σ hA

example {V U Y : Type} {H : SimpleGraph V} {C : SimpleGraph U} {K : SimpleGraph Y} [Finite Y]
    (φ : H ≃g C ⊕g K) {N' N : ℕ} (hN : N = N' + Nat.card Y) {ε : ℝ} {t : ℕ}
    (ht : t ∈ XorQueryCounts (adjRead (N := N)) (answer H) ε) :
    t ∈ XorQueryCounts (adjRead (N := N')) (answer C) ε :=
  component_mem_xorQueryCounts φ hN ht

example {V U Y : Type} {H : SimpleGraph V} {C : SimpleGraph U} {K : SimpleGraph Y} [Finite Y]
    (φ : H ≃g C ⊕g K) {N' N t : ℕ} (hN : N = N' + Nat.card Y) (ht : Cost H N t) :
    Cost C N' t :=
  component_cost φ hN ht

example {V U : Type} {H : SimpleGraph V} {C : SimpleGraph U} (ψ : H ≃g C) {N t : ℕ} :
    Cost H N t ↔ Cost C N t :=
  cost_congr ψ

/-! ## A component of the pattern -/

example {V : Type} {H : SimpleGraph V} [Finite V] (C : H.ConnectedComponent) {N t : ℕ}
    (hN : Nat.card (C.suppᶜ : Set V) ≤ N) (ht : Cost H N t) :
    Cost (H.induce C.supp) (N - Nat.card (C.suppᶜ : Set V)) t :=
  component_cost_supp C hN ht

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] (h : BlockIn B H) :
    ∃ C : H.ConnectedComponent, (H.induce C.supp).Connected ∧ BlockIn B (H.induce C.supp) ∧
      Nat.card V = Nat.card C.supp + Nat.card (C.suppᶜ : Set V) ∧
      ∀ ⦃N t : ℕ⦄, Nat.card (C.suppᶜ : Set V) ≤ N → Cost H N t →
        Cost (H.induce C.supp) (N - Nat.card (C.suppᶜ : Set V)) t :=
  h.exists_component_cost

/-! ## Tests -/

namespace BlockComponentsTest

/-! ### `K` empty -/

/-- A graph is its disjoint sum with the empty graph. -/
def isoSumEmpty {U : Type} (C : SimpleGraph U) : C ≃g C ⊕g (⊥ : SimpleGraph Empty) where
  toEquiv := (Equiv.sumEmpty U Empty).symm
  map_rel_iff' := Iff.rfl

/-- With `K` empty the reduction keeps the size: `N' = N`. -/
example {U : Type} (C : SimpleGraph U) {N t : ℕ} (ht : Cost (C ⊕g (⊥ : SimpleGraph Empty)) N t) :
    Cost C N t :=
  component_cost (Iso.refl) (by simp) ht

example {U : Type} (C : SimpleGraph U) {N t : ℕ} (ht : Cost C N t) : Cost C N t :=
  component_cost (isoSumEmpty C) (by simp) ht

/-- The triangle is connected, so its only component has an empty complement. -/
theorem card_compl_supp_top (C : (⊤ : SimpleGraph (Fin 3)).ConnectedComponent) :
    Nat.card (C.suppᶜ : Set (Fin 3)) = 0 := by
  rw [ConnectedComponent.top_supp_eq_univ C, Set.compl_univ]
  simp

/-- For the triangle, the component reduction keeps the size and lands on the triangle. -/
example (C : (⊤ : SimpleGraph (Fin 3)).ConnectedComponent) {N t : ℕ}
    (ht : Cost (⊤ : SimpleGraph (Fin 3)) N t) :
    Cost ((⊤ : SimpleGraph (Fin 3)).induce C.supp) N t := by
  have h := component_cost_supp C (by rw [card_compl_supp_top]; exact Nat.zero_le N) ht
  rwa [card_compl_supp_top, Nat.sub_zero] at h

/-! ### `K` made of isolated vertices -/

/-- **The triangle with two isolated vertices, as a direct sum**: a `K₃`-detector on `N'`
vertices from a `(K₃ ⊕ 2K₁)`-detector on `N' + 2` vertices. -/
example {N' t : ℕ}
    (ht : Cost ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))) (N' + 2) t) :
    Cost (⊤ : SimpleGraph (Fin 3)) N' t :=
  component_cost Iso.refl (by simp) ht

/-- The triangle `0, 1, 2` with the isolated vertices `3, 4`. -/
def triIso : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2)

instance : DecidableRel triIso.Adj := fun i j => by
  unfold triIso; infer_instance

/-- Only the triangle's vertices have neighbours. -/
theorem triIso_low : ∀ x y : Fin 5, triIso.Adj x y → x.val < 3 := by
  decide +kernel

/-- Every vertex of the triangle is `0` or adjacent to `0`. -/
theorem triIso_zero : ∀ x : Fin 5, x.val < 3 → x = 0 ∨ triIso.Adj x 0 := by
  decide +kernel

/-- Membership in a set closed under adjacency is preserved by reachability. -/
theorem reach_closed {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ x y, G.Adj x y → (P x ↔ P y)) {x y : V} (h : G.Reachable x y) : P x ↔ P y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (hP _ _ hadj).trans ih

/-- The component of `0` is the triangle. -/
theorem supp_triIso : (triIso.connectedComponentMk 0).supp = {x | x.val < 3} := by
  have hclosed : ∀ x y : Fin 5, triIso.Adj x y → (x.val < 3 ↔ y.val < 3) := fun x y h =>
    ⟨fun _ => triIso_low y x h.symm, fun _ => triIso_low x y h⟩
  ext x
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq]
  constructor
  · exact fun h => (reach_closed (fun z : Fin 5 => z.val < 3) hclosed h).2 (by decide)
  · intro hx
    rcases triIso_zero x hx with rfl | h
    · exact Reachable.refl _
    · exact h.reachable

/-- The complement of the triangle's component has the two isolated vertices. -/
theorem card_compl_supp_triIso :
    Nat.card ((triIso.connectedComponentMk 0).suppᶜ : Set (Fin 5)) = 2 := by
  rw [supp_triIso]
  change Nat.card {x : Fin 5 // ¬ x.val < 3} = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- The induced graph on the triangle's vertices is the triangle. -/
def triIsoLowIso : triIso.induce {x : Fin 5 | x.val < 3} ≃g (⊤ : SimpleGraph (Fin 3)) where
  toFun x := ⟨x.1.val, x.2⟩
  invFun i := ⟨Fin.castLE (by norm_num) i, i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    change (⟨a.val, ha⟩ : Fin 3) ≠ ⟨b.val, hb⟩ ↔ triIso.Adj a b
    revert a b
    decide

/-- **The component reduction on the triangle with two isolated vertices**: for `N ≥ 2`, a
`K₃`-detector on `N − 2` vertices from a `triIso`-detector on `N` vertices. -/
example {N t : ℕ} (hN : 2 ≤ N) (ht : Cost triIso N t) :
    Cost (⊤ : SimpleGraph (Fin 3)) (N - 2) t := by
  have h := component_cost_supp (triIso.connectedComponentMk 0)
    (by rw [card_compl_supp_triIso]; exact hN) ht
  rw [card_compl_supp_triIso, supp_triIso] at h
  exact (cost_congr triIsoLowIso).1 h

/-- The triangle of `triIso`. -/
def triIsoCopy : (⊤ : SimpleGraph (Fin 3)).Copy triIso :=
  ⟨⟨Fin.castLE (by norm_num), fun {i j} h => by revert i j; decide⟩,
    Fin.castLE_injective (by norm_num)⟩

theorem card_arcs_top_three : Nat.card (Arcs (⊤ : SimpleGraph (Fin 3))) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem card_arcs_triIso : Nat.card (Arcs triIso) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem blockIn_triIso : BlockIn (⊤ : SimpleGraph (Fin 3)) triIso :=
  blockIn_of_mostEdges (by simp) noCut_top ⟨triIsoCopy⟩
    (mostEdges_of_card_arcs_le (by rw [card_arcs_triIso, card_arcs_top_three]))

/-- **The component of the block found by `BlockIn.exists_component_cost` is the triangle's**,
its complement has two vertices, and the reduction gives budgets on `N − 2` vertices. -/
example : ∃ C : triIso.ConnectedComponent, C = triIso.connectedComponentMk 0 ∧
    Nat.card (C.suppᶜ : Set (Fin 5)) = 2 ∧
    ∀ ⦃N t : ℕ⦄, 2 ≤ N → Cost triIso N t → Cost (triIso.induce C.supp) (N - 2) t := by
  obtain ⟨C, -, ⟨h3, -, c, -⟩, -, hcost⟩ := blockIn_triIso.exists_component_cost
  -- A vertex of the block copy has a neighbour, so it is a vertex of the triangle.
  have hlow : ((c 0 : C.supp) : Fin 5).val < 3 :=
    triIso_low _ ((c 1 : C.supp) : Fin 5) (c.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1
      by decide))
  have hC : C = triIso.connectedComponentMk 0 := by
    have hmem : ((c 0 : C.supp) : Fin 5) ∈ C.supp := (c 0).2
    rw [ConnectedComponent.mem_supp_iff] at hmem
    rw [← hmem]
    rcases triIso_zero _ hlow with h | h
    · rw [h]
    · exact ConnectedComponent.sound h.reachable
  subst hC
  exact ⟨_, rfl, card_compl_supp_triIso, fun N t hN ht => by
    simpa only [card_compl_supp_triIso] using hcost (by rw [card_compl_supp_triIso]; exact hN) ht⟩

/-! ### Repeated and nested isomorphism types -/

/-- **Two disjoint triangles**, reduced to one triangle: `K` is a copy of `C`. -/
example {N' t : ℕ}
    (ht : Cost ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) (N' + 3) t) :
    Cost (⊤ : SimpleGraph (Fin 3)) N' t :=
  component_cost Iso.refl (by simp) ht

/-- **A triangle beside `K₄`**, reduced to the triangle: `K = K₄` contains `C = K₃`. -/
example {N' t : ℕ}
    (ht : Cost ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 4))) (N' + 4) t) :
    Cost (⊤ : SimpleGraph (Fin 3)) N' t :=
  component_cost Iso.refl (by simp) ht

/-- The same pattern reduced to `K₄`, through `Iso.sumComm`. -/
example {N' t : ℕ}
    (ht : Cost ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 4))) (N' + 3) t) :
    Cost (⊤ : SimpleGraph (Fin 4)) N' t :=
  component_cost Iso.sumComm (by simp) ht

/-- The triangle is contained in `K₄`. -/
example : (⊤ : SimpleGraph (Fin 3)) ⊑ (⊤ : SimpleGraph (Fin 4)) :=
  ⟨⟨⟨Fin.castLE (by norm_num), fun {i j} h => by revert i j; decide⟩,
    Fin.castLE_injective (by norm_num)⟩⟩

/-! ### Negative control: no vertex may be added -/

/-- The empty input on no vertex has no isolated vertex: `answer K₁` is `false`. -/
theorem answer_bot_fin_zero :
    answer (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 0)) = false := by
  rw [← Bool.not_eq_true, answer_eq_true_iff]
  rintro ⟨c⟩
  exact (c 0).elim0

/-- The reduction is exact for `K₁ ⊕ K₃` and `C = K₁` on the empty input on `Fin 0`: the
appended graph does not contain the pattern. -/
example (e : Fin 0 ⊕ Fin 3 ≃ Fin 3) :
    answer ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3)))
      (appendGraph (⊤ : SimpleGraph (Fin 3)) e ⊥) = false := by
  rw [answer_appendGraph _ e Iso.refl, answer_bot_fin_zero]

/-- With one more isolated vertex in the host, the pattern `K₁ ⊕ K₃` is contained, though the
input contains no `K₁`: the reduction needs `N = N' + |V(K)|` exactly. -/
example : answer ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3)))
      ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))) = true := by
  rw [answer_eq_true_iff]
  exact IsContained.refl _

end BlockComponentsTest
