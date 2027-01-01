import QuantumQueryProblems.FourCycle

/-!
# Statement checks: blocks, components and the uniform density

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/BlockExistence.lean

The driver of milestone B2 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, with A1 folded in
(`Subgraph.Blocks.Existence`, `.Components`, `.Room`). It is kept apart from
`Test/BlockEndpoints.lean`, the driver of B0 and of the query endpoints from B1 on, so that the
parallel tracks do not edit the same driver. Each `example` restates a statement in full and
proves it by the library theorem, so that a change of statement fails this file:

* the definitions, pinned by `rfl`: `BlockIn`, `HasSize`, `Room`, `uniformTheta`, `cB`; the
  restricted copy and the action of the splitting `componentIso`, by their application lemmas
  (`copyInduce_apply`, `componentIso_apply_of_mem`, `componentIso_apply_of_notMem`: the action of
  `componentIso` on a general vertex does not reduce by `rfl`);
* B2, item 1: `NoCut` against connectivity and connectivity after deleting a vertex, minimum degree
  two, no forest; item 2: `IsBlock` against inclusion maximality (an induced copy whose image is a
  maximal `NoCut` vertex set), and transport under isomorphisms; item 3: cycles have no cut, a
  maximum-edge block and a minimum-order block of every graph that is not a forest, and no block
  in a forest; item 4: the component of a block and `H ≃ C ⊔ K`;
* A1: the room for one overlap at both densities, the edge count, the uniform density with its
  explicit gap, the choice of `c_B`, and planting and `InteractionBound` at `c_B` and at the
  uniform density.

The tests are those of the plan:
* B2 is done when the existence proof works for a triangle with isolated vertices (its least block
  order is three) and for a cyclic component beside a larger tree (a triangle beside a star with
  five vertices, the two components counted directly: the component of every block is the
  triangle's, not the larger one), and the block predicate excludes a square with a chord on its
  own four vertices (no copy of `C₄` in the diamond is a block); forests, a single vertex and the
  empty graph have no block;
* A1 tests both densities on `C₄` and `C₆` (for cycles they agree: `2/3` and `4/5`; the strict
  instance from `strict2bal_of_card_edgeFinset_eq` and, for `C₆`, from the mask check of S0), and
  the uniform density on two squares sharing an edge (`v = 6`, `m = 7`, `θ = 4/5`): the uniform
  instance holds, the square overlap has slack `2/5`, and the strict instance fails, as does
  strict 2-balance, so `InterpHyp` fails at every degree. The two squares sharing an edge have no
  cut, through a bijective homomorphism from the six-cycle onto them (`NoCut.of_bijective` and
  `noCut_cycleGraph`); through `noCut_iff_connected`, they are connected and stay connected after
  deleting any one vertex.
-/

open SimpleGraph Function
open scoped SimpleGraph
open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle.Subgraph.Blocks

/-! ## The definitions -/

example {V I : Type} (B : SimpleGraph I) (H : SimpleGraph V) :
    BlockIn B H ↔ 3 ≤ Nat.card I ∧ NoCut B ∧ ∃ e : B.Copy H, IsBlock e :=
  Iff.rfl

example {V : Type} (H : SimpleGraph V) (b : ℕ) :
    HasSize H b ↔ ∃ B : SimpleGraph (Fin b), BlockIn B H :=
  Iff.rfl

example (v m a l θ : ℝ) : Room v m a l θ ↔ v - a ≤ θ * (m - l) ∧ (2 ≤ l → v - a < θ * (m - l)) :=
  Iff.rfl

example (v : ℕ) : uniformTheta v = ((v : ℝ) - 2) / ((v : ℝ) - 1) :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    cB H = 1 / (10 * ((H.edgeFinset.card : ℝ) ^ 2 + 1)
      * 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V) :=
  rfl

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (c : B.Copy H) (S : Set V)
    (hS : ∀ i, c i ∈ S) (i : I) : ((copyInduce c S hS i : S) : V) = c i :=
  copyInduce_apply c S hS i

example {V : Type} {H : SimpleGraph V} (C : H.ConnectedComponent) {x : V} (hx : x ∈ C.supp) :
    componentIso C x = Sum.inl ⟨x, hx⟩ :=
  componentIso_apply_of_mem C hx

example {V : Type} {H : SimpleGraph V} (C : H.ConnectedComponent) {x : V} (hx : x ∉ C.supp) :
    componentIso C x = Sum.inr ⟨x, hx⟩ :=
  componentIso_apply_of_notMem C hx

/-! ## B2, item 1: `NoCut` against connectivity -/

example {I I' : Type} {B : SimpleGraph I} {B' : SimpleGraph I'} (hb : NoCut B) (f : B →g B')
    (hf : Bijective f) : NoCut B' :=
  hb.of_bijective f hf

example {I I' : Type} {B : SimpleGraph I} {B' : SimpleGraph I'} (φ : B ≃g B') :
    NoCut B ↔ NoCut B' :=
  noCut_congr φ

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (hb : NoCut B) (c : B.Copy H) :
    NoCut (H.induce (Set.range c)) :=
  hb.induce_range c

example {I : Type} {B : SimpleGraph I} [Nonempty I] (hb : NoCut B) : B.Connected :=
  hb.connected

example {I : Type} {B : SimpleGraph I} [Nontrivial I] (hb : NoCut B) (k : I) :
    (B.induce ({k}ᶜ : Set I)).Connected :=
  hb.connected_induce_compl k

example {I : Type} {B : SimpleGraph I} (hc : B.Connected)
    (hd : ∀ k, (B.induce ({k}ᶜ : Set I)).Connected) : NoCut B :=
  noCut_of_connected hc hd

/-- `NoCut` is two-connectivity, on at least two vertices. -/
example {I : Type} {B : SimpleGraph I} [Nontrivial I] :
    NoCut B ↔ B.Connected ∧ ∀ k, (B.induce ({k}ᶜ : Set I)).Connected :=
  noCut_iff_connected

example {I : Type} (h3 : 3 ≤ Nat.card I) : Finite I :=
  finite_of_three_le_card h3

example {I : Type} (h3 : 3 ≤ Nat.card I) : Nontrivial I :=
  nontrivial_of_three_le_card h3

example {I : Type} {B : SimpleGraph I} (hb : NoCut B) (h3 : 3 ≤ Nat.card I) (i : I) :
    ∃ j k, j ≠ k ∧ B.Adj i j ∧ B.Adj i k :=
  hb.exists_two_neighbors h3 i

example {I : Type} {B : SimpleGraph I} [Fintype I] [DecidableRel B.Adj] (hb : NoCut B)
    (h3 : 3 ≤ Fintype.card I) (i : I) : 2 ≤ B.degree i :=
  hb.two_le_degree h3 i

example {I : Type} {B : SimpleGraph I} (hb : NoCut B) (h3 : 3 ≤ Nat.card I) : ¬ B.IsAcyclic :=
  hb.not_isAcyclic h3

/-! ## B2, item 2: `IsBlock` against inclusion maximality, and isomorphisms -/

example {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G') :
    Nat.card (Arcs G) = Nat.card (Arcs G') :=
  card_arcs_congr φ

example {V I I' : Type} {H : SimpleGraph V} {B : SimpleGraph I} {B' : SimpleGraph I'}
    (φ : B ≃g B') : MostEdges B H ↔ MostEdges B' H :=
  mostEdges_congr φ

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {c c' : B.Copy H}
    (h : ∀ i, c i = c' i) : IsBlock c ↔ IsBlock c' :=
  isBlock_congr h

example {V I I' : Type} {H : SimpleGraph V} {B : SimpleGraph I} {B' : SimpleGraph I'}
    (φ : B ≃g B') (c : B.Copy H) : IsBlock (c.comp φ.symm.toCopy) ↔ IsBlock c :=
  isBlock_comp_iso φ c

example {V V' I : Type} {H : SimpleGraph V} {H' : SimpleGraph V'} {B : SimpleGraph I}
    (ψ : H ≃g H') (c : B.Copy H) : IsBlock (ψ.toCopy.comp c) ↔ IsBlock c :=
  isBlock_map_iso_iff ψ c

example {V V' I : Type} {H : SimpleGraph V} {H' : SimpleGraph V'} {B : SimpleGraph I}
    (ψ : H ≃g H') {c : B.Copy H} (hc : IsBlock c) : IsBlock (ψ.toCopy.comp c) :=
  hc.map_iso ψ

/-- **`IsBlock` is inclusion maximality**: an induced copy whose image is a maximal vertex set
with a `NoCut` induced graph. -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] [Nontrivial I]
    (hb : NoCut B) (c : B.Copy H) :
    IsBlock c ↔ (∀ ⦃i j⦄, H.Adj (c i) (c j) → B.Adj i j) ∧
      Maximal (fun S : Set V => NoCut (H.induce S)) (Set.range c) :=
  isBlock_iff_maximal hb c

/-! ## B2, item 3: cycles, and the existence of blocks -/

example (n : ℕ) : NoCut (cycleGraph n) :=
  noCut_cycleGraph n

example {V : Type} [Finite V] {G : SimpleGraph V} (h : ∀ v, ∃ w, G.Adj v w) :
    Nat.card V ≤ Nat.card (Arcs G) :=
  card_le_card_arcs h

example {V : Type} [Finite V] {G : SimpleGraph V} (h : Nat.card V ≤ 2) :
    Nat.card (Arcs G) ≤ 2 :=
  card_arcs_le_two h

example {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) :
    Nat.card (Arcs (G.induce S)) ≤ Nat.card (Arcs G) :=
  card_arcs_induce_le G S

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V]
    (h : Nat.card (Arcs H) ≤ Nat.card (Arcs B)) : MostEdges B H :=
  mostEdges_of_card_arcs_le h

example {V : Type} {H : SimpleGraph V} [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ S : Set V, 3 ≤ Nat.card S ∧ NoCut (H.induce S) ∧ MostEdges (H.induce S) H :=
  exists_mostEdges_induce h

example {V I I' : Type} {H : SimpleGraph V} {B : SimpleGraph I} {B' : SimpleGraph I'}
    (φ : B ≃g B') : BlockIn B H ↔ BlockIn B' H :=
  blockIn_congr φ

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (h3 : 3 ≤ Nat.card I)
    (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H) : BlockIn B H :=
  blockIn_of_mostEdges h3 hb ex hm

example {V : Type} {H : SimpleGraph V} {b : ℕ} (h : HasSize H b) : 3 ≤ b :=
  h.three_le

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (h : BlockIn B H) :
    HasSize H (Nat.card I) :=
  hasSize_of_blockIn h

/-- **A maximum-edge block** of every finite graph that is not a forest. -/
example {V : Type} {H : SimpleGraph V} [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B H ∧ MostEdges B H :=
  exists_blockIn_mostEdges h

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (h : BlockIn B H) :
    ¬ H.IsAcyclic :=
  h.not_isAcyclic

/-- A finite graph has a block exactly when it is not a forest. -/
example {V : Type} {H : SimpleGraph V} [Finite V] : (∃ b, HasSize H b) ↔ ¬ H.IsAcyclic :=
  exists_hasSize_iff

/-- **A minimum-order block.** -/
example {V : Type} {H : SimpleGraph V} [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ b, HasSize H b ∧ ∀ a, HasSize H a → b ≤ a :=
  exists_min_hasSize h

example {V : Type} {H : SimpleGraph V} [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B H ∧
      ∀ {I' : Type} (B' : SimpleGraph I'), BlockIn B' H → b ≤ Nat.card I' :=
  exists_min_blockIn h

/-! ## B2, item 4: the component of a block -/

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (hb : B.Connected)
    (c : B.Copy H) : ∃ C : H.ConnectedComponent, ∀ i, c i ∈ C.supp :=
  exists_component_of_connected hb c

example {V : Type} {H : SimpleGraph V} {C D : H.ConnectedComponent} {v : V} (hC : v ∈ C.supp)
    (hD : v ∈ D.supp) : C = D :=
  component_eq_of_mem hC hD

example {V : Type} {H : SimpleGraph V} {S : Set V} (hS : (H.induce S).Connected)
    (C : H.ConnectedComponent) {v : V} (hv : v ∈ S) (hvC : v ∈ C.supp) : S ⊆ C.supp :=
  subset_supp_of_connected hS C hv hvC

/-- `H ≃ C ⊔ K`. -/
noncomputable example {V : Type} {H : SimpleGraph V} (C : H.ConnectedComponent) :
    H ≃g H.induce C.supp ⊕g H.induce C.suppᶜ :=
  componentIso C

example {V : Type} {H : SimpleGraph V} (C : H.ConnectedComponent) :
    (H.induce C.supp).Connected :=
  connected_induce_supp C

example {V : Type} {H : SimpleGraph V} [Finite V] (C : H.ConnectedComponent) :
    Nat.card V = Nat.card C.supp + Nat.card (C.suppᶜ : Set V) :=
  card_eq_card_supp_add C

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {c : B.Copy H} (hc : IsBlock c)
    (A : Set V) (hA : ∀ i, c i ∈ A) : IsBlock (copyInduce c A hA) :=
  hc.induce A hA

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Nonempty I] {c : B.Copy H}
    (C : H.ConnectedComponent) (hC : ∀ i, c i ∈ C.supp) :
    IsBlock (copyInduce c C.supp hC) ↔ IsBlock c :=
  isBlock_induce_supp_iff C hC

/-- **The component of a block copy**, with the copy restricted to it. -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Nonempty I] (hb : NoCut B)
    {c : B.Copy H} (hc : IsBlock c) :
    ∃ (C : H.ConnectedComponent) (hC : ∀ i, c i ∈ C.supp),
      (H.induce C.supp).Connected ∧ IsBlock (copyInduce c C.supp hC) :=
  hc.exists_component hb

/-- **Every block of `H` is a block of a component of `H`.** -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (h : BlockIn B H) :
    ∃ C : H.ConnectedComponent, (H.induce C.supp).Connected ∧ BlockIn B (H.induce C.supp) :=
  h.exists_component

/-! ## A1: the room, the edge count and the uniform density -/

example {v m a l : ℝ} (hm : 1 < m) (ha : 2 ≤ a) (hl : l = 1 ∨ 2 ≤ l)
    (hg : 2 ≤ l → (v - 2) * (l - 1) < (m - 1) * (a - 2)) :
    Room v m a l ((v - 2) / (m - 1)) :=
  room_strict hm ha hl hg

example {v m a l : ℝ} (hv : 3 ≤ v) (ha : 2 ≤ a) (hs : 2 ≤ l → 2 < a)
    (he : v - a + 1 ≤ m - l) : Room v m a l ((v - 2) / (v - 1)) :=
  room_uniform hv ha hs he

example {v : ℕ} (hv : 3 ≤ v) : 0 < uniformTheta v :=
  uniformTheta_pos hv

example {v : ℕ} (hv : 2 ≤ v) : uniformTheta v < 1 :=
  uniformTheta_lt_one hv

example {v : ℕ} (hv : 2 ≤ v) :
    1 + (1 - uniformTheta v) * 1 / (2 * (1 + 2)) = 1 + 1 / (6 * ((v : ℝ) - 1)) :=
  expo_uniform hv

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

example (θ : ℝ) : OverlapHyp H θ ↔ ∀ J ⊂ H.edgeFinset, J.Nonempty →
    Room (Fintype.card V) H.edgeFinset.card (support J).card J.card θ :=
  overlapHyp_iff_room θ

example {J J' : Finset (Sym2 V)} (h : J ⊆ J') : support J ⊆ support J' :=
  support_mono h

example {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (hne : J.Nonempty) :
    2 ≤ (support J).card :=
  two_le_card_support hJ hne

example {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (h2 : 2 ≤ J.card) :
    3 ≤ (support J).card :=
  three_le_card_support hJ h2

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) : 3 ≤ Fintype.card V :=
  three_le_card_of_two_le_degree hc hd

/-- **The edge count**: `m − ℓ ≥ (v − a) + 1`. -/
example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) {J : Finset (Sym2 V)}
    (hJ : J ⊂ H.edgeFinset) (hne : J.Nonempty) :
    Fintype.card V + 1 + J.card ≤ H.edgeFinset.card + (support J).card :=
  card_add_le_of_connected hc hd hJ hne

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) {J : Finset (Sym2 V)}
    (hJ : J ⊂ H.edgeFinset) (hne : J.Nonempty) :
    (((support J).card : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ≤
      uniformTheta (Fintype.card V) * ((H.edgeFinset.card : ℝ) - J.card)
        - ((Fintype.card V : ℝ) - (support J).card) :=
  slack_uniform hc hd hJ hne

/-- **The uniform density** for every connected pattern of minimum degree two. -/
example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    OverlapHyp H (uniformTheta (Fintype.card V)) :=
  overlapHyp_uniform hc hd

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    OverlapGap H (uniformTheta (Fintype.card V)) (1 / ((Fintype.card V : ℝ) - 1)) :=
  overlapGap_uniform hc hd

example (hb : NoCut H) (h3 : 3 ≤ Fintype.card V) :
    OverlapHyp H (uniformTheta (Fintype.card V)) :=
  hb.overlapHyp_uniform h3

example (hb : NoCut H) (h3 : 3 ≤ Fintype.card V) :
    OverlapGap H (uniformTheta (Fintype.card V)) (1 / ((Fintype.card V : ℝ) - 1)) :=
  hb.overlapGap_uniform h3

example (hm : H.edgeFinset.card = Fintype.card V) :
    ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)
      = uniformTheta (Fintype.card V) :=
  uniformTheta_eq_of_card_edgeFinset_eq hm

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u)
    (hm : H.edgeFinset.card = Fintype.card V) :
    ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) :=
  strict2bal_of_card_edgeFinset_eq hc hd hm

/-! ## A1: the choice of `c_B` -/

example : 0 < cB H :=
  cB_pos H

example : cB H ≤ 1 :=
  cB_le_one H

example : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
    * cB H ≤ 1 :=
  plant_cB H

example : momentConst H (cB H) ≤ 1 / 10 :=
  momentConst_cB_le H

example {p : ℝ} (hp : 0 < p) (w : ℝ) : p * min (4 * (momentConst H (cB H) / p)) w ≤ 2 / 5 :=
  p_mul_dInt_le H hp w

end Graph

section Laws

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]
  (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

example {θ : ℝ} (hθ : OverlapHyp H θ) (hn : 1 ≤ n) (hp : q.p ≤ cB H * (n : ℝ) ^ (-θ))
    (C : T.Copy H) : 1 / 2 ≤ (negDist T H hE q).probOf (PlantOK T H C.1) :=
  half_le_probOf_plantOK_cB T hE q hθ hn hp C

example {θ : ℝ} (hθ : OverlapHyp H θ) (hn : 1 ≤ n) (hp : q.p ≤ cB H * (n : ℝ) ^ (-θ))
    (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2) (C : T.Copy H) : rC T H hE q C ≤ 4 :=
  rC_le_four_cB T hE q hθ hn hp hmp C

example {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 2 ≤ n)
    (hp : q.p ≤ cB H * (n : ℝ) ^ (-θ)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder A n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) (Fintype.card V * n)
      (Good T H (2 * (momentConst H (cB H) / q.p)) q) ((n : ℝ) ^ A)⁻¹
      (min (4 * (momentConst H (cB H) / q.p)) (Fintype.card V * n)) :=
  interactionBound_cB T hE q hθ hγ hn hp A hk hD hU

/-- **Planting at the uniform density.** -/
example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) (hn : 1 ≤ n)
    (hp : q.p ≤ cB H * (n : ℝ) ^ (-uniformTheta (Fintype.card V))) (C : T.Copy H) :
    1 / 2 ≤ (negDist T H hE q).probOf (PlantOK T H C.1) :=
  uniform_half_le_probOf_plantOK T hE q hc hd hn hp C

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) (hn : 1 ≤ n)
    (hp : q.p ≤ cB H * (n : ℝ) ^ (-uniformTheta (Fintype.card V)))
    (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2) (C : T.Copy H) : rC T H hE q C ≤ 4 :=
  uniform_rC_le_four T hE q hc hd hn hp hmp C

/-- **The interaction hypotheses at the uniform density.** -/
example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) (hn : 2 ≤ n)
    (hp : q.p ≤ cB H * (n : ℝ) ^ (-uniformTheta (Fintype.card V))) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder A n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ (1 / ((Fintype.card V : ℝ) - 1)))
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) (Fintype.card V * n)
      (Good T H (2 * (momentConst H (cB H) / q.p)) q) ((n : ℝ) ^ A)⁻¹
      (min (4 * (momentConst H (cB H) / q.p)) (Fintype.card V * n)) :=
  uniform_interactionBound T hE q hc hd hn hp A hk hD hU

end Laws

/-! ## Tests -/

namespace BlockExistenceTest

/-- Membership in a set closed under adjacency is preserved by reachability. -/
theorem reach_closed {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ x y, G.Adj x y → (P x ↔ P y)) {x y : V} (h : G.Reachable x y) : P x ↔ P y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (hP _ _ hadj).trans ih

/-! ### A triangle with two isolated vertices -/

/-- The triangle `0, 1, 2` with the isolated vertices `3, 4`. -/
def triIso : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2)

instance : DecidableRel triIso.Adj := fun i j => by
  unfold triIso; infer_instance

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

/-- The triangle is a block of `triIso`. -/
theorem blockIn_triIso : BlockIn (⊤ : SimpleGraph (Fin 3)) triIso :=
  blockIn_of_mostEdges (by simp) noCut_top ⟨triIsoCopy⟩
    (mostEdges_of_card_arcs_le (by rw [card_arcs_triIso, card_arcs_top_three]))

theorem not_isAcyclic_triIso : ¬ triIso.IsAcyclic :=
  blockIn_triIso.not_isAcyclic

/-- The existence proofs apply. -/
example : ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B triIso ∧ MostEdges B triIso :=
  exists_blockIn_mostEdges not_isAcyclic_triIso

example : ∃ b, HasSize triIso b ∧ ∀ a, HasSize triIso a → b ≤ a :=
  exists_min_hasSize not_isAcyclic_triIso

/-- **The least block order of the triangle with isolated vertices is three.** -/
example (b : ℕ) (hb : HasSize triIso b) (hmin : ∀ a, HasSize triIso a → b ≤ a) : b = 3 :=
  le_antisymm (hmin 3 (by simpa using hasSize_of_blockIn blockIn_triIso)) hb.three_le

/-! ### A triangle beside a larger tree -/

/-- The triangle `0, 1, 2` beside the star with centre `3` and leaves `4, 5, 6, 7`, a tree with
five vertices. -/
def triStar : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨
    (i = 3 ∧ 4 ≤ j.val)

instance : DecidableRel triStar.Adj := fun i j => by
  unfold triStar; infer_instance

/-- No edge leaves the triangle. -/
theorem triStar_closed : ∀ x y : Fin 8, triStar.Adj x y → (x.val < 3 ↔ y.val < 3) := by
  decide +kernel

/-- A leaf of the star has the single neighbour `3`. -/
theorem triStar_leaf : ∀ x y : Fin 8, triStar.Adj x y → 4 ≤ x.val → y = 3 := by
  decide +kernel

/-- Every vertex of the triangle is `0` or adjacent to `0`. -/
theorem triStar_zero : ∀ x : Fin 8, x.val < 3 → x = 0 ∨ triStar.Adj x 0 := by
  decide +kernel

theorem card_arcs_triStar_low :
    (Finset.univ.filter fun a : Fin 8 × Fin 8 => triStar.Adj a.1 a.2 ∧ a.1.val < 3).card = 6 := by
  decide +kernel

/-- The triangle of `triStar`. -/
def triStarCopy : (⊤ : SimpleGraph (Fin 3)).Copy triStar :=
  ⟨⟨Fin.castLE (by norm_num), fun {i j} h => by revert i j; decide⟩,
    Fin.castLE_injective (by norm_num)⟩

/-- In `triStar`, a vertex set with a `NoCut` induced graph and at least three vertices lies in
the triangle: it is connected, so it lies in one component, and in the star it would contain a
leaf, which has one neighbour. -/
theorem triStar_noCut_low (S : Set (Fin 8)) (hS : NoCut (triStar.induce S))
    (h3 : 3 ≤ Nat.card S) : ∀ y ∈ S, y.val < 3 := by
  have : Nontrivial S := nontrivial_of_three_le_card h3
  have hlow : ∃ x ∈ S, x.val < 3 := by
    by_contra hno
    push Not at hno
    obtain ⟨a, b, hab⟩ := exists_pair_ne S
    obtain ⟨x, hx3⟩ : ∃ x : S, x.1 ≠ 3 := by
      by_cases ha : a.1 = 3
      · exact ⟨b, fun hb => hab (Subtype.ext (ha.trans hb.symm))⟩
      · exact ⟨a, ha⟩
    have hx4 : 4 ≤ x.1.val := by
      have := hno x.1 x.2
      have : x.1.val ≠ 3 := fun h => hx3 (Fin.ext h)
      omega
    obtain ⟨j, k, hjk, hj, hk⟩ := hS.exists_two_neighbors h3 x
    exact hjk (Subtype.ext ((triStar_leaf x.1 j.1 hj hx4).trans (triStar_leaf x.1 k.1 hk hx4).symm))
  obtain ⟨x, hxS, hx⟩ := hlow
  intro y hy
  exact (reach_closed (fun z : Fin 8 => z.val < 3) triStar_closed
    ((hS.connected.preconnected ⟨x, hxS⟩ ⟨y, hy⟩).map (Embedding.induce S).toHom)).1 hx

/-- The triangle has the most edges among the induced `NoCut` subgraphs of `triStar`. -/
theorem mostEdges_triStar : MostEdges (⊤ : SimpleGraph (Fin 3)) triStar := by
  intro S hS
  rw [card_arcs_top_three]
  by_cases h2 : Nat.card S ≤ 2
  · exact (card_arcs_le_two h2).trans (by norm_num)
  have hsub := triStar_noCut_low S hS (by omega)
  let F : Arcs (triStar.induce S) →
      {a : Fin 8 × Fin 8 // triStar.Adj a.1 a.2 ∧ a.1.val < 3} :=
    fun a => ⟨(a.1.1.1, a.1.2.1), a.2, hsub _ a.1.1.2⟩
  have hF : Injective F := by
    intro a b h
    have h1 := congrArg (fun z => z.1.1) h
    have h2 := congrArg (fun z => z.1.2) h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  refine (Nat.card_le_card_of_injective F hF).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_arcs_triStar_low.le

theorem blockIn_triStar : BlockIn (⊤ : SimpleGraph (Fin 3)) triStar :=
  blockIn_of_mostEdges (by simp) noCut_top ⟨triStarCopy⟩ mostEdges_triStar

theorem not_isAcyclic_triStar : ¬ triStar.IsAcyclic :=
  blockIn_triStar.not_isAcyclic

/-- The existence proofs apply. -/
example : ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B triStar ∧ MostEdges B triStar :=
  exists_blockIn_mostEdges not_isAcyclic_triStar

example : ∃ b, HasSize triStar b ∧ ∀ a, HasSize triStar a → b ≤ a :=
  exists_min_hasSize not_isAcyclic_triStar

/-- `0` does not reach `3`: the triangle and the star are different components. -/
theorem triStar_not_reach : ¬ triStar.Reachable 0 3 := fun h =>
  absurd ((reach_closed (fun z : Fin 8 => z.val < 3) triStar_closed h).1 (by decide))
    (by decide)

/-- Label counts: five labels are at least `3`, three are below. These count labels only;
`card_supp_triStar` below identifies them with the two components. -/
theorem triStar_star_larger :
    (Finset.univ.filter fun x : Fin 8 => 3 ≤ x.val).card = 5 ∧
      (Finset.univ.filter fun x : Fin 8 => x.val < 3).card = 3 := by
  decide +kernel

/-- Every vertex of the star is `3` or adjacent to `3`. -/
theorem triStar_three : ∀ x : Fin 8, 3 ≤ x.val → x = 3 ∨ triStar.Adj x 3 := by
  decide +kernel

/-- **The star component has five vertices, more than the triangle's three**: the components of
`3` and of `0` in `triStar`, counted directly. -/
theorem card_supp_triStar : Nat.card (triStar.connectedComponentMk 3).supp = 5 ∧
    Nat.card (triStar.connectedComponentMk 0).supp = 3 := by
  have reach (x y : Fin 8) :
      x ∈ (triStar.connectedComponentMk y).supp ↔ triStar.Reachable x y := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  have s3 : (triStar.connectedComponentMk 3).supp = {x : Fin 8 | 3 ≤ x.val} := by
    ext x
    rw [reach]
    constructor
    · exact fun h => le_of_not_gt fun hx =>
        (by decide : ¬ (3 : Fin 8).val < 3)
          ((reach_closed (fun z : Fin 8 => z.val < 3) triStar_closed h).mp hx)
    · intro hx
      rcases triStar_three x hx with rfl | h
      · exact Reachable.refl _
      · exact h.reachable
  have s0 : (triStar.connectedComponentMk 0).supp = {x : Fin 8 | x.val < 3} := by
    ext x
    rw [reach]
    constructor
    · exact fun h => (reach_closed (fun z : Fin 8 => z.val < 3) triStar_closed h).mpr (by decide)
    · intro hx
      rcases triStar_zero x hx with rfl | h
      · exact Reachable.refl _
      · exact h.reachable
  rw [s3, s0]
  constructor
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact triStar_star_larger.1
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact triStar_star_larger.2

/-- **The component of the chosen triangle block is the triangle's, not the larger star's.** -/
example : ∃ (C : triStar.ConnectedComponent) (hC : ∀ i, triStarCopy i ∈ C.supp),
    (triStar.induce C.supp).Connected ∧ IsBlock (copyInduce triStarCopy C.supp hC) ∧
      (0 : Fin 8) ∈ C.supp ∧ (3 : Fin 8) ∉ C.supp := by
  obtain ⟨C, hC, hconn, hblock⟩ :=
    IsBlock.exists_component (c := triStarCopy) noCut_top
      (fun S _ hS => mostEdges_triStar S hS)
  have h0 : (0 : Fin 8) ∈ C.supp := hC 0
  refine ⟨C, hC, hconn, hblock, h0, fun h3 => triStar_not_reach ?_⟩
  exact ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff C 0).1 h0 |>.trans
    ((ConnectedComponent.mem_supp_iff C 3).1 h3).symm)

/-- **Every block of `triStar` lies in the triangle's component**, whichever block it is. -/
example {I : Type} (B : SimpleGraph I) (C : triStar.ConnectedComponent)
    (h : BlockIn B (triStar.induce C.supp)) : (0 : Fin 8) ∈ C.supp ∧ (3 : Fin 8) ∉ C.supp := by
  obtain ⟨h3, hb, e, -⟩ := h
  let c : B.Copy triStar := (Copy.induce triStar C.supp).comp e
  have hR := triStar_noCut_low (Set.range c) (hb.induce_range c) (by
    have hinj : Injective c := c.injective
    rw [Nat.card_range_of_injective hinj]
    exact h3)
  obtain ⟨i⟩ := (nontrivial_of_three_le_card h3).to_nonempty
  have hxC : c i ∈ C.supp := (e i).2
  have hx : (c i).val < 3 := hR _ ⟨i, rfl⟩
  have h0 : (0 : Fin 8) ∈ C.supp := by
    rcases triStar_zero _ hx with h | h
    · rw [← h]
      exact hxC
    · exact (ConnectedComponent.mem_supp_congr_adj C h).1 hxC
  refine ⟨h0, fun h3' => triStar_not_reach ?_⟩
  exact ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff C 0).1 h0).trans
    ((ConnectedComponent.mem_supp_iff C 3).1 h3').symm)

/-! ### The diamond: a square with a chord -/

/-- **The diamond**: the square `0, 1, 2, 3` with the chord `0 2`. -/
def diamond : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 2)

instance : DecidableRel diamond.Adj := fun i j => by
  unfold diamond; infer_instance

theorem cycleGraph_le_diamond : SimpleGraph.cycleGraph 4 ≤ diamond := by
  intro i j h
  revert i j h
  decide +kernel

theorem noCut_diamond : NoCut diamond :=
  (noCut_cycleGraph 4).mono cycleGraph_le_diamond

theorem card_arcs_diamond : Nat.card (Arcs diamond) = 10 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem card_arcs_cycleGraph_four : Nat.card (Arcs (SimpleGraph.cycleGraph 4)) = 8 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- **The block predicate excludes the square inside the diamond**: no copy of `C₄` in the
diamond, which lies on all four vertices, is a block, since the diamond itself is `NoCut` with
ten arcs against eight. -/
example (c : (SimpleGraph.cycleGraph 4).Copy diamond) : ¬ IsBlock c := by
  intro hc
  have h := hc Set.univ (fun _ => Set.mem_univ _)
    ((noCut_congr (induceUnivIso diamond)).2 noCut_diamond)
  rw [card_arcs_congr (induceUnivIso diamond), card_arcs_diamond, card_arcs_cycleGraph_four] at h
  omega

/-- Equivalently, by `isBlock_iff_maximal`: such a copy is not induced, the chord being missed. -/
example (c : (SimpleGraph.cycleGraph 4).Copy diamond) :
    ¬ ∀ ⦃i j⦄, diamond.Adj (c i) (c j) → (SimpleGraph.cycleGraph 4).Adj i j := by
  intro hind
  have hsurj : Surjective c := by
    have hinj : Injective c := c.injective
    exact (Finite.injective_iff_surjective.1 hinj)
  have : ∀ a b : Fin 4, diamond.Adj a b → (SimpleGraph.cycleGraph 4).Adj
      (Function.surjInv hsurj a) (Function.surjInv hsurj b) := fun a b hab => hind (by
    rwa [Function.surjInv_eq hsurj a, Function.surjInv_eq hsurj b])
  have hle : Nat.card (Arcs diamond) ≤ Nat.card (Arcs (SimpleGraph.cycleGraph 4)) :=
    Nat.card_le_card_of_injective
      (fun a => ⟨(Function.surjInv hsurj a.1.1, Function.surjInv hsurj a.1.2), this _ _ a.2⟩)
      fun a b hab => by
        have h1 := congrArg (fun z : Arcs (SimpleGraph.cycleGraph 4) => c z.1.1) hab
        have h2 := congrArg (fun z : Arcs (SimpleGraph.cycleGraph 4) => c z.1.2) hab
        simp only [Function.surjInv_eq hsurj] at h1 h2
        exact Subtype.ext (Prod.ext h1 h2)
  rw [card_arcs_diamond, card_arcs_cycleGraph_four] at hle
  omega

/-- The diamond itself is its block. -/
example : BlockIn diamond diamond :=
  blockIn_of_mostEdges (by simp) noCut_diamond ⟨Copy.id diamond⟩
    (mostEdges_of_card_arcs_le le_rfl)

/-! ### Forests and small graphs have no block -/

example {V : Type} [Finite V] (H : SimpleGraph V) (h : H.IsAcyclic) : ¬ ∃ b, HasSize H b :=
  fun hb => exists_hasSize_iff.1 hb h

example : ¬ ∃ b, HasSize (⊥ : SimpleGraph (Fin 4)) b :=
  fun hb => exists_hasSize_iff.1 hb isAcyclic_bot

example (H : SimpleGraph (Fin 2)) : ¬ ∃ b, HasSize H b := by
  rintro ⟨b, B, h3, -, e, -⟩
  have := Nat.card_le_card_of_injective e e.injective
  simp at this h3
  omega

/-! ### `C₄` and `C₆` at both densities -/

theorem two_le_degree_C4 : ∀ u, 2 ≤ (SimpleGraph.cycleGraph 4).degree u := by
  decide +kernel

theorem two_le_degree_C6 : ∀ u, 2 ≤ (SimpleGraph.cycleGraph 6).degree u := by
  decide +kernel

/-- `C₄` at the uniform density `2/3`, with gap `1/3`. -/
example : OverlapHyp (SimpleGraph.cycleGraph 4) (2 / 3) ∧
    OverlapGap (SimpleGraph.cycleGraph 4) (2 / 3) (1 / 3) := by
  have h1 := overlapHyp_uniform SimpleGraph.cycleGraph_connected two_le_degree_C4
  have h2 := overlapGap_uniform SimpleGraph.cycleGraph_connected two_le_degree_C4
  simp only [Fintype.card_fin, uniformTheta] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- `C₄` at the strict density `(v − 2)/(m − 1) = 2/3`, from strict 2-balance, which follows from
`m = v`. -/
example : OverlapHyp (SimpleGraph.cycleGraph 4) (2 / 3) := by
  have h := overlapHyp_of_strict2bal (by rw [card_edgeFinset_C4]; norm_num)
    (strict2bal_of_card_edgeFinset_eq SimpleGraph.cycleGraph_connected two_le_degree_C4
      (by rw [card_edgeFinset_C4, Fintype.card_fin]))
  rw [card_edgeFinset_C4, Fintype.card_fin] at h
  norm_num at h
  exact h

/-- `C₆` at the uniform density `4/5`, with gap `1/5`. -/
example : OverlapHyp (SimpleGraph.cycleGraph 6) (4 / 5) ∧
    OverlapGap (SimpleGraph.cycleGraph 6) (4 / 5) (1 / 5) := by
  have h1 := overlapHyp_uniform SimpleGraph.cycleGraph_connected two_le_degree_C6
  have h2 := overlapGap_uniform SimpleGraph.cycleGraph_connected two_le_degree_C6
  simp only [Fintype.card_fin, uniformTheta] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- `C₆` at the strict density `4/5`, from S0's mask check, and again from `m = v`. -/
example : OverlapHyp C6 (4 / 5) ∧ OverlapHyp C6 (4 / 5) := by
  have h1 := interpHyp_C6.overlapHyp
  have h2 := overlapHyp_of_strict2bal (by rw [card_edgeFinset_C6]; norm_num)
    (strict2bal_of_card_edgeFinset_eq SimpleGraph.cycleGraph_connected two_le_degree_C6
      (by rw [card_edgeFinset_C6, Fintype.card_fin]))
  rw [card_edgeFinset_C6, Fintype.card_fin] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- For cycles the two densities agree. -/
example : ((Fintype.card (Fin 6) : ℝ) - 2) / ((C6.edgeFinset.card : ℝ) - 1)
    = uniformTheta (Fintype.card (Fin 6)) :=
  uniformTheta_eq_of_card_edgeFinset_eq (by rw [card_edgeFinset_C6, Fintype.card_fin])

/-- The exponent at the uniform density for `C₆`: `1 + 1/30`. -/
example : 1 + (1 - uniformTheta 6) * 1 / (2 * (1 + 2)) = 31 / 30 := by
  rw [expo_uniform (by norm_num)]
  norm_num

/-! ### Two squares sharing an edge -/

/-- **Two squares sharing the edge `0 1`**: the squares `0, 1, 2, 3` and `0, 1, 4, 5`, with
`v = 6`, `m = 7`. -/
def twoSquares : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
      (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 0)

instance : DecidableRel twoSquares.Adj := fun i j => by
  unfold twoSquares; infer_instance

theorem twoSquares_connected : twoSquares.Connected :=
  connected_of_root 0 (by decide +kernel)

theorem two_le_degree_twoSquares : ∀ u, 2 ≤ twoSquares.degree u := by
  decide +kernel

theorem card_edgeFinset_twoSquares : twoSquares.edgeFinset.card = 7 := by
  decide +kernel

/-- The Hamiltonian cycle `0, 3, 2, 1, 4, 5` of the two squares. -/
def twoSquaresCycle : SimpleGraph.cycleGraph 6 →g twoSquares :=
  ⟨![0, 3, 2, 1, 4, 5], fun {i j} h => by revert i j; decide⟩

/-- The two squares have no cut: they contain a spanning cycle. -/
theorem noCut_twoSquares : NoCut twoSquares :=
  (noCut_cycleGraph 6).of_bijective twoSquaresCycle (by decide +kernel)

/-- Through `noCut_iff_connected`: the two squares stay connected after deleting any vertex. -/
example : twoSquares.Connected ∧ ∀ k, (twoSquares.induce {k}ᶜ).Connected :=
  noCut_iff_connected.mp noCut_twoSquares

/-- The square `0, 1, 2, 3`, as an edge set. -/
def square : Finset (Sym2 (Fin 6)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

theorem square_ssubset : square ⊂ twoSquares.edgeFinset := by
  decide +kernel

theorem card_square : square.card = 4 := by
  decide

theorem card_support_square : (support square).card = 4 := by
  decide +kernel

/-- **The uniform instance holds** at `θ = 4/5`, with gap `1/5`. -/
theorem twoSquares_uniform : OverlapHyp twoSquares (4 / 5) ∧
    OverlapGap twoSquares (4 / 5) (1 / 5) := by
  have h1 := overlapHyp_uniform twoSquares_connected two_le_degree_twoSquares
  have h2 := overlapGap_uniform twoSquares_connected two_le_degree_twoSquares
  simp only [Fintype.card_fin, uniformTheta] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- The same from `NoCut`. -/
example : OverlapHyp twoSquares (uniformTheta (Fintype.card (Fin 6))) :=
  noCut_twoSquares.overlapHyp_uniform (by simp)

/-- **The square overlap has slack `(4/5)·3 − 2 = 2/5`.** -/
example : uniformTheta (Fintype.card (Fin 6)) * ((twoSquares.edgeFinset.card : ℝ) - square.card)
    - ((Fintype.card (Fin 6) : ℝ) - (support square).card) = 2 / 5 := by
  rw [card_edgeFinset_twoSquares, card_square, card_support_square, Fintype.card_fin, uniformTheta]
  norm_num

/-- **The strict instance fails**: at `(v − 2)/(m − 1) = 2/3` the square overlap has
`v − a = 2 = θ(m − ℓ)`, with no strict room. -/
theorem twoSquares_not_strict :
    ¬ OverlapHyp twoSquares
      (((Fintype.card (Fin 6) : ℝ) - 2) / ((twoSquares.edgeFinset.card : ℝ) - 1)) := by
  intro h
  have := (h square square_ssubset (Finset.card_pos.1 (by rw [card_square]; norm_num))).2
    (by rw [card_square]; norm_num)
  rw [card_edgeFinset_twoSquares, card_square, card_support_square, Fintype.card_fin] at this
  norm_num at this

/-- Strict 2-balance fails at the square, so `InterpHyp` fails at every degree. -/
example (d : ℕ) : ¬ InterpHyp twoSquares d := by
  intro h
  have := h.strict2bal square square_ssubset (by rw [card_square]; norm_num)
  rw [card_edgeFinset_twoSquares, card_square, card_support_square, Fintype.card_fin] at this
  norm_num at this

/-- The strict density of the two squares is `2/3`, below the uniform `4/5`. -/
example : ((Fintype.card (Fin 6) : ℝ) - 2) / ((twoSquares.edgeFinset.card : ℝ) - 1) = 2 / 3 ∧
    uniformTheta (Fintype.card (Fin 6)) = 4 / 5 := by
  rw [card_edgeFinset_twoSquares, Fintype.card_fin, uniformTheta]
  norm_num

end BlockExistenceTest
