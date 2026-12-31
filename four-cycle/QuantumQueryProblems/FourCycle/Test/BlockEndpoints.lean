import QuantumQueryProblems.FourCycle

/-!
# Statement checks: the block-transfer track

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/BlockEndpoints.lean

This is the driver of `four-cycle/BLOCK_TRANSFER_PLAN.md` (its section 6 names it). Each
`example` restates a statement in full, with nothing abbreviated, and proves it by the library
theorem, so that a change of statement fails this file. It restates the graph statements of
milestone B0 (`Subgraph.Blocks.Structure`, `.Attachment`, `.Labels`, `.DisjointSum`) and the
query statements of milestone B1 (`Subgraph.Blocks.Oracle`, `.Square`); the endpoints of B2–B5
are added as they land:

* the definitions, pinned by `rfl`: attached sets, `NoCut`, exposed branches, arcs, `MostEdges`,
  `IsBlock`, the tags, the gadget `Layout.attach` and the labelled gadget `Layout.selectBranch`;
  `Layout` by its anonymous constructor from exactly its four fields and by their projections;
* the three invariants that the plan's B0 asks the review to check: `layout_of_block` uses
  maximality of the given copy only, while `exposed_layout` needs every copy to be the core of a
  layout; `Layout.disjoint_branches` works with one private branch per input vertex; `no_escape`
  assumes `f` injective on `T` only, and no `f(T) ⊆ T`;
* the deterministic transfer `maximum_block_transfer` and the labelled transfer
  `arbitrary_block_transfer`, with the layout and the root chosen before the input graph, the
  label count, and the cancellation `disjoint_cancel`;
* B1: the mask `maskAlg`, local constructions and `Cost`, pinned by `rfl`; the masked success,
  the exact simulation of a local construction (stated for every number of queries; the case
  `t = 0` is instantiated), budgets along a local construction, the placed gadget as a local
  construction with the three placement facts (an address `s(f p, f q)` inside the range reads the
  adjacency of `p, q`, an address with an endpoint outside the range reads `0`, a diagonal
  address reads `0`), the answer of the placed gadget, `maximum_block_detector` with its general
  success parameter `σ` (instantiated at `t = 0`), `exact_cost`, the graph finding corollaries,
  the square (`square_no_cut`, `contains_square_iff`), and the endpoint `square_block_lower` with
  its `Cost` form;
* nonvacuity: complete graphs are `NoCut`, two isolated vertices are not; for the *paw* (a
  triangle `0, 1, 2` with a pendant vertex `3` at `2`), which has a cut vertex, the triangle is a
  block of maximum edge count, and both transfers apply to it; `disjoint_cancel` cancels a
  repeated component together with an isolated vertex; for the *square with a pendant vertex*
  (the four-cycle `0, 1, 2, 3` with `4` attached at `3`), which has a cut vertex, the square is a
  block of maximum edge count and `square_block_lower` gives `⌊N/5⌋^{13/12}/10¹² ≤ t` for
  `N ≥ 5 · 10²⁰`.
-/

open SimpleGraph Function
open scoped SimpleGraph
open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle (HasFourCycle)
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open QuantumQueryProblems.FourCycle.Subgraph (answer)
open QuantumQueryProblems.FourCycle.Subgraph.Blocks

/-! ## The definitions -/

example {V : Type} (H : SimpleGraph V) (T : Set V) (r : V) :
    Attached H T r ↔ r ∈ T ∧ ∀ ⦃x y⦄, H.Adj x y → x ∈ T → y ∉ T → x = r :=
  Iff.rfl

example {I : Type} (B : SimpleGraph I) :
    NoCut B ↔ ∀ (U Z : Set I), Z.Subsingleton →
      (∀ ⦃i j⦄, B.Adj i j → i ∈ U → j ∉ U → i ∈ Z) →
      ∀ i ∈ U, i ∉ Z → ∀ j, j ∈ U :=
  Iff.rfl

/-- `Layout` is built from exactly these four fields. -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (core : B.Copy H) (role : V → I)
    (back : ∀ i, role (core i) = i)
    (cross : ∀ ⦃x y⦄, H.Adj x y → role x ≠ role y →
      x = core (role x) ∧ y = core (role y) ∧ B.Adj (role x) (role y)) :
    ∃ L : Layout B H, L.core = core ∧ L.role = role :=
  ⟨⟨core, role, back, cross⟩, rfl, rfl⟩

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (L : Layout B H) :
    (∀ i, L.role (L.core i) = i) ∧
    ∀ ⦃x y⦄, H.Adj x y → L.role x ≠ L.role y →
      x = L.core (L.role x) ∧ y = L.core (L.role y) ∧ B.Adj (L.role x) (L.role y) :=
  ⟨L.back, L.cross⟩

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (L : Layout B H) (b : I) :
    L.Exposed b ↔ ∀ (e : B.Copy H) (i : I), (∀ j, L.role (e j) = i) → i = b :=
  Iff.rfl

example {V : Type} (G : SimpleGraph V) : Arcs G = {a : V × V // G.Adj a.1 a.2} :=
  rfl

example {V I : Type} (B : SimpleGraph I) (H : SimpleGraph V) :
    MostEdges B H ↔ ∀ S : Set V, NoCut (H.induce S) →
      Nat.card (Arcs (H.induce S)) ≤ Nat.card (Arcs B) :=
  Iff.rfl

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (c : B.Copy H) :
    IsBlock c ↔ ∀ S : Set V, (∀ i, c i ∈ S) → NoCut (H.induce S) →
      Nat.card (Arcs (H.induce S)) ≤ Nat.card (Arcs B) :=
  Iff.rfl

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (u : V) :
    L.tag b u = if u = L.core (L.role u) then L.core b else u :=
  rfl

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b i : I) (z : V) :
    L.readTag b i z = if z = L.core b then L.core i else z :=
  rfl

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b i : I) (z : V) :
    L.OnBranch b i z ↔ ∃ u, L.role u = i ∧ L.tag b u = z :=
  Iff.rfl

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) (p q : X × V) :
    (L.attach b G).Adj p q ↔
      (p.2 = L.core b ∧ q.2 = L.core b ∧ G.Adj p.1 q.1) ∨
      (p.1 = q.1 ∧ ∃ i, L.OnBranch b i p.2 ∧ L.OnBranch b i q.2 ∧
        H.Adj (L.readTag b i p.2) (L.readTag b i q.2)) :=
  Iff.rfl

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) (ρ : X → I) (p q : X × V) :
    (L.selectBranch b G ρ).Adj p q ↔
      (L.attach b G).Adj p q ∧ L.OnBranch b (ρ p.1) p.2 ∧ L.OnBranch b (ρ q.1) q.2 :=
  Iff.rfl

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (x : X) (i : I) :
    L.side b x i = {p | p.1 = x ∧ L.OnBranch b i p.2} :=
  rfl

/-! ## Separations and the metric argument -/

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {T : Set V} {r : V} [Finite V]
    (hc : H.Connected) (ht : Attached H T r)
    (f : V → V) (houtside : ∀ x, x ∉ T → f x = f r)
    (hinj : Set.InjOn f T)
    (hmap : ∀ ⦃x y⦄, H.Adj x y → x ∈ T → y ∈ T → H.Adj (f x) (f y))
    (hclosed : ∀ (e : B.Copy H) (i : I), e i ∈ T → ∀ j, e j ∈ T)
    (e : B.Copy H) (i j : I) (hi : e i = f r) (hiT : e i ∈ T) :
    ∃ x ∈ T, f x = e j :=
  no_escape hc ht f houtside hinj hmap hclosed e i j hi hiT

example {V : Type} {H : SimpleGraph V} {T : Set V} {r : V} (ht : Attached H T r)
    (hc : H.Connected) {x y : V} (hx : x ∈ T) (hy : y ∉ T) :
    H.dist x r + H.dist r y ≤ H.dist x y :=
  ht.dist_through hc hx hy

example {I : Type} {B : SimpleGraph I} [Nontrivial I] (hb : NoCut B) (i : I) :
    ∃ j, B.Adj i j :=
  hb.has_neighbor i

example {I W : Type} {B : SimpleGraph I} {G : SimpleGraph W} (h : NoCut B) (e : B.Copy G)
    {A : Set W} {w : W} (ha : Attached G A w) (i : I) (hi : e i ∈ A) (hiw : e i ≠ w) :
    ∀ j, e j ∈ A :=
  h.stays e ha i hi hiw

example {I : Type} {B B' : SimpleGraph I} (hb : NoCut B) (hle : B ≤ B') : NoCut B' :=
  hb.mono hle

example {I : Type} : NoCut (⊤ : SimpleGraph I) :=
  noCut_top

/-! ## Layouts and blocks -/

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (L : Layout B H) (i : I) :
    Attached H {v | L.role v = i} (L.core i) :=
  L.attached i

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] [Nontrivial I]
    (hc : NoCut H) (c : B.Copy H) (he : Nat.card (Arcs H) ≤ Nat.card (Arcs B)) :
    Surjective c ∧ ∀ ⦃i j⦄, H.Adj (c i) (c j) → B.Adj i j :=
  full_copy hc c he

/-- Invariant 1 of the plan's B0, first half: a layout from the maximality of the given copy
only. -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] [Nontrivial I]
    (hb : NoCut B) (c : B.Copy H) (hm : IsBlock c) : ∃ L : Layout B H, L.core = c :=
  layout_of_block hb c hm

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] [Nontrivial I]
    (hb : NoCut B) (hm : MostEdges B H) (c : B.Copy H) : ∃ L : Layout B H, L.core = c :=
  layout_of_most_edges hb hm c

/-- Invariant 1 of the plan's B0, second half: the farthest-copy argument needs every copy to be
the core of a layout. -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] (hc : H.Connected)
    (z : V) (ex : B ⊑ H) (hall : ∀ e : B.Copy H, ∃ L : Layout B H, L.core = e) :
    ∃ (L : Layout B H) (b : I), L.Exposed b :=
  exposed_layout hc z ex hall

/-! ## The gadget and the deterministic transfer -/

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) (e : B.Copy G) :
    H ⊑ L.attach b G :=
  L.forward b G e

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) (x : X) (i : I) :
    Attached (L.attach b G) (L.side b x i) (x, L.core b) :=
  L.side_attached b G x i

/-- Invariant 2 of the plan's B0: one private branch `ρ x` at each input vertex `x`. -/
example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) [Finite V] [Nontrivial I] (hc : H.Connected)
    (a : H.Copy (L.attach b G)) (ρ : X → I)
    (hlocal : ∀ e : B.Copy H, ∃ x, ∀ i, a (e i) ∈ L.side b x (ρ x)) : False :=
  L.disjoint_branches b G hc a ρ hlocal

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) [Finite V] [Nontrivial I] (hc : H.Connected) (hb : NoCut B)
    (hf : L.Exposed b) (a : H.Copy (L.attach b G)) : B ⊑ G :=
  L.backward b G hc hb hf a

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) [Finite V] [Nontrivial I] (hc : H.Connected) (hb : NoCut B)
    (hf : L.Exposed b) : H ⊑ L.attach b G ↔ B ⊑ G :=
  L.transfer b G hc hb hf

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] [Nontrivial I]
    [DecidableEq V] (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H)
    (hall : ∀ e : B.Copy H, ∃ L : Layout B H, L.core = e) :
    ∃ (L : Layout B H) (b : I), ∀ (G : SimpleGraph X), H ⊑ L.attach b G ↔ B ⊑ G :=
  block_transfer hc hb ex hall

/-- The deterministic transfer: the layout and the root come before the input graph. -/
example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] [Nontrivial I]
    [DecidableEq V] (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H) :
    ∃ (L : Layout B H) (b : I), ∀ (G : SimpleGraph X), H ⊑ L.attach b G ↔ B ⊑ G :=
  maximum_block_transfer hc hb ex hm

/-! ## The labelled transfer -/

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) (ρ : X → I) (e : B.Copy G) (h : ∀ i, ρ (e i) = i) :
    H ⊑ L.selectBranch b G ρ :=
  L.label_forward b G ρ e h

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) (ρ : X → I) [Finite V] [Nontrivial I] (hc : H.Connected)
    (hb : NoCut B) (h : H ⊑ L.selectBranch b G ρ) : B ⊑ G :=
  L.label_backward b G ρ hc hb h

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) (G : SimpleGraph X) [Finite I] [Nonempty I] [Finite X] (e : B.Copy G) :
    Nat.card (X → I) ≤
      Nat.card {ρ : X → I // H ⊑ L.selectBranch b G ρ} * Nat.card I ^ Nat.card I :=
  L.label_count b G e

/-- The labelled transfer for an arbitrary block: the layout and the root come before the input
graph; only the given copy is assumed maximal. -/
example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] [Nontrivial I]
    [Finite I] [Finite X] [DecidableEq V] (hc : H.Connected) (hb : NoCut B) (e : B.Copy H)
    (he : IsBlock e) :
    ∃ (L : Layout B H) (b : I), ∀ G : SimpleGraph X,
      (∀ ρ, H ⊑ L.selectBranch b G ρ → B ⊑ G) ∧
      (B ⊑ G → Nat.card (X → I) ≤
        Nat.card {ρ : X → I // H ⊑ L.selectBranch b G ρ} * Nat.card I ^ Nat.card I) :=
  arbitrary_block_transfer hc hb e he

/-! ## Cancelling a common summand -/

example {V X W : Type} [Finite W] (C : SimpleGraph V) (G : SimpleGraph X) (K : SimpleGraph W) :
    (C ⊕g K) ⊑ (G ⊕g K) ↔ C ⊑ G :=
  disjoint_cancel C G K

/-! ## B1: the mask and local constructions -/

example {ι O W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (A : QAlg ι Bool O W) (m : ι → Bool) (t : ℕ) :
    (maskAlg A m).init = A.init ∧ (maskAlg A m).readout = A.readout ∧
      (maskAlg A m).step 0 = A.step 0 ∧
      (maskAlg A m).step (t + 1) = A.step (t + 1) * xorOracleMat m :=
  ⟨rfl, rfl, rfl, rfl⟩

example {ι O W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [DecidableEq O]
    (A : QAlg ι Bool O W) (m a : ι → Bool) (t : ℕ) :
    xorState (maskAlg A m) a t = xorState A (fun i => xor (m i) (a i)) t :=
  xorState_maskAlg A m a t

example {ι O W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [DecidableEq O]
    {X : Type} [Fintype X] (A : QAlg ι Bool O W) (m : ι → Bool) (t : ℕ)
    (read : X → ι → Bool) (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    xorSuccessProbOn (maskAlg A m) t read Good x
      = xorSuccessProbOn A t (fun x i => xor (m i) (read x i)) Good x :=
  xorSuccessProbOn_maskAlg A m t read Good x

example {n N : ℕ} (F : SimpleGraph (Fin n) → SimpleGraph (Fin N)) :
    LocalConstruction F ↔
      ∃ (φ : Sym2 (Fin N) → Option (Sym2 (Fin n))) (m : Sym2 (Fin N) → Bool),
        ∀ (G : SimpleGraph (Fin n)) (e : Sym2 (Fin N)),
          adjRead (F G) e = xor (m e) (padRead φ (adjRead G) e) :=
  Iff.rfl

example {n N : ℕ} {F : SimpleGraph (Fin n) → SimpleGraph (Fin N)}
    (hF : LocalConstruction F) {O W : Type} [Fintype W] [DecidableEq W] [DecidableEq O]
    (A : QAlg (Sym2 (Fin N)) Bool O W) :
    ∃ D : QAlg (Sym2 (Fin n)) Bool O (QBasis (Sym2 (Fin N)) Bool W),
      ∀ (t : ℕ) (G : SimpleGraph (Fin n)) (o : O),
        qProb D.readout (xorState D (adjRead G) t) o =
          qProb A.readout (xorState A (adjRead (F G)) t) o :=
  hF.exists_alg A

/-- The simulation at `t = 0`: before any query, `D` has the output distribution of `A`. -/
example {n N : ℕ} {F : SimpleGraph (Fin n) → SimpleGraph (Fin N)}
    (hF : LocalConstruction F) {O W : Type} [Fintype W] [DecidableEq W] [DecidableEq O]
    (A : QAlg (Sym2 (Fin N)) Bool O W) :
    ∃ D : QAlg (Sym2 (Fin n)) Bool O (QBasis (Sym2 (Fin N)) Bool W),
      ∀ (G : SimpleGraph (Fin n)) (o : O),
        qProb D.readout (xorState D (adjRead G) 0) o =
          qProb A.readout (xorState A (adjRead (F G)) 0) o :=
  let ⟨D, hD⟩ := hF.exists_alg A
  ⟨D, hD 0⟩

example {n N : ℕ} {F : SimpleGraph (Fin n) → SimpleGraph (Fin N)}
    (hF : LocalConstruction F) {O : Type} [DecidableEq O] {f : SimpleGraph (Fin N) → O}
    {g : SimpleGraph (Fin n) → O} (hfg : ∀ G, f (F G) = g G) {ε : ℝ} {t : ℕ}
    (ht : t ∈ XorQueryCounts adjRead f ε) : t ∈ XorQueryCounts adjRead g ε :=
  hF.mem_xorQueryCounts hfg ht

/-! ## B1: the placed gadget -/

/-- Inside the range of the placement. -/
example {N : ℕ} {X : Type} (G' : SimpleGraph X) (f : X ↪ Fin N) (p q : X) :
    adjRead (G'.map f) s(f p, f q) = true ↔ G'.Adj p q :=
  adjRead_map_apply G' f p q

/-- Outside the range of the placement. -/
example {N : ℕ} {X : Type} (G' : SimpleGraph X) (f : X ↪ Fin N) {i : Fin N}
    (hi : i ∉ Set.range f) (j : Fin N) : adjRead (G'.map f) s(i, j) = false :=
  adjRead_map_of_not_mem_range G' f hi j

/-- Diagonal addresses. -/
example {N : ℕ} (G : SimpleGraph (Fin N)) (u : Fin N) : adjRead G s(u, u) = false :=
  adjRead_diag G u

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {n N : ℕ} [DecidableEq V]
    (L : Layout B H) (b : I) (f : Fin n × V ↪ Fin N) :
    LocalConstruction (fun G : SimpleGraph (Fin n) => (L.attach b G).map f) :=
  L.localConstruction_attach b f

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) [Finite V] [Nontrivial I] (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H)
    (hf : L.Exposed b) {X U : Type} (f : X × V ↪ U) (G : SimpleGraph X) :
    answer H ((L.attach b G).map f) = answer B G :=
  L.answer_attach_map b hc hb ex hf f G

/-! ## B1: the detector and budgets -/

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {n N : ℕ} [Fintype V]
    [Nontrivial I] (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H)
    (hn : n * Fintype.card V ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ) (σ : ℝ)
    (hA : ∀ G : SimpleGraph (Fin N),
      σ ≤ qProb A.readout (xorState A (adjRead G) t) (answer H G)) :
    ∃ D : QAlg (Sym2 (Fin n)) Bool Bool (QBasis (Sym2 (Fin N)) Bool W),
      ∀ G : SimpleGraph (Fin n),
        σ ≤ qProb D.readout (xorState D (adjRead G) t) (answer B G) :=
  maximum_block_detector hc hb ex hm hn A t σ hA

/-- The detector at `t = 0`. -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {n N : ℕ} [Fintype V]
    [Nontrivial I] (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H)
    (hn : n * Fintype.card V ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (σ : ℝ)
    (hA : ∀ G : SimpleGraph (Fin N),
      σ ≤ qProb A.readout (xorState A (adjRead G) 0) (answer H G)) :
    ∃ D : QAlg (Sym2 (Fin n)) Bool Bool (QBasis (Sym2 (Fin N)) Bool W),
      ∀ G : SimpleGraph (Fin n),
        σ ≤ qProb D.readout (xorState D (adjRead G) 0) (answer B G) :=
  maximum_block_detector hc hb ex hm hn A 0 σ hA

open Classical in
/-- The prototype's success relation `o = true ↔ H ⊑ G` has the success of the Boolean answer. -/
example {V : Type} {N : ℕ} {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph V)
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ) (G : SimpleGraph (Fin N)) :
    xorSuccessProbOn A t adjRead (fun F (o : Bool) => (o = true ↔ H ⊑ F)) G =
      qProb A.readout (xorState A (adjRead G) t) (answer H G) :=
  xorSuccessProbOn_contains_eq H A t G

example {V : Type} (H : SimpleGraph V) (N t : ℕ) :
    Cost H N t ↔ t ∈ XorQueryCounts (adjRead (N := N)) (answer H) (1 / 3) :=
  Iff.rfl

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V] [Nontrivial I]
    {n N t : ℕ} (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H)
    (hn : n * Fintype.card V ≤ N) (ht : Cost H N t) : Cost B n t :=
  exact_cost hc hb ex hm hn ht

/-! ## B1: finding, as a graph corollary -/

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [DecidableEq V] (L : Layout B H)
    (b : I) [Finite V] [Nontrivial I] (hc : H.Connected) (hb : NoCut B) (hf : L.Exposed b)
    (G : SimpleGraph X) (a : H.Copy (L.attach b G)) :
    ∃ e : B.Copy G, ∀ ⦃i j⦄, B.Adj i j →
      ∃ u v, H.Adj u v ∧ a u = (e i, L.core b) ∧ a v = (e j, L.core b) :=
  L.exists_copy_of_attach b hc hb hf G a

example {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Finite V] [Nontrivial I]
    [DecidableEq V] (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H) :
    ∃ (L : Layout B H) (b : I),
      (∀ G : SimpleGraph X, H ⊑ L.attach b G ↔ B ⊑ G) ∧
      ∀ (G : SimpleGraph X) (a : H.Copy (L.attach b G)), ∃ e : B.Copy G, ∀ ⦃i j⦄, B.Adj i j →
        ∃ u v, H.Adj u v ∧ a u = (e i, L.core b) ∧ a v = (e j, L.core b) :=
  maximum_block_finding hc hb ex hm

/-! ## B1: the square endpoint -/

example (p q : Bool × Bool) : square.Adj p q ↔ p.1 ≠ q.1 :=
  Iff.rfl

example : NoCut square :=
  square_no_cut

example {V : Type} (G : SimpleGraph V) : square ⊑ G ↔ HasFourCycle G :=
  contains_square_iff G

example {V : Type} (G : SimpleGraph V) :
    answer square G = answer (SimpleGraph.cycleGraph 4) G :=
  answer_square_cycleGraph G

example {V : Type} [Fintype V] (H : SimpleGraph V)
    (hc : H.Connected) (hex : HasFourCycle H) (hm : MostEdges square H)
    {N : ℕ} (hN : 10 ^ 20 * Fintype.card V ≤ N)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
      (1 / 3)) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  square_block_lower H hc hex hm hN A t hA

example {V : Type} [Fintype V] (H : SimpleGraph V)
    (hc : H.Connected) (hex : HasFourCycle H) (hm : MostEdges square H)
    {N t : ℕ} (hN : 10 ^ 20 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  square_block_lower_cost H hc hex hm hN ht

/-! ## Nonvacuity -/

namespace BlockEndpointsTest

/-- Two isolated vertices have a cut (the empty separator). -/
example : ¬ NoCut (⊥ : SimpleGraph (Fin 2)) := by
  intro h
  have := h {0} ∅ Set.subsingleton_empty (fun _ _ hab => hab.elim) 0 rfl (by simp) 1
  simp at this

/-- **The paw**: the triangle `0, 1, 2` with the pendant vertex `3` at `2`. -/
def paw : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3)

instance : DecidableRel paw.Adj := fun i j => by
  unfold paw; infer_instance

theorem paw_connected : paw.Connected := by
  have h : ∀ v, paw.Reachable 2 v := by
    intro v
    fin_cases v
    · exact (show paw.Adj 2 0 by decide).reachable
    · exact (show paw.Adj 2 1 by decide).reachable
    · exact Reachable.refl _
    · exact (show paw.Adj 2 3 by decide).reachable
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

/-- The triangle `0, 1, 2` of the paw. -/
def triangle : (⊤ : SimpleGraph (Fin 3)).Copy paw :=
  ⟨⟨Fin.castSucc, fun {i j} h => by
    revert i j; decide⟩, Fin.castSucc_injective _⟩

/-- The edges out of `{2, 3}`, `2–0` and `2–1`, both start at `2`. -/
theorem paw_cut : ∀ a b : Fin 4, paw.Adj a b → (a = 2 ∨ a = 3) → ¬(b = 2 ∨ b = 3) → a = 2 := by
  decide

/-- Removing any vertex of the paw leaves at most six arcs. -/
theorem paw_arcs_avoid : ∀ k : Fin 4,
    (Finset.univ.filter fun a : Fin 4 × Fin 4 =>
      paw.Adj a.1 a.2 ∧ a.1 ≠ k ∧ a.2 ≠ k).card ≤ 6 := by
  decide

/-- The paw has a cut vertex, `2`. -/
theorem not_noCut_paw : ¬ NoCut paw := by
  intro h
  have := h {v | v = 2 ∨ v = 3} {2} Set.subsingleton_singleton
    (fun a b hab ha hb => paw_cut a b hab ha hb) 3 (by simp) (by simp) 0
  simp at this

theorem card_arcs_top : Nat.card (Arcs (⊤ : SimpleGraph (Fin 3))) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- The triangle has the most edges among the induced `NoCut` subgraphs of the paw: the whole
paw has a cut, and every other induced subgraph misses a vertex. -/
theorem mostEdges_paw : MostEdges (⊤ : SimpleGraph (Fin 3)) paw := by
  intro S hS
  rw [card_arcs_top]
  by_cases hall : ∀ k, k ∈ S
  · exfalso
    have := hS {p | p.1 = 2 ∨ p.1 = 3} {⟨2, hall 2⟩} Set.subsingleton_singleton
      (fun a b hab ha hb => Subtype.ext (paw_cut a.1 b.1 hab ha hb)) ⟨3, hall 3⟩ (by simp)
      (by simp) ⟨0, hall 0⟩
    simp at this
  · obtain ⟨k, hk⟩ := not_forall.mp hall
    let F : Arcs (paw.induce S) →
        {a : Fin 4 × Fin 4 // paw.Adj a.1 a.2 ∧ a.1 ≠ k ∧ a.2 ≠ k} :=
      fun a => ⟨(a.1.1.1, a.1.2.1), a.2, fun h => hk (h ▸ a.1.1.2), fun h => hk (h ▸ a.1.2.2)⟩
    have hF : Injective F := by
      intro a b h
      apply Subtype.ext
      have h1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg (fun z => z.1.2) h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    refine (Nat.card_le_card_of_injective F hF).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact paw_arcs_avoid k

/-- The deterministic transfer applies to the triangle in the paw. -/
example {X : Type} : ∃ (L : Layout (⊤ : SimpleGraph (Fin 3)) paw) (b : Fin 3),
    ∀ (G : SimpleGraph X), paw ⊑ L.attach b G ↔ (⊤ : SimpleGraph (Fin 3)) ⊑ G :=
  maximum_block_transfer paw_connected noCut_top ⟨triangle⟩ mostEdges_paw

/-- The labelled transfer applies to the triangle in the paw. -/
example {X : Type} [Finite X] : ∃ (L : Layout (⊤ : SimpleGraph (Fin 3)) paw) (b : Fin 3),
    ∀ G : SimpleGraph X,
      (∀ ρ, paw ⊑ L.selectBranch b G ρ → (⊤ : SimpleGraph (Fin 3)) ⊑ G) ∧
      ((⊤ : SimpleGraph (Fin 3)) ⊑ G → Nat.card (X → Fin 3) ≤
        Nat.card {ρ : X → Fin 3 // paw ⊑ L.selectBranch b G ρ} *
          Nat.card (Fin 3) ^ Nat.card (Fin 3)) :=
  arbitrary_block_transfer paw_connected noCut_top triangle (fun S _ => mostEdges_paw S)

/-- `C ⊔ C ⊔ K₁` against `G ⊔ C ⊔ K₁`: a repeated component and an isolated vertex cancel. -/
example {V X : Type} [Finite V] (C : SimpleGraph V) (G : SimpleGraph X) :
    (C ⊕g (C ⊕g (⊥ : SimpleGraph (Fin 1)))) ⊑ (G ⊕g (C ⊕g (⊥ : SimpleGraph (Fin 1)))) ↔
      C ⊑ G :=
  disjoint_cancel C G _

/-- **The square with a pendant vertex**: the four-cycle `0, 1, 2, 3` with `4` attached at `3`. -/
def squarePendant : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 4)

instance : DecidableRel squarePendant.Adj := fun i j => by
  unfold squarePendant; infer_instance

theorem squarePendant_connected : squarePendant.Connected := by
  have h : ∀ v, squarePendant.Reachable 3 v := by
    intro v
    fin_cases v
    · exact (show squarePendant.Adj 3 0 by decide).reachable
    · exact (show squarePendant.Adj 3 0 by decide).reachable.trans
        (show squarePendant.Adj 0 1 by decide).reachable
    · exact (show squarePendant.Adj 3 2 by decide).reachable
    · exact Reachable.refl _
    · exact (show squarePendant.Adj 3 4 by decide).reachable
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

theorem squarePendant_hasFourCycle : HasFourCycle squarePendant :=
  ⟨0, 1, 2, 3, by decide⟩

/-- The edges out of `{3, 4}`, `3–0` and `3–2`, both start at `3`. -/
theorem squarePendant_cut : ∀ a b : Fin 5, squarePendant.Adj a b → (a = 3 ∨ a = 4) →
    ¬(b = 3 ∨ b = 4) → a = 3 := by
  decide

/-- Removing any vertex of the square with a pendant vertex leaves at most eight arcs. -/
theorem squarePendant_arcs_avoid : ∀ k : Fin 5,
    (Finset.univ.filter fun a : Fin 5 × Fin 5 =>
      squarePendant.Adj a.1 a.2 ∧ a.1 ≠ k ∧ a.2 ≠ k).card ≤ 8 := by
  decide

theorem card_arcs_square : Nat.card (Arcs square) = 8 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- The square has the most edges among the induced `NoCut` subgraphs: the whole graph has the
cut vertex `3`, and every other induced subgraph misses a vertex. -/
theorem mostEdges_squarePendant : MostEdges square squarePendant := by
  intro S hS
  rw [card_arcs_square]
  by_cases hall : ∀ k, k ∈ S
  · exfalso
    have := hS {p | p.1 = 3 ∨ p.1 = 4} {⟨3, hall 3⟩} Set.subsingleton_singleton
      (fun a b hab ha hb => Subtype.ext (squarePendant_cut a.1 b.1 hab ha hb)) ⟨4, hall 4⟩
      (by simp) (by simp) ⟨0, hall 0⟩
    simp at this
  · obtain ⟨k, hk⟩ := not_forall.mp hall
    let F : Arcs (squarePendant.induce S) →
        {a : Fin 5 × Fin 5 // squarePendant.Adj a.1 a.2 ∧ a.1 ≠ k ∧ a.2 ≠ k} :=
      fun a => ⟨(a.1.1.1, a.1.2.1), a.2, fun h => hk (h ▸ a.1.1.2), fun h => hk (h ▸ a.1.2.2)⟩
    have hF : Injective F := by
      intro a b h
      apply Subtype.ext
      have h1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg (fun z => z.1.2) h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    refine (Nat.card_le_card_of_injective F hF).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact squarePendant_arcs_avoid k

/-- **The square endpoint applies** to the square with a pendant vertex: for `N ≥ 5 · 10²⁰`,
every `t`-query XOR algorithm deciding whether it is contained in a graph on `Fin N`, with error at
most `1/3`, has `⌊N/5⌋^{13/12}/10¹² ≤ t`. -/
example {N : ℕ} (hN : 10 ^ 20 * 5 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer squarePendant G) (1 / 3)) :
    ((N / 5 : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  have h := square_block_lower squarePendant squarePendant_connected squarePendant_hasFourCycle
    mostEdges_squarePendant (by simpa only [Fintype.card_fin] using hN) A t hA
  simpa only [Fintype.card_fin] using h

end BlockEndpointsTest
