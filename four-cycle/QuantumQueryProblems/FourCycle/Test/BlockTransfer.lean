import QuantumQueryProblems.FourCycle
import QuantumQueryProblems.FourCycle.Test.BlockEndpoints
import QuantumQueryProblems.FourCycle.Test.BlockExistence

/-!
# Statement checks: every block, and the transfer of exponents

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/BlockTransfer.lean

The driver of milestones B4b and B5 of `four-cycle/BLOCK_TRANSFER_PLAN.md`
(`Subgraph.Blocks.AnyBlock`, `.Transfer` and `.Applications`). It is kept apart from the drivers
of the earlier milestones so that the parallel tracks do not edit the same driver; it imports
`Test/BlockEndpoints.lean` and `Test/BlockExistence.lean` for their fixtures (the square with a
pendant vertex and the arc counts of the square, the triangle and `K₄`; the triangle with two
isolated vertices and the triangle beside a star), so that the drivers test the same graphs. Each
`example` restates a statement in full and proves it by the library theorem, so that a change of
statement fails this file:

* the definitions, pinned by `rfl`: the plan's `FiniteTransfer` (section 3, with `BlockIn`) and
  `LB`; the overhead for a block on four vertices, evaluated (`overhead 4 = 688 · 13 · 1024`);
* B4b: `MostEdges.induce`, `any_block_cost` (also with `BlockIn` written out, and expanded to
  `XorComputesWithErrorOn` on both sides), `finiteTransfer`, `finiteTransfer_of_connected` and
  `maximum_any_block_cost`;
* B5: the transfer with the plan's constants `transfer_lower` (`n = ⌊N/h⌋` inside the proof,
  `N₀ = 2h · max(1, n₀)`, `c_H = c/(L (2h)^r)`) and its `LB` form, both forms for any block
  (`block_lower`, `lower_of_block`) and for a maximum-edge block (`maximum_block_lower`,
  `lower_of_maximum_block`, `L = 1`); Ta's bound for the square (`square_cost_lower`,
  `square_lower`) and the `13/12` row (`square_any_block_lower`, also with `LB` and `Cost` expanded
  to `XorComputesWithErrorOn` on `SimpleGraph (Fin N)`; `square_any_block_lower_cost`;
  `square_maximum_block_lower`);
* B5, the `11/10` and `9/8` rows: the floor forms of the transfer (`block_floor_lower`,
  `maximum_block_floor_lower`), `noCut_completeBipartite`, the overheads for blocks on five and six
  vertices, evaluated (`overhead 5 = 688 · 17 · 12500`, `overhead 6 = 688 · 21 · 186624`), and for
  each of `K₂,₃` and `K₃,₃` the five forms of the square row: S5's bound as a budget bound
  (`k23_cost_lower`, also with `K23` and `Cost` written out), `LB` (`k23_lower`), any block
  (`k23_any_block_lower`, also expanded to `XorComputesWithErrorOn`), the explicit form with the
  floor and the overhead (`k23_any_block_lower_cost`) and the maximum-edge form
  (`k23_maximum_block_lower`); the same for `k33_…`.

The tests cover the cases the plan's B4b names, at every permitted `n` and `N`:
* `K` empty: the triangle itself, at exactly `N = 3n`, by both the labelled and the exact route;
* `K` made of isolated vertices: the triangle with two isolated vertices (`h = 5`), at exactly
  `N = 5n`, at the tight size `n = 1`, `N = 5`, and at the size `5n + 3`, which `h` does not
  divide; and the exact route, the triangle having the most edges, at `N = 5n` and at
  `N = 5n + 3`;
* `K` with edges: the triangle beside a star with five vertices (`h = 8`), by both routes.

And for B5 and the `13/12` row:
* the exponent transfer from the triangle to both disconnected patterns, at every `r ≥ 0`
  (including `r = 0`), by `lower_of_block` and by `lower_of_maximum_block`;
* the square with a pendant vertex (connected, a maximum-edge square): `LB` at `13/12` and the
  explicit bound without overhead, now with no connectivity hypothesis;
* the square with two isolated vertices (disconnected, a maximum-edge square): `LB` at `13/12`, the
  explicit bound with overhead and the one without;
* a square and `K₄` meeting at one vertex: the square is a block but not of maximum edge count (the
  `K₄` has twelve arcs), so the maximum-edge corollary does not apply, and the driver exercises the
  labelled reduction (an exact reduction, with no overhead, through an exposed layout that puts the
  whole `K₄` in the branch of the shared vertex can also be composed from B1's
  `Layout.localConstruction_attach` and `Layout.answer_attach_map`; this driver does not state
  it); the labelled route gives `LB` at `13/12` and `⌊N/7⌋^{13/12}/10¹² ≤ 9158656 t` for
  `N ≥ 7 · 10²⁰`, expanded to one algorithm.

And for the `11/10` and `9/8` rows, the same three kinds of pattern for each of `K₂,₃` and `K₃,₃`
(three general test lemmas carry the common arguments: `mostEdges_of_pendant`, `isBlock_of_side`,
`not_mostEdges_of_top5`):
* `K₂,₃` with a pendant vertex (`h = 6`) and `K₃,₃` with a pendant vertex (`h = 7`): a
  maximum-edge block, although the pattern has more edges than the block; `LB` and the explicit
  bound without overhead;
* `K₂,₃` with two isolated vertices (`h = 7`) and `K₃,₃` with two isolated vertices (`h = 8`),
  both disconnected: `LB`, the explicit bound with overhead and the one without;
* `K₂,₃` and `K₅` meeting at one vertex (`h = 9`), and `K₃,₃` and `K₅` meeting at one vertex
  (`h = 10`): the bipartite graph is a block but not of maximum edge count (the `K₅` has twenty
  arcs, `K₂,₃` twelve and `K₃,₃` eighteen), so the maximum-edge corollaries do not apply, and the
  driver exercises the labelled reduction (as for the square and `K₄`, an exact reduction through
  an exposed layout with the `K₅` in the branch of the shared vertex can also be composed, but is
  not stated here); `LB` and the explicit bound with overhead, expanded to one algorithm;
* and a negative check: `K₂,₃ ⊑ K₃,₃`, but `K₂,₃` is not a block of `K₃,₃`, which is itself
  `NoCut` with eighteen arcs.
-/

open SimpleGraph Function
open scoped SimpleGraph
open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle (HasFourCycle)
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open QuantumQueryProblems.FourCycle.Subgraph (answer K23 K33)
open QuantumQueryProblems.FourCycle.Subgraph.Blocks

/-! ## The definitions -/

example {V I : Type} [Fintype V] [Fintype I] (B : SimpleGraph I) (H : SimpleGraph V) :
    FiniteTransfer B H = (BlockIn B H → ∀ ⦃n N t : ℕ⦄, 1 ≤ n → n * Fintype.card V ≤ N →
      Cost H N t → Cost B n (overhead (Fintype.card I) * t)) :=
  rfl

example {V I : Type} (B : SimpleGraph I) (H : SimpleGraph V) :
    BlockIn B H = (3 ≤ Nat.card I ∧ NoCut B ∧ ∃ e : B.Copy H, IsBlock e) :=
  rfl

example {V : Type} (H : SimpleGraph V) (N t : ℕ) :
    Cost H N t = (t ∈ XorQueryCounts (adjRead (N := N)) (answer H) (1 / 3)) :=
  rfl

example {V : Type} (H : SimpleGraph V) (r : ℝ) :
    LB H r = ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N → Cost H N t →
      c * (N : ℝ) ^ r ≤ t :=
  rfl

/-- The overhead for a block on four vertices: `4 · 4⁴ = 1024` trials, `⌊log₂ 6144⌋ + 1 = 13`
rounds. -/
example : trials 4 = 1024 ∧ rounds 4 = 13 ∧ overhead 4 = 9158656 := by
  decide

/-! ## B4b: every block of every finite pattern -/

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} (hm : MostEdges B H) (A : Set V) :
    MostEdges B (H.induce A) :=
  hm.induce A

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V] [Fintype I]
    (hB : BlockIn B H) {n N t : ℕ} (hn : 1 ≤ n) (hN : n * Fintype.card V ≤ N)
    (ht : Cost H N t) :
    Cost B n (overhead (Fintype.card I) * t) :=
  any_block_cost hB hn hN ht

/-- `any_block_cost` with `BlockIn` written out. -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V] [Fintype I]
    (h3 : 3 ≤ Nat.card I) (hb : NoCut B) (e : B.Copy H) (he : IsBlock e) {n N t : ℕ}
    (hn : 1 ≤ n) (hN : n * Fintype.card V ≤ N) (ht : Cost H N t) :
    Cost B n (overhead (Fintype.card I) * t) :=
  any_block_cost ⟨h3, hb, e, he⟩ hn hN ht

/-- `any_block_cost` expanded to `XorComputesWithErrorOn` on both sides. -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V] [Fintype I]
    (hB : BlockIn B H) {n N t : ℕ} (hn : 1 ≤ n) (hN : n * Fintype.card V ≤ N)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
      (1 / 3)) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (D : QAlg (Sym2 (Fin n)) Bool Bool W'),
      XorComputesWithErrorOn D (overhead (Fintype.card I) * t) adjRead
        (fun G : SimpleGraph (Fin n) => answer B G) (1 / 3) :=
  any_block_cost hB hn hN (mem_xorQueryCounts hA)

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V] [Fintype I] :
    FiniteTransfer B H :=
  finiteTransfer

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V] [Fintype I]
    (hc : H.Connected) : FiniteTransfer B H :=
  finiteTransfer_of_connected hc

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V]
    (hB : BlockIn B H) (hm : MostEdges B H) {n N t : ℕ} (hn : 1 ≤ n)
    (hN : n * Fintype.card V ≤ N) (ht : Cost H N t) : Cost B n t :=
  maximum_any_block_cost hB hm hn hN ht

/-! ## B5: the transfer of exponents -/

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {h L : ℕ} (hh : 0 < h)
    (hL : 0 < L) (hT : ∀ ⦃n N t : ℕ⦄, 1 ≤ n → n * h ≤ N → Cost H N t → Cost B n (L * t))
    {r c : ℝ} (hr : 0 ≤ r) {n₀ : ℕ}
    (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → c * (n : ℝ) ^ r ≤ t)
    {N t : ℕ} (hN : 2 * h * max 1 n₀ ≤ N) (ht : Cost H N t) :
    c / (L * (2 * h) ^ r) * (N : ℝ) ^ r ≤ t :=
  transfer_lower hh hL hT hr hsrc hN ht

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {h L : ℕ} (hh : 0 < h)
    (hL : 0 < L) (hT : ∀ ⦃n N t : ℕ⦄, 1 ≤ n → n * h ≤ N → Cost H N t → Cost B n (L * t))
    {r : ℝ} (hr : 0 ≤ r) (hsrc : LB B r) : LB H r :=
  lower_of_transfer hh hL hT hr hsrc

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V] [Fintype I]
    (hB : BlockIn B H) {r c : ℝ} (hr : 0 ≤ r) {n₀ : ℕ}
    (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → c * (n : ℝ) ^ r ≤ t)
    {N t : ℕ} (hN : 2 * Fintype.card V * max 1 n₀ ≤ N) (ht : Cost H N t) :
    c / (overhead (Fintype.card I) * (2 * Fintype.card V) ^ r) * (N : ℝ) ^ r ≤ t :=
  block_lower hB hr hsrc hN ht

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V] [Fintype I]
    (hB : BlockIn B H) {r : ℝ} (hr : 0 ≤ r) (hsrc : LB B r) : LB H r :=
  lower_of_block hB hr hsrc

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V]
    (hB : BlockIn B H) (hm : MostEdges B H) {r c : ℝ} (hr : 0 ≤ r) {n₀ : ℕ}
    (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → c * (n : ℝ) ^ r ≤ t)
    {N t : ℕ} (hN : 2 * Fintype.card V * max 1 n₀ ≤ N) (ht : Cost H N t) :
    c / (2 * Fintype.card V) ^ r * (N : ℝ) ^ r ≤ t :=
  maximum_block_lower hB hm hr hsrc hN ht

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V]
    (hB : BlockIn B H) (hm : MostEdges B H) {r : ℝ} (hr : 0 ≤ r) (hsrc : LB B r) : LB H r :=
  lower_of_maximum_block hB hm hr hsrc

/-! ## B5: the `13/12` row -/

example {n t : ℕ} (hn : 10 ^ 20 ≤ n) (ht : Cost square n t) :
    (n : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  square_cost_lower hn ht

example : LB square ((13 : ℝ) / 12) :=
  square_lower

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn square H) :
    LB H ((13 : ℝ) / 12) :=
  square_any_block_lower H hB

/-- `square_any_block_lower` with `LB` and `Cost` expanded to `XorComputesWithErrorOn` on the
graphs on `Fin N`. -/
example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn square H) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
      (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W),
        XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
          (1 / 3)) →
      c * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ t :=
  square_any_block_lower H hB

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn square H) {N t : ℕ}
    (hN : 10 ^ 20 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ overhead 4 * t :=
  square_any_block_lower_cost H hB hN ht

example {V : Type} [Fintype V] (H : SimpleGraph V) (hex : HasFourCycle H)
    (hm : MostEdges square H) {N t : ℕ} (hN : 10 ^ 20 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  square_maximum_block_lower H hex hm hN ht

/-! ## B5: the floor forms of the transfer -/

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V] [Fintype I]
    (hB : BlockIn B H) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {f : ℕ → ℝ}
    (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → f n ≤ t)
    {N t : ℕ} (hN : n₀ * Fintype.card V ≤ N) (ht : Cost H N t) :
    f (N / Fintype.card V) ≤ overhead (Fintype.card I) * t :=
  block_floor_lower hB hn₀ hsrc hN ht

example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype V]
    (hB : BlockIn B H) (hm : MostEdges B H) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {f : ℕ → ℝ}
    (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → f n ≤ t)
    {N t : ℕ} (hN : n₀ * Fintype.card V ≤ N) (ht : Cost H N t) :
    f (N / Fintype.card V) ≤ t :=
  maximum_block_floor_lower hB hm hn₀ hsrc hN ht

/-! ## B5: the `11/10` and `9/8` rows -/

example {α β : Type} [Nontrivial α] [Nontrivial β] : NoCut (completeBipartiteGraph α β) :=
  noCut_completeBipartite

/-- The overheads for blocks on five and six vertices: `4 · 5⁵ = 12500` trials and
`⌊log₂ 75000⌋ + 1 = 17` rounds; `4 · 6⁶ = 186624` trials and `⌊log₂ 1119744⌋ + 1 = 21` rounds. -/
example : trials 5 = 12500 ∧ rounds 5 = 17 ∧ overhead 5 = 146200000 ∧
    trials 6 = 186624 ∧ rounds 6 = 21 ∧ overhead 6 = 2696343552 := by
  decide

example {n t : ℕ} (hn : 10 ^ 110 ≤ n) (ht : Cost K23 n t) :
    (n : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_cost_lower hn ht

/-- `k23_cost_lower` with `K23` and `Cost` written out. -/
example {n : ℕ} (hn : 10 ^ 110 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin n)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin n) => answer (completeBipartiteGraph (Fin 2) (Fin 3)) G)
      (1 / 3)) :
    (n : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_cost_lower hn (mem_xorQueryCounts hA)

example : LB K23 ((11 : ℝ) / 10) :=
  k23_lower

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn K23 H) :
    LB H ((11 : ℝ) / 10) :=
  k23_any_block_lower H hB

/-- `k23_any_block_lower` with `LB` and `Cost` expanded to `XorComputesWithErrorOn` on the graphs
on `Fin N`. -/
example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn K23 H) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
      (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W),
        XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
          (1 / 3)) →
      c * (N : ℝ) ^ ((11 : ℝ) / 10) ≤ t :=
  k23_any_block_lower H hB

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn K23 H) {N t : ℕ}
    (hN : 10 ^ 110 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ overhead 5 * t :=
  k23_any_block_lower_cost H hB hN ht

example {V : Type} [Fintype V] (H : SimpleGraph V) (hex : K23 ⊑ H) (hm : MostEdges K23 H)
    {N t : ℕ} (hN : 10 ^ 110 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_maximum_block_lower H hex hm hN ht

example {n t : ℕ} (hn : 10 ^ 50 ≤ n) (ht : Cost K33 n t) :
    (n : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_cost_lower hn ht

/-- `k33_cost_lower` with `K33` and `Cost` written out. -/
example {n : ℕ} (hn : 10 ^ 50 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin n)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin n) => answer (completeBipartiteGraph (Fin 3) (Fin 3)) G)
      (1 / 3)) :
    (n : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_cost_lower hn (mem_xorQueryCounts hA)

example : LB K33 ((9 : ℝ) / 8) :=
  k33_lower

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn K33 H) :
    LB H ((9 : ℝ) / 8) :=
  k33_any_block_lower H hB

/-- `k33_any_block_lower` with `LB` and `Cost` expanded to `XorComputesWithErrorOn` on the graphs
on `Fin N`. -/
example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn K33 H) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
      (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W),
        XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
          (1 / 3)) →
      c * (N : ℝ) ^ ((9 : ℝ) / 8) ≤ t :=
  k33_any_block_lower H hB

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn K33 H) {N t : ℕ}
    (hN : 10 ^ 50 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ overhead 6 * t :=
  k33_any_block_lower_cost H hB hN ht

example {V : Type} [Fintype V] (H : SimpleGraph V) (hex : K33 ⊑ H) (hm : MostEdges K33 H)
    {N t : ℕ} (hN : 10 ^ 50 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_maximum_block_lower H hex hm hN ht

/-! ## Tests -/

namespace BlockTransferTest

open BlockEndpointsTest (squarePendant squarePendant_hasFourCycle mostEdges_squarePendant
  card_arcs_square card_arcs_top4)
open BlockExistenceTest (triIso blockIn_triIso card_arcs_triIso card_arcs_top_three triStar
  blockIn_triStar mostEdges_triStar)

/-! ### B4b, `K` empty: the triangle itself -/

theorem blockIn_top_three : BlockIn (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) :=
  blockIn_of_mostEdges (by simp) noCut_top (IsContained.refl _) (mostEdges_of_card_arcs_le le_rfl)

/-- The triangle at exactly `N = 3n`, by the labelled route. -/
example {n t : ℕ} (hn : 1 ≤ n) (ht : Cost (⊤ : SimpleGraph (Fin 3)) (n * 3) t) :
    Cost (⊤ : SimpleGraph (Fin 3)) n (overhead 3 * t) := by
  have h := any_block_cost blockIn_top_three hn (by simp) ht
  simpa only [Fintype.card_fin] using h

/-- The triangle at exactly `N = 3n`, by the exact route. -/
example {n t : ℕ} (hn : 1 ≤ n) (ht : Cost (⊤ : SimpleGraph (Fin 3)) (n * 3) t) :
    Cost (⊤ : SimpleGraph (Fin 3)) n t :=
  maximum_any_block_cost blockIn_top_three (mostEdges_of_card_arcs_le le_rfl) hn (by simp) ht

/-! ### B4b, `K` made of isolated vertices: the triangle with two isolated vertices -/

/-- At exactly `N = 5n`: the component reduction leaves `5n − 2 ≥ 3n` vertices for the gadget of
the triangle, padded with `2n − 2` isolated vertices. -/
example {n t : ℕ} (hn : 1 ≤ n) (ht : Cost triIso (n * 5) t) :
    Cost (⊤ : SimpleGraph (Fin 3)) n (overhead 3 * t) := by
  have h := any_block_cost blockIn_triIso hn (by simp) ht
  simpa only [Fintype.card_fin] using h

/-- The tight size `n = 1`, `N = h = 5`: no padding is left. -/
example {t : ℕ} (ht : Cost triIso 5 t) : Cost (⊤ : SimpleGraph (Fin 3)) 1 (overhead 3 * t) := by
  have h := any_block_cost blockIn_triIso le_rfl (by simp) ht
  simpa only [Fintype.card_fin] using h

/-- A size that `h = 5` does not divide, `N = 5n + 3`. -/
example {n t : ℕ} (hn : 1 ≤ n) (ht : Cost triIso (5 * n + 3) t) :
    Cost (⊤ : SimpleGraph (Fin 3)) n (overhead 3 * t) := by
  have h := any_block_cost blockIn_triIso hn (by simp; omega) ht
  simpa only [Fintype.card_fin] using h

theorem mostEdges_triIso : MostEdges (⊤ : SimpleGraph (Fin 3)) triIso :=
  mostEdges_of_card_arcs_le (by rw [card_arcs_triIso, card_arcs_top_three])

/-- The exact route at exactly `N = 5n`. -/
example {n t : ℕ} (hn : 1 ≤ n) (ht : Cost triIso (n * 5) t) :
    Cost (⊤ : SimpleGraph (Fin 3)) n t :=
  maximum_any_block_cost blockIn_triIso mostEdges_triIso hn (by simp) ht

/-- The exact route at the size `N = 5n + 3`, which `h = 5` does not divide. -/
example {n t : ℕ} (hn : 1 ≤ n) (ht : Cost triIso (5 * n + 3) t) :
    Cost (⊤ : SimpleGraph (Fin 3)) n t :=
  maximum_any_block_cost blockIn_triIso mostEdges_triIso hn (by simp; omega) ht

/-! ### B4b, `K` with edges: the triangle beside a star with five vertices -/

example {n N t : ℕ} (hn : 1 ≤ n) (hN : n * 8 ≤ N) (ht : Cost triStar N t) :
    Cost (⊤ : SimpleGraph (Fin 3)) n (overhead 3 * t) := by
  have h := any_block_cost blockIn_triStar hn (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

example {n N t : ℕ} (hn : 1 ≤ n) (hN : n * 8 ≤ N) (ht : Cost triStar N t) :
    Cost (⊤ : SimpleGraph (Fin 3)) n t :=
  maximum_any_block_cost blockIn_triStar mostEdges_triStar hn
    (by simpa only [Fintype.card_fin] using hN) ht

/-! ### B5, the exponent transfer to disconnected patterns -/

/-- From the triangle to the triangle with two isolated vertices, at every `r ≥ 0`. -/
example {r : ℝ} (hr : 0 ≤ r) (h : LB (⊤ : SimpleGraph (Fin 3)) r) : LB triIso r :=
  lower_of_block blockIn_triIso hr h

/-- `r = 0` is allowed. -/
example (h : LB (⊤ : SimpleGraph (Fin 3)) 0) : LB triStar 0 :=
  lower_of_block blockIn_triStar le_rfl h

/-- From the triangle to the triangle beside a star, without the overhead. -/
example {r : ℝ} (hr : 0 ≤ r) (h : LB (⊤ : SimpleGraph (Fin 3)) r) : LB triStar r :=
  lower_of_maximum_block blockIn_triStar mostEdges_triStar hr h

/-! ### B5, the `13/12` row -/

/-- **The square with a pendant vertex** (connected, a maximum-edge square). -/
theorem blockIn_squarePendant : BlockIn square squarePendant :=
  blockIn_of_mostEdges (by simp) square_no_cut
    ((contains_square_iff _).2 squarePendant_hasFourCycle) mostEdges_squarePendant

example : LB squarePendant ((13 : ℝ) / 12) :=
  square_any_block_lower squarePendant blockIn_squarePendant

/-- The explicit bound without overhead, from the theorem without connectivity. -/
example {N t : ℕ} (hN : 10 ^ 20 * 5 ≤ N) (ht : Cost squarePendant N t) :
    ((N / 5 : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  have h := square_maximum_block_lower squarePendant squarePendant_hasFourCycle
    mostEdges_squarePendant (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-- **The square with two isolated vertices**: the four-cycle `0, 1, 2, 3`, and `4`, `5`. -/
def sqIso : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)

instance : DecidableRel sqIso.Adj := fun i j => by
  unfold sqIso; infer_instance

theorem sqIso_hasFourCycle : HasFourCycle sqIso :=
  ⟨0, 1, 2, 3, by decide⟩

theorem sqIso_not_connected : ¬ sqIso.Connected := fun h => by
  obtain ⟨p⟩ := h.preconnected 0 4
  have key : ∀ x y : Fin 6, sqIso.Adj x y → (x.val < 4 ↔ y.val < 4) := by decide
  have : ∀ {u v : Fin 6} (_ : sqIso.Walk u v), (u.val < 4 ↔ v.val < 4) := by
    intro u v q
    induction q with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (key _ _ hadj).trans ih
  exact absurd ((this p).1 (by decide)) (by decide)

theorem card_arcs_sqIso : Nat.card (Arcs sqIso) = 8 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem mostEdges_sqIso : MostEdges square sqIso :=
  mostEdges_of_card_arcs_le (by rw [card_arcs_sqIso, card_arcs_square])

theorem blockIn_sqIso : BlockIn square sqIso :=
  blockIn_of_mostEdges (by simp) square_no_cut ((contains_square_iff _).2 sqIso_hasFourCycle)
    mostEdges_sqIso

example : LB sqIso ((13 : ℝ) / 12) :=
  square_any_block_lower sqIso blockIn_sqIso

example {N t : ℕ} (hN : 10 ^ 20 * 6 ≤ N) (ht : Cost sqIso N t) :
    ((N / 6 : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ overhead 4 * t := by
  have h := square_any_block_lower_cost sqIso blockIn_sqIso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

example {N t : ℕ} (hN : 10 ^ 20 * 6 ≤ N) (ht : Cost sqIso N t) :
    ((N / 6 : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  have h := square_maximum_block_lower sqIso sqIso_hasFourCycle mostEdges_sqIso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-- **A square and a `K₄` meeting at one vertex**: the complete graph on `0, 1, 2, 3` and the
four-cycle `3, 4, 5, 6`. -/
def squareK4 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j => (i < 4 ∧ j < 4) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨
    (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 3)

instance : DecidableRel squareK4.Adj := fun i j => by
  unfold squareK4; infer_instance

/-- The four-cycle `3, 4, 5, 6`: the parts `{(false, ·)}` and `{(true, ·)}` of the square go to
`{3, 5}` and `{4, 6}`. -/
def squareK4Map : Bool × Bool → Fin 7
  | (false, false) => 3
  | (true, false) => 4
  | (false, true) => 5
  | (true, true) => 6

/-- The square `3, 4, 5, 6` of `squareK4`. -/
def squareK4Square : square.Copy squareK4 :=
  ⟨⟨squareK4Map, fun {p q} h => by revert p q; decide⟩, fun p q h => by revert p q; decide⟩

/-- An edge from `{3, …, 6}` to `{0, 1, 2}` starts at `3`. -/
theorem squareK4_cut : ∀ a b : Fin 7, squareK4.Adj a b → 3 ≤ a → ¬ 3 ≤ b → a = 3 := by
  decide

/-- The arcs on `{3, …, 6}`. -/
theorem squareK4_arcs_square : (Finset.univ.filter fun a : Fin 7 × Fin 7 =>
    squareK4.Adj a.1 a.2 ∧ 3 ≤ a.1 ∧ 3 ≤ a.2).card ≤ 8 := by
  decide

/-- **The square is a block** of `squareK4`: an induced subgraph containing it and a vertex of
the `K₄` other than `3` has the cut vertex `3`, and on `{3, …, 6}` it has eight arcs. -/
theorem isBlock_squareK4Square : IsBlock squareK4Square := by
  intro S hS hn
  rw [card_arcs_square]
  by_cases hsub : ∀ k ∈ S, 3 ≤ k
  · let F : Arcs (squareK4.induce S) →
        {a : Fin 7 × Fin 7 // squareK4.Adj a.1 a.2 ∧ 3 ≤ a.1 ∧ 3 ≤ a.2} :=
      fun a => ⟨(a.1.1.1, a.1.2.1), a.2, hsub _ a.1.1.2, hsub _ a.1.2.2⟩
    have hF : Injective F := by
      intro a b h
      apply Subtype.ext
      have h1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg (fun z => z.1.2) h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    refine (Nat.card_le_card_of_injective F hF).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact squareK4_arcs_square
  · exfalso
    obtain ⟨k, hkS, hk⟩ := not_forall₂.mp hsub
    have h3 : (3 : Fin 7) ∈ S := hS (false, false)
    have h4 : (4 : Fin 7) ∈ S := hS (true, false)
    have := hn {p | 3 ≤ p.1} {⟨3, h3⟩} Set.subsingleton_singleton
      (fun a b hab ha hb => Subtype.ext (squareK4_cut a.1 b.1 hab ha hb)) ⟨4, h4⟩
      (show (3 : Fin 7) ≤ 4 by decide)
      (by simp) ⟨k, hkS⟩
    exact hk this

theorem blockIn_squareK4 : BlockIn square squareK4 :=
  ⟨by simp, square_no_cut, squareK4Square, isBlock_squareK4Square⟩

/-- The square is not of maximum edge count: the `K₄` on `0, 1, 2, 3` has twelve arcs. -/
theorem not_mostEdges_squareK4 : ¬ MostEdges square squareK4 := by
  intro hm
  let S : Set (Fin 7) := {k | k < 4}
  have hS : ∀ i : Fin 4, (⟨i.1, by omega⟩ : Fin 7) ∈ S := fun i => by
    change (⟨i.1, _⟩ : Fin 7) < 4
    exact i.2
  have htop : (⊤ : SimpleGraph S) ≤ squareK4.induce S := by
    intro p q hpq
    have hp : p.1 < 4 := p.2
    have hq : q.1 < 4 := q.2
    simp only [comap_adj, Embedding.subtype_apply, squareK4, fromRel_adj]
    exact ⟨fun h => hpq (Subtype.ext h), Or.inl (Or.inl ⟨hp, hq⟩)⟩
  have h := hm S (noCut_top.mono htop)
  rw [card_arcs_square] at h
  let F : Arcs (⊤ : SimpleGraph (Fin 4)) → Arcs (squareK4.induce S) :=
    fun a => ⟨(⟨_, hS a.1.1⟩, ⟨_, hS a.1.2⟩), htop (fun he => a.2 (Fin.ext (by
      simpa using congrArg (fun z : S => z.1.1) he)))⟩
  have hF : Injective F := by
    intro a b hab
    apply Subtype.ext
    have h1 := congrArg (fun z : Arcs (squareK4.induce S) => z.1.1.1.1) hab
    have h2 := congrArg (fun z : Arcs (squareK4.induce S) => z.1.2.1.1) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have := Nat.card_le_card_of_injective F hF
  rw [card_arcs_top4] at this
  omega

/-- **The `13/12` exponent through a square block that is not of maximum edge count.** -/
example : LB squareK4 ((13 : ℝ) / 12) :=
  square_any_block_lower squareK4 blockIn_squareK4

/-- **The explicit bound**, expanded to one algorithm: for `N ≥ 7 · 10²⁰`, every `t`-query XOR
algorithm deciding whether `squareK4` is contained in a graph on `Fin N`, with error at most
`1/3`, has `⌊N/7⌋^{13/12}/10¹² ≤ 9158656 t`. -/
example {N : ℕ} (hN : 10 ^ 20 * 7 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer squareK4 G) (1 / 3)) :
    ((N / 7 : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ 9158656 * t := by
  have h := square_any_block_lower_cost squareK4 blockIn_squareK4
    (by simpa only [Fintype.card_fin] using hN) (mem_xorQueryCounts hA)
  rw [show overhead 4 = 9158656 by decide] at h
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

/-! ### B5, the `11/10` and `9/8` rows -/

theorem card_arcs_K23 : Nat.card (Arcs K23) = 12 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem card_arcs_K33 : Nat.card (Arcs K33) = 18 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem card_arcs_top5 : Nat.card (Arcs (⊤ : SimpleGraph (Fin 5))) = 20 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- **A pendant vertex `q` at `p`.** If every edge leaving `{p, q}` starts at `p`, some vertex `r`
lies outside `{p, q}`, and deleting any one vertex leaves at most as many arcs as `B`, then no
induced `NoCut` subgraph has more arcs than `B`. The whole graph is not `NoCut`: the set `{p, q}`,
whose only exit is `p`, contains `q ≠ p` but not `r`, which is the separation that `NoCut` forbids
(when the graph is connected, `p` is a cut vertex; the hypotheses also allow disconnected graphs,
where the same separation witnesses the failure of `NoCut`). Every other induced subgraph misses a
vertex. -/
theorem mostEdges_of_pendant {N : ℕ} {I : Type} {B : SimpleGraph I} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] {p q r : Fin N} (hqp : q ≠ p) (hrp : r ≠ p) (hrq : r ≠ q)
    (hcut : ∀ a b : Fin N, G.Adj a b → (a = p ∨ a = q) → ¬(b = p ∨ b = q) → a = p)
    (havoid : ∀ k : Fin N, (Finset.univ.filter fun a : Fin N × Fin N =>
      G.Adj a.1 a.2 ∧ a.1 ≠ k ∧ a.2 ≠ k).card ≤ Nat.card (Arcs B)) :
    MostEdges B G := by
  intro S hS
  by_cases hall : ∀ k, k ∈ S
  · exfalso
    have := hS {x | x.1 = p ∨ x.1 = q} {⟨p, hall p⟩} Set.subsingleton_singleton
      (fun a b hab ha hb => Subtype.ext (hcut a.1 b.1 hab ha hb)) ⟨q, hall q⟩
      (Or.inr rfl) (by simpa using hqp) ⟨r, hall r⟩
    rcases this with h | h
    · exact hrp h
    · exact hrq h
  · obtain ⟨k, hk⟩ := not_forall.mp hall
    let F : Arcs (G.induce S) → {a : Fin N × Fin N // G.Adj a.1 a.2 ∧ a.1 ≠ k ∧ a.2 ≠ k} :=
      fun a => ⟨(a.1.1.1, a.1.2.1), a.2, fun h => hk (h ▸ a.1.1.2), fun h => hk (h ▸ a.1.2.2)⟩
    have hF : Injective F := by
      intro a b h
      apply Subtype.ext
      have h1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg (fun z => z.1.2) h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    refine (Nat.card_le_card_of_injective F hF).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact havoid k

/-- **A side cut off at one vertex.** If every edge of `G` from the side `{k | m ≤ k}` to the
rest starts at `m`, the copy `c` meets `m` and another vertex of the side, and the side spans at
most as many arcs as `B`, then `c` is a block copy: an induced `NoCut` subgraph containing `c`
lies in the side, since one with a vertex below `m` would have the cut vertex `m`. -/
theorem isBlock_of_side {N : ℕ} {I : Type} {B : SimpleGraph I} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (c : B.Copy G) {m : Fin N} {i₀ i₁ : I} (h₀ : c i₀ = m)
    (h₁ : m < c i₁)
    (hcut : ∀ a b : Fin N, G.Adj a b → m ≤ a → ¬ m ≤ b → a = m)
    (harcs : (Finset.univ.filter fun a : Fin N × Fin N =>
      G.Adj a.1 a.2 ∧ m ≤ a.1 ∧ m ≤ a.2).card ≤ Nat.card (Arcs B)) :
    IsBlock c := by
  intro S hS hn
  by_cases hsub : ∀ k ∈ S, m ≤ k
  · let F : Arcs (G.induce S) → {a : Fin N × Fin N // G.Adj a.1 a.2 ∧ m ≤ a.1 ∧ m ≤ a.2} :=
      fun a => ⟨(a.1.1.1, a.1.2.1), a.2, hsub _ a.1.1.2, hsub _ a.1.2.2⟩
    have hF : Injective F := by
      intro a b h
      apply Subtype.ext
      have h1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg (fun z => z.1.2) h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    refine (Nat.card_le_card_of_injective F hF).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact harcs
  · exfalso
    obtain ⟨k, hkS, hk⟩ := not_forall₂.mp hsub
    have hm : m ∈ S := h₀ ▸ hS i₀
    have := hn {x | m ≤ x.1} {⟨m, hm⟩} Set.subsingleton_singleton
      (fun a b hab ha hb => Subtype.ext (hcut a.1 b.1 hab ha hb)) ⟨c i₁, hS i₁⟩ h₁.le
      (by simpa using h₁.ne') ⟨k, hkS⟩
    exact hk this

/-- **A `K₅` on the first five vertices**: if `G` on `Fin N` has every edge among `0, …, 4` and
`B` has fewer than twenty arcs, then `B` does not have the most edges, as that `K₅` is an induced
`NoCut` subgraph with twenty arcs. -/
theorem not_mostEdges_of_top5 {N : ℕ} {I : Type} {B : SimpleGraph I} {G : SimpleGraph (Fin N)}
    (hN : 5 ≤ N) (hG : ∀ i j : Fin N, i.1 < 5 → j.1 < 5 → i ≠ j → G.Adj i j)
    (hB : Nat.card (Arcs B) < 20) : ¬ MostEdges B G := by
  intro hm
  let S : Set (Fin N) := {k | k.1 < 5}
  have hS : ∀ i : Fin 5, (⟨i.1, by omega⟩ : Fin N) ∈ S := fun i => i.2
  have htop : (⊤ : SimpleGraph S) ≤ G.induce S := fun x y hxy =>
    hG x.1 y.1 x.2 y.2 fun h => hxy (Subtype.ext h)
  have h := hm S (noCut_top.mono htop)
  let F : Arcs (⊤ : SimpleGraph (Fin 5)) → Arcs (G.induce S) :=
    fun a => ⟨(⟨_, hS a.1.1⟩, ⟨_, hS a.1.2⟩), htop (fun he => a.2 (Fin.ext (by
      simpa using congrArg (fun z : S => z.1.1) he)))⟩
  have hF : Injective F := by
    intro a b hab
    apply Subtype.ext
    have h1 := congrArg (fun z : Arcs (G.induce S) => z.1.1.1.1) hab
    have h2 := congrArg (fun z : Arcs (G.induce S) => z.1.2.1.1) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have := Nat.card_le_card_of_injective F hF
  rw [card_arcs_top5] at this
  omega

/-- `K₂,₃` placed on `Fin N`, with parts `{o, o + 1}` and `{o + 2, o + 3, o + 4}`. -/
def k23At (N o : ℕ) (h : o + 5 ≤ N) : Fin 2 ⊕ Fin 3 → Fin N :=
  Sum.elim (fun a => ⟨o + a.1, by have := a.isLt; omega⟩)
    (fun b => ⟨o + 2 + b.1, by have := b.isLt; omega⟩)

/-- `K₃,₃` placed on `Fin N`, with parts `{o, o + 1, o + 2}` and `{o + 3, o + 4, o + 5}`. -/
def k33At (N o : ℕ) (h : o + 6 ≤ N) : Fin 3 ⊕ Fin 3 → Fin N :=
  Sum.elim (fun a => ⟨o + a.1, by have := a.isLt; omega⟩)
    (fun b => ⟨o + 3 + b.1, by have := b.isLt; omega⟩)

/-! #### `K₂,₃` with a pendant vertex -/

/-- **`K₂,₃` with a pendant vertex**: the parts `{0, 1}` and `{2, 3, 4}`, and the edge `4–5`. -/
def k23Pendant : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j => (i < 2 ∧ 2 ≤ j ∧ j < 5) ∨ (i = 4 ∧ j = 5)

instance : DecidableRel k23Pendant.Adj := fun i j => by
  unfold k23Pendant; infer_instance

def k23PendantCopy : K23.Copy k23Pendant :=
  ⟨⟨k23At 6 0 (by norm_num), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

/-- The pattern has fourteen arcs, more than `K₂,₃`; deleting any vertex leaves at most twelve, and
the whole pattern has the cut vertex `4`. -/
theorem mostEdges_k23Pendant : MostEdges K23 k23Pendant :=
  mostEdges_of_pendant (p := 4) (q := 5) (r := 0) (by decide) (by decide) (by decide)
    (by decide) (by rw [card_arcs_K23]; decide)

theorem blockIn_k23Pendant : BlockIn K23 k23Pendant :=
  blockIn_of_mostEdges (by simp) noCut_completeBipartite ⟨k23PendantCopy⟩ mostEdges_k23Pendant

example : LB k23Pendant ((11 : ℝ) / 10) :=
  k23_any_block_lower k23Pendant blockIn_k23Pendant

/-- The explicit bound without overhead. -/
example {N t : ℕ} (hN : 10 ^ 110 * 6 ≤ N) (ht : Cost k23Pendant N t) :
    ((N / 6 : ℕ) : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t := by
  have h := k23_maximum_block_lower k23Pendant ⟨k23PendantCopy⟩ mostEdges_k23Pendant
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-! #### `K₂,₃` with two isolated vertices -/

/-- **`K₂,₃` with two isolated vertices**: the parts `{0, 1}` and `{2, 3, 4}`, and `5`, `6`. -/
def k23Iso : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j => i < 2 ∧ 2 ≤ j ∧ j < 5

instance : DecidableRel k23Iso.Adj := fun i j => by
  unfold k23Iso; infer_instance

def k23IsoCopy : K23.Copy k23Iso :=
  ⟨⟨k23At 7 0 (by norm_num), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

theorem k23Iso_not_connected : ¬ k23Iso.Connected := fun h => by
  obtain ⟨p⟩ := h.preconnected 0 5
  have key : ∀ x y : Fin 7, k23Iso.Adj x y → (x.val < 5 ↔ y.val < 5) := by decide
  have : ∀ {u v : Fin 7} (_ : k23Iso.Walk u v), (u.val < 5 ↔ v.val < 5) := by
    intro u v q
    induction q with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (key _ _ hadj).trans ih
  exact absurd ((this p).1 (by decide)) (by decide)

theorem card_arcs_k23Iso : Nat.card (Arcs k23Iso) = 12 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem mostEdges_k23Iso : MostEdges K23 k23Iso :=
  mostEdges_of_card_arcs_le (by rw [card_arcs_k23Iso, card_arcs_K23])

theorem blockIn_k23Iso : BlockIn K23 k23Iso :=
  blockIn_of_mostEdges (by simp) noCut_completeBipartite ⟨k23IsoCopy⟩ mostEdges_k23Iso

example : LB k23Iso ((11 : ℝ) / 10) :=
  k23_any_block_lower k23Iso blockIn_k23Iso

example {N t : ℕ} (hN : 10 ^ 110 * 7 ≤ N) (ht : Cost k23Iso N t) :
    ((N / 7 : ℕ) : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ overhead 5 * t := by
  have h := k23_any_block_lower_cost k23Iso blockIn_k23Iso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

example {N t : ℕ} (hN : 10 ^ 110 * 7 ≤ N) (ht : Cost k23Iso N t) :
    ((N / 7 : ℕ) : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t := by
  have h := k23_maximum_block_lower k23Iso ⟨k23IsoCopy⟩ mostEdges_k23Iso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-! #### `K₂,₃` and `K₅` meeting at one vertex -/

/-- **`K₂,₃` and `K₅` meeting at one vertex**: the complete graph on `0, …, 4`, and `K₂,₃` with
the parts `{4, 5}` and `{6, 7, 8}`. -/
def k23K5 : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun i j => (i < 5 ∧ j < 5) ∨ ((i = 4 ∨ i = 5) ∧ 6 ≤ j)

instance : DecidableRel k23K5.Adj := fun i j => by
  unfold k23K5; infer_instance

def k23K5Copy : K23.Copy k23K5 :=
  ⟨⟨k23At 9 4 (by norm_num), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

/-- **The `K₂,₃` is a block** of `k23K5`: it lies on `{4, …, 8}`, which is cut off at `4` and spans
its twelve arcs. -/
theorem isBlock_k23K5Copy : IsBlock k23K5Copy :=
  isBlock_of_side k23K5Copy (m := 4) (i₀ := .inl 0) (i₁ := .inl 1) (by decide) (by decide)
    (by decide) (by rw [card_arcs_K23]; decide)

theorem blockIn_k23K5 : BlockIn K23 k23K5 :=
  ⟨by simp, noCut_completeBipartite, k23K5Copy, isBlock_k23K5Copy⟩

/-- `K₂,₃` is not of maximum edge count in `k23K5`: the `K₅` has twenty arcs. -/
theorem not_mostEdges_k23K5 : ¬ MostEdges K23 k23K5 :=
  not_mostEdges_of_top5 (by norm_num) (by decide) (by rw [card_arcs_K23]; norm_num)

/-- **The `11/10` exponent through a `K₂,₃` block that is not of maximum edge count.** -/
example : LB k23K5 ((11 : ℝ) / 10) :=
  k23_any_block_lower k23K5 blockIn_k23K5

/-- **The explicit bound**, expanded to one algorithm: for `N ≥ 9 · 10¹¹⁰`, every `t`-query XOR
algorithm deciding whether `k23K5` is contained in a graph on `Fin N`, with error at most `1/3`,
has `⌊N/9⌋^{11/10}/10¹⁹ ≤ 146200000 t`. -/
example {N : ℕ} (hN : 10 ^ 110 * 9 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer k23K5 G) (1 / 3)) :
    ((N / 9 : ℕ) : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ 146200000 * t := by
  have h := k23_any_block_lower_cost k23K5 blockIn_k23K5
    (by simpa only [Fintype.card_fin] using hN) (mem_xorQueryCounts hA)
  rw [show overhead 5 = 146200000 by decide] at h
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

/-! #### `K₃,₃` with a pendant vertex -/

/-- **`K₃,₃` with a pendant vertex**: the parts `{0, 1, 2}` and `{3, 4, 5}`, and the edge
`5–6`. -/
def k33Pendant : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j => (i < 3 ∧ 3 ≤ j ∧ j < 6) ∨ (i = 5 ∧ j = 6)

instance : DecidableRel k33Pendant.Adj := fun i j => by
  unfold k33Pendant; infer_instance

def k33PendantCopy : K33.Copy k33Pendant :=
  ⟨⟨k33At 7 0 (by norm_num), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

/-- The pattern has twenty arcs, more than `K₃,₃`; deleting any vertex leaves at most eighteen, and
the whole pattern has the cut vertex `5`. -/
theorem mostEdges_k33Pendant : MostEdges K33 k33Pendant :=
  mostEdges_of_pendant (p := 5) (q := 6) (r := 0) (by decide) (by decide) (by decide)
    (by decide) (by rw [card_arcs_K33]; decide)

theorem blockIn_k33Pendant : BlockIn K33 k33Pendant :=
  blockIn_of_mostEdges (by simp) noCut_completeBipartite ⟨k33PendantCopy⟩ mostEdges_k33Pendant

example : LB k33Pendant ((9 : ℝ) / 8) :=
  k33_any_block_lower k33Pendant blockIn_k33Pendant

/-- The explicit bound without overhead. -/
example {N t : ℕ} (hN : 10 ^ 50 * 7 ≤ N) (ht : Cost k33Pendant N t) :
    ((N / 7 : ℕ) : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t := by
  have h := k33_maximum_block_lower k33Pendant ⟨k33PendantCopy⟩ mostEdges_k33Pendant
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-! #### `K₃,₃` with two isolated vertices -/

/-- **`K₃,₃` with two isolated vertices**: the parts `{0, 1, 2}` and `{3, 4, 5}`, and `6`, `7`. -/
def k33Iso : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j => i < 3 ∧ 3 ≤ j ∧ j < 6

instance : DecidableRel k33Iso.Adj := fun i j => by
  unfold k33Iso; infer_instance

def k33IsoCopy : K33.Copy k33Iso :=
  ⟨⟨k33At 8 0 (by norm_num), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

theorem k33Iso_not_connected : ¬ k33Iso.Connected := fun h => by
  obtain ⟨p⟩ := h.preconnected 0 6
  have key : ∀ x y : Fin 8, k33Iso.Adj x y → (x.val < 6 ↔ y.val < 6) := by decide
  have : ∀ {u v : Fin 8} (_ : k33Iso.Walk u v), (u.val < 6 ↔ v.val < 6) := by
    intro u v q
    induction q with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (key _ _ hadj).trans ih
  exact absurd ((this p).1 (by decide)) (by decide)

theorem card_arcs_k33Iso : Nat.card (Arcs k33Iso) = 18 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem mostEdges_k33Iso : MostEdges K33 k33Iso :=
  mostEdges_of_card_arcs_le (by rw [card_arcs_k33Iso, card_arcs_K33])

theorem blockIn_k33Iso : BlockIn K33 k33Iso :=
  blockIn_of_mostEdges (by simp) noCut_completeBipartite ⟨k33IsoCopy⟩ mostEdges_k33Iso

example : LB k33Iso ((9 : ℝ) / 8) :=
  k33_any_block_lower k33Iso blockIn_k33Iso

example {N t : ℕ} (hN : 10 ^ 50 * 8 ≤ N) (ht : Cost k33Iso N t) :
    ((N / 8 : ℕ) : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ overhead 6 * t := by
  have h := k33_any_block_lower_cost k33Iso blockIn_k33Iso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

example {N t : ℕ} (hN : 10 ^ 50 * 8 ≤ N) (ht : Cost k33Iso N t) :
    ((N / 8 : ℕ) : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t := by
  have h := k33_maximum_block_lower k33Iso ⟨k33IsoCopy⟩ mostEdges_k33Iso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-! #### `K₃,₃` and `K₅` meeting at one vertex -/

/-- **`K₃,₃` and `K₅` meeting at one vertex**: the complete graph on `0, …, 4`, and `K₃,₃` with
the parts `{4, 5, 6}` and `{7, 8, 9}`. -/
def k33K5 : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun i j => (i < 5 ∧ j < 5) ∨ ((i = 4 ∨ i = 5 ∨ i = 6) ∧ 7 ≤ j)

instance : DecidableRel k33K5.Adj := fun i j => by
  unfold k33K5; infer_instance

def k33K5Copy : K33.Copy k33K5 :=
  ⟨⟨k33At 10 4 (by norm_num), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

/-- **The `K₃,₃` is a block** of `k33K5`: it lies on `{4, …, 9}`, which is cut off at `4` and spans
its eighteen arcs. -/
theorem isBlock_k33K5Copy : IsBlock k33K5Copy :=
  isBlock_of_side k33K5Copy (m := 4) (i₀ := .inl 0) (i₁ := .inl 1) (by decide) (by decide)
    (by decide) (by rw [card_arcs_K33]; decide)

theorem blockIn_k33K5 : BlockIn K33 k33K5 :=
  ⟨by simp, noCut_completeBipartite, k33K5Copy, isBlock_k33K5Copy⟩

/-- `K₃,₃` is not of maximum edge count in `k33K5`: the `K₅` has twenty arcs. -/
theorem not_mostEdges_k33K5 : ¬ MostEdges K33 k33K5 :=
  not_mostEdges_of_top5 (by norm_num) (by decide) (by rw [card_arcs_K33]; norm_num)

/-- **The `9/8` exponent through a `K₃,₃` block that is not of maximum edge count.** -/
example : LB k33K5 ((9 : ℝ) / 8) :=
  k33_any_block_lower k33K5 blockIn_k33K5

/-- **The explicit bound**, expanded to one algorithm: for `N ≥ 10 · 10⁵⁰`, every `t`-query XOR
algorithm deciding whether `k33K5` is contained in a graph on `Fin N`, with error at most `1/3`,
has `⌊N/10⌋^{9/8}/10²¹ ≤ 2696343552 t`. -/
example {N : ℕ} (hN : 10 ^ 50 * 10 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer k33K5 G) (1 / 3)) :
    ((N / 10 : ℕ) : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ 2696343552 * t := by
  have h := k33_any_block_lower_cost k33K5 blockIn_k33K5
    (by simpa only [Fintype.card_fin] using hN) (mem_xorQueryCounts hA)
  rw [show overhead 6 = 2696343552 by decide] at h
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

/-! #### A `K₂,₃` that is not a block -/

/-- `K₂,₃` is contained in `K₃,₃` (drop the last vertex of the first part). -/
theorem k23_isContained_k33 : K23 ⊑ K33 :=
  ⟨⟨⟨Sum.map (Fin.castLE (by norm_num)) id, fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩⟩

/-- **But `K₂,₃` is not a block of `K₃,₃`**: `K₃,₃` itself is `NoCut` and has eighteen arcs, more
than the twelve of `K₂,₃`, so no copy of `K₂,₃` is maximal. -/
theorem not_blockIn_k23_k33 : ¬ BlockIn K23 K33 := by
  rintro ⟨-, -, e, he⟩
  have h := he Set.univ (fun _ => Set.mem_univ _)
    ((noCut_congr (induceUnivIso K33)).2 noCut_completeBipartite)
  rw [card_arcs_congr (induceUnivIso K33), card_arcs_K33, card_arcs_K23] at h
  omega

end BlockTransferTest
