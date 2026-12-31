import QuantumQueryProblems.FourCycle
import QuantumQueryProblems.FourCycle.Test.BlockCyclic

/-!
# Statement checks: the `C₆`, Heawood and general rows of B5, and the girth bridge

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/BlockGirth.lean

The driver of the last rows of milestone B5 of `four-cycle/BLOCK_TRANSFER_PLAN.md`
(`Subgraph.Blocks.Applications`, after S8). It is kept apart from `Test/BlockTransfer.lean`, the
driver of the first rows, so that it can import `Test/BlockCyclic.lean` (and through it
`Test/BlockTransfer.lean`, `Test/BlockEndpoints.lean` and `Test/BlockExistence.lean`) for their
fixtures and helpers: the Heawood graph and a square meeting at a vertex, the cut lemmas
`isBlock_of_cut`, `isBlock_of_side`, `mostEdges_of_pendant` and `not_mostEdges_of_top5`, and the
minimum-order lemmas. Each `example` restates a statement in full and proves it by the library
theorem, so that a change of statement fails this file:

* the definitions, pinned by `rfl`: the plan's `GirthTransfer` (section 3); the Heawood graph's
  adjacency; the overhead for a block on fourteen vertices, evaluated
  (`overhead 14 = 688 · 58 · 4 · 14¹⁴`);
* the `16/15` row, from S8's `c6_detection_lower`: `c6_cost_lower` (also with `C6` and `Cost`
  written out), `c6_lower`, `c6_any_block_lower` (also expanded to `XorComputesWithErrorOn`),
  `c6_any_block_lower_cost` and `c6_maximum_block_lower`;
* the `17/15` row, from S8's `heawood_detection_lower`: `noCut_heawood` and its Hamiltonian cycle,
  and the same five forms `heawood_…`;
* the general row: `interpHyp_lower`, `interpolation_of_block` (also expanded to
  `XorComputesWithErrorOn`, and with `InterpHyp` written out) and `girthTransfer`; at `C₆`, the
  Heawood graph, `K₂,₃` and `K₃,₃` it gives the exponents of their rows, `16/15`, `17/15`,
  `11/10` and `9/8`;
* the girth bridge: `acyclic_of_card_lt_girth`, `acyclic_of_add_two_le_girth`,
  `add_two_le_girth_of_acyclic`, `interpHyp_iff_girth`, `interpHyp_girth`, `expo_girth_sub_two`,
  `expo_le_expo_girth` and `girth_block_lower`; the strict 2-balance hypothesis is the field of
  `InterpHyp` and G3's `StrictTwoBal`.

**The test of `d = g − 2`.** The girths of the patterns of S5 and S8 are computed: `g(C₆) = 6`,
`g(Heawood) = 6`, `g(K₂,₃) = g(K₃,₃) = g(C₄) = 4`. The lower bounds for `C₆`, the Heawood graph,
`K₂,₃` and `K₃,₃` are the converse bridge applied to S0's `InterpHyp` (`C₆` and the Heawood graph
at `d = 4`, `K₂,₃` and `K₃,₃` at `d = 2`); that for `C₄` is separate (`four_le_girth`: a graph
with a cycle and no triangle has girth at least four, with `not_isAcyclic_C4` and the
triangle-freeness of `cycleGraph 4` by `decide`). Each upper bound is a cycle (`C₆` and `C₄`
have at most as many vertices as their length; the Heawood graph contains `C₆`, and `K₂,₃` and
`K₃,₃` contain `C₄`). Then section 1's formula
`1 + (1 − θ)(g − 2)/(2g)`, as `expo_girth_sub_two` states it, evaluates to `16/15`, `17/15`,
`11/10`, `9/8` and `13/12`; `interpHyp_girth` gives back S0's degrees (`InterpHyp C6 4`,
`InterpHyp heawood 4`), and no larger degree is allowed (`¬ InterpHyp C6 5`).

**The fixtures**, as for the earlier rows, for each of `C₆` and the Heawood graph:
* a pendant vertex (`C₆` plus the edge `5–6`, `h = 7`; the Heawood graph plus the edge `13–14`,
  `h = 15`): a maximum-edge block of a pattern with more edges; `LB` and the explicit bound
  without overhead;
* two isolated vertices (`h = 8`, `h = 16`), disconnected: `LB`, the explicit bound with overhead
  and the one without;
* a block that does not have the most edges: `C₆` and `K₅` meeting at one vertex (`h = 10`; `K₅`
  has twenty arcs, `C₆` twelve), and the Heawood graph and `K₈` meeting at one vertex (`h = 21`;
  `K₈` has fifty-six arcs, the Heawood graph forty-two). The maximum-edge corollaries do not apply
  there, and the driver exercises the labelled reduction (an exact reduction through an exposed
  layout, with the complete graph in the branch of the shared vertex, could also be composed from
  B1's `Layout.localConstruction_attach` and `Layout.answer_attach_map`, but is not stated here):
  `LB` and the explicit bound with overhead, expanded to one algorithm, and the general row and the
  girth form at the same exponent.

**Section 6's row "Heawood and a square meeting at one vertex"** (`heawoodSquare` of
`Test/BlockCyclic.lean`, on `Fin 17`). The pattern has girth four (`heawoodSquare.girth = 4`: it
contains the square and has no triangle), so it does not satisfy `InterpHyp` at `d = 4`, nor at
any `d ≥ 3`. Still the Heawood graph is a block of it, and the block of maximum edge count
(forty-two arcs; the square has eight, and an induced `NoCut` subgraph lies on one side of the cut
vertex `0`), so `17/15` transfers from the Heawood block: `LB heawoodSquare (17/15)` by the
Heawood row, by the maximum-edge route, by the general row at `d = 4` and by the girth form at
`g(Heawood) = 6`, and explicitly with and without overhead. The minimum-order witness is checked
separately: the least block order is `b = 4`, at the square (as in `Test/BlockCyclic.lean`), so
`cyclic_lower` gives only `uniformExp 4 = 19/18`, less than `17/15`; the Heawood block has order
fourteen.
-/

open SimpleGraph Function
open scoped SimpleGraph
open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle (HasFourCycle)
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open QuantumQueryProblems.FourCycle.Subgraph (answer support thetaS expo InterpHyp C6 K23 K33
  heawood expo_C6 expo_heawood expo_K23 expo_K33 interpHyp_C6 interpHyp_heawood interpHyp_K23
  interpHyp_K33 card_edgeFinset_C6 card_edgeFinset_heawood card_edgeFinset_K23
  card_edgeFinset_K33 card_edgeFinset_C4 card_heawood_verts)
open QuantumQueryProblems.FourCycle.Subgraph.Blocks

/-! ## The definitions -/

example {V I : Type} [Fintype I] [DecidableEq I] (B : SimpleGraph I) [DecidableRel B.Adj]
    (H : SimpleGraph V) :
    GirthTransfer B H = (BlockIn B H → ∀ d, InterpHyp B d → LB H (expo B d)) :=
  rfl

/-- The Heawood graph: the point `x` and the line `y` of the Fano plane are adjacent iff
`y − x ∈ {0, 1, 3}` in `ZMod 7`; no two points and no two lines are. -/
example (x y : ZMod 7) :
    heawood.Adj (.inl x) (.inr y) ↔ y - x ∈ ({0, 1, 3} : Finset (ZMod 7)) :=
  Iff.rfl

example (x y : ZMod 7) : ¬ heawood.Adj (.inl x) (.inl y) ∧ ¬ heawood.Adj (.inr x) (.inr y) :=
  ⟨id, id⟩

/-- The overhead for a block on fourteen vertices: `4 · 14¹⁴` trials, and
`⌊log₂(6 · 4 · 14¹⁴)⌋ + 1 = 58` rounds, as `2⁵⁷ ≤ 6 · 4 · 14¹⁴ < 2⁵⁸`. -/
example : trials 14 = 4 * 14 ^ 14 ∧ 2 ^ 57 ≤ 6 * trials 14 ∧ 6 * trials 14 < 2 ^ 58 ∧
    rounds 14 = 58 ∧ overhead 14 = 688 * 58 * (4 * 14 ^ 14) ∧
    overhead 14 = 1773654081468268281856 := by
  decide

/-! ## The `16/15` row -/

example {n t : ℕ} (hn : 10 ^ 227 ≤ n) (ht : Cost C6 n t) :
    (n : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_cost_lower hn ht

/-- `c6_cost_lower` with `C6` and `Cost` written out. -/
example {n : ℕ} (hn : 10 ^ 227 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin n)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin n) => answer (cycleGraph 6) G) (1 / 3)) :
    (n : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_cost_lower hn (mem_xorQueryCounts hA)

example : LB C6 ((16 : ℝ) / 15) :=
  c6_lower

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn C6 H) :
    LB H ((16 : ℝ) / 15) :=
  c6_any_block_lower H hB

/-- `c6_any_block_lower` with `LB` and `Cost` expanded to `XorComputesWithErrorOn` on the graphs
on `Fin N`. -/
example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn C6 H) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
      (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W),
        XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
          (1 / 3)) →
      c * (N : ℝ) ^ ((16 : ℝ) / 15) ≤ t :=
  c6_any_block_lower H hB

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn C6 H) {N t : ℕ}
    (hN : 10 ^ 227 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ overhead 6 * t :=
  c6_any_block_lower_cost H hB hN ht

example {V : Type} [Fintype V] (H : SimpleGraph V) (hex : C6 ⊑ H) (hm : MostEdges C6 H)
    {N t : ℕ} (hN : 10 ^ 227 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_maximum_block_lower H hex hm hN ht

/-! ## The `17/15` row -/

example : heawoodHamiltonian 0 = .inl 0 ∧ heawoodHamiltonian 1 = .inr 0 ∧
    heawoodHamiltonian 2 = .inl 4 ∧ heawoodHamiltonian 13 = .inr 3 := by
  decide

example : ∀ k : Fin 14, heawood.Adj (heawoodHamiltonian k) (heawoodHamiltonian (k + 1)) := by
  decide

example : Bijective heawoodHamiltonian :=
  heawoodHamiltonian_bijective

example : NoCut heawood :=
  noCut_heawood

example {n t : ℕ} (hn : 10 ^ 209 ≤ n) (ht : Cost heawood n t) :
    (n : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  heawood_cost_lower hn ht

/-- `heawood_cost_lower` with `Cost` written out. -/
example {n : ℕ} (hn : 10 ^ 209 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin n)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin n) => answer heawood G) (1 / 3)) :
    (n : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  heawood_cost_lower hn (mem_xorQueryCounts hA)

example : LB heawood ((17 : ℝ) / 15) :=
  heawood_lower

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn heawood H) :
    LB H ((17 : ℝ) / 15) :=
  heawood_any_block_lower H hB

/-- `heawood_any_block_lower` with `LB` and `Cost` expanded to `XorComputesWithErrorOn` on the
graphs on `Fin N`. -/
example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn heawood H) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
      (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W),
        XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
          (1 / 3)) →
      c * (N : ℝ) ^ ((17 : ℝ) / 15) ≤ t :=
  heawood_any_block_lower H hB

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn heawood H) {N t : ℕ}
    (hN : 10 ^ 209 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ overhead 14 * t :=
  heawood_any_block_lower_cost H hB hN ht

example {V : Type} [Fintype V] (H : SimpleGraph V) (hex : heawood ⊑ H)
    (hm : MostEdges heawood H) {N t : ℕ} (hN : 10 ^ 209 * Fintype.card V ≤ N)
    (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  heawood_maximum_block_lower H hex hm hN ht

/-! ## The general row -/

section General

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I] [DecidableEq I]
  [DecidableRel B.Adj]

example {d : ℕ} (hH : InterpHyp B d) : LB B (expo B d) :=
  interpHyp_lower hH

example [Fintype V] (hB : BlockIn B H) {d : ℕ} (hH : InterpHyp B d) : LB H (expo B d) :=
  interpolation_of_block hB hH

/-- `interpolation_of_block` with `InterpHyp`, `expo`, `LB` and `Cost` written out, on the graphs
on `Fin N`. -/
example [Fintype V] (hB : BlockIn B H) {d : ℕ} (hc : B.Connected)
    (hdeg : ∀ u, 2 ≤ B.degree u)
    (hs : ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
      ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2))
    (hd : 1 ≤ d)
    (hac : ∀ J ⊆ B.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 I))).IsAcyclic) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
      (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W),
        XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
          (1 / 3)) →
      c * (N : ℝ) ^ (1 + (1 - ((Fintype.card I : ℝ) - 2) / ((B.edgeFinset.card : ℝ) - 1)) *
        d / (2 * (d + 2))) ≤ t :=
  interpolation_of_block hB ⟨hc, hdeg, hs, hd, hac⟩

example [Fintype V] : GirthTransfer B H :=
  girthTransfer

end General

/-- **The general row gives the rows of S5 and S8** at their degrees: `16/15`, `17/15`, `11/10`
and `9/8`. -/
example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn C6 H) :
    LB H ((16 : ℝ) / 15) := by
  have h := interpolation_of_block hB interpHyp_C6
  rwa [expo_C6] at h

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn heawood H) :
    LB H ((17 : ℝ) / 15) := by
  have h := interpolation_of_block hB interpHyp_heawood
  rwa [expo_heawood] at h

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn K23 H) :
    LB H ((11 : ℝ) / 10) := by
  have h := interpolation_of_block hB interpHyp_K23
  rwa [expo_K23] at h

example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn K33 H) :
    LB H ((9 : ℝ) / 8) := by
  have h := interpolation_of_block hB interpHyp_K33
  rwa [expo_K33] at h

/-! ## The girth bridge -/

/-! `expo_girth_sub_two` needs no `DecidableEq I`: it is restated in its own section, with only
`Fintype I` and `DecidableRel B.Adj`, so that a version of the theorem asking for more instances
would fail here. -/

section GirthExpo

variable {I : Type} {B : SimpleGraph I} [Fintype I] [DecidableRel B.Adj]

example (hB : ¬ B.IsAcyclic) :
    expo B (B.girth - 2) = 1 + (1 - ((Fintype.card I : ℝ) - 2) / ((B.edgeFinset.card : ℝ) - 1)) *
      ((B.girth : ℝ) - 2) / (2 * B.girth) :=
  expo_girth_sub_two hB

end GirthExpo

section Bridge

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I] [DecidableEq I]
  [DecidableRel B.Adj]

example {J : Finset (Sym2 I)} (hJ : J ⊆ B.edgeFinset) (h : J.card < B.girth) :
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 I))).IsAcyclic :=
  acyclic_of_card_lt_girth hJ h

example {d : ℕ} (h : d + 2 ≤ B.girth) :
    ∀ J ⊆ B.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 I))).IsAcyclic :=
  acyclic_of_add_two_le_girth h

example {d : ℕ} (hB : ¬ B.IsAcyclic)
    (h : ∀ J ⊆ B.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 I))).IsAcyclic) : d + 2 ≤ B.girth :=
  add_two_le_girth_of_acyclic hB h

example {d : ℕ} :
    InterpHyp B d ↔ B.Connected ∧ (∀ u, 2 ≤ B.degree u) ∧
      (∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
        ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
          < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) ∧
      1 ≤ d ∧ d + 2 ≤ B.girth :=
  interpHyp_iff_girth

example (hb : NoCut B) (h3 : 3 ≤ Fintype.card I)
    (hs : ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
      ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    InterpHyp B (B.girth - 2) :=
  interpHyp_girth hb h3 hs

example {d : ℕ} (hH : InterpHyp B d) : expo B d ≤ expo B (B.girth - 2) :=
  expo_le_expo_girth hH

example [Fintype V] (hB : BlockIn B H)
    (hs : ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
      ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    LB H (1 + (1 - ((Fintype.card I : ℝ) - 2) / ((B.edgeFinset.card : ℝ) - 1)) *
      ((B.girth : ℝ) - 2) / (2 * B.girth)) :=
  girth_block_lower hB hs

/-- The strict 2-balance hypothesis of `interpHyp_girth` and `girth_block_lower` is G3's
`StrictTwoBal` (and the field `strict2bal` of `InterpHyp`). -/
example :
    QuantumQueryProblems.FourCycle.Subgraph.Certificates.StrictTwoBal B ↔
      ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
        ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
          < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) :=
  Iff.rfl

end Bridge

/-! ## Tests -/

namespace BlockGirthTest

open BlockTransferTest (mostEdges_of_pendant isBlock_of_side not_mostEdges_of_top5 card_arcs_top5
  card_arcs_K23 card_arcs_K33)
open BlockCyclicTest (heawoodSquare isBlock_of_cut
  hasSize_four_heawoodSquare heawoodSquare_triangle_free min_order_eq lt_four_not_hasSize
  not_hasSize_three not_isAcyclic_C4)

/-! ### The test of `d = g − 2` -/

/-- A cycle has at most as many edges as the graph has vertices: its support, without the first
vertex, has no repetition. -/
theorem girth_le_card {V : Type} [Fintype V] {G : SimpleGraph V} (hG : ¬ G.IsAcyclic) :
    G.girth ≤ Fintype.card V := by
  obtain ⟨u, c, hc, hg⟩ := exists_girth_eq_length.2 hG
  have h1 := hc.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support] at h1
  omega

/-- A graph with a cycle and no triangle has girth at least four: a cycle of length three is a
triangle. -/
theorem four_le_girth {V : Type} {G : SimpleGraph V} (hG : ¬ G.IsAcyclic)
    (h : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) : 4 ≤ G.girth := by
  obtain ⟨a, w, hw, hlen⟩ := exists_girth_eq_length.2 hG
  have h3 := hw.three_le_length
  by_contra hlt
  have hw3 : w.length = 3 := by omega
  match w, hw3 with
  | .cons h1 (.cons h2 (.cons h3' .nil)), _ => exact h _ _ _ h1 h2 h3'.symm

/-- **`g(C₆) = 6`**: at least `4 + 2` by the converse bridge and S0's `InterpHyp C6 4`, at most the
number of vertices. -/
theorem girth_C6 : C6.girth = 6 := by
  have h := add_two_le_girth_of_acyclic interpHyp_C6.not_isAcyclic interpHyp_C6.acyclic
  have := girth_le_card interpHyp_C6.not_isAcyclic
  simp only [Fintype.card_fin] at this
  omega

/-- The first six positions of the Hamiltonian cycle span a six-cycle of the Heawood graph. -/
def c6Heawood : C6.Copy heawood :=
  ⟨⟨fun k => heawoodHamiltonian (Fin.castLE (by norm_num) k), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

/-- **`g(Heawood) = 6`**: at least `4 + 2` by the converse bridge and S0's `InterpHyp heawood 4`,
at most the girth of the six-cycle it contains. -/
theorem girth_heawood : heawood.girth = 6 := by
  have h := add_two_le_girth_of_acyclic interpHyp_heawood.not_isAcyclic interpHyp_heawood.acyclic
  have := (IsContained.girth_le ⟨c6Heawood⟩ interpHyp_C6.not_isAcyclic).trans girth_C6.le
  omega

/-- `g(C₄) = 4`: no triangle, and at most the number of vertices. -/
theorem girth_C4 : (cycleGraph 4).girth = 4 := by
  have h := four_le_girth not_isAcyclic_C4 (by decide)
  have := girth_le_card not_isAcyclic_C4
  simp only [Fintype.card_fin] at this
  omega

/-- The four-cycle `0, 2, 1, 3` of `K₂,₃` (parts `{0, 1}` and `{2, 3, 4}`). -/
def c4K23 : (cycleGraph 4).Copy K23 :=
  ⟨⟨![.inl 0, .inr 0, .inl 1, .inr 1], fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

def c4K33 : (cycleGraph 4).Copy K33 :=
  ⟨⟨![.inl 0, .inr 0, .inl 1, .inr 1], fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

/-- **`g(K₂,₃) = 4`**: at least `2 + 2` by S0's `InterpHyp K23 2`, at most `g(C₄)`. -/
theorem girth_K23 : K23.girth = 4 := by
  have h := add_two_le_girth_of_acyclic interpHyp_K23.not_isAcyclic interpHyp_K23.acyclic
  have := (IsContained.girth_le ⟨c4K23⟩ not_isAcyclic_C4).trans girth_C4.le
  omega

theorem girth_K33 : K33.girth = 4 := by
  have h := add_two_le_girth_of_acyclic interpHyp_K33.not_isAcyclic interpHyp_K33.acyclic
  have := (IsContained.girth_le ⟨c4K33⟩ not_isAcyclic_C4).trans girth_C4.le
  omega

/-- **Section 1's formula at `d = g − 2`** gives the exponents of the rows: `16/15` for `C₆`
(`v = 6`, `m = 6`, `g = 6`), `17/15` for the Heawood graph (`v = 14`, `m = 21`, `g = 6`), `11/10`
for `K₂,₃` (`v = 5`, `m = 6`, `g = 4`), `9/8` for `K₃,₃` (`v = 6`, `m = 9`, `g = 4`) and Ta's
`13/12` for `C₄` (`v = 4`, `m = 4`, `g = 4`). -/
example : expo C6 (C6.girth - 2) = 16 / 15 := by
  rw [expo_girth_sub_two interpHyp_C6.not_isAcyclic, girth_C6, card_edgeFinset_C6]
  norm_num

example : expo heawood (heawood.girth - 2) = 17 / 15 := by
  rw [expo_girth_sub_two interpHyp_heawood.not_isAcyclic, girth_heawood, card_edgeFinset_heawood]
  norm_num [ZMod.card]

example : expo K23 (K23.girth - 2) = 11 / 10 := by
  rw [expo_girth_sub_two interpHyp_K23.not_isAcyclic, girth_K23, card_edgeFinset_K23]
  norm_num

example : expo K33 (K33.girth - 2) = 9 / 8 := by
  rw [expo_girth_sub_two interpHyp_K33.not_isAcyclic, girth_K33, card_edgeFinset_K33]
  norm_num

example : expo (cycleGraph 4) ((cycleGraph 4).girth - 2) = 13 / 12 := by
  rw [expo_girth_sub_two not_isAcyclic_C4, girth_C4, card_edgeFinset_C4]
  norm_num

/-- **`interpHyp_girth` gives back S0's degrees**: `d = g − 2 = 4` for `C₆` and the Heawood
graph. -/
example : InterpHyp C6 4 := by
  have h := interpHyp_girth (noCut_cycleGraph 6) (by simp) interpHyp_C6.strict2bal
  rwa [girth_C6] at h

example : InterpHyp heawood 4 := by
  have h := interpHyp_girth noCut_heawood (by simp) interpHyp_heawood.strict2bal
  rwa [girth_heawood] at h

/-- **No larger degree**: `InterpHyp C6 5` fails, as `5 + 2 > g(C₆)`. -/
example : ¬ InterpHyp C6 5 := fun h => by
  have := (interpHyp_iff_girth.1 h).2.2.2.2
  rw [girth_C6] at this
  omega

example : ¬ InterpHyp heawood 5 := fun h => by
  have := (interpHyp_iff_girth.1 h).2.2.2.2
  rw [girth_heawood] at this
  omega

/-- **The girth form through a `C₆` block** gives `16/15`. -/
example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn C6 H) :
    LB H ((16 : ℝ) / 15) := by
  have h := girth_block_lower hB interpHyp_C6.strict2bal
  rw [girth_C6, card_edgeFinset_C6] at h
  convert h using 2
  norm_num

/-- **The girth form through a Heawood block** gives `17/15`. -/
example {V : Type} [Fintype V] (H : SimpleGraph V) (hB : BlockIn heawood H) :
    LB H ((17 : ℝ) / 15) := by
  have h := girth_block_lower hB interpHyp_heawood.strict2bal
  rw [girth_heawood, card_edgeFinset_heawood] at h
  convert h using 2
  norm_num [ZMod.card]

/-! ### Placements and arc counts -/

/-- `C₆` placed on `Fin N` at `o, …, o + 5`. -/
def c6At (N o : ℕ) (h : o + 6 ≤ N) : Fin 6 → Fin N :=
  fun k => ⟨o + k.1, by have := k.isLt; omega⟩

/-- The Heawood graph placed on `Fin N` at `o, …, o + 13`, along the inverse of the Hamiltonian
cycle: the point `x` at `o + 2 (2x mod 7)`, the line `y` at `o + 2 (2y mod 7) + 1`. -/
def heawoodAt (N o : ℕ) (h : o + 14 ≤ N) : ZMod 7 ⊕ ZMod 7 → Fin N :=
  Sum.elim
    (fun x => ⟨o + 2 * ((2 * x.val) % 7), by
      have := Nat.mod_lt (2 * x.val) (by norm_num : 7 > 0); omega⟩)
    (fun y => ⟨o + 2 * ((2 * y.val) % 7) + 1, by
      have := Nat.mod_lt (2 * y.val) (by norm_num : 7 > 0); omega⟩)

/-- The Heawood graph in the numbering of the Hamiltonian cycle (its LCF notation `[5, −5]⁷`):
`i ~ i + 1 mod 14`, and `i ~ i + 5 mod 14` for even `i`, on `0, …, 13`. -/
def lcfRel (i j : ℕ) : Bool :=
  i < 14 && j < 14 && (j == (i + 1) % 14 || (i % 2 == 0 && j == (i + 5) % 14))

theorem card_arcs_C6 : Nat.card (Arcs C6) = 12 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem card_arcs_heawood : Nat.card (Arcs heawood) = 42 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem card_arcs_top8 : Nat.card (Arcs (⊤ : SimpleGraph (Fin 8))) = 56 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- **A `K₈` on the first eight vertices**: if `G` on `Fin N` has every edge among `0, …, 7` and
`B` has fewer than fifty-six arcs, then `B` does not have the most edges, as that `K₈` is an
induced `NoCut` subgraph with fifty-six arcs. -/
theorem not_mostEdges_of_top8 {N : ℕ} {I : Type} {B : SimpleGraph I} {G : SimpleGraph (Fin N)}
    (hN : 8 ≤ N) (hG : ∀ i j : Fin N, i.1 < 8 → j.1 < 8 → i ≠ j → G.Adj i j)
    (hB : Nat.card (Arcs B) < 56) : ¬ MostEdges B G := by
  intro hm
  let S : Set (Fin N) := {k | k.1 < 8}
  have hS : ∀ i : Fin 8, (⟨i.1, by omega⟩ : Fin N) ∈ S := fun i => i.2
  have htop : (⊤ : SimpleGraph S) ≤ G.induce S := fun x y hxy =>
    hG x.1 y.1 x.2 y.2 fun h => hxy (Subtype.ext h)
  have h := hm S (noCut_top.mono htop)
  let F : Arcs (⊤ : SimpleGraph (Fin 8)) → Arcs (G.induce S) :=
    fun a => ⟨(⟨_, hS a.1.1⟩, ⟨_, hS a.1.2⟩), htop (fun he => a.2 (Fin.ext (by
      simpa using congrArg (fun z : S => z.1.1) he)))⟩
  have hF : Injective F := by
    intro a b hab
    apply Subtype.ext
    have h1 := congrArg (fun z : Arcs (G.induce S) => z.1.1.1.1) hab
    have h2 := congrArg (fun z : Arcs (G.induce S) => z.1.2.1.1) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have := Nat.card_le_card_of_injective F hF
  rw [card_arcs_top8] at this
  omega

/-- **Two sides meeting at a cut vertex.** If every edge of `G` leaving `X` starts at `z`, and
both `X` and the rest together with `z` span at most as many arcs as `B`, then `B` has the most
edges: an induced `NoCut` subgraph with a vertex of `X` other than `z` lies in `X` (else `z` would
cut it), and one with no such vertex lies in the rest together with `z`. -/
theorem mostEdges_of_cut {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I : Type} {B : SimpleGraph I} (X : Finset V) (z : V)
    (hcut : ∀ a b, G.Adj a b → a ∈ X → b ∉ X → a = z)
    (hX : (Finset.univ.filter fun a : V × V => G.Adj a.1 a.2 ∧ a.1 ∈ X ∧ a.2 ∈ X).card
      ≤ Nat.card (Arcs B))
    (hY : (Finset.univ.filter fun a : V × V =>
        G.Adj a.1 a.2 ∧ (a.1 ∉ X ∨ a.1 = z) ∧ (a.2 ∉ X ∨ a.2 = z)).card ≤ Nat.card (Arcs B)) :
    MostEdges B G := by
  intro S hS
  by_cases hin : ∃ k ∈ S, k ∈ X ∧ k ≠ z
  · obtain ⟨k, hkS, hkX, hkz⟩ := hin
    have hSX : ∀ j ∈ S, j ∈ X := fun j hj =>
      hS {p | p.1 ∈ X} {p | p.1 = z} (fun p hp q hq => Subtype.ext (hp.trans hq.symm))
        (fun a b hab ha hb => hcut a.1 b.1 hab ha hb) ⟨k, hkS⟩ hkX hkz ⟨j, hj⟩
    let F : Arcs (G.induce S) → {a : V × V // G.Adj a.1 a.2 ∧ a.1 ∈ X ∧ a.2 ∈ X} :=
      fun a => ⟨(a.1.1.1, a.1.2.1), a.2, hSX _ a.1.1.2, hSX _ a.1.2.2⟩
    have hF : Injective F := by
      intro a b h
      apply Subtype.ext
      have h1 := congrArg (fun w => w.1.1) h
      have h2 := congrArg (fun w => w.1.2) h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    refine (Nat.card_le_card_of_injective F hF).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hX
  · have hSY : ∀ j ∈ S, j ∉ X ∨ j = z := fun j hj => by
      by_contra h
      push Not at h
      exact hin ⟨j, hj, h⟩
    let F : Arcs (G.induce S) →
        {a : V × V // G.Adj a.1 a.2 ∧ (a.1 ∉ X ∨ a.1 = z) ∧ (a.2 ∉ X ∨ a.2 = z)} :=
      fun a => ⟨(a.1.1.1, a.1.2.1), a.2, hSY _ a.1.1.2, hSY _ a.1.2.2⟩
    have hF : Injective F := by
      intro a b h
      apply Subtype.ext
      have h1 := congrArg (fun w => w.1.1) h
      have h2 := congrArg (fun w => w.1.2) h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    refine (Nat.card_le_card_of_injective F hF).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hY

/-! ### `C₆` with a pendant vertex -/

/-- **`C₆` with a pendant vertex**: the cycle `0, 1, …, 5`, and the edge `5–6`. -/
def c6Pendant : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j => (i.1 < 6 ∧ j.1 = (i.1 + 1) % 6) ∨ (i = 5 ∧ j = 6)

instance : DecidableRel c6Pendant.Adj := fun i j => by
  unfold c6Pendant; infer_instance

def c6PendantCopy : C6.Copy c6Pendant :=
  ⟨⟨c6At 7 0 (by norm_num), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

/-- The pattern has fourteen arcs, more than `C₆`; deleting any vertex leaves at most twelve, and
the edges leaving `{5, 6}` start at `5`. -/
theorem mostEdges_c6Pendant : MostEdges C6 c6Pendant :=
  mostEdges_of_pendant (p := 5) (q := 6) (r := 0) (by decide) (by decide) (by decide)
    (by decide) (by rw [card_arcs_C6]; decide)

theorem blockIn_c6Pendant : BlockIn C6 c6Pendant :=
  blockIn_of_mostEdges (by simp) (noCut_cycleGraph 6) ⟨c6PendantCopy⟩ mostEdges_c6Pendant

example : LB c6Pendant ((16 : ℝ) / 15) :=
  c6_any_block_lower c6Pendant blockIn_c6Pendant

/-- The explicit bound without overhead. -/
example {N t : ℕ} (hN : 10 ^ 227 * 7 ≤ N) (ht : Cost c6Pendant N t) :
    ((N / 7 : ℕ) : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t := by
  have h := c6_maximum_block_lower c6Pendant ⟨c6PendantCopy⟩ mostEdges_c6Pendant
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-! ### `C₆` with two isolated vertices -/

/-- **`C₆` with two isolated vertices**: the cycle `0, 1, …, 5`, and `6`, `7`. -/
def c6Iso : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j => i.1 < 6 ∧ j.1 = (i.1 + 1) % 6

instance : DecidableRel c6Iso.Adj := fun i j => by
  unfold c6Iso; infer_instance

def c6IsoCopy : C6.Copy c6Iso :=
  ⟨⟨c6At 8 0 (by norm_num), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

theorem c6Iso_not_connected : ¬ c6Iso.Connected := fun h => by
  obtain ⟨p⟩ := h.preconnected 0 6
  have key : ∀ x y : Fin 8, c6Iso.Adj x y → (x.val < 6 ↔ y.val < 6) := by decide
  have : ∀ {u v : Fin 8} (_ : c6Iso.Walk u v), (u.val < 6 ↔ v.val < 6) := by
    intro u v q
    induction q with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (key _ _ hadj).trans ih
  exact absurd ((this p).1 (by decide)) (by decide)

theorem card_arcs_c6Iso : Nat.card (Arcs c6Iso) = 12 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem mostEdges_c6Iso : MostEdges C6 c6Iso :=
  mostEdges_of_card_arcs_le (by rw [card_arcs_c6Iso, card_arcs_C6])

theorem blockIn_c6Iso : BlockIn C6 c6Iso :=
  blockIn_of_mostEdges (by simp) (noCut_cycleGraph 6) ⟨c6IsoCopy⟩ mostEdges_c6Iso

example : LB c6Iso ((16 : ℝ) / 15) :=
  c6_any_block_lower c6Iso blockIn_c6Iso

example {N t : ℕ} (hN : 10 ^ 227 * 8 ≤ N) (ht : Cost c6Iso N t) :
    ((N / 8 : ℕ) : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ overhead 6 * t := by
  have h := c6_any_block_lower_cost c6Iso blockIn_c6Iso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

example {N t : ℕ} (hN : 10 ^ 227 * 8 ≤ N) (ht : Cost c6Iso N t) :
    ((N / 8 : ℕ) : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t := by
  have h := c6_maximum_block_lower c6Iso ⟨c6IsoCopy⟩ mostEdges_c6Iso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-! ### `C₆` and `K₅` meeting at one vertex -/

/-- **`C₆` and `K₅` meeting at one vertex**: the complete graph on `0, …, 4`, and the cycle
`4, 5, …, 9`. -/
def c6K5 : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun i j => (i.1 < 5 ∧ j.1 < 5) ∨ (4 ≤ i.1 ∧ j.1 = 4 + (i.1 - 4 + 1) % 6)

instance : DecidableRel c6K5.Adj := fun i j => by
  unfold c6K5; infer_instance

def c6K5Copy : C6.Copy c6K5 :=
  ⟨⟨c6At 10 4 (by norm_num), fun {p q} h => by revert p q; decide⟩,
    fun p q h => by revert p q; decide⟩

/-- **The `C₆` is a block** of `c6K5`: it lies on `{4, …, 9}`, which is cut off at `4` and spans
its twelve arcs (no chord). -/
theorem isBlock_c6K5Copy : IsBlock c6K5Copy :=
  isBlock_of_side c6K5Copy (m := 4) (i₀ := 0) (i₁ := 1) (by decide) (by decide)
    (by decide) (by rw [card_arcs_C6]; decide)

theorem blockIn_c6K5 : BlockIn C6 c6K5 :=
  ⟨by simp, noCut_cycleGraph 6, c6K5Copy, isBlock_c6K5Copy⟩

/-- `C₆` is not of maximum edge count in `c6K5`: the `K₅` has twenty arcs. -/
theorem not_mostEdges_c6K5 : ¬ MostEdges C6 c6K5 :=
  not_mostEdges_of_top5 (by norm_num) (by decide) (by rw [card_arcs_C6]; norm_num)

/-- **The `16/15` exponent through a `C₆` block that is not of maximum edge count.** -/
example : LB c6K5 ((16 : ℝ) / 15) :=
  c6_any_block_lower c6K5 blockIn_c6K5

/-- **The explicit bound**, expanded to one algorithm: for `N ≥ 10 · 10²²⁷`, every `t`-query XOR
algorithm deciding whether `c6K5` is contained in a graph on `Fin N`, with error at most `1/3`,
has `⌊N/10⌋^{16/15}/10⁵⁴ ≤ 2696343552 t`. -/
example {N : ℕ} (hN : 10 ^ 227 * 10 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer c6K5 G) (1 / 3)) :
    ((N / 10 : ℕ) : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ 2696343552 * t := by
  have h := c6_any_block_lower_cost c6K5 blockIn_c6K5
    (by simpa only [Fintype.card_fin] using hN) (mem_xorQueryCounts hA)
  rw [show overhead 6 = 2696343552 by decide] at h
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

/-- The general row at `d = 4` and the girth form at `g(C₆) = 6`, at the same pattern. -/
example : LB c6K5 (expo C6 4) :=
  interpolation_of_block blockIn_c6K5 interpHyp_C6

example : LB c6K5 ((16 : ℝ) / 15) := by
  have h := girth_block_lower blockIn_c6K5 interpHyp_C6.strict2bal
  rw [girth_C6, card_edgeFinset_C6] at h
  convert h using 2
  norm_num

/-! ### The Heawood graph with a pendant vertex -/

/-- **The Heawood graph with a pendant vertex**: the Heawood graph on `0, …, 13` (in the numbering
of its Hamiltonian cycle), and the edge `13–14`. -/
def heawoodPendant : SimpleGraph (Fin 15) :=
  SimpleGraph.fromRel fun i j => lcfRel i.1 j.1 = true ∨ (i = 13 ∧ j = 14)

instance : DecidableRel heawoodPendant.Adj := fun i j => by
  unfold heawoodPendant; infer_instance

def heawoodPendantCopy : heawood.Copy heawoodPendant :=
  ⟨⟨heawoodAt 15 0 (by norm_num), fun {p q} h => by revert p q; decide +kernel⟩,
    fun p q h => by revert p q; decide +kernel⟩

/-- The pattern has forty-four arcs, more than the Heawood graph; deleting any vertex leaves at
most forty-two, and the edges leaving `{13, 14}` start at `13`. -/
theorem mostEdges_heawoodPendant : MostEdges heawood heawoodPendant :=
  mostEdges_of_pendant (p := 13) (q := 14) (r := 0) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rw [card_arcs_heawood]; decide +kernel)

theorem blockIn_heawoodPendant : BlockIn heawood heawoodPendant :=
  blockIn_of_mostEdges (by simp) noCut_heawood ⟨heawoodPendantCopy⟩ mostEdges_heawoodPendant

example : LB heawoodPendant ((17 : ℝ) / 15) :=
  heawood_any_block_lower heawoodPendant blockIn_heawoodPendant

/-- The explicit bound without overhead. -/
example {N t : ℕ} (hN : 10 ^ 209 * 15 ≤ N) (ht : Cost heawoodPendant N t) :
    ((N / 15 : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t := by
  have h := heawood_maximum_block_lower heawoodPendant ⟨heawoodPendantCopy⟩
    mostEdges_heawoodPendant (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-! ### The Heawood graph with two isolated vertices -/

/-- **The Heawood graph with two isolated vertices**: the Heawood graph on `0, …, 13`, and `14`,
`15`. -/
def heawoodIso : SimpleGraph (Fin 16) :=
  SimpleGraph.fromRel fun i j => lcfRel i.1 j.1 = true

instance : DecidableRel heawoodIso.Adj := fun i j => by
  unfold heawoodIso; infer_instance

def heawoodIsoCopy : heawood.Copy heawoodIso :=
  ⟨⟨heawoodAt 16 0 (by norm_num), fun {p q} h => by revert p q; decide +kernel⟩,
    fun p q h => by revert p q; decide +kernel⟩

theorem heawoodIso_not_connected : ¬ heawoodIso.Connected := fun h => by
  obtain ⟨p⟩ := h.preconnected 0 14
  have key : ∀ x y : Fin 16, heawoodIso.Adj x y → (x.val < 14 ↔ y.val < 14) := by
    decide +kernel
  have : ∀ {u v : Fin 16} (_ : heawoodIso.Walk u v), (u.val < 14 ↔ v.val < 14) := by
    intro u v q
    induction q with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (key _ _ hadj).trans ih
  exact absurd ((this p).1 (by decide)) (by decide)

theorem card_arcs_heawoodIso : Nat.card (Arcs heawoodIso) = 42 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

theorem mostEdges_heawoodIso : MostEdges heawood heawoodIso :=
  mostEdges_of_card_arcs_le (by rw [card_arcs_heawoodIso, card_arcs_heawood])

theorem blockIn_heawoodIso : BlockIn heawood heawoodIso :=
  blockIn_of_mostEdges (by simp) noCut_heawood ⟨heawoodIsoCopy⟩ mostEdges_heawoodIso

example : LB heawoodIso ((17 : ℝ) / 15) :=
  heawood_any_block_lower heawoodIso blockIn_heawoodIso

example {N t : ℕ} (hN : 10 ^ 209 * 16 ≤ N) (ht : Cost heawoodIso N t) :
    ((N / 16 : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ overhead 14 * t := by
  have h := heawood_any_block_lower_cost heawoodIso blockIn_heawoodIso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

example {N t : ℕ} (hN : 10 ^ 209 * 16 ≤ N) (ht : Cost heawoodIso N t) :
    ((N / 16 : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t := by
  have h := heawood_maximum_block_lower heawoodIso ⟨heawoodIsoCopy⟩ mostEdges_heawoodIso
    (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-! ### The Heawood graph and `K₈` meeting at one vertex -/

/-- **The Heawood graph and `K₈` meeting at one vertex**: the complete graph on `0, …, 7`, and the
Heawood graph on `7, …, 20`. -/
def heawoodK8 : SimpleGraph (Fin 21) :=
  SimpleGraph.fromRel fun i j =>
    (i.1 < 8 ∧ j.1 < 8) ∨ (7 ≤ i.1 ∧ 7 ≤ j.1 ∧ lcfRel (i.1 - 7) (j.1 - 7) = true)

instance : DecidableRel heawoodK8.Adj := fun i j => by
  unfold heawoodK8; infer_instance

def heawoodK8Copy : heawood.Copy heawoodK8 :=
  ⟨⟨heawoodAt 21 7 (by norm_num), fun {p q} h => by revert p q; decide +kernel⟩,
    fun p q h => by revert p q; decide +kernel⟩

/-- **The Heawood graph is a block** of `heawoodK8`: it lies on `{7, …, 20}`, which is cut off at
`7` and spans its forty-two arcs. -/
theorem isBlock_heawoodK8Copy : IsBlock heawoodK8Copy :=
  isBlock_of_side heawoodK8Copy (m := 7) (i₀ := .inl 0) (i₁ := .inr 0) (by decide) (by decide)
    (by decide +kernel) (by rw [card_arcs_heawood]; decide +kernel)

theorem blockIn_heawoodK8 : BlockIn heawood heawoodK8 :=
  ⟨by simp, noCut_heawood, heawoodK8Copy, isBlock_heawoodK8Copy⟩

/-- The Heawood graph is not of maximum edge count in `heawoodK8`: the `K₈` has fifty-six arcs. -/
theorem not_mostEdges_heawoodK8 : ¬ MostEdges heawood heawoodK8 :=
  not_mostEdges_of_top8 (by norm_num) (by decide +kernel) (by rw [card_arcs_heawood]; norm_num)

/-- **The `17/15` exponent through a Heawood block that is not of maximum edge count.** -/
example : LB heawoodK8 ((17 : ℝ) / 15) :=
  heawood_any_block_lower heawoodK8 blockIn_heawoodK8

/-- **The explicit bound**, expanded to one algorithm: for `N ≥ 21 · 10²⁰⁹`, every `t`-query XOR
algorithm deciding whether `heawoodK8` is contained in a graph on `Fin N`, with error at most
`1/3`, has `⌊N/21⌋^{17/15}/10⁷⁴ ≤ 1773654081468268281856 t`. -/
example {N : ℕ} (hN : 10 ^ 209 * 21 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer heawoodK8 G) (1 / 3)) :
    ((N / 21 : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ 1773654081468268281856 * t := by
  have h := heawood_any_block_lower_cost heawoodK8 blockIn_heawoodK8
    (by simpa only [Fintype.card_fin] using hN) (mem_xorQueryCounts hA)
  rw [show overhead 14 = 1773654081468268281856 by decide] at h
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

/-- The general row at `d = 4` and the girth form at `g(Heawood) = 6`, at the same pattern. -/
example : LB heawoodK8 (expo heawood 4) :=
  interpolation_of_block blockIn_heawoodK8 interpHyp_heawood

example : LB heawoodK8 ((17 : ℝ) / 15) := by
  have h := girth_block_lower blockIn_heawoodK8 interpHyp_heawood.strict2bal
  rw [girth_heawood, card_edgeFinset_heawood] at h
  convert h using 2
  norm_num [ZMod.card]

/-! ### Section 6: the Heawood graph and a square meeting at one vertex -/

/-- The Heawood graph on `0, …, 13` of `heawoodSquare`. -/
def heawoodSquareHeawood : heawood.Copy heawoodSquare :=
  ⟨⟨heawoodAt 17 0 (by norm_num), fun {p q} h => by revert p q; decide +kernel⟩,
    fun p q h => by revert p q; decide +kernel⟩

/-- **The Heawood graph is a block** of `heawoodSquare`: every edge leaving `{0, …, 13}` starts at
`0`, and `{0, …, 13}` spans forty-two arcs. -/
theorem isBlock_heawoodSquareHeawood : IsBlock heawoodSquareHeawood :=
  isBlock_of_cut heawoodSquareHeawood (Finset.univ.filter fun i : Fin 17 => i.1 < 14) 0
    (by decide +kernel) (by decide +kernel) (.inr 0) (by decide)
    (by rw [card_arcs_heawood]; decide +kernel)

theorem blockIn_heawoodSquare : BlockIn heawood heawoodSquare :=
  ⟨by simp, noCut_heawood, heawoodSquareHeawood, isBlock_heawoodSquareHeawood⟩

/-- **And of maximum edge count**: an induced `NoCut` subgraph lies in `{0, …, 13}` (forty-two
arcs) or in the square `{0, 14, 15, 16}` (eight arcs), as `0` cuts the pattern. -/
theorem mostEdges_heawoodSquare : MostEdges heawood heawoodSquare :=
  mostEdges_of_cut (Finset.univ.filter fun i : Fin 17 => i.1 < 14) 0 (by decide +kernel)
    (by rw [card_arcs_heawood]; decide +kernel) (by rw [card_arcs_heawood]; decide +kernel)

/-- The square `0, 14, 15, 16` of `heawoodSquare`, as a four-cycle. -/
def c4HeawoodSquare : (cycleGraph 4).Copy heawoodSquare :=
  ⟨⟨![0, 14, 15, 16], fun {p q} h => by revert p q; decide⟩, fun p q h => by revert p q; decide⟩

/-- **Global girth four**: the pattern contains the square and has no triangle. -/
theorem girth_heawoodSquare : heawoodSquare.girth = 4 := by
  have hc : ¬ heawoodSquare.IsAcyclic := blockIn_heawoodSquare.not_isAcyclic
  have h4 := four_le_girth hc heawoodSquare_triangle_free
  have := (IsContained.girth_le ⟨c4HeawoodSquare⟩ not_isAcyclic_C4).trans girth_C4.le
  omega

/-- **So the girth form does not apply to the pattern itself** at the Heawood degree: no
`InterpHyp heawoodSquare d` for `d ≥ 3`. -/
example {d : ℕ} (hd : 3 ≤ d) : ¬ InterpHyp heawoodSquare d := fun h => by
  have := (interpHyp_iff_girth.1 h).2.2.2.2
  rw [girth_heawoodSquare] at this
  omega

/-- **`17/15` transfers from the Heawood block**: by the Heawood row, by the maximum-edge route,
by the general row at `d = 4`, and by the girth form at `g(Heawood) = 6`. -/
example : LB heawoodSquare ((17 : ℝ) / 15) :=
  heawood_any_block_lower heawoodSquare blockIn_heawoodSquare

example : LB heawoodSquare ((17 : ℝ) / 15) :=
  lower_of_maximum_block blockIn_heawoodSquare mostEdges_heawoodSquare (by norm_num) heawood_lower

example : LB heawoodSquare ((17 : ℝ) / 15) := by
  have h := interpolation_of_block blockIn_heawoodSquare interpHyp_heawood
  rwa [expo_heawood] at h

example : LB heawoodSquare ((17 : ℝ) / 15) := by
  have h := girth_block_lower blockIn_heawoodSquare interpHyp_heawood.strict2bal
  rw [girth_heawood, card_edgeFinset_heawood] at h
  convert h using 2
  norm_num [ZMod.card]

/-- The explicit bounds, with overhead (expanded to one algorithm) and without. -/
example {N : ℕ} (hN : 10 ^ 209 * 17 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer heawoodSquare G) (1 / 3)) :
    ((N / 17 : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ 1773654081468268281856 * t := by
  have h := heawood_any_block_lower_cost heawoodSquare blockIn_heawoodSquare
    (by simpa only [Fintype.card_fin] using hN) (mem_xorQueryCounts hA)
  rw [show overhead 14 = 1773654081468268281856 by decide] at h
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

example {N t : ℕ} (hN : 10 ^ 209 * 17 ≤ N) (ht : Cost heawoodSquare N t) :
    ((N / 17 : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t := by
  have h := heawood_maximum_block_lower heawoodSquare ⟨heawoodSquareHeawood⟩
    mostEdges_heawoodSquare (by simpa only [Fintype.card_fin] using hN) ht
  simpa only [Fintype.card_fin] using h

/-- **The minimum-order witness, separately**: the least block order is `b = 4`, at the square,
while the Heawood block has order fourteen; `cyclic_lower`'s exponent `uniformExp 4 = 19/18` is
less than the `17/15` of the Heawood block. -/
example {b : ℕ} (hb : HasSize heawoodSquare b) (hmin : ∀ a, HasSize heawoodSquare a → b ≤ a) :
    b = 4 :=
  min_order_eq hasSize_four_heawoodSquare
    (lt_four_not_hasSize (not_hasSize_three heawoodSquare_triangle_free)) hb hmin

example : HasSize heawoodSquare 14 := by
  have h := hasSize_of_blockIn blockIn_heawoodSquare
  rwa [Nat.card_eq_fintype_card, card_heawood_verts] at h

example : uniformExp 4 = (19 : ℝ) / 18 ∧ (19 : ℝ) / 18 < 17 / 15 := by
  norm_num [uniformExp]

end BlockGirthTest
