import QuantumQueryProblems.FourCycle
import QuantumQueryProblems.FourCycle.Test.BlockExistence

/-!
# Statement checks: critical sets and the planting parameter (milestone E0)

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointCritical.lean

The driver of milestone E0 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (`Subgraph.Critical`).
It imports `Test/BlockExistence.lean` only to compare the two squares sharing an edge with the
fixture `twoSquares` there. Each `example` restates a statement in full and proves it by the
library theorem, so that a change of statement fails this file:

* the definitions, pinned by `rfl`: the nonempty proper edge sets, the overlap ratio, `θ_P`, the
  weight, `Critical`, the cap `L_* = 2^m`, the critical gap and the structure `EndpointHyp` of
  section 1 of the plan;
* the first row of section 1: `thetaP_pos`, `thetaP_lt_one`, `weakOverlap_thetaP` (with the weak
  half of `OverlapHyp` written out, and as the first conjunct of `OverlapHyp` at `θ_P`),
  `thetaP_le_of_overlapHyp` and `thetaP_eq_of_balanced`, with `thetaP_le_iff`,
  `thetaP_le_uniformTheta`, `thetaS_le_thetaP`, `thetaP_eq_thetaS_iff` and `InterpHyp.thetaP_eq`;
* critical sets and the gap: `weight_edgeFinset_le`, `weight_edgeFinset_eq`,
  `critical_iff_of_ssubset`, `overlapHyp_thetaP_iff`, `exists_critical_ssubset`,
  `criticalGap_pos`, `weight_add_criticalGap_le`, `add_criticalGap_le`, `card_critical_le`;
* `EndpointHyp`: the bridges to `InterpHypTheta` in both directions, the shape facts, the girth
  form `endpointHyp_iff_girth`, `EndpointHyp B (g(B) − 2)` for every `NoCut` graph on at least
  three vertices and for every block, such a block for every finite pattern that is not a forest,
  `d = g − 2` as the best degree, and the exponent there;
* the two squares sharing an edge: the same graph as `BlockExistenceTest.twoSquares`, `θ_P = 2/3`
  (also `= thetaS`, as the pattern is 2-balanced with ties), exactly the two squares and the whole
  pattern critical among the edge sets with at least two edges, every edge critical, `OverlapHyp`
  false at `θ_P` although it holds at the uniform density `4/5`, girth four, a block of itself with
  `EndpointHyp` at `d = g − 2 = 2`, and the exponent `13/12`.
-/

open SimpleGraph Function
open scoped SimpleGraph
open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle.Subgraph.Blocks

namespace EndpointCriticalTest

open Finset

section Defs

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-! ## The definitions -/

example : properEdgeSets H = H.edgeFinset.ssubsets.filter Finset.Nonempty := rfl

example (J : Finset (Sym2 V)) : overlapRatio H J
    = ((Fintype.card V : ℝ) - (support J).card) / ((H.edgeFinset.card : ℝ) - J.card) := rfl

example : thetaP H =
    if h : (properEdgeSets H).Nonempty then (properEdgeSets H).sup' h (overlapRatio H) else 0 :=
  rfl

example (θ : ℝ) (J : Finset (Sym2 V)) : weight θ J = ((support J).card : ℝ) - θ * J.card := rfl

example (P : Finset (Sym2 V)) : Critical H P ↔
    P ⊆ H.edgeFinset ∧ P.Nonempty ∧ weight (thetaP H) P = weight (thetaP H) H.edgeFinset :=
  Iff.rfl

example : Lstar H = 2 ^ H.edgeFinset.card := rfl

example : criticalGap H =
    if h : ((properEdgeSets H).filter fun J => ¬ Critical H J).Nonempty then
      ((properEdgeSets H).filter fun J => ¬ Critical H J).inf' h
        fun J => weight (thetaP H) J - weight (thetaP H) H.edgeFinset
    else 1 :=
  rfl

example (d : ℕ) : EndpointHyp H d ↔
    H.Connected ∧ (∀ u, 2 ≤ H.degree u) ∧ 1 ≤ d ∧
      ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
        (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic :=
  ⟨fun h => ⟨h.connected, h.two_le_degree, h.one_le, h.acyclic⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-! ## The planting parameter (first row of section 1) -/

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) : 0 < thetaP H :=
  thetaP_pos hc hd

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) : thetaP H < 1 :=
  thetaP_lt_one hc hd

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    thetaP H ≤ ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) :=
  thetaP_le_uniformTheta hc hd

example : ∀ J ⊂ H.edgeFinset, J.Nonempty →
    (Fintype.card V : ℝ) - (support J).card ≤ thetaP H * ((H.edgeFinset.card : ℝ) - J.card) :=
  weakOverlap_thetaP H

/-- The weak overlap condition is the first conjunct of `OverlapHyp` at `θ_P`. -/
example (h : ∀ J ⊂ H.edgeFinset, J.Nonempty → 2 ≤ J.card →
      (Fintype.card V : ℝ) - (support J).card
        < thetaP H * ((H.edgeFinset.card : ℝ) - J.card)) :
    OverlapHyp H (thetaP H) :=
  fun J hJ hne => ⟨weakOverlap_thetaP H J hJ hne, h J hJ hne⟩

example (hm : 2 ≤ H.edgeFinset.card) {θ : ℝ} (hθ : OverlapHyp H θ) : thetaP H ≤ θ :=
  thetaP_le_of_overlapHyp hm hθ

example (hm : 2 ≤ H.edgeFinset.card) {θ : ℝ} :
    thetaP H ≤ θ ↔ ∀ J ⊂ H.edgeFinset, J.Nonempty →
      (Fintype.card V : ℝ) - (support J).card ≤ θ * ((H.edgeFinset.card : ℝ) - J.card) :=
  thetaP_le_iff hm

example (hm : 2 ≤ H.edgeFinset.card)
    (hb : ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        ≤ ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    thetaP H = ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1) :=
  thetaP_eq_of_balanced hm hb

example (hm : 2 ≤ H.edgeFinset.card) :
    ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1) ≤ thetaP H :=
  thetaS_le_thetaP hm

example (hm : 2 ≤ H.edgeFinset.card) :
    thetaP H = ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1) ↔
      ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
        ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
          ≤ ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) :=
  thetaP_eq_thetaS_iff hm

example {d : ℕ} (hH : InterpHyp H d) :
    thetaP H = ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1) :=
  hH.thetaP_eq

/-! ## Critical sets and the gap -/

example {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (hne : J.Nonempty) :
    weight (thetaP H) H.edgeFinset ≤ weight (thetaP H) J :=
  weight_edgeFinset_le hJ hne

example (h : ∀ u, ∃ w, H.Adj u w) (θ : ℝ) :
    weight θ H.edgeFinset = Fintype.card V - θ * H.edgeFinset.card :=
  weight_edgeFinset_eq h θ

example (hne : H.edgeFinset.Nonempty) : Critical H H.edgeFinset :=
  critical_edgeFinset hne

example (h : ∀ u, ∃ w, H.Adj u w) {J : Finset (Sym2 V)} (hJ : J ⊂ H.edgeFinset)
    (hne : J.Nonempty) :
    Critical H J ↔
      (Fintype.card V : ℝ) - (support J).card = thetaP H * ((H.edgeFinset.card : ℝ) - J.card) :=
  critical_iff_of_ssubset h hJ hne

example (h : ∀ u, ∃ w, H.Adj u w) :
    OverlapHyp H (thetaP H) ↔ ∀ P, Critical H P → 2 ≤ P.card → P = H.edgeFinset :=
  overlapHyp_thetaP_iff h

example (hm : 2 ≤ H.edgeFinset.card) (h : ∀ u, ∃ w, H.Adj u w) :
    ∃ J ⊂ H.edgeFinset, Critical H J :=
  exists_critical_ssubset hm h

example : 0 < criticalGap H :=
  criticalGap_pos

example {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (hne : J.Nonempty)
    (hnc : ¬ Critical H J) :
    weight (thetaP H) H.edgeFinset + criticalGap H ≤ weight (thetaP H) J :=
  weight_add_criticalGap_le hJ hne hnc

example (h : ∀ u, ∃ w, H.Adj u w) {J : Finset (Sym2 V)} (hJ : J ⊂ H.edgeFinset)
    (hne : J.Nonempty) (hnc : ¬ Critical H J) :
    (Fintype.card V : ℝ) - (support J).card + criticalGap H
      ≤ thetaP H * ((H.edgeFinset.card : ℝ) - J.card) :=
  add_criticalGap_le h hJ hne hnc

example : (H.edgeFinset.powerset.filter (Critical H)).card ≤ 2 ^ H.edgeFinset.card :=
  card_critical_le

/-! ## `EndpointHyp` -/

example {d : ℕ} {θ : ℝ} (hH : InterpHypTheta H d θ) : EndpointHyp H d :=
  hH.toEndpointHyp

example {d : ℕ} (hH : EndpointHyp H d) {θ : ℝ} (hθ : OverlapHyp H θ) (h0 : 0 < θ)
    (h1 : θ < 1) : InterpHypTheta H d θ :=
  hH.toInterpHypTheta hθ h0 h1

example {d : ℕ} (hH : EndpointHyp H d) :
    InterpHypTheta H d (((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1)) :=
  hH.interpHypTheta_uniform

example {d : ℕ} (hH : EndpointHyp H d) (hθ : OverlapHyp H (thetaP H)) :
    InterpHypTheta H d (thetaP H) :=
  hH.interpHypTheta_thetaP hθ

example {d : ℕ} (hH : EndpointHyp H d) :
    d + 2 ≤ Fintype.card V ∧ Fintype.card V ≤ H.edgeFinset.card ∧ (∀ u, ∃ w, H.Adj u w) ∧
      ¬ H.IsAcyclic :=
  ⟨hH.add_two_le_card, hH.card_le_card_edgeFinset, hH.noIsolated, hH.not_isAcyclic⟩

example {d : ℕ} (hH : EndpointHyp H d) :
    0 < thetaP H ∧ thetaP H < 1 ∧ 1 ≤ expoTheta (thetaP H) d :=
  ⟨hH.thetaP_pos, hH.thetaP_lt_one, hH.one_le_expoTheta⟩

example {d : ℕ} {θ : ℝ} (hH : InterpHypTheta H d θ) :
    thetaP H ≤ θ ∧ expoTheta θ d ≤ expoTheta (thetaP H) d :=
  ⟨hH.thetaP_le, hH.expoTheta_le_thetaP⟩

end Defs

section Girth

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I] [DecidableEq I]
  [DecidableRel B.Adj]

example {d : ℕ} :
    EndpointHyp B d ↔ B.Connected ∧ (∀ u, 2 ≤ B.degree u) ∧ 1 ≤ d ∧ d + 2 ≤ B.girth :=
  endpointHyp_iff_girth

example (hb : NoCut B) (h3 : 3 ≤ Fintype.card I) : EndpointHyp B (B.girth - 2) :=
  hb.endpointHyp_girth h3

/-- **Every block `B` of a pattern satisfies `EndpointHyp B (g(B) − 2)`.** -/
example (hB : BlockIn B H) : EndpointHyp B (B.girth - 2) :=
  hB.endpointHyp

/-- Every finite pattern that is not a forest has a block on `Fin b` with `EndpointHyp` at
`d = g − 2`. -/
example [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B H ∧
      ∀ [DecidableRel B.Adj], EndpointHyp B (B.girth - 2) :=
  exists_blockIn_endpointHyp h

example {d : ℕ} (hH : EndpointHyp B d) {θ : ℝ} (hθ : θ ≤ 1) :
    expoTheta θ d ≤ expoTheta θ (B.girth - 2) :=
  hH.expoTheta_le_girth hθ

example (hB : ¬ B.IsAcyclic) (θ : ℝ) :
    expoTheta θ (B.girth - 2) = 1 + (1 - θ) * ((B.girth : ℝ) - 2) / (2 * B.girth) :=
  expoTheta_girth_sub_two hB θ

/-- At a block, the exponent `r(θ_P(B), g(B) − 2)` is section 1's
`1 + (1 − θ_P(B))(g(B) − 2)/(2g(B))`, and at least `1`. -/
example (hB : BlockIn B H) :
    expoTheta (thetaP B) (B.girth - 2)
      = 1 + (1 - thetaP B) * ((B.girth : ℝ) - 2) / (2 * B.girth) ∧
    1 ≤ expoTheta (thetaP B) (B.girth - 2) :=
  ⟨expoTheta_girth_sub_two hB.endpointHyp.not_isAcyclic _, hB.endpointHyp.one_le_expoTheta⟩

end Girth

/-! ## Two squares sharing an edge -/

/-- The same graph as the fixture of the B2 driver. -/
example : squaresSharingEdge = BlockExistenceTest.twoSquares := rfl

example : squaresSharingEdge.edgeFinset.card = 7 := card_edgeFinset_squaresSharingEdge

example : squareA = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} ∧
    squareB = {s(0, 1), s(1, 4), s(4, 5), s(5, 0)} :=
  ⟨rfl, rfl⟩

/-- **`θ_P = 2/3`.** -/
example : thetaP squaresSharingEdge = 2 / 3 := thetaP_squaresSharingEdge

/-- The two squares are 2-balanced with ties, so `θ_P = (v − 2)/(m − 1) = 4/6`. -/
example : thetaP squaresSharingEdge
    = ((Fintype.card (Fin 6) : ℝ) - 2) / ((squaresSharingEdge.edgeFinset.card : ℝ) - 1) := by
  rw [thetaP_squaresSharingEdge, card_edgeFinset_squaresSharingEdge, Fintype.card_fin]
  norm_num

/-- **Among edge sets with at least two edges, exactly the two squares and the whole pattern are
critical.** -/
example {P : Finset (Sym2 (Fin 6))} (h2 : 2 ≤ P.card) :
    Critical squaresSharingEdge P ↔
      P = squareA ∨ P = squareB ∨ P = squaresSharingEdge.edgeFinset :=
  critical_squaresSharingEdge_iff h2

example : Critical squaresSharingEdge squareA ∧ Critical squaresSharingEdge squareB ∧
    Critical squaresSharingEdge squaresSharingEdge.edgeFinset :=
  ⟨(critical_squaresSharingEdge_iff (by decide)).2 (Or.inl rfl),
    (critical_squaresSharingEdge_iff (by decide)).2 (Or.inr (Or.inl rfl)),
    (critical_squaresSharingEdge_iff (by rw [card_edgeFinset_squaresSharingEdge]; omega)).2
      (Or.inr (Or.inr rfl))⟩

/-- A path of two edges is not critical. -/
example : ¬ Critical squaresSharingEdge {s(0, 1), s(1, 2)} := fun h => by
  rcases (critical_squaresSharingEdge_iff (by decide)).1 h with h | h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · have := congrArg card h
    rw [card_edgeFinset_squaresSharingEdge] at this
    exact absurd this (by decide)

example {e : Sym2 (Fin 6)} (he : e ∈ squaresSharingEdge.edgeFinset) :
    Critical squaresSharingEdge {e} :=
  critical_singleton_squaresSharingEdge he

/-- **`OverlapHyp` fails at `θ_P`**, although it holds at the uniform density `4/5`. -/
example : ¬ OverlapHyp squaresSharingEdge (thetaP squaresSharingEdge) ∧
    OverlapHyp squaresSharingEdge (4 / 5) :=
  ⟨not_overlapHyp_thetaP_squaresSharingEdge, BlockExistenceTest.twoSquares_uniform.1⟩

example : squaresSharingEdge.girth = 4 := girth_squaresSharingEdge

example : EndpointHyp squaresSharingEdge 2 := endpointHyp_squaresSharingEdge

example : BlockIn squaresSharingEdge squaresSharingEdge ∧ NoCut squaresSharingEdge :=
  ⟨blockIn_squaresSharingEdge, noCut_squaresSharingEdge⟩

/-- Through `BlockIn.endpointHyp`, the block gives `EndpointHyp` at `d = g − 2 = 2`. -/
example : EndpointHyp squaresSharingEdge 2 := by
  have h := blockIn_squaresSharingEdge.endpointHyp
  rwa [girth_squaresSharingEdge] at h

/-- **The exponent `13/12`** at the critical density and `d = g − 2`. -/
example : expoTheta (thetaP squaresSharingEdge) (squaresSharingEdge.girth - 2) = 13 / 12 :=
  expoTheta_thetaP_squaresSharingEdge

example : expoTheta (2 / 3) 2 = 13 / 12 := by norm_num [expoTheta]

end EndpointCriticalTest
