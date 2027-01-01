import QuantumQueryProblems.FourCycle

/-!
# Statement checks: sub-milestone E6d of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/Endpoint.lean

Sub-milestone E6d of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (modules `Subgraph.Endpoint` and
`Subgraph.Blocks.Endpoint`) proves the six statements of section 1 of the plan marked E6: the
interpolation theorem at the critical planting density `θ_P` (the working notes
`cyclic-patterns.tex`: the laws of the page "At the critical planting density", bookmarked
`critical`, and the exponent (7) of the next page, `powers`, at `θ = θ_P`) and its block rows.
This file checks, with
every statement written out in full:

* **the hypotheses and the exponent**: `EndpointHyp H d` field by field (connected, minimum degree
  two, `1 ≤ d`, every set of at most `d + 1` edges acyclic; nothing about `θ`), `thetaP` as the
  maximum of the overlap ratios, and `expoTheta θ d = 1 + (1 − θ) d/(2(d + 2))`;
* **the six statements** (`interpolation_lower_endpoint`, `interpolation_detection_lower_endpoint`,
  `interpolation_bipartite_lower_endpoint`, `Blocks.endpoint_block_lower`,
  `Blocks.balanced_block_lower`, `Blocks.two_squares_lower`), the three bounds at the parameters
  they are proved from (`deg_contract_endpoint`, `promised_bound_endpoint`,
  `promised_square_bound_endpoint`) and the additions (`Blocks.endpointHyp_lower`,
  `Blocks.endpoint_of_block`, `Blocks.two_squares_any_block_lower`);
* **the relation to the theorem at `θ`**: the statements at `θ_P` have the form of those of
  `Subgraph.GeneralTheta` with `EndpointHyp H d` for `InterpHypTheta H d θ` and `θ_P` for `θ`
  (both written here as one template in the hypothesis and the exponent), and imply them for every
  admissible `θ`; the block row at `θ_P` has an exponent at least that of the uniform row, and
  gives the conclusion of `girth_block_lower_uniform` (by `LB.mono`);
  `balanced_block_lower` gives the conclusion of `girth_block_lower` under its strict hypothesis;
* **what the proofs use**: the closing step and parameters at `θ_P` (E6b, E6c), not those at `θ`;
  and, walking from the six statements through every declaration of the two packages whose
  statement reaches no count hypothesis (`InteractionBound`, `Extra.StarHyp`, `Extra.ForestHyp`),
  no declaration used reaches one; with the interaction indicator counted too, exactly the two
  proofs E6b's driver names read it, of statements that do not mention it;
* **two squares sharing an edge** (`θ_P = 2/3`, `d = g − 2 = 2`): the theorem at `θ_P` in numbers
  (exponent `13/12`), which no admissible `θ` of `GeneralTheta` reaches (every one has exponent
  below `13/12`; the uniform density gives `21/20`); the pattern is 2-balanced with ties but not
  strictly, so `balanced_block_lower` applies to it and `girth_block_lower` does not;
* **axioms**: the six statements and the three bounds use only `propext`, `Classical.choice`,
  `Quot.sound`.
-/

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density bipGraph)
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open scoped Matrix

namespace EndpointTest

/-! ## The hypotheses and the exponent -/

section Hyp

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **`EndpointHyp H d`, field by field**: nothing about a planting exponent. -/
example (d : ℕ) :
    EndpointHyp H d ↔
      H.Connected
      ∧ (∀ u, 2 ≤ H.degree u)
      ∧ 1 ≤ d
      ∧ ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
          (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic :=
  ⟨fun h => ⟨h.connected, h.two_le_degree, h.one_le, h.acyclic⟩,
    fun ⟨a, b, c, e⟩ => ⟨a, b, c, e⟩⟩

/-- **`θ_P`**: the maximum of `(v − v(J))/(m − |J|)` over the nonempty proper edge sets `J`. -/
example : thetaP H = if h : (properEdgeSets H).Nonempty then (properEdgeSets H).sup' h
    (fun J => ((Fintype.card V : ℝ) - (support J).card) / ((H.edgeFinset.card : ℝ) - J.card))
    else 0 := rfl

example : properEdgeSets H = H.edgeFinset.ssubsets.filter Finset.Nonempty := rfl

/-- **The exponent** `r(θ, d) = 1 + (1 − θ) d/(2(d + 2))`. -/
example (θ : ℝ) (d : ℕ) : expoTheta θ d = 1 + (1 - θ) * d / (2 * (d + 2)) := rfl

/-- The hypotheses at `θ_P` are those at `θ` without the overlap condition and the bounds on
`θ`. -/
example {d : ℕ} {θ : ℝ} (h : InterpHypTheta H d θ) : EndpointHyp H d := h.toEndpointHyp

/-- Under them, `0 < θ_P < 1` and `r(θ_P, d) ≥ 1`. -/
example {d : ℕ} (h : EndpointHyp H d) :
    0 < thetaP H ∧ thetaP H < 1 ∧ 1 ≤ expoTheta (thetaP H) d :=
  ⟨h.thetaP_pos, h.thetaP_lt_one, h.one_le_expoTheta⟩

end Hyp

/-! ## The statements at the parameters -/

section Bounds

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **`deg_contract_endpoint`**, in full. -/
example {d : ℕ} (hH : EndpointHyp H d) {κ : ℝ} (hP : DegParamsEndpoint H d κ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hE : H.edgeFinset.Nonempty) (q : Density)
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) :
    Extra.upsilonD T hE (capFamily T H) q (radiusD n q d) d (resPow d)
        *ᵥ (Extra.negDist T H hE (capFamily T H) q).ket
        = (Extra.posMix T H hE (capFamily T H) q).ket
      ∧ 0 ≤ alphaPar T H q d (resPow d)
      ∧ 0 ≤ betaParEndpoint T H q (κ ^ (d + 2)) d (resPow d)
      ∧ (∀ (Y : Type) [Fintype Y] [DecidableEq Y],
          CompBound (Extra.negDist T H hE (capFamily T H) q)
            (fun cy : (Extra.posMix T H hE (capFamily T H) q).Supp => cy.1.2) (fun x => x)
            (Extra.upsilonD T hE (capFamily T H) q (radiusD n q d) d (resPow d))
            (fun _ => alphaPar T H q d (resPow d))
            (fun _ => betaParEndpoint T H q (κ ^ (d + 2)) d (resPow d)) Y)
      ∧ Real.sqrt ((⨆ _e : ι, alphaPar T H q d (resPow d))
          + ∑ _e : ι, betaParEndpoint T H q (κ ^ (d + 2)) d (resPow d))
        ≤ Real.sqrt (degConst H d)
          / (Real.sqrt (κ ^ d) * (n : ℝ) ^ (1 + (1 - thetaP H) * d / (2 * (d + 2)))) :=
  deg_contract_endpoint hH hP T hM hE q hq

/-- **`promised_bound_endpoint`**, in full: on any host with a copy and `M ≥ c_M n^v` copies, for
a decider correct on the promised inputs (at most one copy). -/
example {d : ℕ} (hH : EndpointHyp H d) {κ : ℝ} (hP : DegParamsEndpoint H d κ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    {X : Type} [Fintype X] [DecidableEq X] (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d)
          / (Real.sqrt (κ ^ d) * (n : ℝ) ^ (1 + (1 - thetaP H) * d / (2 * (d + 2))))) :=
  promised_bound_endpoint hH hP T hM A t hA

/-- **`promised_square_bound_endpoint`**, in full: on the square host, for `H` with a proper
2-colouring. -/
example {d : ℕ} (hH : EndpointHyp H d) (col : H.Coloring Bool) {κ : ℝ}
    (hP : DegParamsEndpoint H d κ n) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg (Fin n × Fin n) Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d)
          / (Real.sqrt (κ ^ d) * (n : ℝ) ^ (1 + (1 - thetaP H) * d / (2 * (d + 2))))) :=
  promised_square_bound_endpoint hH col hP A t hA

/-- The constant of the closing condition: S8's `K_H = closingConstD + 1` at `b = ⌈d/2⌉`,
`c_M = (2^v v!)⁻¹`. -/
example (d : ℕ) :
    degConst H d = closingConstD H d ((d + 1) / 2) (2 ^ Fintype.card V
      * ((Fintype.card V).factorial : ℝ))⁻¹ + 1 := rfl

end Bounds

/-! ## The six statements -/

section Six

/-- **`interpolation_lower_endpoint`**, in full: under `EndpointHyp H d`, every XOR decider on
`Fin N` with error at most `1/3` on the graphs with at most one copy of `H` makes `t ≥ c N^r`
queries for `N ≥ N₀`, `r = 1 + (1 − θ_P) d/(2(d + 2))`. -/
example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hH : EndpointHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies H G).card ≤ 1} => adjRead G.1)
        (fun G => answer H G.1) (1 / 3) →
      c * (N : ℝ) ^ (1 + (1 - thetaP H) * d / (2 * (d + 2))) ≤ t :=
  interpolation_lower_endpoint H hH

/-- **`interpolation_detection_lower_endpoint`**, in full: the same on all graphs. -/
example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hH : EndpointHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G) (1 / 3) →
      c * (N : ℝ) ^ (1 + (1 - thetaP H) * d / (2 * (d + 2))) ≤ t :=
  interpolation_detection_lower_endpoint H hH

/-- **`interpolation_bipartite_lower_endpoint`**, in full: for `H` with a proper 2-colouring, the
promised public-bipartition form (`BipLowerBound`, written out). -/
example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : H.Coloring Bool) {d : ℕ} (hH : EndpointHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ ⦃W : Type⦄ [Fintype W] [DecidableEq W]
        (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
        XorComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
          (fun x => answer H (bipGraph x.1)) (1 / 3) →
        c * (N : ℝ) ^ (1 + (1 - thetaP H) * d / (2 * (d + 2))) ≤ t :=
  interpolation_bipartite_lower_endpoint H col hH

open Blocks in
/-- **`Blocks.endpoint_block_lower`**, in full (`LB` written out): every block `B` of a finite
`H` gives the exponent `1 + (1 − θ_P(B))(g(B) − 2)/(2g(B))`. -/
example {V I : Type} [Fintype V] {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I]
    [DecidableEq I] [DecidableRel B.Adj] (hB : BlockIn B H) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
      t ∈ XorQueryCounts (adjRead (N := N)) (answer H) (1 / 3) →
      c * (N : ℝ) ^ (1 + (1 - thetaP B) * ((B.girth : ℝ) - 2) / (2 * B.girth)) ≤ t :=
  endpoint_block_lower hB

open Blocks in
/-- **`Blocks.balanced_block_lower`**, in full: a 2-balanced block with ties allowed. -/
example {V I : Type} [Fintype V] {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I]
    [DecidableEq I] [DecidableRel B.Adj] (hB : BlockIn B H)
    (hb : ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
      ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
        ≤ ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
      t ∈ XorQueryCounts (adjRead (N := N)) (answer H) (1 / 3) →
      c * (N : ℝ) ^ (1 + (1 - ((Fintype.card I : ℝ) - 2) / ((B.edgeFinset.card : ℝ) - 1))
        * ((B.girth : ℝ) - 2) / (2 * B.girth)) ≤ t :=
  balanced_block_lower hB hb

open Blocks in
/-- **`Blocks.two_squares_lower`**, in full: `13/12` for two squares sharing an edge. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
      t ∈ XorQueryCounts (adjRead (N := N)) (answer squaresSharingEdge) (1 / 3) →
      c * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ t :=
  two_squares_lower

/-- `Cost H N t`, which `LB` reads: `t` is an attainable XOR budget for `answer H` on the graphs on
`Fin N` read through `adjRead`, with error at most `1/3`. -/
example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (N t : ℕ) :
    Blocks.Cost H N t ↔ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool Bool W),
      XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G) (1 / 3) :=
  Iff.rfl

open Blocks in
/-- The additions: the theorem at `θ_P` as `LB`, through a block, and `13/12` through a block. -/
example {V I : Type} [Fintype V] {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I]
    [DecidableEq I] [DecidableRel B.Adj] {d : ℕ} :
    (EndpointHyp B d → LB B (expoTheta (thetaP B) d))
      ∧ (BlockIn B H → EndpointHyp B d → LB H (expoTheta (thetaP B) d))
      ∧ (BlockIn squaresSharingEdge H → LB H ((13 : ℝ) / 12)) :=
  ⟨endpointHyp_lower, fun hB hH => endpoint_of_block hB hH, two_squares_any_block_lower⟩

end Six

/-! ## The relation to the theorem at `θ` -/

section Relation

/-- **One template for both theorems**: the statement of `interpolation_lower_theta` and that of
`interpolation_lower_endpoint`, as a function of the hypothesis `P` and the exponent `r`. -/
def LowerAt {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (P : Prop) (r : ℝ) : Prop :=
  P → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
    XorComputesWithErrorOn A t
      (fun G : {G : SimpleGraph (Fin N) // (copies H G).card ≤ 1} => adjRead G.1)
      (fun G => answer H G.1) (1 / 3) →
    c * (N : ℝ) ^ r ≤ t

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)
    (θ : ℝ) :
    LowerAt H (InterpHypTheta H d θ) (expoTheta θ d)
      ∧ LowerAt H (EndpointHyp H d) (expoTheta (thetaP H) d) :=
  ⟨interpolation_lower_theta H, interpolation_lower_endpoint H⟩

/-- **The theorem at `θ_P` implies the theorem at every admissible `θ`** (on all graphs): under
`InterpHypTheta H d θ`, `r(θ, d) ≤ r(θ_P, d)`, so `c N^{r(θ, d)} ≤ c N^{r(θ_P, d)} ≤ t` for
`N ≥ 1`. -/
example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    {θ : ℝ} (hH : InterpHypTheta H d θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G) (1 / 3) →
      c * (N : ℝ) ^ expoTheta θ d ≤ t := by
  obtain ⟨c, hc, N₀, h⟩ := interpolation_detection_lower_endpoint H hH.toEndpointHyp
  refine ⟨c, hc, max N₀ 1, fun {N} hN W _ _ A t hA => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  calc c * (N : ℝ) ^ expoTheta θ d ≤ c * (N : ℝ) ^ expoTheta (thetaP H) d :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hH.expoTheta_le_thetaP)
          hc.le
    _ ≤ t := h (le_trans (le_max_left _ _) hN) A t hA

/-- **The block row at `θ_P` is at least the uniform row**: for a block `B` on `b` vertices of
girth `g`, `1 + (g − 2)/(2g(b − 1)) ≤ 1 + (1 − θ_P(B))(g − 2)/(2g)`, since
`θ_P(B) ≤ (b − 2)/(b − 1)`. -/
example {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I] [DecidableEq I]
    [DecidableRel B.Adj] (hB : Blocks.BlockIn B H) :
    1 + ((B.girth : ℝ) - 2) / (2 * B.girth * ((Fintype.card I : ℝ) - 1))
      ≤ 1 + (1 - thetaP B) * ((B.girth : ℝ) - 2) / (2 * B.girth) := by
  have hT := hB.endpointHyp
  have h3 : 3 ≤ Fintype.card I := hT.three_le_card
  have hg := SimpleGraph.three_le_girth (hB.2.1.not_isAcyclic hB.1)
  rw [← Blocks.expoTheta_uniform_girth h3 hg, ← expoTheta_girth_sub_two (hB.2.1.not_isAcyclic hB.1)]
  have h := thetaP_le_uniformTheta hT.connected hT.two_le_degree
  unfold expoTheta
  have hpos : (0 : ℝ) < 2 * (((B.girth - 2 : ℕ) : ℝ) + 2) := by positivity
  rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hpos]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- **The uniform row from the row at `θ_P`**: `endpoint_block_lower` and the comparison of the
exponents give the conclusion of `girth_block_lower_uniform`, as it states it, by `LB.mono`. -/
example {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {H : SimpleGraph V}
    {B : SimpleGraph I} [DecidableRel B.Adj] (hB : Blocks.BlockIn B H) :
    Blocks.LB H (1 + ((B.girth : ℝ) - 2) / (2 * B.girth * ((Fintype.card I : ℝ) - 1))) := by
  apply (Blocks.endpoint_block_lower hB).mono
  have hcy := hB.2.1.not_isAcyclic hB.1
  rw [← Blocks.expoTheta_uniform_girth hB.endpointHyp.three_le_card
    (SimpleGraph.three_le_girth hcy), ← expoTheta_girth_sub_two hcy]
  exact hB.endpointHyp.interpHypTheta_uniform.expoTheta_le_thetaP

/-- **`balanced_block_lower` under the strict hypothesis of `girth_block_lower`** gives its
conclusion, written as `girth_block_lower` states it. -/
example {V I : Type} [Fintype V] {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I]
    [DecidableEq I] [DecidableRel B.Adj] (hB : Blocks.BlockIn B H)
    (hs : ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
      ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    Blocks.LB H (1 + (1 - ((Fintype.card I : ℝ) - 2) / ((B.edgeFinset.card : ℝ) - 1)) *
      ((B.girth : ℝ) - 2) / (2 * B.girth)) :=
  Blocks.balanced_block_lower hB fun J hJ h2 => (hs J hJ h2).le

example {V I : Type} [Fintype V] {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I]
    [DecidableEq I] [DecidableRel B.Adj] (hB : Blocks.BlockIn B H)
    (hs : ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
      ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    Blocks.LB H (1 + (1 - ((Fintype.card I : ℝ) - 2) / ((B.edgeFinset.card : ℝ) - 1)) *
      ((B.girth : ℝ) - 2) / (2 * B.girth)) :=
  Blocks.girth_block_lower hB hs

end Relation

/-! ## What the proofs use

The checks below are metaprograms over the environment; they fail the file (`throwError`) if a
check fails. -/

open Lean Meta Elab Command

/-- The constants the value of the theorem `c` uses. -/
def usedBy (c : Name) : CoreM NameSet := do
  let some (.thmInfo v) := (← getEnv).find? c | throwError "{c} is not a theorem"
  return v.value.getUsedConstants.foldl (·.insert ·) {}

/-! **The inputs at `θ_P`, not at `θ`.** The closing step at the parameters calls E6b's
closing step and E6c's list of hypotheses; the promised bound calls the finder for every extra
family; the three theorems call E6c's existence of the parameters; and none calls the closing
step, the parameters or the statements at `θ`. -/
run_cmd liftTermElabM do
  let P := `QuantumQueryProblems.FourCycle.Subgraph
  let checks : List (Name × List Name × List Name) :=
    [(P ++ `deg_contract_endpoint,
      [P ++ `EndpointHyp.closing_endpoint, P ++ `DegParamsEndpoint.closing_hyps,
       P ++ `Extra.upsilonD_mulVec_ket, P ++ `betaParEndpoint_nonneg, P ++ `sqrt_closing_eq_d],
      [P ++ `queryBoundD_closing, P ++ `queryBoundD_closing_endpoint, P ++ `deg_contract_theta,
       P ++ `deg_contract]),
     (P ++ `promised_bound_endpoint,
      [P ++ `deg_contract_endpoint, P ++ `Extra.promised_finding_bound_of_forall,
       P ++ `DegParamsEndpoint.exists_density],
      [P ++ `promised_finding_bound_of_forall, P ++ `deg_contract_theta]),
     (P ++ `interpolation_lower_endpoint,
      [P ++ `EndpointHyp.exists_degParams, P ++ `promised_bound_endpoint,
       P ++ `DegParamsEndpoint.copies_complete, P ++ `lower_of_promised],
      [P ++ `InterpHypTheta.exists_degParams, P ++ `promised_bound_theta,
       P ++ `interpolation_lower_theta]),
     (P ++ `interpolation_bipartite_lower_endpoint,
      [P ++ `EndpointHyp.exists_degParams, P ++ `promised_square_bound_endpoint],
      [P ++ `InterpHypTheta.exists_degParams, P ++ `promised_square_bound_theta,
       P ++ `interpolation_bipartite_lower_theta]),
     (P ++ `Blocks.endpointHyp_lower,
      [P ++ `interpolation_detection_lower_endpoint],
      [P ++ `interpolation_detection_lower_theta])]
  for (c, needed, absent) in checks do
    let used ← usedBy c
    for k in needed do
      unless used.contains k do throwError "the proof of {c} does not use {k}"
    for k in absent do
      if used.contains k then throwError "the proof of {c} uses {k}"

/-- The declarations of the two packages (this library and `QuantumQueryComplexity`). -/
def inPkg (n : Name) : Bool :=
  let u := privateToUserName n
  (`QuantumQueryProblems).isPrefixOf u || (`QuantumQueryComplexity).isPrefixOf u

/-- The count hypotheses (E6b's driver): the single-slot count of the interaction indicator and
S4's and S7's hypotheses, which contain it. -/
def hypCarriers : List Name :=
  [``QuantumQueryProblems.FourCycle.Quadratic.InteractionBound,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.StarHyp,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestHyp]

/-- The count hypotheses and the interaction indicator itself (with its decidability instance and
its diagonal operator). -/
def allCarriers : List Name :=
  hypCarriers ++
  [``CondBern.Interact, ``CondBern.instDecidablePredForallBoolInteract, ``CondBern.interactOp]

/-- Whether the declaration `c` reaches one of `carriers` through its type and, for a definition
or an inductive type, its value or constructors (not through the proofs of theorems), within the
two packages; memoized. -/
partial def reaches (carriers : List Name) (env : Environment) (c : Name) :
    StateM (NameMap Bool) Bool := do
  if carriers.contains c then return true
  if !inPkg c then return false
  if let some r := (← get).find? c then return r
  modify (·.insert c false)
  let some ci := env.find? c | return false
  let mut cs := ci.type.getUsedConstants.toList
  match ci with
  | .defnInfo v => cs := cs ++ v.value.getUsedConstants.toList
  | .inductInfo v => cs := cs ++ v.ctors
  | _ => pure ()
  let mut r := false
  for c' in cs do
    if ← reaches carriers env c' then
      r := true
      break
  modify (·.insert c r)
  return r

/-- Walk from `roots` through every declaration of the two packages whose statement (with the
values of definitions) reaches none of `carriers`, into the proofs of theorems and the values of
definitions; return the declarations entered that use a declaration reaching a carrier, each with
those it uses, and the number of declarations visited. -/
def walk (carriers : List Name) (roots : List Name) :
    TermElabM (Array (Name × List Name) × Nat) := do
  let env ← getEnv
  let mut memo : NameMap Bool := {}
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut boundary : Array (Name × List Name) := #[]
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c || !inPkg c then continue
      seen := seen.insert c
      let (r, m) := (reaches carriers env c).run memo
      memo := m
      if r then continue
      let some ci := env.find? c | continue
      let kids := match ci with
        | .thmInfo v => v.value.getUsedConstants.toList
        | .defnInfo v => v.value.getUsedConstants.toList
        | _ => []
      let mut hits := []
      for k in kids do
        let (r, m) := (reaches carriers env k).run memo
        memo := m
        if r && inPkg k then hits := hits ++ [k]
      unless hits.isEmpty do boundary := boundary.push (c, hits)
      todo := kids ++ todo
  return (boundary, seen.size)

/-- The six statements. -/
def six : List Name :=
  [``QuantumQueryProblems.FourCycle.Subgraph.interpolation_lower_endpoint,
   ``QuantumQueryProblems.FourCycle.Subgraph.interpolation_detection_lower_endpoint,
   ``QuantumQueryProblems.FourCycle.Subgraph.interpolation_bipartite_lower_endpoint,
   ``QuantumQueryProblems.FourCycle.Subgraph.Blocks.endpoint_block_lower,
   ``QuantumQueryProblems.FourCycle.Subgraph.Blocks.balanced_block_lower,
   ``QuantumQueryProblems.FourCycle.Subgraph.Blocks.two_squares_lower]

/-! **No count hypothesis anywhere.** The six statements reach no count hypothesis, and walking
from them through every declaration of the two packages whose statement reaches none, no
declaration used reaches one: the theorems at `θ_P` assume no bound on the interaction count,
directly or through any lemma on the way. The walk is not vacuous (more than a thousand
declarations). From the statements at `θ` and `Blocks.girth_block_lower_uniform` the same walk
stops at exactly `queryBoundD_closing` (E6a's survey, section 4 of the plan). -/

run_cmd liftTermElabM do
  let env ← getEnv
  for c in six do
    let (r, _) := (reaches hypCarriers env c).run {}
    if r then throwError "the statement of {c} reaches a count hypothesis"
  let (b, k) ← walk hypCarriers six
  unless b.isEmpty do
    throwError "declarations on the way to the statements at θ_P use a count hypothesis: {b}"
  unless 1000 ≤ k do
    throwError "the walk visited only {k} declarations"
  let (b, _) ← walk hypCarriers
    [``QuantumQueryProblems.FourCycle.Subgraph.interpolation_lower_theta,
     ``QuantumQueryProblems.FourCycle.Subgraph.interpolation_detection_lower_theta,
     ``QuantumQueryProblems.FourCycle.Subgraph.interpolation_bipartite_lower_theta,
     ``QuantumQueryProblems.FourCycle.Subgraph.Blocks.girth_block_lower_uniform]
  let names := b.toList.map (·.1)
  unless names == [``QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing] do
    throwError "the walk from the statements at θ meets the count at {b}"

/-! **Where the indicator is read.** With the interaction indicator `Aᵢⱼ` and its operator counted
as well, the walk from the six statements finds exactly the two proofs E6b's driver names
(`Quadratic.jNormSq_diffComm_le`, proved through `interactOp`, and E3's
`Quadratic.qNormSq_wvec_diffComm_le_nonProd`, proved from the library's bound weighted by `Aᵢⱼ`
and `Nᵢⱼ ⇒ Aᵢⱼ`), and neither statement mentions them. -/

run_cmd liftTermElabM do
  let (b, _) ← walk allCarriers six
  let names := b.toList.map (·.1)
  let expected := [``QuantumQueryProblems.FourCycle.Quadratic.qNormSq_wvec_diffComm_le_nonProd,
    ``QuantumQueryProblems.FourCycle.Quadratic.jNormSq_diffComm_le]
  unless names.length == expected.length && expected.all names.contains do
    throwError "the proofs on the way that read the indicator are {b}"
  let env ← getEnv
  for c in names do
    let (r, _) := ((← getConstInfo c).type.getUsedConstants.toList.anyM
      (reaches allCarriers env)).run {}
    if r then throwError "the statement of {c} mentions the indicator"

/-! **No overlap condition in the statements**: the six statements do not mention `OverlapHyp`,
`OverlapGap` or `InterpHypTheta`, directly or through the values of the definitions they use. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let bad := [``QuantumQueryProblems.FourCycle.Subgraph.OverlapHyp,
    ``QuantumQueryProblems.FourCycle.Subgraph.OverlapGap,
    ``QuantumQueryProblems.FourCycle.Subgraph.InterpHypTheta]
  for c in six do
    let (r, _) := (reaches bad env c).run {}
    if r then throwError "the statement of {c} mentions the overlap condition"

/-! ## Two squares sharing an edge

`θ_P = 2/3`, `v = 6`, `m = 7`, girth `4`, `d = g − 2 = 2`. -/

open Blocks in
/-- **The theorem at `θ_P` in numbers**: on all graphs, `c N^{13/12} ≤ t`. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t adjRead
        (fun G : SimpleGraph (Fin N) => answer squaresSharingEdge G) (1 / 3) →
      c * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ t := by
  have h := interpolation_detection_lower_endpoint squaresSharingEdge
    endpointHyp_squaresSharingEdge
  rwa [thetaP_squaresSharingEdge, show expoTheta (2 / 3) 2 = 13 / 12 by norm_num [expoTheta]] at h

/-- The same with a known bipartition (the parity colouring). -/
example : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
    BipLowerBound squaresSharingEdge N (c * (N : ℝ) ^ ((13 : ℝ) / 12)) := by
  have h := interpolation_bipartite_lower_endpoint squaresSharingEdge
    squaresSharingEdgeColoring endpointHyp_squaresSharingEdge
  rwa [thetaP_squaresSharingEdge, show expoTheta (2 / 3) 2 = 13 / 12 by norm_num [expoTheta]] at h

/-- **No admissible `θ` of `GeneralTheta` reaches `13/12`**: the overlap condition fails at
`θ_P = 2/3`, so every `θ` with `InterpHypTheta squaresSharingEdge d θ` has `θ > 2/3`, and
`d ≤ g − 2 = 2`, so `r(θ, d) ≤ r(θ, 2) < 13/12`. -/
example {d : ℕ} {θ : ℝ} (h : InterpHypTheta squaresSharingEdge d θ) : expoTheta θ d < 13 / 12 := by
  have hle := h.thetaP_le
  have hne : thetaP squaresSharingEdge ≠ θ := fun heq =>
    not_overlapHyp_thetaP_squaresSharingEdge (heq ▸ h.overlap)
  have hlt : 2 / 3 < θ := by
    rw [thetaP_squaresSharingEdge] at hle hne
    exact lt_of_le_of_ne hle hne
  have hg := h.toEndpointHyp.expoTheta_le_girth h.lt_one.le
  rw [girth_squaresSharingEdge] at hg
  refine hg.trans_lt ?_
  norm_num [expoTheta]
  linarith

/-- The uniform density `θ = 4/5` (`girth_block_lower_uniform`) gives `21/20`. -/
example : (1 : ℝ) + ((squaresSharingEdge.girth : ℝ) - 2)
      / (2 * squaresSharingEdge.girth * ((Fintype.card (Fin 6) : ℝ) - 1)) = 21 / 20 := by
  rw [girth_squaresSharingEdge, Fintype.card_fin]
  norm_num

/-- The block row at `θ_P` for the pattern as its own block: `13/12`. -/
example : (1 : ℝ) + (1 - thetaP squaresSharingEdge) * ((squaresSharingEdge.girth : ℝ) - 2)
      / (2 * squaresSharingEdge.girth) = 13 / 12 := by
  rw [thetaP_squaresSharingEdge, girth_squaresSharingEdge]
  norm_num

/-- `endpoint_block_lower` at the pattern as its own block. -/
example : Blocks.LB squaresSharingEdge
    (1 + (1 - thetaP squaresSharingEdge) * ((squaresSharingEdge.girth : ℝ) - 2)
      / (2 * squaresSharingEdge.girth)) :=
  Blocks.endpoint_block_lower Blocks.blockIn_squaresSharingEdge

/-- **The two squares are 2-balanced with ties**: `θ_P = 2/3 = (6 − 2)/(7 − 1)`, so the hypothesis
of `balanced_block_lower` holds (`thetaP_eq_thetaS_iff`), and it gives `13/12` again. -/
theorem balanced_squaresSharingEdge : ∀ J ⊂ squaresSharingEdge.edgeFinset, 2 ≤ J.card →
    ((Fintype.card (Fin 6) : ℝ) - 2) * ((J.card : ℝ) - 1)
      ≤ ((squaresSharingEdge.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) := by
  refine (thetaP_eq_thetaS_iff (by rw [card_edgeFinset_squaresSharingEdge]; omega)).1 ?_
  rw [thetaP_squaresSharingEdge, thetaS, card_edgeFinset_squaresSharingEdge, Fintype.card_fin]
  norm_num

example : Blocks.LB squaresSharingEdge ((13 : ℝ) / 12) := by
  have h := Blocks.balanced_block_lower Blocks.blockIn_squaresSharingEdge
    balanced_squaresSharingEdge
  rwa [card_edgeFinset_squaresSharingEdge, girth_squaresSharingEdge, Fintype.card_fin,
    show (1 : ℝ) + (1 - ((6 : ℕ) - 2) / (((7 : ℕ) : ℝ) - 1)) * (((4 : ℕ) : ℝ) - 2) / (2 * (4 : ℕ))
      = 13 / 12 by norm_num] at h

/-- **But not strictly**: at the square `0, 1, 2, 3` the inequality is an equality
(`4 · 3 = 6 · 2`), so the hypothesis of `girth_block_lower` fails. -/
example : ¬ ∀ J ⊂ squaresSharingEdge.edgeFinset, 2 ≤ J.card →
    ((Fintype.card (Fin 6) : ℝ) - 2) * ((J.card : ℝ) - 1)
      < ((squaresSharingEdge.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) := by
  intro h
  have hA : squareA.card = 4 := by decide
  have hsA : (support squareA).card = 4 := by
    rw [squareA_eq, support_image_listedEdge]
    decide +kernel
  have hne : squareA ≠ squaresSharingEdge.edgeFinset := fun heq => by
    have := congrArg card heq
    rw [hA, card_edgeFinset_squaresSharingEdge] at this
    omega
  have := h squareA (Finset.ssubset_iff_subset_ne.2 ⟨squareA_subset, hne⟩) (by omega)
  rw [hA, hsA, card_edgeFinset_squaresSharingEdge, Fintype.card_fin] at this
  norm_num at this

end EndpointTest

/-! ## Axioms -/

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.interpolation_lower_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.interpolation_lower_endpoint

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.interpolation_detection_lower_endpoint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.interpolation_detection_lower_endpoint

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.interpolation_bipartite_lower_endpoint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.interpolation_bipartite_lower_endpoint

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.Blocks.endpoint_block_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.Blocks.endpoint_block_lower

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.Blocks.balanced_block_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.Blocks.balanced_block_lower

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.Blocks.two_squares_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.Blocks.two_squares_lower

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.deg_contract_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.deg_contract_endpoint

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.promised_bound_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.promised_bound_endpoint

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.promised_square_bound_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.promised_square_bound_endpoint
