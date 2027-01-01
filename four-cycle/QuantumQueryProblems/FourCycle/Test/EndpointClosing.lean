import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone E6b of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 \
      four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointClosing.lean

Milestone E6b of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (module `Subgraph.EndpointClosing`)
proves S8's closing step at the critical planting density `θ_P`, for the laws with the cap
witnesses as extra family. This file checks, with every statement written out in full:

* **the statements**: `betaParEndpoint`, `betaParEndpoint_nonneg`, `queryBoundD_closing_endpoint`
  with the hypothesis list of the plan's section 4 (E6b), and its form under `EndpointHyp`;
* **the coefficients**: `β` at `θ_P` is S8's `betaPar` with one argument changed, the count
  `min (4K/p) (vn)` of `forestHyp_of_pow` replaced by E5's `min (2 · pivotCount H (K_T/p)) (vn)`;
  `α` is S8's `alphaPar`, unchanged, and equals the `α` of `Extra.compBound_upsilonD_pivot` at
  the occupancy and total weight of E5's producer; and the arguments of `betaParEndpoint` other
  than the growth factor `ν = nuD` are exactly the parameters of E5's forest pivot hypotheses at
  `A = tailExp d` (`ν` is the one `Extra.compBound_upsilonD_pivot` asks for, chosen by the closing
  proof as in S8);
* **the conclusion is S8's at another family**: both `queryBoundD_closing` (at the empty family,
  `β = betaPar`) and `queryBoundD_closing_endpoint` (at `capFamily T H`,
  `β = betaParEndpoint`) conclude one template, written here as a function of the extra family
  and of `β`;
* **what the proof uses**: it calls E6a's `Extra.compBound_upsilonD_pivot`, E5's
  `forestPivotHyp_partnersGood_pow` and E2's `rC_le_four_capFamily`, and not S8's
  `compBound_upsilonD`, `forestHyp_of_pow`, `rC_le_four_of` or `queryBoundD_closing`; and,
  walking from `queryBoundD_closing_endpoint` through every declaration of the two packages whose
  statement reaches no count hypothesis (`InteractionBound`, `Extra.StarHyp`,
  `Extra.ForestHyp`), no declaration it uses reaches one (the same walk from
  `queryBoundD_closing` stops at exactly its three count-reading dependencies). With the indicator
  `Aᵢⱼ = CondBern.Interact` and its operator counted as well, exactly two proofs on the way read
  them, both of statements that do not mention them;
* **the parameters of E6c give the hypotheses**: the fields the plan lists for
  `DegParamsEndpoint H d κ n` (copied here; E6c runs on another track), with `EndpointHyp H d`, a
  host with `M ≥ copyConst v · n^v` copies and `q.p = κ^{d+2} n^{−θ_P}`, discharge every
  hypothesis at `c = κ^{d+2}` and `b = resPow d`;
* **two squares sharing an edge** (`θ_P = 2/3`, `m = 7`, `v = 6`, `d = g − 2 = 2`): S8's
  closing step needs `OverlapHyp H θ`, which fails at `θ_P`; the closing step at `θ_P` applies,
  with the shape hypotheses discharged by `EndpointHyp` and the constants evaluated.
-/

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density dThr cTail)

/-! ## The statements -/

section Statements

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **`β` at `θ_P`**: `betaD` at `R = D^{(d+1)/(d+2)}`, `wmax = vn`, the degree tail
`2n e^{−c₀ np}`, the moment tail `n^{−tailExp d}`, E5's count
`min (2 · pivotCount H (K_T/p)) (vn)` with `K_T = partnerConst H c`, the occupancy `v ⌈4np⌉` and
`ν = nuD`. -/
example (q : Density) (c : ℝ) (d b : ℕ) :
    betaParEndpoint T H q c d b
      = betaD T H q (radiusD n q d) d b ((Fintype.card V : ℝ) * n)
          (2 * n * Real.exp (-(cTail * n * q.p))) ((n : ℝ) ^ tailExp d)⁻¹
          (min (2 * pivotCount H (partnerConst H c / q.p)) ((Fintype.card V : ℝ) * n))
          ((Fintype.card V : ℝ) * (dThr n q : ℝ)) (nuD (Fintype.card V) n q d) :=
  rfl

/-- `β ≥ 0` at `θ_P` for `c ≥ 0`. -/
example (q : Density) {c : ℝ} (hc0 : 0 ≤ c) (d b : ℕ) : 0 ≤ betaParEndpoint T H q c d b :=
  betaParEndpoint_nonneg q hc0 d b

variable {T H}

/-- **The closing step at `θ_P`**, with the hypothesis list of the plan's section 4 (E6b). -/
example [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty) (hH : ∀ u, ∃ w, H.Adj u w)
    (q : Density) {d b : ℕ}
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hd1 : 1 ≤ d) (hdm : d < H.edgeFinset.card) (hdv : d + 2 ≤ Fintype.card V)
    (hdb : d ≤ 2 * b) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (hK : pivotConst H c ≤ 2 / 5)
    (hk : ((Fintype.card V * momentOrder (tailExp d + Fintype.card V) n : ℕ) : ℝ)
      ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3)
    (hD : (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p)
    (hu : scaleMin d (Fintype.card V) ≤ scaleD n q d) {cM : ℝ} (hcM : 0 < cM)
    (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hKβ : tailConstD H d b cM ≤ n) (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (Extra.negDist T H hE (capFamily T H) q)
        (fun cy : (Extra.posMix T H hE (capFamily T H) q).Supp => cy.1.2) (fun x => x)
        (Extra.upsilonD T hE (capFamily T H) q (radiusD n q d) d b)
        (fun _ => alphaPar T H q d b) (fun _ => betaParEndpoint T H q c d b) Y
      ∧ (⨆ _e : ι, alphaPar T H q d b) + ∑ _e : ι, betaParEndpoint T H q c d b
        ≤ (closingConstD H d b cM + 1)
          * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2))) :=
  queryBoundD_closing_endpoint hE hH q hac hd1 hdm hdv hdb hn hc0 hc1 hc hp hmp hK hk hN hD hu
    hcM hM hKβ Y

/-- A pattern under `EndpointHyp` has an edge. -/
example {d : ℕ} (hH : EndpointHyp H d) : H.edgeFinset.Nonempty := hH.edgeFinset_nonempty

/-- **The closing step at `θ_P` under `EndpointHyp H d`**: the shape hypotheses (no isolated
vertex, small edge sets acyclic, `1 ≤ d < m`, `d + 2 ≤ v`) come from the structure. -/
example {d : ℕ} (hH : EndpointHyp H d) [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty)
    (q : Density) {b : ℕ} (hdb : d ≤ 2 * b) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (hK : pivotConst H c ≤ 2 / 5)
    (hk : ((Fintype.card V * momentOrder (tailExp d + Fintype.card V) n : ℕ) : ℝ)
      ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3)
    (hD : (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p)
    (hu : scaleMin d (Fintype.card V) ≤ scaleD n q d) {cM : ℝ} (hcM : 0 < cM)
    (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hKβ : tailConstD H d b cM ≤ n) (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (Extra.negDist T H hE (capFamily T H) q)
        (fun cy : (Extra.posMix T H hE (capFamily T H) q).Supp => cy.1.2) (fun x => x)
        (Extra.upsilonD T hE (capFamily T H) q (radiusD n q d) d b)
        (fun _ => alphaPar T H q d b) (fun _ => betaParEndpoint T H q c d b) Y
      ∧ (⨆ _e : ι, alphaPar T H q d b) + ∑ _e : ι, betaParEndpoint T H q c d b
        ≤ (closingConstD H d b cM + 1)
          * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2))) :=
  hH.closing_endpoint hE q hdb hn hc0 hc1 hc hp hmp hK hk hN hD hu hcM hM hKβ Y

end Statements

/-! ## The coefficients -/

namespace EndpointClosingTest

section Coefficients

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- S8's `β` at the parameters, as a function of the count `d_I` alone: every other argument is
the one `betaPar` and `betaParEndpoint` share. -/
noncomputable def betaAt (q : Density) (d b : ℕ) (dI : ℝ) : ℝ :=
  betaD T H q (radiusD n q d) d b ((Fintype.card V : ℝ) * n)
    (2 * n * Real.exp (-(cTail * n * q.p))) ((n : ℝ) ^ tailExp d)⁻¹ dI
    ((Fintype.card V : ℝ) * (dThr n q : ℝ)) (nuD (Fintype.card V) n q d)

/-- S8's `β`: the count of `forestHyp_of_pow`, `min (4K/p) (vn)`, `K = momentConst H c`. -/
example (q : Density) (c : ℝ) (d b : ℕ) :
    betaPar T H q c d b
      = betaAt T H q d b (min (4 * (momentConst H c / q.p)) ((Fintype.card V : ℝ) * n)) :=
  rfl

/-- `β` at `θ_P`: E5's count `min (2 · pivotCount H (K_T/p)) (vn)`, `K_T = partnerConst H c`. -/
example (q : Density) (c : ℝ) (d b : ℕ) :
    betaParEndpoint T H q c d b
      = betaAt T H q d b
          (min (2 * pivotCount H (partnerConst H c / q.p)) ((Fintype.card V : ℝ) * n)) :=
  rfl

/-- `α` is S8's `alphaPar`, and it is the `α` that `Extra.compBound_upsilonD_pivot` gives at the
occupancy `Λ = v ⌈4np⌉` and total weight `wmax = vn` of E5's producer:
`alphaD … (2Λ + 2p wmax)`. -/
example (q : Density) (d b : ℕ) :
    alphaPar T H q d b
      = alphaD T H q (radiusD n q d) d b
          (2 * ((Fintype.card V : ℝ) * (dThr n q : ℝ)) + 2 * q.p * ((Fintype.card V : ℝ) * n)) :=
  rfl

/-- **The arguments of `betaParEndpoint` other than `ν` are the parameters of E5's forest pivot
hypotheses at `A = tailExp d`**: the producer gives `Extra.ForestPivotHyp … wmax G G' bm bd dI Λ`
with these `wmax, bm, bd, dI, Λ`, and `betaParEndpoint = betaD … wmax bd bm dI Λ ν` at the same
ones, with `ν = nuD`, which the producer does not give (the closing proof chooses it for
`Extra.compBound_upsilonD_pivot`, as S8's does). -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (d b : ℕ)
    (hk : ((Fintype.card V * momentOrder (tailExp d + Fintype.card V) n : ℕ) : ℝ)
      ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3) :
    ∃ (wmax bm bd dI Λ : ℝ),
      Extra.ForestPivotHyp T hE (capFamily T H) q wmax
          (PartnersGood T H (partnerConst H c / q.p)) (fun x => ∀ w, T.degIn x w ≤ dThr n q)
          bm bd dI Λ
        ∧ betaParEndpoint T H q c d b
          = betaD T H q (radiusD n q d) d b wmax bd bm dI Λ (nuD (Fintype.card V) n q d)
        ∧ alphaPar T H q d b = alphaD T H q (radiusD n q d) d b (2 * Λ + 2 * q.p * wmax) :=
  ⟨_, _, _, _, _, forestPivotHyp_partnersGood_pow T hE q hH hn hc0 hc1 hp hK (tailExp d) hk hN,
    rfl, rfl⟩

end Coefficients

/-! ## The conclusion is S8's at another family -/

section Template

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **The conclusion of S8's closing step** at an extra family `Fc` and a coefficient `β`:
`CompBound` for `Extra.negDist`, `Extra.posMix` and `Υ = Extra.upsilonD` at `Fc`, with
`α = alphaPar` and `β`, and the closing condition. -/
def ClosingAt [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H)
    (q : Density) (d b : ℕ) (cM β : ℝ) (Y : Type) [Fintype Y] [DecidableEq Y] : Prop :=
  CompBound (Extra.negDist T H hE Fc q) (fun cy : (Extra.posMix T H hE Fc q).Supp => cy.1.2)
      (fun x => x) (Extra.upsilonD T hE Fc q (radiusD n q d) d b) (fun _ => alphaPar T H q d b)
      (fun _ => β) Y
    ∧ (⨆ _e : ι, alphaPar T H q d b) + ∑ _e : ι, β
      ≤ (closingConstD H d b cM + 1)
        * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2)))

/-- S8's closing step concludes `ClosingAt` at the empty family with `β = betaPar`. -/
example [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty) (q : Density)
    {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) {d b : ℕ}
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hd1 : 1 ≤ d) (hdm : d < H.edgeFinset.card) (hdv : d + 2 ≤ Fintype.card V)
    (hdb : d ≤ 2 * b) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (hK : momentConst H c ≤ 1 / 10)
    (hk : ((Fintype.card V * momentOrder (tailExp d) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ γ)
    (hD : (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p)
    (hu : scaleMin d (Fintype.card V) ≤ scaleD n q d) {cM : ℝ} (hcM : 0 < cM)
    (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hKβ : tailConstD H d b cM ≤ n) (Y : Type) [Fintype Y] [DecidableEq Y] :
    ClosingAt T hE ∅ q d b cM (betaPar T H q c d b) Y :=
  queryBoundD_closing hE q hθ hγ hac hd1 hdm hdv hdb hn hc0 hc1 hc hp hmp hK hk hD hu hcM hM hKβ Y

/-- E6b's closing step concludes `ClosingAt` at the cap family with `β = betaParEndpoint`. -/
example [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty) (hH : ∀ u, ∃ w, H.Adj u w)
    (q : Density) {d b : ℕ}
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hd1 : 1 ≤ d) (hdm : d < H.edgeFinset.card) (hdv : d + 2 ≤ Fintype.card V)
    (hdb : d ≤ 2 * b) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (hK : pivotConst H c ≤ 2 / 5)
    (hk : ((Fintype.card V * momentOrder (tailExp d + Fintype.card V) n : ℕ) : ℝ)
      ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3)
    (hD : (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p)
    (hu : scaleMin d (Fintype.card V) ≤ scaleD n q d) {cM : ℝ} (hcM : 0 < cM)
    (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hKβ : tailConstD H d b cM ≤ n) (Y : Type) [Fintype Y] [DecidableEq Y] :
    ClosingAt T hE (capFamily T H) q d b cM (betaParEndpoint T H q c d b) Y :=
  queryBoundD_closing_endpoint hE hH q hac hd1 hdm hdv hdb hn hc0 hc1 hc hp hmp hK hk hN hD hu
    hcM hM hKβ Y

end Template

/-! ## The parameters of E6c give the hypotheses

E6c (`Subgraph/EndpointParams.lean`, on another track) builds the structure
`DegParamsEndpoint H d κ n` for this hypothesis list. The fields below are those the plan's
section 4 lists for it, copied here (this driver cannot import E6c). With `EndpointHyp H d`, a host
with `M ≥ c_M n^v` copies for `c_M = copyConst v`, and `q.p = κ^{d+2} n^{−θ_P}`, they give every
hypothesis of `queryBoundD_closing_endpoint` at `c = κ^{d+2}` and `b = resPow d`, as
`deg_contract_theta` does at `θ`. -/

section Params

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

variable (H) in
/-- The fields of `DegParamsEndpoint H d κ n` as the plan's section 4 lists them. -/
structure PlanParams (d : ℕ) (κ : ℝ) (n : ℕ) : Prop where
  verts : d + 2 ≤ Fintype.card V
  edges : d < H.edgeFinset.card
  pos : 0 < κ
  plant : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
    * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1
  pivot : pivotConst H (κ ^ (d + 2)) ≤ 2 / 5
  size : 2 * Fintype.card V ≤ n
  moment : ((Fintype.card V * momentOrder (tailExp d + Fintype.card V) n : ℕ) : ℝ)
    ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H
  cube : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 ≤ (n : ℝ) ^ 3
  degree : (tailExp d + 1) * Real.log n + Real.log 4
    ≤ (κ * (n : ℝ) ^ ((1 - thetaP H) / ((d : ℝ) + 2))) ^ (d + 2)
  scale : scaleMin d (Fintype.card V) ≤ κ * (n : ℝ) ^ ((1 - thetaP H) / ((d : ℝ) + 2))
  tail : tailConstD H d (resPow d) (copyConst (Fintype.card V)) ≤ n

/-- **The plan's parameters discharge the hypothesis list**: the closing step at `θ_P` at
`c = κ^{d+2}`, `b = resPow d`, `c_M = copyConst v` and `q.p = κ^{d+2} n^{−θ_P}`. -/
example {d : ℕ} (hH : EndpointHyp H d) {κ : ℝ} (hP : PlanParams H d κ n) (T : Host ι W n)
    [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hE : H.edgeFinset.Nonempty) (q : Density)
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) (Y : Type) [Fintype Y] [DecidableEq Y] :
    ClosingAt T hE (capFamily T H) q d (resPow d) (copyConst (Fintype.card V))
      (betaParEndpoint T H q (κ ^ (d + 2)) d (resPow d)) Y := by
  have hv := hP.verts
  have hm := hP.edges
  have hn := hP.size
  have hn1 : 1 ≤ n := by omega
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hκ := hP.pos
  have hθ0 : 0 ≤ thetaP H := hH.thetaP_pos.le
  -- the planting bound of S8's form, hence `κ^{d+2} ≤ 1/2` and `m κ^{d+2} ≤ 1/2`
  have hplant : 2 ^ (H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1 := by
    refine le_trans ?_ hP.plant
    gcongr
    · norm_num
    · omega
  obtain ⟨hκ2, hmκ⟩ := plant_consequences (H := H) (d := d) hκ (by omega) (by omega) hplant
  have hrp : (n : ℝ) ^ (-thetaP H) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
  have hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2 := by
    rw [hq]
    calc (H.edgeFinset.card : ℝ) * (κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H))
        ≤ (H.edgeFinset.card : ℝ) * (κ ^ (d + 2) * 1) := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one]; exact hmκ
  have hD : (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p := by
    rw [n_mul_p_eq_d hn1 hq]
    exact hP.degree
  have hu : scaleMin d (Fintype.card V) ≤ scaleD n q d := by
    rw [scaleD_eq_d hκ.le hn1 hq]
    exact hP.scale
  exact hH.closing_endpoint hE q (le_two_mul_resPow d) (by omega) (pow_nonneg hκ.le _)
    (by linarith) hP.plant hq.le hmp hP.pivot hP.moment hP.cube hD hu (copyConst_pos _) hM hP.tail
    Y

end Params

/-! ## What the proof uses

The checks below are metaprograms over the environment; they fail the file (`throwError`) if a
check fails. -/

open Lean Meta Elab Command

/-- The declarations of the two packages (this library and `QuantumQueryComplexity`). -/
def inPkg (n : Name) : Bool :=
  let u := privateToUserName n
  (`QuantumQueryProblems).isPrefixOf u || (`QuantumQueryComplexity).isPrefixOf u

/-- The count hypotheses: the single-slot count of the interaction indicator and S4's and S7's
hypotheses, which contain it (`Subgraph.StarHyp` and `Subgraph.ForestHyp` are these at the empty
family, and reach them through their values). -/
def hypCarriers : List Name :=
  [``QuantumQueryProblems.FourCycle.Quadratic.InteractionBound,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.StarHyp,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestHyp]

/-- The count hypotheses and the interaction indicator itself (with its decidability instance and
its diagonal operator): the six carriers of E6a's driver. -/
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

/-! **The replaced declarations.** The proof of `queryBoundD_closing_endpoint` calls E6a's
`Extra.compBound_upsilonD_pivot`, E5's `forestPivotHyp_partnersGood_pow` and E2's
`rC_le_four_capFamily`, with S8's closing bounds as they are (`closing_conds`,
`alphaD_le_closing`, `sum_betaD_le_closing`), and none of the declarations of S8's proof they
replace. -/

run_cmd liftTermElabM do
  let some (.thmInfo v) := (← getEnv).find?
      ``QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing_endpoint
    | throwError "queryBoundD_closing_endpoint is not a theorem"
  let used := v.value.getUsedConstants
  let needed := [``QuantumQueryProblems.FourCycle.Subgraph.Extra.compBound_upsilonD_pivot,
    ``QuantumQueryProblems.FourCycle.Subgraph.forestPivotHyp_partnersGood_pow,
    ``QuantumQueryProblems.FourCycle.Subgraph.rC_le_four_capFamily,
    ``QuantumQueryProblems.FourCycle.Subgraph.closing_conds,
    ``QuantumQueryProblems.FourCycle.Subgraph.alphaD_le_closing,
    ``QuantumQueryProblems.FourCycle.Subgraph.sum_betaD_le_closing]
  let absent := [``QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing,
    ``QuantumQueryProblems.FourCycle.Subgraph.compBound_upsilonD,
    ``QuantumQueryProblems.FourCycle.Subgraph.Extra.compBound_upsilonD,
    ``QuantumQueryProblems.FourCycle.Subgraph.forestHyp_of_pow,
    ``QuantumQueryProblems.FourCycle.Subgraph.rC_le_four_of,
    ``QuantumQueryProblems.FourCycle.Subgraph.OverlapHyp,
    ``QuantumQueryProblems.FourCycle.Subgraph.OverlapGap]
  for c in needed do
    unless used.contains c do throwError "the proof does not use {c}"
  for c in absent do
    if used.contains c then throwError "the proof uses {c}"

/-! **No count hypothesis anywhere.** Walking from `queryBoundD_closing_endpoint` through every
declaration of the two packages whose statement reaches no count hypothesis, no declaration used
reaches one: the closing step at `θ_P` assumes no bound on the interaction count, directly or
through any lemma on the way. The walk is not vacuous: it visits more than a thousand
declarations, and from S8's `queryBoundD_closing` it stops at exactly the three dependencies that
read the count (S7's forest hypotheses, their producer and S8's `CompBound`, at the empty family),
which E6b replaces. -/

run_cmd liftTermElabM do
  let (b, k) ← walk hypCarriers
    [``QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing_endpoint]
  unless b.isEmpty do
    throwError "declarations on the way to the closing step at θ_P use a count hypothesis: {b}"
  unless 1000 ≤ k do
    throwError "the walk visited only {k} declarations"
  let (b, _) ← walk hypCarriers [``QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing]
  let expected : Array (Name × List Name) :=
    #[(``QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing,
      [``QuantumQueryProblems.FourCycle.Subgraph.ForestHyp,
       ``QuantumQueryProblems.FourCycle.Subgraph.forestHyp_of_pow,
       ``QuantumQueryProblems.FourCycle.Subgraph.compBound_upsilonD])]
  unless b == expected do
    throwError "the walk from queryBoundD_closing meets the count at {b}"

/-! **Where the indicator is read.** With the interaction indicator `Aᵢⱼ` and its operator
counted as well, the walk from `queryBoundD_closing_endpoint` finds exactly two proofs that read
them, and neither statement mentions them (so each holds whatever its proof reads):
* `Quadratic.jNormSq_diffComm_le` (a norm bound on the commutator of two conditional
  differences, for every law), proved through `interactOp`;
* `Quadratic.qNormSq_wvec_diffComm_le_nonProd` (E3, the bound weighted by `Nᵢⱼ`), proved by cases:
  where `Nᵢⱼ(x)` holds, from the library's bound weighted by `Aᵢⱼ`
  (`CondBern.qNormSq_wvec_diffComm_le`) and `Nᵢⱼ ⇒ Aᵢⱼ` (`interact_of_nonProd`); where it fails
  (`Aᵢⱼ(x)` may still hold there, even on the support), the commutator vanishes at `x`
  (`wvecAt_comm_eq_zero`). -/

run_cmd liftTermElabM do
  let (b, _) ← walk allCarriers
    [``QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing_endpoint]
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

/-! ## Two squares sharing an edge

`θ_P = 2/3`, `m = 7`, `v = 6`, girth `4`, so `d = g − 2 = 2` (E0's
`endpointHyp_squaresSharingEdge`) and `b = 1`. -/

/-- S8's closing step needs `OverlapHyp H θ`, which fails at `θ_P = 2/3` (E0). -/
example : ¬ OverlapHyp squaresSharingEdge (2 / 3) := by
  rw [← thetaP_squaresSharingEdge]
  exact not_overlapHyp_thetaP_squaresSharingEdge

/-- E2's planting constant `2^{2m+v+1} v^v = 2^{21} · 6^6` and E4's `2^{m+v} m² = 2^{13} · 49`. -/
theorem consts_squaresSharingEdge :
    (2 : ℝ) ^ (2 * squaresSharingEdge.edgeFinset.card + Fintype.card (Fin 6) + 1)
        * (Fintype.card (Fin 6) : ℝ) ^ Fintype.card (Fin 6) = 97844723712
      ∧ (2 : ℝ) ^ (squaresSharingEdge.edgeFinset.card + Fintype.card (Fin 6))
        * (squaresSharingEdge.edgeFinset.card : ℝ) ^ 2 = 401408 := by
  rw [card_edgeFinset_squaresSharingEdge, Fintype.card_fin]
  norm_num

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}

/-- **The closing step at `θ_P = 2/3`** for two squares sharing an edge, at `d = 2`, `b = 1`, in
every host with a copy: the shape hypotheses come from `EndpointHyp`, and what is left is the
density `p ≤ c n^{−2/3}` with `7p ≤ 1/2`, `2^{21} · 6^6 c ≤ 1`, `pivotConst ≤ 2/5`, the moment
threshold, `401408 ≤ n³`, the degree tail, the scale, the number of copies and the tail
constant. -/
example (T : Host ι W n) [Nonempty (T.Copy squaresSharingEdge)] (q : Density) (hn : 2 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : 97844723712 * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-(2 / 3 : ℝ))) (hmp : 7 * q.p ≤ 1 / 2)
    (hK : pivotConst squaresSharingEdge c ≤ 2 / 5)
    (hk : ((6 * momentOrder (tailExp 2 + 6) n : ℕ) : ℝ) ^ 6
      ≤ (n : ℝ) ^ criticalGap squaresSharingEdge)
    (hN : 401408 ≤ (n : ℝ) ^ 3)
    (hD : (tailExp 2 + 1) * Real.log n + Real.log 4 ≤ n * q.p)
    (hu : scaleMin 2 6 ≤ scaleD n q 2) {cM : ℝ} (hcM : 0 < cM)
    (hM : cM * (n : ℝ) ^ 6 ≤ Fintype.card (T.Copy squaresSharingEdge))
    (hKβ : tailConstD squaresSharingEdge 2 1 cM ≤ n) (Y : Type) [Fintype Y] [DecidableEq Y] :
    ClosingAt T endpointHyp_squaresSharingEdge.edgeFinset_nonempty
      (capFamily T squaresSharingEdge) q 2 1 cM (betaParEndpoint T squaresSharingEdge q c 2 1) Y :=
  endpointHyp_squaresSharingEdge.closing_endpoint _ q (by norm_num) hn hc0 hc1
    (by rw [consts_squaresSharingEdge.1]; exact hc) (by rwa [thetaP_squaresSharingEdge])
    (by rw [card_edgeFinset_squaresSharingEdge]; exact_mod_cast hmp) hK
    (by simpa only [Fintype.card_fin] using hk) (by rw [consts_squaresSharingEdge.2]; exact hN) hD
    (by simpa only [Fintype.card_fin] using hu) hcM (by simpa only [Fintype.card_fin] using hM)
    hKβ Y

end EndpointClosingTest

/-! ## Axioms -/

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing_endpoint

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.EndpointHyp.closing_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.EndpointHyp.closing_endpoint

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.betaParEndpoint_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.betaParEndpoint_nonneg
