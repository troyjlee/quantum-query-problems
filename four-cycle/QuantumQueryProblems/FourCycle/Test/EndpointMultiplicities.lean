import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone E5 of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 \
      four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointMultiplicities.lean

Milestone E5 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (module `Subgraph.EndpointPivot`)
proves the interaction multiplicities of the working notes (`cyclic-patterns.tex`, "At the critical
planting density", subhead "The cap can create additional interactions"): under the negative law
conditioned on legality, on one good event, every slot has `O(1/p)` non-product partners, which is
the hypothesis `Quadratic.PivotBound` of milestone E3 with `p d ≤ 2/5`. This file checks, with
every statement written out in full:

* **the general statements**: the definitions (the candidate slots of a failing cap, the count
  and the constant, the good event, the star and forest pivot hypotheses with an extra family) and
  every headline theorem, from the three settings at the cap witnesses to the forest hypotheses at
  the critical density, on E4's partner event and on the good event with degrees;
* **the regression**: at the empty family the new star and forest hypotheses are those of E3
  (`Subgraph.Pivot`), and the bridges from `StarHyp` and `ForestHyp` agree with E3's;
* **what `PivotBound` records about `d`**: the weighted count on the event, `0 ≤ d ≤ v n` and
  `p d ≤ 2/5`;
* **the hypotheses can be met**: a constant `c ∈ (0, 1]` with `pivotConst H c ≤ 2/5`, E4's moment
  threshold by `moment_threshold_order` at `A + v`, the thresholds `2^{m+v+1} m² ≤ n³` (for
  `n ≥ 2^{m+v+1} m²`) and `2^{m+v} m² ≤ n³`, the degree threshold `(A + 1) log n + log 4 ≤ np`
  (needed only on the good event with degrees) at `p = c n^{−θ_P}` with `c > 0` by
  `degree_threshold_d` (it needs `θ_P < 1`, and a lower bound on `p`: `p ≤ c n^{−θ_P}` alone does
  not give it), and no isolated vertex under `EndpointHyp` (`EndpointHyp.noIsolated`);
* **the two good events differ**: for `K₃,₃` in the square host, a full row has positive mass under
  the law conditioned on legality, lies in the partner event at every level, and fails the degree
  cut of `PivotGood` (for `n ≥ 2`, `p ≤ 1/8`);
* **two squares sharing an edge** (`squaresSharingEdge`, `m = 7`, `v = 6`, `L_* = 128`):
  `pivotCount = 903 + 897 κ`, `pivotConst = (1806 + 1794 · 2^{34} · 3^6 · 49) c`, and the
  hypothesis `hH` of the vacant case.
-/

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle.Quadratic (PivotBound NonProd fibrePt)
open QuantumQueryProblems.FourCycle (Density dThr cTail)
open scoped Matrix MatrixOrder ComplexOrder

/-! ## The general statements -/

section General

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-! ### Definitions -/

example (z : ι → Bool) (i : ι) :
    capSlots T H z i
      = ((critCopiesAt T H i).filter (Present · (Function.update z i true))).biUnion id := rfl

example (κ : ℝ) :
    pivotCount H κ
      = ((Lstar H : ℝ) + 1) * H.edgeFinset.card + (1 + (Lstar H : ℝ) * H.edgeFinset.card) * κ :=
  rfl

example (c : ℝ) :
    pivotConst H c = 2 * (((Lstar H : ℝ) + 1) * H.edgeFinset.card * c
      + (1 + (Lstar H : ℝ) * H.edgeFinset.card) * partnerConst H c) := rfl

example (κ : ℝ) (q : Density) (x : ι → Bool) :
    PivotGood T H κ q x ↔ PartnersGood T H κ x ∧ ∀ w, T.degIn x w ≤ dThr n q := Iff.rfl

example {hE : H.edgeFinset.Nonempty} (Fc : ExtraFamily T H) (q : Density) (wmax : ℝ)
    (G : (ι → Bool) → Prop) [DecidablePred G] (b d : ℝ) :
    Extra.StarPivotHyp T hE Fc q wmax G b d ↔ ∀ U : Finset W, U.card ≤ Fintype.card V →
      PivotBound (Extra.subCB T H hE Fc q) (T.vertWeight U) wmax G b d := Iff.rfl

example {hE : H.edgeFinset.Nonempty} (Fc : ExtraFamily T H) (q : Density) (wmax : ℝ)
    (G G' : (ι → Bool) → Prop) [DecidablePred G] [DecidablePred G'] (b b' d Λ : ℝ) :
    Extra.ForestPivotHyp T hE Fc q wmax G G' b b' d Λ ↔
      Extra.StarPivotHyp T hE Fc q wmax G b d ∧ ∀ U : Finset W, U.card ≤ Fintype.card V →
        DegreeBound (Extra.subCB T H hE Fc q) (T.vertWeight U) wmax G' b' Λ :=
  ⟨fun h => ⟨h.star, h.degree⟩, fun h => ⟨h.1, h.2⟩⟩

variable {T H}

/-! ### The three settings and the occupied case -/

/-- **The three settings at the cap witnesses.** -/
example {hE : H.edgeFinset.Nonempty} {q : Density} {i j : ι} {x : ι → Bool} :
    NonProd (Extra.subCB T H hE (capFamily T H) q) i j x ↔
      Legal T H (fibrePt i j x true false) ∧ Legal T H (fibrePt i j x false true) ∧
        ¬ Legal T H (fibrePt i j x true true) :=
  nonProd_capFamily_iff

/-- **The occupied case**: at most `(L_* + 1) m` occupied non-product slots, for every input. -/
example {hE : H.edgeFinset.Nonempty} {q : Density} (i : ι) (x : ι → Bool) :
    ((univ.erase i).filter fun j =>
        x j = true ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card
      ≤ (Lstar H + 1) * H.edgeFinset.card :=
  card_nonProd_occupied_le i x

/-! ### The vacant case -/

/-- **The vacant case**: through `T_i(z)` and `T_a(z)`, `a ∈ capSlots T H z i`, `z = x ∖ {i}`. -/
example {hE : H.edgeFinset.Nonempty} {q : Density} (hH : ∀ u, ∃ w, H.Adj u w) {i j : ι}
    (hji : j ≠ i) {x : ι → Bool} (hxj : x j = false)
    (hN : NonProd (Extra.subCB T H hE (capFamily T H) q) i j x) :
    j ∈ critPartners T H (Function.update x i false) i ∪
      (capSlots T H (Function.update x i false) i).biUnion
        (critPartners T H (Function.update x i false)) :=
  nonProd_vacant_mem hH hji hxj hN

/-- **At most `L_* m` choices of `a`.** -/
example {z : ι → Bool} {i : ι} (hcap : critCount T H (Function.update z i true) i ≤ Lstar H) :
    (capSlots T H z i).card ≤ Lstar H * H.edgeFinset.card :=
  card_capSlots_le hcap

/-- **The vacant count** on the partner event. -/
example {hE : H.edgeFinset.Nonempty} {q : Density} (hH : ∀ u, ∃ w, H.Adj u w) {κ : ℝ}
    (hκ : 0 ≤ κ) {x : ι → Bool} (hx : Legal T H x) (hG : PartnersGood T H κ x) (i : ι) :
    (((univ.erase i).filter fun j =>
        x j = false ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card : ℝ)
      ≤ (1 + Lstar H * H.edgeFinset.card) * κ :=
  card_nonProd_vacant_le hH hκ hx hG i

/-! ### The count -/

/-- **The count of the non-product slots.** -/
example {hE : H.edgeFinset.Nonempty} {q : Density} (hH : ∀ u, ∃ w, H.Adj u w) {κ : ℝ}
    (hκ : 0 ≤ κ) {x : ι → Bool} (hx : Legal T H x) (hG : PartnersGood T H κ x) (i : ι) :
    (((univ.erase i).filter fun j =>
        NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card : ℝ) ≤ pivotCount H κ :=
  card_nonProd_le hH hκ hx hG i

/-- **The weighted count** for weights at most `2`. -/
example {hE : H.edgeFinset.Nonempty} {q : Density} (hH : ∀ u, ∃ w, H.Adj u w) {κ : ℝ}
    (hκ : 0 ≤ κ) {x : ι → Bool} (hx : Legal T H x) (hG : PartnersGood T H κ x) (i : ι)
    {w : ι → ℝ} (hw2 : ∀ j, w j ≤ 2) :
    ∑ j ∈ univ.erase i,
        w j * (if NonProd (Extra.subCB T H hE (capFamily T H) q) i j x then 1 else 0)
      ≤ 2 * pivotCount H κ :=
  sum_weight_nonProd_le hH hκ hx hG i hw2

/-! ### The good event, `PivotBound` and `DegreeBound` -/

/-- **The failure probability of the good event**, for every extra family. -/
example (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H) (q : Density) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) :
    (Extra.negDist T H hE Fc q).probOf (fun x => ¬ PivotGood T H (partnerConst H c / q.p) q x)
      ≤ 2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3)
        + 2 * n * Real.exp (-(cTail * n * q.p)) :=
  Extra.negDist_probOf_not_pivotGood_le hE Fc q hn hc0 hc1 hp A hk

/-- **The `PivotBound` instance at the cap witnesses, on the partner event of E4.** -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    PivotBound (Extra.subCB T H hE (capFamily T H) q) (T.vertWeight U) (Fintype.card V * n)
      (PartnersGood T H (partnerConst H c / q.p))
      (2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3))
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  pivotBound_vertWeight_partnersGood T hE q hH hn hc0 hc1 hp hK A hk hU

/-- **What `PivotBound` records about `d`**: the weighted count on the event, `0 ≤ d ≤ w_max` and
`p d ≤ 2/5`; here `d = min(2 · pivotCount H (K_T/p), v n)`. -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) {U : Finset W} (hU : U.card ≤ Fintype.card V)
    (i : ι) (x : (Extra.negDist T H hE (capFamily T H) q).Supp)
    (hx : PartnersGood T H (partnerConst H c / q.p) x.1) :
    (∑ j ∈ univ.erase i, T.vertWeight U j *
        (if NonProd (Extra.subCB T H hE (capFamily T H) q) i j x.1 then 1 else 0)
      ≤ min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) ∧
    0 ≤ min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n) ∧
    min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)
      ≤ Fintype.card V * n ∧
    q.p * min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n) ≤ 2 / 5 :=
  let h := pivotBound_vertWeight_partnersGood T hE q hH hn hc0 hc1 hp hK A hk hU
  ⟨h.nonProd_le i x hx, h.d_nonneg, h.d_le, h.p_mul_d_le⟩

/-- **The instance on the partner event with failure probability `n^{−A}`.** -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 ≤ (n : ℝ) ^ 3)
    {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    PivotBound (Extra.subCB T H hE (capFamily T H) q) (T.vertWeight U) (Fintype.card V * n)
      (PartnersGood T H (partnerConst H c / q.p)) ((n : ℝ) ^ A)⁻¹
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  pivotBound_vertWeight_partnersGood_pow T hE q hH hn hc0 hc1 hp hK A hk hN hU

/-- **The `PivotBound` instance at the cap witnesses, on the good event with degrees.** -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    PivotBound (Extra.subCB T H hE (capFamily T H) q) (T.vertWeight U) (Fintype.card V * n)
      (PivotGood T H (partnerConst H c / q.p) q)
      (2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3)
        + 2 * n * Real.exp (-(cTail * n * q.p)))
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  pivotBound_vertWeight_capFamily T hE q hH hn hc0 hc1 hp hK A hk hU

/-- **The `PivotBound` instance with failure probability `n^{−A}`.** -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    PivotBound (Extra.subCB T H hE (capFamily T H) q) (T.vertWeight U) (Fintype.card V * n)
      (PivotGood T H (partnerConst H c / q.p) q) ((n : ℝ) ^ A)⁻¹
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  pivotBound_vertWeight_capFamily_pow T hE q hH hn hc0 hc1 hp hK A hk hN hD hU

/-- **`DegreeBound` on the good event**, for every extra family. -/
example (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H) (q : Density) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    DegreeBound (Extra.subCB T H hE Fc q) (T.vertWeight U) (Fintype.card V * n)
      (PivotGood T H (partnerConst H c / q.p) q)
      (2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3)
        + 2 * n * Real.exp (-(cTail * n * q.p)))
      (U.card * dThr n q) :=
  Extra.degreeBound_vertWeight_pivotGood hE Fc q hn hc0 hc1 hp A hk hU

/-! ### The star and forest hypotheses -/

/-- **The single-slot estimate under `StarPivotHyp`**, for every extra family. -/
example {A : Type} [Fintype A] [DecidableEq A] {hE : H.edgeFinset.Nonempty}
    {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
    {b d R : ℝ} (hS : Extra.StarPivotHyp T hE Fc q wmax G b d) (C : T.Copy H) (i : ι)
    (hR : 1 ≤ R) (g : JVec (Extra.negDist T H hE Fc q).Supp A) :
    jNormSq ((Extra.negDist T H hE Fc q).condDiff i * (Extra.copyAvg T hE Fc q R C * g))
      ≤ 4 * jNormSq (Extra.copyAvg T hE Fc q R C * ((Extra.negDist T H hE Fc q).condDiff i * g))
        + q.p / R * jNormSq g
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (Extra.negDist T H hE Fc q).infNormSq g :=
  Extra.copyAvg_move_pivot hS C i hR g

/-- **The star hypotheses at the critical density, on the partner event.** -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3) :
    Extra.StarPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PartnersGood T H (partnerConst H c / q.p)) ((n : ℝ) ^ A)⁻¹
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  starPivotHyp_partnersGood_pow T hE q hH hn hc0 hc1 hp hK A hk hN

/-- **The forest hypotheses at the critical density, on the partner event** (no degree
threshold: the degree event is separate). -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3) :
    Extra.ForestPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PartnersGood T H (partnerConst H c / q.p)) (fun x => ∀ w, T.degIn x w ≤ dThr n q)
      ((n : ℝ) ^ A)⁻¹ (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) :=
  forestPivotHyp_partnersGood_pow T hE q hH hn hc0 hc1 hp hK A hk hN

/-- **The star hypotheses at the critical density, on the good event with degrees.** -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    Extra.StarPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PivotGood T H (partnerConst H c / q.p) q) ((n : ℝ) ^ A)⁻¹
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  starPivotHyp_capFamily_pow T hE q hH hn hc0 hc1 hp hK A hk hN hD

/-- **The forest hypotheses at the critical density, on the good event with degrees.** -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    Extra.ForestPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PivotGood T H (partnerConst H c / q.p) q) (fun x => ∀ w, T.degIn x w ≤ dThr n q)
      ((n : ℝ) ^ A)⁻¹ (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) :=
  forestPivotHyp_capFamily_pow T hE q hH hn hc0 hc1 hp hK A hk hN hD

end General

/-! ## The regression at the empty family -/

section Regression

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
  {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop}
  [DecidablePred G] [DecidablePred G'] {b b' d Λ : ℝ}

/-- At `Fc = ∅` the star hypotheses are E3's, by definition. -/
example : Extra.StarPivotHyp T hE ∅ q wmax G b d ↔ StarPivotHyp T hE q wmax G b d := Iff.rfl

example : Extra.ForestPivotHyp T hE ∅ q wmax G G' b b' d Λ ↔
    ForestPivotHyp T hE q wmax G G' b b' d Λ :=
  Extra.forestPivotHyp_empty_iff

/-- At `Fc = ∅` the bridge from `StarHyp` gives E3's star hypotheses, as `StarHyp.toPivot`. -/
example (hS : StarHyp T hE q wmax G b d) : StarPivotHyp T hE q wmax G b d :=
  Extra.StarHyp.toPivot (hE := hE) (Fc := ∅) hS

/-- At `Fc = ∅` the bridge from `ForestHyp` gives E3's forest hypotheses. -/
example (hF : ForestHyp T hE q wmax G G' b b' d Λ) : ForestPivotHyp T hE q wmax G G' b b' d Λ :=
  Extra.forestPivotHyp_empty_iff.1 (Extra.ForestHyp.toPivot (hE := hE) (Fc := ∅) hF)

/-- At `Fc = ∅` the single-slot estimate is E3's `copyAvg_move_pivot`. -/
example {A : Type} [Fintype A] [DecidableEq A] {R : ℝ} (hS : StarPivotHyp T hE q wmax G b d)
    (C : T.Copy H) (i : ι) (hR : 1 ≤ R) (g : JVec (negDist T H hE q).Supp A) :
    jNormSq ((negDist T H hE q).condDiff i * (copyAvg T hE q R C * g))
      ≤ 4 * jNormSq (copyAvg T hE q R C * ((negDist T H hE q).condDiff i * g))
        + q.p / R * jNormSq g
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE q).infNormSq g :=
  Extra.copyAvg_move_pivot (hE := hE) (Fc := ∅) hS C i hR g

end Regression

/-! ## The hypotheses can be met -/

section Thresholds

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {n : ℕ}

/-- **A constant** `c ∈ (0, 1]` with `pivotConst H c ≤ 2/5`; `pivotConst` is linear in `c`. -/
example : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ pivotConst H c ≤ 2 / 5 := exists_pivotConst_le

example (c : ℝ) : pivotConst H c = c * pivotConst H 1 := pivotConst_eq_mul c

/-- **E4's moment threshold** at the order `momentOrder (A + v) n`, by `moment_threshold_order`
at `A + v`, for every `n ≥ 2^{k₀}`. -/
example (hE : H.edgeFinset.Nonempty) (A e k₀ : ℕ) (hk₀ : 1 ≤ k₀) (he : 2 * e ≤ k₀)
    (h0 : (Fintype.card V * (A + Fintype.card V + 3) * k₀) ^ e ≤ 2 ^ (k₀ - 1))
    (hn : 2 ^ k₀ ≤ n) (hve : (Fintype.card V : ℝ) ≤ criticalGap H * e) :
    ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H :=
  moment_threshold_order (le_trans (by norm_num) (two_le_card_of_edgeFinset_nonempty hE)) hk₀ he
    h0 hn criticalGap_pos.le hve

/-- **The threshold `2^{m+v+1} m² ≤ n³`** holds for every `n ≥ 2^{m+v+1} m²`. -/
example (hn : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2 ≤ n) :
    (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2 ≤ (n : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simpa using hn
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    calc (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2 ≤ n := hn
      _ = n * 1 * 1 := by ring
      _ ≤ n * n * n := by gcongr
      _ = (n : ℝ) ^ 3 := by ring

/-- **The threshold `2^{m+v} m² ≤ n³`** of the partner forms follows from that of the joint
forms. -/
example (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3) :
    (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 ≤ (n : ℝ) ^ 3 := by
  have e : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2
      = 2 * ((2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2) := by ring
  have : (0 : ℝ) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 := by
    positivity
  linarith

/-- **The degree threshold** at `p = c n^{−θ_P}`: `(A + 1) log n + log 4 ≤ np` once
`(A + 1)/ρ + 3 ≤ c n^ρ` with `ρ = (1 − θ_P)/2 > 0`, by `degree_threshold_d` at degree `e = 2`
with `κ = √c`; `np = c n^{1−θ_P} = (√c n^ρ)²`. For fixed `c > 0` and `A` it holds for large `n`. -/
example (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (hθ : thetaP H < 1) (q : Density)
    (hq : q.p = c * (n : ℝ) ^ (-thetaP H)) (A : ℕ)
    (h : ((A : ℝ) + 1) / ((1 - thetaP H) / 2) + 3 ≤ c * (n : ℝ) ^ ((1 - thetaP H) / 2)) :
    (A + 1) * Real.log n + Real.log 4 ≤ n * q.p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ : 0 < (1 - thetaP H) / 2 := by linarith
  have key := degree_threshold_d (κ := √c) hρ hn (A := A) (e := 2) (by norm_num)
    (by rwa [Real.sq_sqrt hc.le, show 2 - 1 = 1 from rfl, pow_one])
  have e1 : (√c * (n : ℝ) ^ ((1 - thetaP H) / 2)) ^ 2 = c * (n : ℝ) ^ (1 - thetaP H) := by
    rw [mul_pow, Real.sq_sqrt hc.le, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have e2 : (n : ℝ) * q.p = c * (n : ℝ) ^ (1 - thetaP H) := by
    rw [hq, Real.rpow_sub hn0, Real.rpow_one, Real.rpow_neg hn0.le]
    field_simp
  rw [e2, ← e1]
  exact_mod_cast key

end Thresholds

/-! ## Two squares sharing an edge -/

section TwoSquares

/-- The hypothesis `hH` of the vacant case, from `EndpointHyp`. -/
example : ∀ u, ∃ w, squaresSharingEdge.Adj u w :=
  endpointHyp_squaresSharingEdge.noIsolated

/-- **The constants for two squares sharing an edge** (`m = 7`, `v = 6`, `L_* = 128`):
`pivotCount = 903 + 897 κ` and `pivotConst = (1806 + 1794 · 2^{34} · 3^6 · 49) c`. -/
example (κ c : ℝ) :
    pivotCount squaresSharingEdge κ = 903 + 897 * κ ∧
      pivotConst squaresSharingEdge c = (1806 + 1794 * (2 ^ 34 * 3 ^ 6 * 49)) * c := by
  have hm := card_edgeFinset_squaresSharingEdge
  have hL : Lstar squaresSharingEdge = 2 ^ 7 := by rw [Lstar, hm]
  have hv : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  refine ⟨?_, ?_⟩
  · rw [pivotCount, hm, hL]
    push_cast
    ring
  · rw [pivotConst, partnerConst, completionConst, hm, hv, hL]
    push_cast
    ring

end TwoSquares

/-! ## The two good events differ

The instance on the partner event (`pivotBound_vertWeight_partnersGood`) is not a weakening of the
one on the good event with degrees: the degree cut removes inputs of positive mass that the partner
event keeps. The example, for `K₃,₃` in the square host, is the round-1 auditor's. -/

namespace EndpointMultiplicitiesTest

open QuantumQueryProblems.FourCycle (star card_star mem_star_inl)

variable {n : ℕ}

/-- A single full row `u` of the square host. -/
def row (u : Fin n) (k : Fin n × Fin n) : Bool := decide (k.1 = u)

/-- A copy of `K₃,₃` has `9` slots and at most `6` vertices, so at most `6` of its slots lie in one
row (their column endpoints are distinct): even with two further slots it is not present. -/
theorem missing_three (u : Fin n) {S : Finset (Fin n × Fin n)}
    (hS : S ∈ (Host.square n).slotCopies K33) (i j : Fin n × Fin n) :
    ¬ ∀ k ∈ S, k ≠ i → k ≠ j → row u k = true := by
  intro hp
  let R := S \ {i, j}
  have hr : ∀ k ∈ R, k.1 = u := by
    intro k hk
    obtain ⟨hk, h⟩ := mem_sdiff.mp hk
    simp only [mem_insert, mem_singleton, not_or] at h
    exact of_decide_eq_true (hp k hk h.1 h.2)
  have hin : R.card ≤ ((Host.square n).verts S).card := by
    refine card_le_card_of_injOn (fun k => Sum.inr k.2) ?_ ?_
    · intro k hk
      exact (Host.square n).mem_verts.mpr ⟨k, (mem_sdiff.mp hk).1, Sym2.mem_mk_right _ _⟩
    · intro k hk l hl e
      exact Prod.ext ((hr k hk).trans (hr l hl).symm) (Sum.inr.inj e)
  have hb : R.card ≤ 6 := by simpa using hin.trans (Host.card_verts_le hS)
  have hi : (S ∩ {i, j}).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (by simpa using card_insert_le i {j})
  have hs := card_sdiff_add_card_inter S {i, j}
  rw [Host.card_of_mem_slotCopies hS, card_edgeFinset_K33] at hs
  change R.card + _ = 9 at hs
  omega

/-- For `K₃,₃` (strictly balanced, so `OverlapHyp` holds at `θ_P`) the critical copies with at least
two slots are the copies. -/
theorem large_critical {S : Finset (Fin n × Fin n)}
    (hS : S ∈ critCopies (Host.square n) K33) (h2 : 2 ≤ S.card) :
    S ∈ (Host.square n).slotCopies K33 := by
  have ho : OverlapHyp K33 (thetaP K33) := by
    rw [interpHyp_K33.thetaP_eq]
    exact interpHyp_K33.overlapHyp
  obtain ⟨P, hP, hc⟩ := mem_critCopies.1 hS
  have hle : S.card ≤ P.card := by
    rw [Host.card_of_mem_slotCopies hc, card_edgeFinset_edgeGraph (not_isDiag_of_subset hP.1)]
  rw [(overlapHyp_thetaP_iff interpHyp_K33.noIsolated).mp ho _ hP (h2.trans hle),
    (Host.square n).slotCopies_edgeGraph_edgeFinset interpHyp_K33.noIsolated] at hc
  exact hc

/-- **The events differ**: for `n ≥ 2` and `p ≤ 1/8`, a full row has positive mass under the law
conditioned on legality, lies in the partner event at every level `κ ≥ 0`, and is not in the good
event with degrees (its row vertex has degree `n > ⌈4np⌉`). -/
theorem separation (hn : 2 ≤ n) (u : Fin n) (q : Density) (hp : q.p ≤ 1 / 8)
    (hE : K33.edgeFinset.Nonempty) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < (Extra.negDist (Host.square n) K33 hE (capFamily (Host.square n) K33) q).mass (row u) ∧
    PartnersGood (Host.square n) K33 κ (row u) ∧
    ¬ PivotGood (Host.square n) K33 κ q (row u) := by
  have hmiss : ∀ S ∈ (Host.square n).slotCopies K33, ¬ Present S (row u) :=
    fun _ hS hP => missing_three u hS (u, u) (u, u) (fun k hk _ _ => hP k hk)
  refine ⟨(mass_pos_negDist_capFamily_iff hE q).2 ⟨hmiss, ?_⟩, ?_, ?_⟩
  · intro a
    refine le_trans ?_ (one_le_Lstar (H := K33))
    unfold critCount
    apply card_le_one.mpr
    have singleton : ∀ S ∈ (critCopiesAt (Host.square n) K33 a).filter (Present · (row u)),
        S = {a} := by
      intro S hS
      obtain ⟨hc, hP⟩ := mem_filter.mp hS
      obtain ⟨hk, ha⟩ := mem_critCopiesAt.mp hc
      have hs : S.card < 2 := lt_of_not_ge fun h => hmiss _ (large_critical hk h) hP
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
        (by rw [card_singleton]; omega)).symm
    exact fun a ha b hb => (singleton a ha).trans (singleton b hb).symm
  · intro y hy i _
    have he : critPartners (Host.square n) K33 y i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hne, S, hS, hi, hj, hr⟩ := mem_critPartners.mp hj
      have h2 : 2 ≤ S.card := by
        have hs : ({j, i} : Finset _ ) ⊆ S := insert_subset hj (singleton_subset_iff.mpr hi)
        simpa [hne] using card_le_card hs
      apply missing_three u (large_critical hS h2) i j
      intro k hk hki hkj
      have h := hy k
      rw [hr k hk hki hkj] at h
      exact top_le_iff.mp h
    simpa only [he, card_empty, Nat.cast_zero] using hκ
  · intro h
    have hg := h.2 (Sum.inl u)
    have he : (Host.square n).degIn (row u) (Sum.inl u) = n := by
      rw [Host.degIn, Host.square_star, filter_true_of_mem, card_star]
      intro k hk
      exact decide_eq_true (mem_star_inl.mp hk)
    have hD : dThr n q ≤ n - 1 := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n)]
    omega

end EndpointMultiplicitiesTest
