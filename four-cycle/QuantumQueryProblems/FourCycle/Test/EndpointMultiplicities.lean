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
  the critical density;
* **the regression**: at the empty family the new star and forest hypotheses are those of E3
  (`Subgraph.Pivot`), and the bridges from `StarHyp` and `ForestHyp` agree with E3's;
* **the hypotheses can be met**: a constant `c ∈ (0, 1]` with `pivotConst H c ≤ 2/5`, E4's moment
  threshold by `moment_threshold_order` at `A + v`, the threshold `2^{m+v+1} m² ≤ n³` for
  `n ≥ 2^{m+v+1} m²`, the degree threshold `(A + 1) log n + log 4 ≤ np` at `p = c n^{−θ_P}` by
  `degree_threshold_d` (it needs `θ_P < 1`), and no isolated vertex under `EndpointHyp`;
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

/-- **The `PivotBound` instance at the cap witnesses.** -/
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

/-- **The star hypotheses at the critical density.** -/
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

/-- **The forest hypotheses at the critical density.** -/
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
  endpointHyp_squaresSharingEdge.exists_adj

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
