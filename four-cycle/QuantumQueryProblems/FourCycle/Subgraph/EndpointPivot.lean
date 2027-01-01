import QuantumQueryProblems.FourCycle.Subgraph.EndpointTails
import QuantumQueryProblems.FourCycle.Subgraph.Pivot

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the interaction multiplicities at the critical density

Milestone E5 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`, from the page "At the critical
planting density" of the working notes `cyclic-patterns.tex` (label `critical`, subhead "The cap
can create additional interactions"): under the negative law conditioned on legality, on one good
event, every slot `i` has at most `O(1/p)` slots `j` with `Λᵢⱼ = 1`, where `Λᵢⱼ` is the
three-setting event of the notes, the non-product indicator `Nᵢⱼ = Quadratic.NonProd` of
milestone E3. This is the hypothesis `Quadratic.PivotBound` with `p d ≤ 2/5`, which replaces
`InteractionBound` at the critical density (`Quadratic.Pivot` explains why the count of
`CondBern.Interact` is too large there).

Throughout, `m = |E(H)|`, `v = |V|`, `θ_P = thetaP H`, `L_* = Lstar H = 2^m` (milestone E0),
the critical copies, the legal event, the cap witnesses `capFamily T H` and the witness lemma
`exists_witness_of_not_legal` are those of milestone E1b, and the partners
`T_a(y) = critPartners T H y a`, the partner event `PartnersGood` and its tail are those of
milestone E4. The law is `μ = Extra.subCB T H hE (capFamily T H) q`, whose allowed inputs are the
legal ones (`avoids_subCB_capFamily_iff`).

## The three settings

`nonProd_capFamily_iff`: `Nᵢⱼ(x)` holds for `μ` exactly when, with `x` read outside `{i, j}`,
the single insertions `10` and `01` are legal and the double insertion `11` is not. It depends
only on the coordinates outside `{i, j}`, so the occupancy of `i` in `x` plays no role.

## The occupied case (`card_nonProd_occupied_le`)

*Every new violation has a witness of at most `(L + 1)m` edges, so the occupied pivotal bound on
page 3 still holds with a constant.* If `j` is present in `x`, the setting `11` is `x + i`, and
`10` is `x + i − j`. If some occupied `j` has `Nᵢⱼ(x)`, then `x + i` is illegal; fix one present
minimal illegal support `S` of `x + i` (the witness lemma; it depends on `x` and `i` only). Every
occupied `j` with `Nᵢⱼ(x)` lies in `S`, since otherwise `S` is present in the legal `x + i − j`.
So there are at most `(L_* + 1) m` of them, with no probabilistic input.

## The vacant case (`nonProd_vacant_mem`, `card_capSlots_le`, `card_nonProd_vacant_le`)

*For a vacant interacting `j`, put `z = x ∖ {i}`. Both `z + i, z + j` are legal and `z + i + j`
is illegal. If a critical copy contains `i, j` there, then `j ∈ T_i(x)`. Otherwise some cap at
`a ≠ i, j` fails. One counted copy must contain `i` and another `j`. The former lies in `z + i`,
giving at most `Lm` choices of `a`. The latter puts `j ∈ T_a(x)` since `a ∈ x`.* In Lean, with
`z = Function.update x i false` (`z + i = Function.update z i true`):

* if `z + i + j` contains a present copy of `H` (a critical copy, as `H` has no isolated vertex)
  or a present critical copy through `i` and `j`, then `j ∈ T_i(z)`;
* otherwise some slot `a` has more than `L_*` present critical copies in `z + i + j`, and at most
  `L_*` in each of `z + i` and `z + j`; so one of them, `S_i`, contains `i` and not `j` and is
  present in `z + i`, and another, `S_j`, contains `j` and not `i`. Then `a` lies in
  `capSlots T H z i`, the union of the present critical copies through `i` in `z + i`, and
  `j ∈ T_a(z)`.

`capSlots T H z i` has at most `L_* m` slots when the cap at `i` holds in `z + i`
(`card_capSlots_le`). The partner event of E4 is read at `y = z ≤ x`: at `a = i` with `z + i`
legal (the setting `10` of any vacant `j` with `Nᵢⱼ`), and at `a ≠ i` in `capSlots`, where `a` is
present in `z` and `z + a = z` is legal. So on `PartnersGood T H κ x` the vacant `j` with
`Nᵢⱼ(x)` number at most `κ + L_* m κ` (`card_nonProd_vacant_le`).

## The count, the good event and `PivotBound`

* `card_nonProd_le`: at a legal `x` in `PartnersGood T H κ x`, for every slot `i`,
  `#{j ≠ i : Nᵢⱼ(x)} ≤ pivotCount H κ = (L_* + 1) m + (1 + L_* m) κ`; with weights at most `2`
  (such as the star weights `vertWeight U`) the weighted count is at most `2 · pivotCount H κ`
  (`sum_weight_nonProd_le`).
* `PivotGood T H κ q x`: the partner event at level `κ` and every vertex degree at most
  `D = dThr n q = ⌈4np⌉`. At `κ = K_T/p` (`K_T = partnerConst H c`) it fails under
  `Extra.negDist T H hE Fc q`, for every extra family, with probability at most
  `2^{m+v} m² / n^{A+3} + 2n e^{−c₀ np}` (`Extra.negDist_probOf_not_pivotGood_le`: E4's partner
  tail at the moment order `momentOrder (A + v) n` and the degree tail, both by domination).
* **The `PivotBound` instance on the partner event** (`pivotBound_vertWeight_partnersGood`, the
  form the brief asks for). For every set `U` of at most `v` host vertices, the star weights
  `vertWeight U` satisfy `PivotBound` for `μ = Extra.subCB T H hE (capFamily T H) q` with total
  weight at most `v n` (an upper bound: the empty set has total weight `0`), the event
  `PartnersGood T H (K_T/p)` of E4, E4's failure bound `2^{m+v} m² / n^{A+3}` and
  `d = min(2 · pivotCount H (K_T/p), v n)`. So `PivotBound` records the weighted count
  `∑_{j ≠ i} wⱼ Nᵢⱼ(x) ≤ d` on the event, `0 ≤ d ≤ v n`, and
  `p d ≤ 2((L_* + 1) m p + (1 + L_* m) K_T) ≤ pivotConst H c ≤ 2/5`, with
  `pivotConst H c = 2((L_* + 1) m c + (1 + L_* m) K_T)`, linear in `c`, and `p ≤ c` because
  `θ_P ≥ 0` (`thetaP_nonneg`); `pivotConst H c = c · pivotConst H 1` (`pivotConst_eq_mul`), so
  a `c ∈ (0, 1]` with `pivotConst H c ≤ 2/5` exists (`exists_pivotConst_le`). The hypotheses: `H`
  has an edge and no isolated vertex (from `EndpointHyp` by `EndpointHyp.noIsolated`), `n ≥ 1`,
  `0 ≤ c ≤ 1`, `p ≤ c n^{−θ_P}`, `pivotConst H c ≤ 2/5`, and E4's moment threshold
  `(v · momentOrder (A + v) n)^v ≤ n^γ`, `γ = criticalGap H`.
  `pivotBound_vertWeight_partnersGood_pow` has failure bound `n^{−A}` under the further threshold
  `2^{m+v} m² ≤ n³`.
* **On the good event with degrees** (`pivotBound_vertWeight_capFamily`, with the smaller event
  `PivotGood` and the failure bound `2^{m+v} m² / n^{A+3} + 2n e^{−c₀ np}`), for consumers that
  want the count and the degree event of (6) on one event; `pivotBound_vertWeight_capFamily_pow`
  has failure bound `n^{−A}` under the thresholds `2^{m+v+1} m² ≤ n³` and
  `(A + 1) log n + log 4 ≤ np`. The moment threshold and the `n³` thresholds hold for all large
  `n` at fixed `A`; the degree threshold needs a lower bound on the density as well: it holds for
  all large `n` at `p = c n^{−θ_P}` with fixed `c > 0` and `θ_P < 1` (the driver derives it there),
  but not under `p ≤ c n^{−θ_P}` alone.
* **`DegreeBound` on the same event** (`Extra.degreeBound_vertWeight_pivotGood`, the form of
  `degreeBound_vertWeight_good` of `Subgraph.TwoSlot`): for every extra family, the star weights
  (total weight at most `v n`) with the event `PivotGood`, its failure bound and the occupancy
  `|U| D`.

## The star and forest hypotheses at the cap witnesses

`Subgraph.Pivot` (milestone E3) states `StarPivotHyp` and `ForestPivotHyp` for the law of copies
(`Fc = ∅`). Here they are stated for any extra family (`Extra.StarPivotHyp`,
`Extra.ForestPivotHyp`, with the basic facts `StarPivotHyp.copy`, `StarPivotHyp.b_nonneg`,
`ForestPivotHyp.pivot`, the bridges `Extra.StarHyp.toPivot` and `Extra.ForestHyp.toPivot`, and the
single-slot estimate `Extra.copyAvg_move_pivot`, S4's `copyAvg_move` under `StarPivotHyp`); at
`Fc = ∅` they are E3's (`Extra.starPivotHyp_empty_iff`, `Extra.forestPivotHyp_empty_iff`). The
producers at `Fc = capFamily T H` are `starPivotHyp_partnersGood_pow` and
`forestPivotHyp_partnersGood_pow` on the partner event (the forest form with S3's separate degree
event, `Λ = v ⌈4np⌉`, so without a degree threshold), and `starPivotHyp_capFamily_pow` and
`forestPivotHyp_capFamily_pow` on `PivotGood`.
-/

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Quadratic (PivotBound NonProd fibrePt fibrePt_apply_left
  fibrePt_apply_right fibrePt_apply_of_ne fibrePt_congr)
open scoped Matrix MatrixOrder ComplexOrder

namespace QuantumQueryProblems.FourCycle.Subgraph

open Host

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-! ## Small facts -/

section Small

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **The planting parameter is nonnegative**: each overlap ratio `(v − v(J))/(m − |J|)` of a
nonempty proper edge set is, and `θ_P = 0` when there is none. -/
theorem thetaP_nonneg : 0 ≤ thetaP H := by
  unfold thetaP
  split_ifs with h
  · obtain ⟨J, hJ⟩ := h
    refine le_trans ?_ (le_sup' (overlapRatio H) hJ)
    obtain ⟨hs, -⟩ := mem_properEdgeSets.1 hJ
    unfold overlapRatio
    refine div_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 ?_)
    · exact_mod_cast card_le_univ _
    · exact_mod_cast (card_lt_card hs).le
  · exact le_rfl

/-- At `n ≥ 1`, a density `p ≤ c n^{−θ_P}` is at most `c`. -/
theorem le_of_le_mul_rpow_thetaP (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) : p ≤ c := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (-thetaP H) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.2 thetaP_nonneg)
  calc p ≤ c * (n : ℝ) ^ (-thetaP H) := hp
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left h1 hc0
    _ = c := mul_one c

end Small

/-- Clearing a slot gives a smaller input. -/
private lemma update_false_le (x : ι → Bool) (i : ι) : Function.update x i false ≤ x := by
  intro k
  by_cases h : k = i
  · subst h
    rw [Function.update_self]
    exact Bool.false_le _
  · rw [Function.update_of_ne h]

/-- Below in the pointwise order, a set slot of the smaller input is set in the larger one. -/
private lemma imp_of_le {y x : ι → Bool} (h : y ≤ x) : ∀ k, y k = true → x k = true := by
  intro k hk
  have := h k
  rw [hk] at this
  exact top_le_iff.mp this

/-- A present set stays present in a larger input. -/
private lemma present_mono {S : Finset ι} {y x : ι → Bool} (h : ∀ k, y k = true → x k = true)
    (hS : Present S y) : Present S x :=
  fun k hk => h k (hS k hk)

/-- A present minimal illegal support makes the input illegal. -/
private lemma not_legal_of_mem_legalFamily {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {S : Finset ι} (hS : S ∈ legalFamily T H) {x : ι → Bool}
    (hP : Present S x) : ¬ Legal T H x := fun h =>
  (avoids_iff_forall_not_present.1 (avoids_legalFamily_iff.2 h)) S hS hP

/-! ## The three settings at the cap witnesses -/

section Settings

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density}

/-- **The three-setting event at the cap witnesses**: `Nᵢⱼ(x)` holds for the law conditioned on
legality exactly when the single insertions are legal and the double insertion is not. -/
theorem nonProd_capFamily_iff {i j : ι} {x : ι → Bool} :
    NonProd (Extra.subCB T H hE (capFamily T H) q) i j x ↔
      Legal T H (fibrePt i j x true false) ∧ Legal T H (fibrePt i j x false true) ∧
        ¬ Legal T H (fibrePt i j x true true) := by
  simp only [NonProd, avoids_subCB_capFamily_iff]

end Settings

/-! ## The occupied case -/

section Occupied

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density}

/-- At an occupied `j`, the double insertion is the insertion of `i` alone. -/
private lemma fibrePt_true_true_of_true {i j : ι} (hji : j ≠ i) {x : ι → Bool} (hxj : x j = true) :
    fibrePt i j x true true = Function.update x i true := by
  unfold fibrePt
  refine Function.update_eq_self_iff.2 ?_
  rw [Function.update_of_ne hji, hxj]

/-- **The occupied case** (the notes' "occupied pivotal bound ... still holds with a constant"):
the slots `j ≠ i` present in `x` with `Nᵢⱼ(x)` all lie in one present minimal illegal support of
`x + i`, so there are at most `(L_* + 1) m` of them. No hypothesis on `x` is needed. -/
theorem card_nonProd_occupied_le (i : ι) (x : ι → Bool) :
    ((univ.erase i).filter fun j =>
        x j = true ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card
      ≤ (Lstar H + 1) * H.edgeFinset.card := by
  by_cases hleg : Legal T H (Function.update x i true)
  · rw [card_eq_zero.2]
    · exact Nat.zero_le _
    refine filter_eq_empty_iff.2 fun j hj h => ?_
    obtain ⟨hxj, hN⟩ := h
    have hji := ne_of_mem_erase hj
    rw [nonProd_capFamily_iff, fibrePt_true_true_of_true hji hxj] at hN
    exact hN.2.2 hleg
  · obtain ⟨S, hS, hP, hcard⟩ := exists_witness_of_not_legal hleg
    refine le_trans (card_le_card fun j hj => ?_) hcard
    obtain ⟨hj, hxj, hN⟩ := mem_filter.1 hj
    have hji := ne_of_mem_erase hj
    rw [nonProd_capFamily_iff] at hN
    by_contra hjS
    refine not_legal_of_mem_legalFamily hS (fun k hk => ?_) hN.1
    have hkj : k ≠ j := fun h => hjS (h ▸ hk)
    unfold fibrePt
    rw [Function.update_of_ne hkj]
    exact hP k hk

end Occupied

/-! ## The vacant case -/

section Vacant

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The candidates for a failing cap**: the slots of the critical copies through `i` that are
present in `z + i`. In the vacant case, the slot `a` of the failing cap lies here. -/
noncomputable def capSlots (z : ι → Bool) (i : ι) : Finset ι :=
  ((critCopiesAt T H i).filter (Present · (Function.update z i true))).biUnion id

variable {T H}

theorem mem_capSlots {z : ι → Bool} {i a : ι} :
    a ∈ capSlots T H z i ↔
      ∃ S ∈ critCopies T H, i ∈ S ∧ Present S (Function.update z i true) ∧ a ∈ S := by
  simp only [capSlots, mem_biUnion, mem_filter, mem_critCopiesAt, id]
  constructor
  · rintro ⟨S, ⟨⟨hS, hi⟩, hP⟩, ha⟩
    exact ⟨S, hS, hi, hP, ha⟩
  · rintro ⟨S, hS, hi, hP, ha⟩
    exact ⟨S, ⟨⟨hS, hi⟩, hP⟩, ha⟩

/-- **At most `L_* m` choices of `a`**: if at most `L_*` critical copies through `i` are present in
`z + i`, their slots number at most `L_* m`. -/
theorem card_capSlots_le {z : ι → Bool} {i : ι}
    (hcap : critCount T H (Function.update z i true) i ≤ Lstar H) :
    (capSlots T H z i).card ≤ Lstar H * H.edgeFinset.card := by
  calc (capSlots T H z i).card
      ≤ ∑ S ∈ (critCopiesAt T H i).filter (Present · (Function.update z i true)), (id S).card :=
        card_biUnion_le
    _ ≤ ((critCopiesAt T H i).filter (Present · (Function.update z i true))).card
          • H.edgeFinset.card :=
        sum_le_card_nsmul _ _ _ fun S hS =>
          card_le_of_mem_critCopies (mem_critCopiesAt.1 (mem_filter.1 hS).1).1
    _ = critCount T H (Function.update z i true) i * H.edgeFinset.card := by
        rw [smul_eq_mul, critCount]
    _ ≤ Lstar H * H.edgeFinset.card := Nat.mul_le_mul_right _ hcap

variable {hE : H.edgeFinset.Nonempty} {q : Density}

/-- **The vacant case** (the notes' "For a vacant interacting `j`, put `z = x ∖ {i}`"): for a slot
`j ≠ i` absent from `x` with `Nᵢⱼ(x)`, and `z = x` with `i` cleared, either `j ∈ T_i(z)`, or
`j ∈ T_a(z)` for a slot `a` of `capSlots T H z i`. Needs `H` without isolated vertices (so that
every copy of `H` is a critical copy). -/
theorem nonProd_vacant_mem (hH : ∀ u, ∃ w, H.Adj u w) {i j : ι} (hji : j ≠ i) {x : ι → Bool}
    (hxj : x j = false) (hN : NonProd (Extra.subCB T H hE (capFamily T H) q) i j x) :
    j ∈ critPartners T H (Function.update x i false) i ∪
      (capSlots T H (Function.update x i false) i).biUnion
        (critPartners T H (Function.update x i false)) := by
  set z := Function.update x i false with hz
  have hzx : ∀ k, k ≠ i → k ≠ j → x k = z k := fun k hki _ => by
    rw [hz, Function.update_of_ne hki]
  have hzi : z i = false := by rw [hz, Function.update_self]
  rw [nonProd_capFamily_iff] at hN
  simp only [fibrePt_congr hzx] at hN
  obtain ⟨h10, h01, h11⟩ := hN
  -- Values of the three settings.
  have v11 : ∀ k, k ≠ i → k ≠ j → fibrePt i j z true true k = true → z k = true :=
    fun k hki hkj h => by rwa [fibrePt_apply_of_ne hki hkj] at h
  have v10 : ∀ k, k ≠ j → fibrePt i j z true true k = true → fibrePt i j z true false k = true :=
    fun k hkj h => by
      by_cases hki : k = i
      · subst hki
        exact fibrePt_apply_left hji.symm _ _ _
      · rw [fibrePt_apply_of_ne hki hkj] at h ⊢
        exact h
  have v01 : ∀ k, k ≠ i → fibrePt i j z true true k = true → fibrePt i j z false true k = true :=
    fun k hki h => by
      by_cases hkj : k = j
      · subst hkj
        exact fibrePt_apply_right _ _ _
      · rw [fibrePt_apply_of_ne hki hkj] at h ⊢
        exact h
  -- A present critical copy through `i` and `j` gives `j ∈ T_i(z)`.
  have hboth : ∀ S ∈ critCopies T H, Present S (fibrePt i j z true true) → i ∈ S → j ∈ S →
      j ∈ critPartners T H z i := fun S hS hP hi hj =>
    mem_critPartners.2 ⟨hji, S, hS, hi, hj, fun k hk hki hkj => v11 k hki hkj (hP k hk)⟩
  -- A present set of the double insertion without `j` is present in `10`, without `i` in `01`.
  have p10 : ∀ S : Finset ι, Present S (fibrePt i j z true true) → j ∉ S →
      Present S (fibrePt i j z true false) := fun S hP hj k hk =>
    v10 k (fun h => hj (h ▸ hk)) (hP k hk)
  have p01 : ∀ S : Finset ι, Present S (fibrePt i j z true true) → i ∉ S →
      Present S (fibrePt i j z false true) := fun S hP hi k hk =>
    v01 k (fun h => hi (h ▸ hk)) (hP k hk)
  rw [Legal, not_and_or] at h11
  rcases h11 with h | h
  · -- A copy of `H` is present in the double insertion.
    push Not at h
    obtain ⟨C, hC, hP⟩ := h
    refine mem_union_left _ (hboth C (slotCopies_subset_critCopies hE hH hC) hP ?_ ?_)
    · by_contra hi
      exact h01.1 C hC (p01 C hP hi)
    · by_contra hj
      exact h10.1 C hC (p10 C hP hj)
  · -- Some cap fails in the double insertion.
    push Not at h
    obtain ⟨a, ha⟩ := h
    by_cases hb : ∃ S ∈ critCopies T H, Present S (fibrePt i j z true true) ∧ i ∈ S ∧ j ∈ S
    · obtain ⟨S, hS, hP, hi, hj⟩ := hb
      exact mem_union_left _ (hboth S hS hP hi hj)
    push Not at hb
    refine mem_union_right _ (mem_biUnion.2 ?_)
    -- A counted copy at `a` not present in `10`: it contains `j`, not `i`.
    obtain ⟨Sj, hSj, hSj10⟩ := exists_mem_notMem_of_card_lt_card
      (show ((critCopiesAt T H a).filter (Present · (fibrePt i j z true false))).card
          < ((critCopiesAt T H a).filter (Present · (fibrePt i j z true true))).card from
        lt_of_le_of_lt (h10.2 a) ha)
    obtain ⟨hSja, hSjP⟩ := mem_filter.1 hSj
    obtain ⟨hSjc, haSj⟩ := mem_critCopiesAt.1 hSja
    have hjSj : j ∈ Sj := by
      by_contra hj
      exact hSj10 (mem_filter.2 ⟨hSja, p10 Sj hSjP hj⟩)
    have hiSj : i ∉ Sj := fun hi => hb Sj hSjc hSjP hi hjSj
    -- A counted copy at `a` not present in `01`: it contains `i`, not `j`.
    obtain ⟨Si, hSi, hSi01⟩ := exists_mem_notMem_of_card_lt_card
      (show ((critCopiesAt T H a).filter (Present · (fibrePt i j z false true))).card
          < ((critCopiesAt T H a).filter (Present · (fibrePt i j z true true))).card from
        lt_of_le_of_lt (h01.2 a) ha)
    obtain ⟨hSia, hSiP⟩ := mem_filter.1 hSi
    obtain ⟨hSic, haSi⟩ := mem_critCopiesAt.1 hSia
    have hiSi : i ∈ Si := by
      by_contra hi
      exact hSi01 (mem_filter.2 ⟨hSia, p01 Si hSiP hi⟩)
    have hjSi : j ∉ Si := fun hj => hb Si hSic hSiP hiSi hj
    refine ⟨a, mem_capSlots.2 ⟨Si, hSic, hiSi, fun k hk => ?_, haSi⟩, ?_⟩
    · by_cases hki : k = i
      · subst hki
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne hki]
        exact v11 k hki (fun h => hjSi (h ▸ hk)) (hSiP k hk)
    · refine mem_critPartners.2 ⟨fun h => hjSi (h ▸ haSi), Sj, hSjc, haSj, hjSj,
        fun k hk _ hkj => v11 k (fun h => hiSj (h ▸ hk)) hkj (hSjP k hk)⟩

/-- **The vacant count** (the notes' "Thus the total is `O_H(1/p)`"): at a legal input `x` in the
partner event at level `κ ≥ 0`, the slots `j ≠ i` absent from `x` with `Nᵢⱼ(x)` number at most
`(1 + L_* m) κ`. The partner event is read at `z = x ∖ {i}`, at the slot `i` and at the slots of
`capSlots T H z i`. -/
theorem card_nonProd_vacant_le (hH : ∀ u, ∃ w, H.Adj u w) {κ : ℝ} (hκ : 0 ≤ κ)
    {x : ι → Bool} (hx : Legal T H x) (hG : PartnersGood T H κ x) (i : ι) :
    (((univ.erase i).filter fun j =>
        x j = false ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card : ℝ)
      ≤ (1 + Lstar H * H.edgeFinset.card) * κ := by
  set s := (univ.erase i).filter fun j =>
    x j = false ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x with hs
  rcases s.eq_empty_or_nonempty with h0 | ⟨j₀, hj₀⟩
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  set z := Function.update x i false with hz
  have hzx : z ≤ x := update_false_le x i
  have hzleg : Legal T H z := hx.mono (imp_of_le hzx)
  have hzi : Function.update z i true = Function.update x i true := by
    rw [hz, Function.update_idem]
  -- The setting `10` of `j₀` is `z + i`, which is therefore legal.
  have hi : Legal T H (Function.update z i true) := by
    obtain ⟨hj, hxj, hN⟩ := mem_filter.1 hj₀
    have hji := ne_of_mem_erase hj
    rw [nonProd_capFamily_iff] at hN
    have e : fibrePt i j₀ x true false = Function.update z i true := by
      rw [hzi]
      unfold fibrePt
      refine Function.update_eq_self_iff.2 ?_
      rw [Function.update_of_ne hji, hxj]
    exact e ▸ hN.1
  have hsub : s ⊆ critPartners T H z i ∪ (capSlots T H z i).biUnion (critPartners T H z) :=
    fun j hj => by
      obtain ⟨hj, hxj, hN⟩ := mem_filter.1 hj
      exact nonProd_vacant_mem hH (ne_of_mem_erase hj) hxj hN
  have hTi : ((critPartners T H z i).card : ℝ) ≤ κ := hG z hzx i hi
  have hTa : ∀ a ∈ capSlots T H z i, ((critPartners T H z a).card : ℝ) ≤ κ := by
    intro a ha
    by_cases hai : a = i
    · subst hai
      exact hTi
    · refine hG z hzx a ?_
      obtain ⟨S, -, -, hP, haS⟩ := mem_capSlots.1 ha
      have hza : z a = true := by
        have := hP a haS
        rwa [Function.update_of_ne hai] at this
      rwa [Function.update_eq_self_iff.2 hza.symm]
  have hcard : ((capSlots T H z i).card : ℝ) ≤ Lstar H * H.edgeFinset.card := by
    exact_mod_cast card_capSlots_le (hi.2 i)
  calc (s.card : ℝ)
      ≤ ((critPartners T H z i ∪ (capSlots T H z i).biUnion (critPartners T H z)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ (critPartners T H z i).card + ((capSlots T H z i).biUnion (critPartners T H z)).card := by
        exact_mod_cast card_union_le _ _
    _ ≤ (critPartners T H z i).card
          + ∑ a ∈ capSlots T H z i, ((critPartners T H z a).card : ℝ) := by
        gcongr
        exact_mod_cast card_biUnion_le
    _ ≤ κ + ∑ _a ∈ capSlots T H z i, κ := add_le_add hTi (sum_le_sum hTa)
    _ = κ + (capSlots T H z i).card * κ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ κ + Lstar H * H.edgeFinset.card * κ := by gcongr
    _ = (1 + Lstar H * H.edgeFinset.card) * κ := by ring

end Vacant

/-! ## The count on the partner event -/

section Count

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density}

variable (H) in
/-- **The count of non-product slots** at level `κ`: `(L_* + 1) m` occupied ones and
`(1 + L_* m) κ` vacant ones. -/
noncomputable def pivotCount (κ : ℝ) : ℝ :=
  ((Lstar H : ℝ) + 1) * H.edgeFinset.card + (1 + (Lstar H : ℝ) * H.edgeFinset.card) * κ

/-- **The count of the non-product slots** (the notes' "Thus the total is `O_H(1/p)`"): at a legal
input `x` in the partner event at level `κ ≥ 0`, every slot `i` has at most `pivotCount H κ`
slots `j ≠ i` with `Nᵢⱼ(x)`. -/
theorem card_nonProd_le (hH : ∀ u, ∃ w, H.Adj u w) {κ : ℝ} (hκ : 0 ≤ κ) {x : ι → Bool}
    (hx : Legal T H x) (hG : PartnersGood T H κ x) (i : ι) :
    (((univ.erase i).filter fun j =>
        NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card : ℝ) ≤ pivotCount H κ := by
  have hsub : ((univ.erase i).filter fun j =>
        NonProd (Extra.subCB T H hE (capFamily T H) q) i j x)
      ⊆ ((univ.erase i).filter fun j =>
          x j = true ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x)
        ∪ ((univ.erase i).filter fun j =>
          x j = false ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x) := by
    intro j hj
    obtain ⟨hj, hN⟩ := mem_filter.1 hj
    cases hxj : x j
    · exact mem_union_right _ (mem_filter.2 ⟨hj, hxj, hN⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hj, hxj, hN⟩)
  have h1 : (((univ.erase i).filter fun j =>
      x j = true ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card : ℝ)
        ≤ ((Lstar H : ℝ) + 1) * H.edgeFinset.card := by
    exact_mod_cast card_nonProd_occupied_le i x
  have h2 := card_nonProd_vacant_le (hE := hE) (q := q) hH hκ hx hG i
  calc (((univ.erase i).filter fun j =>
        NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card : ℝ)
      ≤ ((((univ.erase i).filter fun j =>
          x j = true ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x)
        ∪ ((univ.erase i).filter fun j =>
          x j = false ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ (((univ.erase i).filter fun j =>
          x j = true ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card : ℝ)
        + (((univ.erase i).filter fun j =>
          x j = false ∧ NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ pivotCount H κ := by
        rw [pivotCount]
        linarith

/-- **The weighted count** for weights at most `2`, such as the star weights `vertWeight U`:
`∑_{j ≠ i} wⱼ Nᵢⱼ(x) ≤ 2 · pivotCount H κ`. -/
theorem sum_weight_nonProd_le (hH : ∀ u, ∃ w, H.Adj u w) {κ : ℝ} (hκ : 0 ≤ κ) {x : ι → Bool}
    (hx : Legal T H x) (hG : PartnersGood T H κ x) (i : ι) {w : ι → ℝ} (hw2 : ∀ j, w j ≤ 2) :
    ∑ j ∈ univ.erase i,
        w j * (if NonProd (Extra.subCB T H hE (capFamily T H) q) i j x then 1 else 0)
      ≤ 2 * pivotCount H κ := by
  calc ∑ j ∈ univ.erase i,
        w j * (if NonProd (Extra.subCB T H hE (capFamily T H) q) i j x then 1 else 0)
      ≤ ∑ j ∈ univ.erase i,
          2 * (if NonProd (Extra.subCB T H hE (capFamily T H) q) i j x then (1 : ℝ) else 0) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw2 j) (by split_ifs <;> norm_num)
    _ = 2 * (((univ.erase i).filter fun j =>
          NonProd (Extra.subCB T H hE (capFamily T H) q) i j x).card : ℝ) := by
        rw [← mul_sum, sum_boole]
    _ ≤ 2 * pivotCount H κ := by
        gcongr
        exact card_nonProd_le hH hκ hx hG i

end Count

/-! ## The good event and its failure probability -/

section Good

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The good event at the critical density**: the partner event of milestone E4 at level `κ`,
and every vertex degree at most `D = dThr n q = ⌈4np⌉`. -/
def PivotGood (κ : ℝ) (q : Density) (x : ι → Bool) : Prop :=
  PartnersGood T H κ x ∧ ∀ w, T.degIn x w ≤ dThr n q

noncomputable instance (κ : ℝ) (q : Density) : DecidablePred (PivotGood T H κ q) :=
  Classical.decPred _

/-- The union bound for two events. -/
private lemma probOf_or_le' {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    ρ.probOf (fun x => A x ∨ B x) ≤ ρ.probOf A + ρ.probOf B := by
  unfold FinDist.probOf
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := ρ.mass_nonneg x
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]
  linarith

variable {T H}

/-- **The degree event on the good event**: `∑_j vertWeight U j · x_j ≤ |U| D`. -/
theorem sum_vertWeight_mul_le_of_pivotGood {κ : ℝ} {q : Density} {x : ι → Bool}
    (hx : PivotGood T H κ q x) (U : Finset W) :
    ∑ j, T.vertWeight U j * (if x j then 1 else 0) ≤ U.card * dThr n q := by
  rw [T.sum_vertWeight_mul_eq U x]
  calc ∑ w ∈ U, (T.degIn x w : ℝ) ≤ ∑ _w ∈ U, (dThr n q : ℝ) :=
        sum_le_sum fun w _ => by exact_mod_cast hx.2 w
    _ = U.card * dThr n q := by rw [sum_const, nsmul_eq_mul]

namespace Extra

variable (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H) (q : Density)

/-- **The failure probability of the good event** at `κ = K_T/p`: under the negative law with any
extra family, `μ(¬ PivotGood) ≤ 2^{m+v} m² / n^{A+3} + 2n e^{−c₀ np}`, from the partner tail of E4
at the moment order `momentOrder (A + v) n` and the degree tail, both by domination. -/
theorem negDist_probOf_not_pivotGood_le (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) :
    (negDist T H hE Fc q).probOf (fun x => ¬ PivotGood T H (partnerConst H c / q.p) q x)
      ≤ 2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3)
        + 2 * n * Real.exp (-(cTail * n * q.p)) := by
  have himp : ∀ x, 0 < (negDist T H hE Fc q).mass x →
      ¬ PivotGood T H (partnerConst H c / q.p) q x →
        ¬ PartnersGood T H (partnerConst H c / q.p) x ∨ ∃ w, dThr n q < T.degIn x w := by
    intro x _ hx
    by_cases h1 : PartnersGood T H (partnerConst H c / q.p) x
    · right
      by_contra h2
      exact hx ⟨h1, fun w => not_lt.1 fun h => h2 ⟨w, h⟩⟩
    · exact Or.inl h1
  calc (negDist T H hE Fc q).probOf (fun x => ¬ PivotGood T H (partnerConst H c / q.p) q x)
      ≤ (negDist T H hE Fc q).probOf (fun x =>
          ¬ PartnersGood T H (partnerConst H c / q.p) x ∨ ∃ w, dThr n q < T.degIn x w) :=
        FinDist.probOf_le_of_imp _ himp
    _ ≤ (negDist T H hE Fc q).probOf (fun x => ¬ PartnersGood T H (partnerConst H c / q.p) x)
          + (negDist T H hE Fc q).probOf (fun x => ∃ w, dThr n q < T.degIn x w) :=
        probOf_or_le' _ _ _
    _ ≤ _ := add_le_add (negDist_probOf_not_partnersGood_le_pow hE Fc q hn hc0 hc1 hp A hk)
          (negDist_probOf_degIn_gt T H hE Fc q)

/-- **`DegreeBound` on the good event** (the form of `degreeBound_vertWeight_good`): for any extra
family, the star weights of a set `U` of at most `v` host vertices, with total weight at most `v n`,
the event
`PivotGood` at `κ = K_T/p`, its failure bound and the occupancy `|U| D`. -/
theorem degreeBound_vertWeight_pivotGood (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    DegreeBound (subCB T H hE Fc q) (T.vertWeight U) (Fintype.card V * n)
      (PivotGood T H (partnerConst H c / q.p) q)
      (2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3)
        + 2 * n * Real.exp (-(cTail * n * q.p)))
      (U.card * dThr n q) where
  weight_nonneg := T.vertWeight_nonneg U
  sum_weight_le := (T.sum_vertWeight_le U).trans (by gcongr)
  prob_le := by
    rw [FinDist.prob_filter_eq_probOf _
      (fun x => ¬ PivotGood T H (partnerConst H c / q.p) q x)]
    exact negDist_probOf_not_pivotGood_le hE Fc q hn hc0 hc1 hp A hk
  occ_nonneg := by positivity
  occ_le x hx := sum_vertWeight_mul_le_of_pivotGood hx U

end Extra

end Good

/-! ## The `PivotBound` instance at the cap witnesses -/

section Instance

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

variable (H) in
/-- **The constant of `p d`**: `pivotConst H c = 2((L_* + 1) m c + (1 + L_* m) K_T)` with
`K_T = partnerConst H c`; it is linear in `c`, so `pivotConst H c ≤ 2/5` for small `c`. -/
noncomputable def pivotConst (c : ℝ) : ℝ :=
  2 * (((Lstar H : ℝ) + 1) * H.edgeFinset.card * c
    + (1 + (Lstar H : ℝ) * H.edgeFinset.card) * partnerConst H c)

/-- **`pivotConst` is linear in `c`**: `pivotConst H c = c · pivotConst H 1`. -/
theorem pivotConst_eq_mul (c : ℝ) : pivotConst H c = c * pivotConst H 1 := by
  unfold pivotConst partnerConst completionConst
  ring

/-- **A constant with `pivotConst H c ≤ 2/5` exists**: `c = min(1, (2/5)/(pivotConst H 1 + 1))`. -/
theorem exists_pivotConst_le : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ pivotConst H c ≤ 2 / 5 := by
  have h1 : 0 ≤ pivotConst H 1 := by
    unfold pivotConst partnerConst completionConst
    positivity
  refine ⟨min 1 ((2 / 5) / (pivotConst H 1 + 1)), lt_min one_pos (by positivity), min_le_left _ _,
    ?_⟩
  rw [pivotConst_eq_mul]
  calc min 1 ((2 / 5) / (pivotConst H 1 + 1)) * pivotConst H 1
      ≤ (2 / 5) / (pivotConst H 1 + 1) * pivotConst H 1 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) h1
    _ ≤ (2 / 5) / (pivotConst H 1 + 1) * (pivotConst H 1 + 1) := by gcongr; linarith
    _ = 2 / 5 := by field_simp

/-- The partner constant is nonnegative for `c ≥ 0`. -/
theorem partnerConst_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ partnerConst H c := by
  unfold partnerConst completionConst
  positivity

/-- A smaller event with its own failure bound keeps a `PivotBound`. -/
private lemma pivotBound_of_imp {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ}
    {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G'] {b b' d : ℝ}
    (h : PivotBound μ w wmax G b d) (hG : ∀ x, G' x → G x)
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G' x.1) ≤ b') :
    PivotBound μ w wmax G' b' d where
  weight_nonneg := h.weight_nonneg
  sum_weight_le := h.sum_weight_le
  prob_le := hb
  nonProd_le i x hx := h.nonProd_le i x (hG x.1 hx)
  d_nonneg := h.d_nonneg
  d_le := h.d_le
  p_mul_d_le := h.p_mul_d_le

/-- **The `PivotBound` instance at the critical density, on the partner event** (the claim of the
notes, "Thus the total is `O_H(1/p)`", in the form of the hypotheses of Lemma 4.6 with `Nᵢⱼ`):
for the law conditioned on legality (`Fc = capFamily T H`), a pattern with an edge and no isolated
vertex, `n ≥ 1`, `0 ≤ c ≤ 1`, `p ≤ c n^{−θ_P}`, `pivotConst H c ≤ 2/5` and the moment threshold of
E4, for every set `U` of at most `v` host vertices the star weights `vertWeight U` satisfy
`PivotBound` with total weight at most `w_max = v n`, the event `PartnersGood T H (K_T/p)` of E4,
its failure bound `2^{m+v} m² / n^{A+3}` and `d = min(2 · pivotCount H (K_T/p), v n)`. -/
theorem pivotBound_vertWeight_partnersGood (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    PivotBound (Extra.subCB T H hE (capFamily T H) q) (T.vertWeight U) (Fintype.card V * n)
      (PartnersGood T H (partnerConst H c / q.p))
      (2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3))
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) where
  weight_nonneg := T.vertWeight_nonneg U
  sum_weight_le := (T.sum_vertWeight_le U).trans (by gcongr)
  prob_le := by
    rw [FinDist.prob_filter_eq_probOf _
      (fun x => ¬ PartnersGood T H (partnerConst H c / q.p) x)]
    exact negDist_capFamily_probOf_not_partnersGood_le_pow hE q hn hc0 hc1 hp A hk
  nonProd_le i x hx := by
    have hleg : Legal T H x.1 := (mass_pos_negDist_capFamily_iff hE q).1 x.2
    have hκ : 0 ≤ partnerConst H c / q.p := div_nonneg (partnerConst_nonneg hc0) q.pos.le
    refine le_min ?_ ?_
    · exact sum_weight_nonProd_le hH hκ hleg hx i (T.vertWeight_le_two U)
    · calc ∑ j ∈ univ.erase i, T.vertWeight U j *
            (if NonProd (Extra.subCB T H hE (capFamily T H) q) i j x.1 then 1 else 0)
          ≤ ∑ j ∈ univ.erase i, T.vertWeight U j := sum_le_sum fun j _ => by
            have := T.vertWeight_nonneg U j
            split_ifs <;> linarith
        _ ≤ ∑ j, T.vertWeight U j :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => T.vertWeight_nonneg U j
        _ ≤ U.card * n := T.sum_vertWeight_le U
        _ ≤ Fintype.card V * n := by gcongr
  d_nonneg := by
    have hκ : 0 ≤ partnerConst H c / q.p := div_nonneg (partnerConst_nonneg hc0) q.pos.le
    refine le_min ?_ (by positivity)
    unfold pivotCount
    positivity
  d_le := min_le_right _ _
  p_mul_d_le := by
    have hp0 := q.pos
    have hpc : q.p ≤ c := le_of_le_mul_rpow_thetaP hn hc0 hp
    change q.p * min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n) ≤ 2 / 5
    have hm : (0 : ℝ) ≤ ((Lstar H : ℝ) + 1) * H.edgeFinset.card := by positivity
    calc q.p * min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)
        ≤ q.p * (2 * pivotCount H (partnerConst H c / q.p)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hp0.le
      _ = 2 * (((Lstar H : ℝ) + 1) * H.edgeFinset.card * q.p
            + (1 + (Lstar H : ℝ) * H.edgeFinset.card) * partnerConst H c) := by
          unfold pivotCount
          field_simp
      _ ≤ pivotConst H c := by
          unfold pivotConst
          gcongr
      _ ≤ 2 / 5 := hK

/-- **The `PivotBound` instance on the good event with degrees**: as
`pivotBound_vertWeight_partnersGood`, with the smaller event `PivotGood` at `κ = K_T/p` (the
partner event and every degree at most `⌈4np⌉`, so that `DegreeBound` holds on the same event,
`Extra.degreeBound_vertWeight_pivotGood`) and its failure bound
`2^{m+v} m² / n^{A+3} + 2n e^{−c₀ np}`. -/
theorem pivotBound_vertWeight_capFamily (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    PivotBound (Extra.subCB T H hE (capFamily T H) q) (T.vertWeight U) (Fintype.card V * n)
      (PivotGood T H (partnerConst H c / q.p) q)
      (2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3)
        + 2 * n * Real.exp (-(cTail * n * q.p)))
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  pivotBound_of_imp (pivotBound_vertWeight_partnersGood T hE q hH hn hc0 hc1 hp hK A hk hU)
    (fun _ hx => hx.1) (by
      rw [FinDist.prob_filter_eq_probOf _
        (fun x => ¬ PivotGood T H (partnerConst H c / q.p) q x)]
      exact Extra.negDist_probOf_not_pivotGood_le hE (capFamily T H) q hn hc0 hc1 hp A hk)

/-- **The partner failure budget `n^{−A}`**: `2^{m+v} m² / n^{A+3} ≤ n^{−A}` once
`2^{m+v} m² ≤ n³`. -/
theorem partnerFailure_le_pow (hn : 1 ≤ n) (A : ℕ)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 ≤ (n : ℝ) ^ 3) :
    2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3)
      ≤ ((n : ℝ) ^ A)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have e : ((n : ℝ) ^ A)⁻¹ * (n : ℝ) ^ (A + 3) = (n : ℝ) ^ 3 := by
    rw [pow_add]
    field_simp
  rw [e]
  exact hN

/-- **The `PivotBound` instance on the partner event with failure probability `n^{−A}`**: under the
hypotheses of `pivotBound_vertWeight_partnersGood` and the threshold `2^{m+v} m² ≤ n³`. -/
theorem pivotBound_vertWeight_partnersGood_pow (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 ≤ (n : ℝ) ^ 3)
    {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    PivotBound (Extra.subCB T H hE (capFamily T H) q) (T.vertWeight U) (Fintype.card V * n)
      (PartnersGood T H (partnerConst H c / q.p)) ((n : ℝ) ^ A)⁻¹
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  let h := pivotBound_vertWeight_partnersGood T hE q hH hn hc0 hc1 hp hK A hk hU
  { h with prob_le := h.prob_le.trans (partnerFailure_le_pow hn A hN) }

/-- **The failure budget `n^{−A}`**: `2^{m+v} m² / n^{A+3} + 2n e^{−c₀ np} ≤ n^{−A}` once
`2^{m+v+1} m² ≤ n³` and `(A + 1) log n + log 4 ≤ np`. -/
theorem pivotFailure_le_pow (hn : 1 ≤ n) (A : ℕ)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3)
        + 2 * n * Real.exp (-(cTail * n * q.p))
      ≤ ((n : ℝ) ^ A)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := two_mul_exp_le_of_log_le A hn hD
  have h1 : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2
      / (n : ℝ) ^ (A + 3) ≤ ((n : ℝ) ^ A)⁻¹ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : ((n : ℝ) ^ A)⁻¹ * (n : ℝ) ^ (A + 3) = (n : ℝ) ^ 3 := by
      rw [pow_add]
      field_simp
    rw [e]
    calc (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 * 2
        = (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2 := by
          rw [pow_succ]
          ring
      _ ≤ (n : ℝ) ^ 3 := hN
  linarith

/-- **The `PivotBound` instance with failure probability `n^{−A}`**: under the hypotheses of
`pivotBound_vertWeight_capFamily` and the thresholds `2^{m+v+1} m² ≤ n³` and
`(A + 1) log n + log 4 ≤ np`. -/
theorem pivotBound_vertWeight_capFamily_pow (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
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
  let h := pivotBound_vertWeight_capFamily T hE q hH hn hc0 hc1 hp hK A hk hU
  { h with prob_le := h.prob_le.trans (pivotFailure_le_pow q hn A hN hD) }

end Instance

/-! ## The star and forest hypotheses with an extra family -/

namespace Extra

section Star

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The star hypotheses with the non-product indicator**, for the law with an extra family: for
every set `U` of at most `v` host vertices, the star weights `vertWeight U` satisfy `PivotBound`
with total weight at most `wmax`, event `G`, failure bound `b` and count bound `d` (E3's
`StarPivotHyp` at `Fc = ∅`, `starPivotHyp_empty_iff`). -/
def StarPivotHyp (wmax : ℝ) (G : (ι → Bool) → Prop) [DecidablePred G] (b d : ℝ) : Prop :=
  ∀ U : Finset W, U.card ≤ Fintype.card V →
    PivotBound (subCB T H hE Fc q) (T.vertWeight U) wmax G b d

variable {T hE Fc q} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}

/-- **At the empty family these are E3's star hypotheses.** -/
theorem starPivotHyp_empty_iff :
    StarPivotHyp T hE ∅ q wmax G b d ↔ Subgraph.StarPivotHyp T hE q wmax G b d := Iff.rfl

/-- **The old star hypotheses give the new ones**, with the same data. -/
theorem StarHyp.toPivot (hS : StarHyp T hE Fc q wmax G b d) : StarPivotHyp T hE Fc q wmax G b d :=
  fun U hU => (hS U hU).toPivot

/-- **The hypotheses for a copy**: the weights `h_C = vertWeight V(C)`. -/
theorem StarPivotHyp.copy (hS : StarPivotHyp T hE Fc q wmax G b d) (C : T.Copy H) :
    PivotBound (subCB T H hE Fc q) (T.vertWeight (T.verts C.1)) wmax G b d :=
  hS _ (Host.card_verts_le C.2)

theorem StarPivotHyp.b_nonneg (hS : StarPivotHyp T hE Fc q wmax G b d) : 0 ≤ b :=
  (hS ∅ (by simp)).b_nonneg

/-- **Moving one difference through `F_C` under `StarPivotHyp`** (S4's `copyAvg_move` with an
extra family and the non-product indicator, from `Quadratic.PivotBound.lemma_4_6`):
`‖Dᵢ F_C g‖² ≤ 4‖F_C Dᵢ g‖² + (p/R)‖g‖² + (64 p² wmax² b / R²)‖g‖∞²`. -/
theorem copyAvg_move_pivot {A : Type} [Fintype A] [DecidableEq A] {R : ℝ}
    (hS : StarPivotHyp T hE Fc q wmax G b d) (C : T.Copy H) (i : ι) (hR : 1 ≤ R)
    (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq ((negDist T H hE Fc q).condDiff i * (copyAvg T hE Fc q R C * g))
      ≤ 4 * jNormSq (copyAvg T hE Fc q R C * ((negDist T H hE Fc q).condDiff i * g))
        + q.p / R * jNormSq g
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq g :=
  (hS.copy C).lemma_4_6 i hR g

end Star

section Forest

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The forest hypotheses with the non-product indicator**, for the law with an extra family:
`StarPivotHyp` and, for the same weights `vertWeight U` (`|U| ≤ v`), S3's degree event with one
occupancy bound `Λ` (E3's `ForestPivotHyp` at `Fc = ∅`, `forestPivotHyp_empty_iff`). -/
structure ForestPivotHyp (wmax : ℝ) (G G' : (ι → Bool) → Prop) [DecidablePred G]
    [DecidablePred G'] (b b' d Λ : ℝ) : Prop where
  /-- The count bounds of the non-product indicator. -/
  star : StarPivotHyp T hE Fc q wmax G b d
  /-- The degree events (S3). -/
  degree : ∀ U : Finset W, U.card ≤ Fintype.card V →
    DegreeBound (subCB T H hE Fc q) (T.vertWeight U) wmax G' b' Λ

variable {T hE Fc q} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
  {b b' d Λ : ℝ}

/-- **At the empty family these are E3's forest hypotheses.** -/
theorem forestPivotHyp_empty_iff :
    ForestPivotHyp T hE ∅ q wmax G G' b b' d Λ ↔
      Subgraph.ForestPivotHyp T hE q wmax G G' b b' d Λ :=
  ⟨fun h => ⟨h.star, h.degree⟩, fun h => ⟨h.star, h.degree⟩⟩

/-- **The old forest hypotheses give the new ones**, with the same data. -/
theorem ForestHyp.toPivot (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) :
    ForestPivotHyp T hE Fc q wmax G G' b b' d Λ :=
  ⟨hF.star.toPivot, hF.degree⟩

/-- The count bound for the stars of a set of at most `v` vertices. -/
theorem ForestPivotHyp.pivot (hF : ForestPivotHyp T hE Fc q wmax G G' b b' d Λ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) : PivotBound (subCB T H hE Fc q) (T.vertWeight U) wmax G b d :=
  hF.star U hU

end Forest

end Extra

/-! ## The star and forest hypotheses at the cap witnesses -/

section Producers

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The star hypotheses at the critical density, on the partner event**
(`pivotBound_vertWeight_partnersGood_pow` for every `U`): for the law conditioned on legality,
with total weight at most `w_max = v n`, the event `PartnersGood T H (K_T/p)`, failure bound
`n^{−A}` and `d = min(2 · pivotCount H (K_T/p), v n)`. -/
theorem starPivotHyp_partnersGood_pow (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3) :
    Extra.StarPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PartnersGood T H (partnerConst H c / q.p)) ((n : ℝ) ^ A)⁻¹
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  fun _ hU => pivotBound_vertWeight_partnersGood_pow T hE q hH hn hc0 hc1 hp hK A hk hN hU

/-- **The forest hypotheses at the critical density, on the partner event**:
`starPivotHyp_partnersGood_pow` and S3's degree event (`Extra.degreeBound_vertWeight`, by
domination) with `Λ = v ⌈4np⌉`, the shape of `forestHyp_of_pow`. The degree event is separate, so
no degree threshold is needed: its failure bound `2n e^{−c₀ np}` is carried as it is. -/
theorem forestPivotHyp_partnersGood_pow (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3) :
    Extra.ForestPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PartnersGood T H (partnerConst H c / q.p)) (fun x => ∀ w, T.degIn x w ≤ dThr n q)
      ((n : ℝ) ^ A)⁻¹ (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) where
  star := starPivotHyp_partnersGood_pow T hE q hH hn hc0 hc1 hp hK A hk hN
  degree U hU := (Extra.degreeBound_vertWeight T hE (capFamily T H) q hU).mono_occ
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (Nat.cast_nonneg _))

/-- **The star hypotheses at the critical density** (`pivotBound_vertWeight_capFamily_pow` for
every `U`): for the law conditioned on legality, with total weight at most `w_max = v n`, the
event `PivotGood` at
`κ = K_T/p`, failure bound `n^{−A}` and `d = min(2 · pivotCount H (K_T/p), v n)`. -/
theorem starPivotHyp_capFamily_pow (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
    (hK : pivotConst H c ≤ 2 / 5) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H)
    (hN : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1) * H.edgeFinset.card ^ 2
      ≤ (n : ℝ) ^ 3)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    Extra.StarPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PivotGood T H (partnerConst H c / q.p) q) ((n : ℝ) ^ A)⁻¹
      (min (2 * pivotCount H (partnerConst H c / q.p)) (Fintype.card V * n)) :=
  fun _ hU => pivotBound_vertWeight_capFamily_pow T hE q hH hn hc0 hc1 hp hK A hk hN hD hU

/-- **The forest hypotheses at the critical density**: `starPivotHyp_capFamily_pow` and S3's
degree event (`Extra.degreeBound_vertWeight`, by domination) with `Λ = v ⌈4np⌉`, the shape of
`forestHyp_of_pow`. -/
theorem forestPivotHyp_capFamily_pow (hH : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H))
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
      (Fintype.card V * dThr n q) where
  star := starPivotHyp_capFamily_pow T hE q hH hn hc0 hc1 hp hK A hk hN hD
  degree U hU := (Extra.degreeBound_vertWeight T hE (capFamily T H) q hU).mono_occ
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (Nat.cast_nonneg _))

end Producers

end QuantumQueryProblems.FourCycle.Subgraph
