import QuantumQueryProblems.FourCycle

/-!
# Statement checks: sub-milestone E6c of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointParams.lean

Sub-milestone E6c of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (module `Subgraph.EndpointParams`)
chooses the parameters of the closing step at the critical planting density `θ_P`. This file
checks, with every statement written out in full:

* **the structure** `DegParamsEndpoint H d κ n`, field by field;
* **the consequences**: `κ^{d+2} ≤ 1/2` and `m κ^{d+2} ≤ 1/2`, the numerical hypotheses of E6b's
  `queryBoundD_closing_endpoint` at a density `q.p = κ^{d+2} n^{−θ_P}` (which exists), `np ≥ 1`,
  the copies of the complete and the square host, and the inputs of E5 (the forest pivot
  hypotheses at the cap family, at `A = tailExp d`) and E2 (`μ(G'_C) ≥ 1/2`, `r_C ≤ 4`);
* **existence**: the constant `κ`, the parameters at every admissible `κ` for all large `n`, and
  `EndpointHyp.exists_degParams`;
* **two squares sharing an edge** (`squaresSharingEdge`, `d = g − 2 = 2`, `v = 6`, `m = 7`,
  `θ_P = 2/3`): the critical gap `1/3`, the structure in numbers (density
  `p = κ^4 n^{−2/3}`, scale `u = κ n^{1/12}`, moment order `39⌈log₂ n⌉`, `scaleMin 2 6 = 3429`,
  `b = 1`, `c_M = 1/46080`), the constant `κ = 2^{−16}` (planting and E5's pivot condition
  `pivotConst H κ^4 ≤ 2/5`), the parameters
  at it for all large `n`, and the point of the new structure: **no `DegParamsTheta` at `θ_P`** for
  any `κ`, `γ`, `n` (its gap would make the overlap condition strict at a square).
-/

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density dThr cTail)

namespace EndpointParamsTest

/-! ## The general statements -/

section General

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-! ### The structure, field by field -/

example (d : ℕ) (κ : ℝ) (n : ℕ) :
    DegParamsEndpoint H d κ n ↔
      d + 2 ≤ Fintype.card V
      ∧ d < H.edgeFinset.card
      ∧ 0 < κ
      ∧ 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
          * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1
      ∧ pivotConst H (κ ^ (d + 2)) ≤ 2 / 5
      ∧ 2 * Fintype.card V ≤ n
      ∧ ((Fintype.card V * momentOrder (tailExp d + Fintype.card V) n : ℕ) : ℝ)
          ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H
      ∧ (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 ≤ (n : ℝ) ^ 3
      ∧ (tailExp d + 1) * Real.log n + Real.log 4
          ≤ (κ * (n : ℝ) ^ ((1 - thetaP H) / ((d : ℝ) + 2))) ^ (d + 2)
      ∧ scaleMin d (Fintype.card V) ≤ κ * (n : ℝ) ^ ((1 - thetaP H) / ((d : ℝ) + 2))
      ∧ tailConstD H d (resPow d) (copyConst (Fintype.card V)) ≤ n :=
  ⟨fun h => ⟨h.verts, h.edges, h.pos, h.plant, h.pivot, h.size, h.moment, h.cube, h.degree,
      h.scale, h.tail⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩

/-- The definitions the fields read. -/
example (A n : ℕ) : momentOrder A n = (A + 3) * Nat.clog 2 n := rfl
example (d : ℕ) : tailExp d = 11 * d + 8 := rfl
example (d : ℕ) : resPow d = (d + 1) / 2 := rfl
example (v : ℕ) : copyConst v = (2 ^ v * (v.factorial : ℝ))⁻¹ := rfl
example (d v : ℕ) :
    scaleMin d v = 12 * (d : ℝ) ^ 2 * 8 ^ d + 32 * (d : ℝ) ^ 2 + 38 * v + 1 := rfl
example (c : ℝ) :
    pivotConst H c = 2 * (((Lstar H : ℝ) + 1) * H.edgeFinset.card * c
      + (1 + (Lstar H : ℝ) * H.edgeFinset.card) * partnerConst H c) := rfl

variable {H}

/-! ### The consequences -/

example {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (hv : 1 ≤ Fintype.card V) (hm : 1 ≤ H.edgeFinset.card)
    (hplant : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1) :
    κ ^ (d + 2) ≤ 1 / 2 ∧ (H.edgeFinset.card : ℝ) * κ ^ (d + 2) ≤ 1 / 2 :=
  plant_consequences_endpoint hκ hv hm hplant

variable {d : ℕ} {κ : ℝ} {n : ℕ}

example (hP : DegParamsEndpoint H d κ n) :
    κ ^ (d + 2) ≤ 1 / 2 ∧ (H.edgeFinset.card : ℝ) * κ ^ (d + 2) ≤ 1 / 2 :=
  hP.plant_consequences

example (hP : DegParamsEndpoint H d κ n) :
    ∃ q : Density, q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H) :=
  hP.exists_density

/-- **The numerical hypotheses of E6b's `queryBoundD_closing_endpoint`**, in the order of the
plan's list, at `c = κ^{d+2}`, `b = resPow d`, `c_M = copyConst v`. -/
example (hP : DegParamsEndpoint H d κ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) :
    d < H.edgeFinset.card ∧ d + 2 ≤ Fintype.card V ∧ d ≤ 2 * resPow d ∧ 2 ≤ n
      ∧ 0 ≤ κ ^ (d + 2) ∧ κ ^ (d + 2) ≤ 1
      ∧ 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
          * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1
      ∧ q.p ≤ κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)
      ∧ (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2
      ∧ pivotConst H (κ ^ (d + 2)) ≤ 2 / 5
      ∧ ((Fintype.card V * momentOrder (tailExp d + Fintype.card V) n : ℕ) : ℝ)
          ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H
      ∧ (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 ≤ (n : ℝ) ^ 3
      ∧ (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p
      ∧ scaleMin d (Fintype.card V) ≤ scaleD n q d
      ∧ 0 < copyConst (Fintype.card V)
      ∧ tailConstD H d (resPow d) (copyConst (Fintype.card V)) ≤ n :=
  hP.closing_hyps hq

example (hP : DegParamsEndpoint H d κ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) : 1 ≤ (n : ℝ) * q.p :=
  hP.one_le_np hq

/-- The hypotheses of `queryBoundD_closing` that the new list keeps are read off exactly as
`deg_contract_theta` reads them from `DegParamsTheta` (`n_mul_p_eq_d`, `scaleD_eq_d`). -/
example (hP : DegParamsEndpoint H d κ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) :
    (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p
      ∧ scaleMin d (Fintype.card V) ≤ scaleD n q d := by
  refine ⟨?_, ?_⟩
  · rw [n_mul_p_eq_d hP.one_le hq]; exact hP.degree
  · rw [scaleD_eq_d hP.pos.le hP.one_le hq]; exact hP.scale

example (hP : DegParamsEndpoint H d κ n) (hH : ∀ u, ∃ w, H.Adj u w) :
    Nonempty ((Host.complete n).Copy H)
      ∧ copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V
        ≤ Fintype.card ((Host.complete n).Copy H) :=
  hP.copies_complete hH

example (hP : DegParamsEndpoint H d κ n) (hH : ∀ u, ∃ w, H.Adj u w) (col : H.Coloring Bool) :
    Nonempty ((Host.square n).Copy H)
      ∧ copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V
        ≤ Fintype.card ((Host.square n).Copy H) :=
  hP.copies_square hH col

/-! ### The inputs of E5 and E2 -/

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

example (hP : DegParamsEndpoint H d κ n) (hH : ∀ u, ∃ w, H.Adj u w) (T : Host ι W n)
    (hE : H.edgeFinset.Nonempty) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) :
    Extra.ForestPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PartnersGood T H (partnerConst H (κ ^ (d + 2)) / q.p))
      (fun x => ∀ w, T.degIn x w ≤ dThr n q)
      ((n : ℝ) ^ tailExp d)⁻¹ (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (2 * pivotCount H (partnerConst H (κ ^ (d + 2)) / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) :=
  hP.forestPivotHyp hH T hE hq

/-- The same from E5's producer directly, with the fields as its hypotheses. -/
example (hP : DegParamsEndpoint H d κ n) (hH : ∀ u, ∃ w, H.Adj u w) (T : Host ι W n)
    (hE : H.edgeFinset.Nonempty) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) :
    Extra.ForestPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PartnersGood T H (partnerConst H (κ ^ (d + 2)) / q.p))
      (fun x => ∀ w, T.degIn x w ≤ dThr n q)
      ((n : ℝ) ^ tailExp d)⁻¹ (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (2 * pivotCount H (partnerConst H (κ ^ (d + 2)) / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) :=
  forestPivotHyp_partnersGood_pow T hE q hH hP.one_le (pow_nonneg hP.pos.le _) hP.c_le_one hq.le
    hP.pivot (tailExp d) hP.moment hP.cube

example (hP : DegParamsEndpoint H d κ n) (hH : ∀ u, ∃ w, H.Adj u w) (T : Host ι W n)
    (hE : H.edgeFinset.Nonempty) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) (C : T.Copy H) :
    1 / 2 ≤ (Extra.negDist T H hE (capFamily T H) q).probOf
      (Extra.PlantOK T H (capFamily T H) C.1) :=
  hP.half_le_probOf_plantOK hH T hE hq C

example (hP : DegParamsEndpoint H d κ n) (hH : ∀ u, ∃ w, H.Adj u w) (T : Host ι W n)
    (hE : H.edgeFinset.Nonempty) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) (C : T.Copy H) :
    Extra.rC T H hE (capFamily T H) q C ≤ 4 :=
  hP.rC_le_four hH T hE hq C

/-! ### Existence -/

example (d : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1
      ∧ 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
          * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1
      ∧ pivotConst H (κ ^ (d + 2)) ≤ 2 / 5 :=
  exists_kappa_endpoint H d

example (hH : EndpointHyp H d) {κ : ℝ} (hκ0 : 0 < κ)
    (hplant : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1)
    (hpivot : pivotConst H (κ ^ (d + 2)) ≤ 2 / 5) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → DegParamsEndpoint H d κ n :=
  hH.eventually_degParams hκ0 hplant hpivot

example (hH : EndpointHyp H d) : ∃ κ : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → DegParamsEndpoint H d κ n :=
  hH.exists_degParams

end General

/-! ## Two squares sharing an edge -/

section TwoSquares

/-- **The critical gap of two squares sharing an edge is `1/3`**: at `θ_P = 2/3`,
`3(w(J) − w(H)) = 3v(J) − 2|J| − 4` is a positive integer for every noncritical `J`, and the path
of two edges `{01, 12}` has `3 · 3 − 2 · 2 − 4 = 1`. -/
theorem criticalGap_squaresSharingEdge : criticalGap squaresSharingEdge = 1 / 3 := by
  have hθ := thetaP_squaresSharingEdge
  have hwH : weight (thetaP squaresSharingEdge) squaresSharingEdge.edgeFinset = 4 / 3 := by
    rw [weight_edgeFinset_eq endpointHyp_squaresSharingEdge.noIsolated, hθ,
      card_edgeFinset_squaresSharingEdge, Fintype.card_fin]
    norm_num
  have hJ₀ : ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 6)))
      ∈ (properEdgeSets squaresSharingEdge).filter fun J => ¬ Critical squaresSharingEdge J := by
    rw [mem_filter, mem_properEdgeSets]
    refine ⟨⟨?_, ⟨s(0, 1), by simp⟩⟩, fun h => ?_⟩
    · refine Finset.ssubset_iff_subset_ne.2 ⟨by decide, fun h => ?_⟩
      have := congrArg card h
      rw [card_edgeFinset_squaresSharingEdge] at this
      exact absurd this (by decide)
    · rcases (critical_squaresSharingEdge_iff (by decide)).1 h with h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · have := congrArg card h
        rw [card_edgeFinset_squaresSharingEdge] at this
        exact absurd this (by decide)
  have hw₀ : weight (thetaP squaresSharingEdge) ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 6)))
      = 5 / 3 := by
    have hs : (support ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 6)))).card = 3 := by decide
    have hc : ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 6))).card = 2 := by decide
    rw [weight, hθ, hs, hc]
    norm_num
  unfold criticalGap
  split_ifs with hne₀
  swap
  · exact absurd ⟨_, hJ₀⟩ hne₀
  refine le_antisymm ((inf'_le _ hJ₀).trans (by rw [hw₀, hwH]; norm_num)) ?_
  refine le_inf' _ _ fun J hJ => ?_
  rw [mem_filter, mem_properEdgeSets] at hJ
  obtain ⟨⟨hs, hne⟩, hnc⟩ := hJ
  have hle := weight_edgeFinset_le hs.subset hne
  have hne' : weight (thetaP squaresSharingEdge) J
      ≠ weight (thetaP squaresSharingEdge) squaresSharingEdge.edgeFinset :=
    fun h => hnc ⟨hs.subset, hne, h⟩
  have hlt := lt_of_le_of_ne hle (Ne.symm hne')
  rw [hwH] at hlt ⊢
  rw [weight, hθ] at hlt ⊢
  have h1 : 2 * J.card + 4 < 3 * (support J).card := by
    have : (2 * (J.card : ℝ) + 4) < 3 * ((support J).card : ℝ) := by linarith
    exact_mod_cast this
  have h2 : ((2 * J.card + 5 : ℕ) : ℝ) ≤ ((3 * (support J).card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * J.card + 5 ≤ 3 * (support J).card)
  push_cast at h2
  linarith

/-- **The constants of the structure for two squares sharing an edge** at `d = 2`:
`2^{2m+v+1} v^v = 2^{21} · 6^6`, `pivotConst H c = (1806 + 1794 · 2^{34} · 3^6 · 49) c`,
`v · momentOrder (tailExp 2 + v) n = 234 ⌈log₂ n⌉` (moment order `39⌈log₂ n⌉`),
`2^{m+v} m² = 2^{13} · 49`, `tailExp 2 = 30`, `(1 − θ_P)/(d + 2) = 1/12`, `scaleMin 2 6 = 3429`,
`b = resPow 2 = 1` and `c_M = copyConst 6 = 1/46080`. -/
theorem constants_squaresSharingEdge (c : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (2 * squaresSharingEdge.edgeFinset.card + Fintype.card (Fin 6) + 1)
        * (Fintype.card (Fin 6) : ℝ) ^ Fintype.card (Fin 6) = 2 ^ 21 * 6 ^ 6
      ∧ pivotConst squaresSharingEdge c = (1806 + 1794 * (2 ^ 34 * 3 ^ 6 * 49)) * c
      ∧ Fintype.card (Fin 6) * momentOrder (tailExp 2 + Fintype.card (Fin 6)) n
          = 234 * Nat.clog 2 n
      ∧ (2 : ℝ) ^ (squaresSharingEdge.edgeFinset.card + Fintype.card (Fin 6))
          * (squaresSharingEdge.edgeFinset.card : ℝ) ^ 2 = 2 ^ 13 * 49
      ∧ tailExp 2 = 30
      ∧ (1 - thetaP squaresSharingEdge) / ((2 : ℕ) + 2 : ℝ) = 1 / 12
      ∧ scaleMin 2 (Fintype.card (Fin 6)) = 3429
      ∧ resPow 2 = 1
      ∧ copyConst (Fintype.card (Fin 6)) = 1 / 46080 := by
  have hm := card_edgeFinset_squaresSharingEdge
  have hv : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have hL : Lstar squaresSharingEdge = 2 ^ 7 := by rw [Lstar, hm]
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, ?_⟩
  · rw [hm, hv]; norm_num
  · rw [pivotConst, partnerConst, completionConst, hm, hv, hL]
    push_cast
    ring
  · rw [hv, momentOrder, tailExp]; ring
  · rw [hm, hv]; norm_num
  · rw [thetaP_squaresSharingEdge]; norm_num
  · rw [hv, scaleMin]; norm_num
  · rw [hv, copyConst]; norm_num [Nat.factorial]

/-- **The structure in numbers for two squares sharing an edge** at `d = g − 2 = 2`: density
`p = κ^4 n^{−2/3}`, scale `u = κ n^{1/12}`, so `np = u^4 = κ^4 n^{1/3}`; the fields are the
planting condition, E5's condition `pivotConst H κ^4 ≤ 2/5` (which gives `p d_I ≤ 2/5` for E5's
interaction bound `d_I`, and is stronger; here `d = 2` is the degree, not `d_I`), `n ≥ 12`, the
moment threshold `(234⌈log₂ n⌉)^6 ≤ n^{1/3}` (the
critical gap is `1/3`), `2^{13} · 49 ≤ n³`, the degree threshold `31 log n + log 4 ≤ u^4`, the scale
`u ≥ 3429` and `n ≥ tailConstD H 2 1 (1/46080)`; `d + 2 ≤ v` and `d < m` hold. -/
theorem degParamsEndpoint_squaresSharingEdge_iff (κ : ℝ) (n : ℕ) :
    DegParamsEndpoint squaresSharingEdge 2 κ n ↔
      0 < κ
      ∧ 2 ^ 21 * 6 ^ 6 * κ ^ 4 ≤ (1 : ℝ)
      ∧ (1806 + 1794 * (2 ^ 34 * 3 ^ 6 * 49)) * κ ^ 4 ≤ (2 / 5 : ℝ)
      ∧ 12 ≤ n
      ∧ ((234 * Nat.clog 2 n : ℕ) : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 3 : ℝ)
      ∧ (2 : ℝ) ^ 13 * 49 ≤ (n : ℝ) ^ 3
      ∧ 31 * Real.log n + Real.log 4 ≤ (κ * (n : ℝ) ^ (1 / 12 : ℝ)) ^ 4
      ∧ 3429 ≤ κ * (n : ℝ) ^ (1 / 12 : ℝ)
      ∧ tailConstD squaresSharingEdge 2 1 (1 / 46080) ≤ n := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := constants_squaresSharingEdge (κ ^ (2 + 2)) n
  have hv : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have hm := card_edgeFinset_squaresSharingEdge
  have hγ := criticalGap_squaresSharingEdge
  have e10 : ((tailExp 2 : ℕ) : ℝ) + 1 = 31 := by rw [e5]; norm_num
  constructor
  · intro h
    refine ⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := h.plant; rw [e1] at this; exact this
    · have := h.pivot; rw [e2] at this; exact this
    · have := h.size; rw [hv] at this; omega
    · have := h.moment; rw [e3, hγ, hv] at this; exact this
    · have := h.cube; rw [e4] at this; exact this
    · have := h.degree; rw [e10, e6] at this; exact this
    · have := h.scale; rw [e6, e7] at this; exact this
    · have := h.tail; rw [e8, e9] at this; exact this
  · rintro ⟨hκ, hpl, hpiv, hn, hmom, hcube, hdeg, hsc, htail⟩
    exact {
      verts := by rw [hv]; omega
      edges := by rw [hm]; norm_num
      pos := hκ
      plant := by rw [e1]; exact hpl
      pivot := by rw [e2]; exact hpiv
      size := by rw [hv]; omega
      moment := by rw [e3, hγ, hv]; exact hmom
      cube := by rw [e4]; exact hcube
      degree := by rw [e10, e6]; exact hdeg
      scale := by rw [e6, e7]; exact hsc
      tail := by rw [e8, e9]; exact htail }

/-- **The constant `κ = 2^{−16}` for two squares sharing an edge**: `2^{21} · 6^6 · 2^{−64} ≤ 1`
and `(1806 + 1794 · 2^{34} · 3^6 · 49) · 2^{−64} ≤ 2/5` (about `0.06`). -/
theorem kappa_squaresSharingEdge :
    2 ^ (2 * squaresSharingEdge.edgeFinset.card + Fintype.card (Fin 6) + 1)
        * (Fintype.card (Fin 6) : ℝ) ^ Fintype.card (Fin 6) * (1 / 65536 : ℝ) ^ (2 + 2) ≤ 1
      ∧ pivotConst squaresSharingEdge ((1 / 65536 : ℝ) ^ (2 + 2)) ≤ 2 / 5 := by
  obtain ⟨e1, e2, -⟩ := constants_squaresSharingEdge ((1 / 65536 : ℝ) ^ (2 + 2)) 0
  rw [e1, e2]
  norm_num

/-- **The parameters for two squares sharing an edge**: at `d = 2` and `κ = 2^{−16}`, the
structure holds for every large `n`. -/
theorem degParamsEndpoint_squaresSharingEdge :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → DegParamsEndpoint squaresSharingEdge 2 (1 / 65536) n :=
  endpointHyp_squaresSharingEdge.eventually_degParams (by norm_num) kappa_squaresSharingEdge.1
    kappa_squaresSharingEdge.2

/-- The same, with the fields in numbers. -/
example : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    12 ≤ n
      ∧ ((234 * Nat.clog 2 n : ℕ) : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 3 : ℝ)
      ∧ (2 : ℝ) ^ 13 * 49 ≤ (n : ℝ) ^ 3
      ∧ 31 * Real.log n + Real.log 4 ≤ ((1 / 65536 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)) ^ 4
      ∧ 3429 ≤ (1 / 65536 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)
      ∧ tailConstD squaresSharingEdge 2 1 (1 / 46080) ≤ n := by
  obtain ⟨n₀, h⟩ := degParamsEndpoint_squaresSharingEdge
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9⟩ :=
    (degParamsEndpoint_squaresSharingEdge_iff _ n).1 (h n hn)
  exact ⟨h4, h5, h6, h7, h8, h9⟩

/-- **The density-dependent closing hypotheses for two squares sharing an edge**, at
`κ = 2^{−16}` and the density `p = 2^{−64} n^{−2/3}`, for all large `n`: the part of E6b's list
that reads the density (the density itself, `m q.p ≤ 1/2`, the degree threshold, `np ≥ 1` and the
scale), with `θ_P = 2/3` and `c = 2^{−64}`. The other numerical hypotheses of the list are fields of
the structure, checked in numbers by `degParamsEndpoint_squaresSharingEdge_iff` above, and the host
hypotheses come from `copies_complete` and `copies_square`. -/
example : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ q : Density,
    q.p = (1 / 65536 : ℝ) ^ 4 * (n : ℝ) ^ (-(2 / 3 : ℝ))
      ∧ 7 * q.p ≤ 1 / 2
      ∧ 31 * Real.log n + Real.log 4 ≤ n * q.p
      ∧ 1 ≤ (n : ℝ) * q.p
      ∧ scaleMin 2 6 ≤ scaleD n q 2 := by
  obtain ⟨n₀, h⟩ := degParamsEndpoint_squaresSharingEdge
  refine ⟨n₀, fun n hn => ?_⟩
  have hP := h n hn
  obtain ⟨q, hq⟩ := hP.exists_density
  have hθ := thetaP_squaresSharingEdge
  have hm := card_edgeFinset_squaresSharingEdge
  have hv : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have e10 : ((tailExp 2 : ℕ) : ℝ) + 1 = 31 := by norm_num [tailExp]
  refine ⟨q, by rw [hq, hθ], ?_, ?_, hP.one_le_np hq, ?_⟩
  · have := hP.mp_le hq; rw [hm] at this; exact_mod_cast this
  · have := hP.degree_le hq; rw [e10] at this; exact this
  · have := hP.scale_le hq; rw [hv] at this; exact this

/-- **No `DegParamsTheta` at `θ_P` for two squares sharing an edge** (the E6a audit, finding F1):
for any `κ`, `γ` and `n`, its moment field forces `γ > 0` (the left side is at least `1`, and
strictly so, while `n^γ ≤ 1` for `γ ≤ 0`), and then its overlap gap at the square `0123` would give
`6 − 4 + γ ≤ (2/3)(7 − 4) = 2`. -/
theorem not_degParamsTheta_squaresSharingEdge (κ γ : ℝ) (n : ℕ) :
    ¬ DegParamsTheta squaresSharingEdge 2 (thetaP squaresSharingEdge) κ γ n := by
  intro hP
  have hv : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have hn : 12 ≤ n := by have := hP.size; rw [hv] at this; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hγ : 0 < γ := by
    by_contra hγ
    have h1 : (n : ℝ) ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (not_lt.1 hγ)
    have hc : 1 ≤ Nat.clog 2 n := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
    have h2 : 2 ≤ Fintype.card (Fin 6) * momentOrder (tailExp 2) n := by
      rw [hv, momentOrder]
      nlinarith
    have h3 : (2 : ℝ) ≤ ((Fintype.card (Fin 6) * momentOrder (tailExp 2) n : ℕ) : ℝ) ^ 6 := by
      have h2' : (2 : ℝ) ≤ ((Fintype.card (Fin 6) * momentOrder (tailExp 2) n : ℕ) : ℝ) := by
        exact_mod_cast h2
      calc (2 : ℝ) ≤ ((Fintype.card (Fin 6) * momentOrder (tailExp 2) n : ℕ) : ℝ) := h2'
        _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
    have h4 := hP.moment
    rw [hv] at h4 h3
    linarith
  have hA : squareA ⊂ squaresSharingEdge.edgeFinset :=
    (critical_squaresSharingEdge_iff (by decide)).2 (Or.inl rfl) |>.1 |> fun hs =>
      Finset.ssubset_iff_subset_ne.2 ⟨hs, fun h => by
        have := congrArg card h
        rw [card_edgeFinset_squaresSharingEdge] at this
        exact absurd this (by decide)⟩
  have hg := hP.gap squareA hA (by decide)
  have hs : (support squareA).card = 4 := by decide
  have hc : squareA.card = 4 := by decide
  rw [hs, hc, thetaP_squaresSharingEdge, card_edgeFinset_squaresSharingEdge, hv] at hg
  norm_num at hg
  linarith

/-- Two squares sharing an edge: the parameters at `θ_P` exist, those of `GeneralTheta` do not. -/
example : (∃ κ : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → DegParamsEndpoint squaresSharingEdge 2 κ n)
    ∧ ∀ κ γ : ℝ, ∀ n : ℕ,
      ¬ DegParamsTheta squaresSharingEdge 2 (thetaP squaresSharingEdge) κ γ n :=
  ⟨endpointHyp_squaresSharingEdge.exists_degParams, not_degParamsTheta_squaresSharingEdge⟩

end TwoSquares

end EndpointParamsTest
