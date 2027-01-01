import QuantumQueryProblems.FourCycle.Subgraph.EndpointCalculus
import QuantumQueryProblems.FourCycle.Subgraph.EndpointPlant

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the closing step at the critical planting density

Milestone E6b of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`: S8's closing step
`queryBoundD_closing` (`Subgraph/QueryBoundD.lean`) at the critical planting density
`θ_P = thetaP H`, for the laws with the cap witnesses as extra forbidden family
(`Fc = capFamily T H`, milestone E1b): the negative law is the prior conditioned on legality (no
copy of `H`, and at most `L_* = 2^m` present critical copies through every slot), the planted
law keeps the caps. Additive: no existing declaration changes.

**What changes from S8, and what does not.** The closing step at `θ` reads the count of
interactions in one place, S7's forest hypotheses: their producer `forestHyp_of_pow` needs the
strict overlap condition `OverlapHyp H θ` and its gap, and the strict half of `OverlapHyp` fails
at `θ_P` as soon as a proper edge set of at least two edges is critical
(`overlapHyp_thetaP_iff`; for two squares sharing an edge, the two squares); and at `θ_P` the
count it bounds can be too large. It is for two squares sharing an edge (`Quadratic/Pivot.lean`),
the example that motivates the change; for a strictly 2-balanced pattern (`InterpHyp`), where
`θ_P = thetaS H` and `OverlapHyp H θ_P` holds, the old `InteractionBound` is still available at
`θ_P` for large hosts (E6b's audit checked this at `K₂,₃`). Three declarations of the old proof
are replaced:
* `compBound_upsilonD` (S8's `CompBound` at the empty family) by
  `Extra.compBound_upsilonD_pivot` (milestone E6a: the same bound for every extra family, under
  `Extra.ForestPivotHyp`, the forest hypotheses with the count of the non-product indicator
  `Nᵢⱼ`, `Quadratic.PivotBound`);
* `forestHyp_of_pow` by `forestPivotHyp_partnersGood_pow` at `A = tailExp d` (milestone E5: the
  forest pivot hypotheses at the cap family, on E4's partner event `PartnersGood T H (K_T/p)`,
  with total weight at most `w_max = v n`, the moment tail `n^{−A}`, S3's degree tail
  `2n e^{−c₀ np}` and occupancy `Λ = v ⌈4np⌉`, as at `θ`, and the count
  `d_I = min(2 · pivotCount H (K_T/p), v n)`, `K_T = partnerConst H c`);
* `rC_le_four_of` (planting at `θ` under `OverlapHyp`) by `rC_le_four_capFamily` (milestone E2:
  `r_C ≤ 4` for the laws at the cap family, at `θ_P`, under `2^{2m+v+1} v^v c ≤ 1` and
  `mp ≤ 1/2`).
Everything else applies as it is: the closing conditions `closing_conds`, the bound on `α`
(`alphaD_le_closing`, which does not see the count), the bound on `∑ β` (`sum_betaD_le_closing`
under `TailScale`, which asks of the count only `0 ≤ d_I ≤ X`; here `d_I ≤ v n`, so the old
`X = (12v + 2) n` serves).

**The coefficients.** `α` is S8's `alphaPar T H q d b`, unchanged: the forest hypotheses of E5
have the same `w_max` and `Λ` as those of `forestHyp_of_pow`, so the occupancy sum
`a = 2Λ + 2p w_max` is `aD v n q`. `β` is `betaParEndpoint T H q c d b`, S8's `betaPar` with
E5's count `min(2 · pivotCount H (K_T/p), v n)` in place of `min(4K/p, v n)`,
`K = momentConst H c`; every other argument is that of `betaPar`.

**The statements.**
* `betaParEndpoint`: the coefficient `β` at `θ_P`;
* `betaParEndpoint_nonneg`: `β ≥ 0` for `c ≥ 0`;
* `queryBoundD_closing_endpoint`: under the hypothesis list of the plan's section 4 (E6b),
  `CompBound` for the laws `Extra.negDist`, `Extra.posMix` at the cap family with
  `Υ = Extra.upsilonD T hE (capFamily T H) q R d b` at `R = D^{(d+1)/(d+2)}`, `αₑ = alphaPar`
  and `βₑ = betaParEndpoint` on every finite workspace, and the closing condition
  `sup α + ∑ β ≤ (closingConstD H d b c_M + 1) n^{−2} D^{−d/(d+2)}`, `D = np`;
* `EndpointHyp.closing_endpoint`: the same with the shape hypotheses (no isolated
  vertex, small edge sets acyclic, `1 ≤ d < m`, `d + 2 ≤ v`) read off `EndpointHyp H d`, and
  `EndpointHyp.edgeFinset_nonempty` (an edge).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

section Closing

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **`β` at the parameters at `θ_P`**: S8's `betaPar` with E5's count. The arguments other than
`ν` are the parameters of `forestPivotHyp_partnersGood_pow` at `A = tailExp d`: `wmax = vn`, the
degree tail `bd = 2n e^{−c₀ np}` with S2's constant `c₀ = cTail = 4 log 4 − 3` (not the density
constant `c`), the moment tail `bm = n^{−A}`, the non-product count
`min (2 · pivotCount H (K_T/p)) (vn)` with `K_T = partnerConst H c`, and the occupancy
`v ⌈4np⌉`. The growth factor `ν = nuD` is not E5's: it is the one `Extra.compBound_upsilonD_pivot`
asks for, chosen by the closing proof as in S8. -/
noncomputable def betaParEndpoint (q : Density) (c : ℝ) (d b : ℕ) : ℝ :=
  betaD T H q (radiusD n q d) d b ((Fintype.card V : ℝ) * n)
    (2 * n * Real.exp (-(cTail * n * q.p))) ((n : ℝ) ^ tailExp d)⁻¹
    (min (2 * pivotCount H (partnerConst H c / q.p)) ((Fintype.card V : ℝ) * n))
    ((Fintype.card V : ℝ) * (dThr n q : ℝ)) (nuD (Fintype.card V) n q d)

variable {T H}

/-- **`β ≥ 0` at `θ_P`**, for every `c ≥ 0`. -/
theorem betaParEndpoint_nonneg (q : Density) {c : ℝ} (hc0 : 0 ≤ c) (d b : ℕ) :
    0 ≤ betaParEndpoint T H q c d b := by
  have hp0 := q.pos
  have hR0 : 0 ≤ radiusD n q d := Real.rpow_nonneg (by positivity) _
  have ha0 : 0 ≤ aD (Fintype.card V) n q := by unfold aD; positivity
  have hν0 : 0 ≤ nuD (Fintype.card V) n q d := by unfold nuD; positivity
  have hκ0 : 0 ≤ partnerConst H c / q.p := div_nonneg (partnerConst_nonneg hc0) hp0.le
  have hP0 : 0 ≤ pivotCount H (partnerConst H c / q.p) := by unfold pivotCount; positivity
  exact betaD_nonneg q hR0 d b (by positivity) (by positivity) (by positivity)
    (le_min (by positivity) (by positivity)) (by positivity) hν0

/-- **The query bound at degree `d` at the critical planting density** (the plan's E6b):
`queryBoundD_closing` for the laws at the cap family `capFamily T H`, at `θ_P = thetaP H`. The
hypotheses: a copy of `H` in the host, an edge and no isolated vertex in `H`, every set of at
most `d + 1` edges acyclic, `1 ≤ d < m`, `d + 2 ≤ v`, `d ≤ 2b`, `n ≥ 2`, `0 ≤ c ≤ 1`, E2's
planting condition `2^{2m+v+1} v^v c ≤ 1`, the density `p ≤ c n^{−θ_P}` with `mp ≤ 1/2`, E5's
smallness `pivotConst H c ≤ 2/5`, E4's moment threshold `(v · momentOrder (A + v) n)^v ≤ n^γ`
(`γ = criticalGap H`) and `2^{m+v} m² ≤ n³` at `A = tailExp d`, the degree tail
`(A + 1) log n + log 4 ≤ np` (it also gives `np ≥ 1`), the scale `u = D^{1/(d+2)} ≥ scaleMin d v`,
`M ≥ c_M n^v` copies with `c_M > 0` and `n ≥ tailConstD H d b c_M`. On every finite workspace
`Y`:
* `Υ = Extra.upsilonD T hE (capFamily T H) q R d b` at `R = D^{(d+1)/(d+2)}` satisfies
  `CompBound` with `αₑ = alphaPar T H q d b` and `βₑ = betaParEndpoint T H q c d b` for every
  queried slot;
* **the closing condition** `sup_e α_e + ∑_e β_e ≤ K_H n^{−2} D^{−d/(d+2)}` with
  `K_H = closingConstD H d b c_M + 1`, the constant of S8. -/
theorem queryBoundD_closing_endpoint [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty)
    (hH : ∀ u, ∃ w, H.Adj u w) (q : Density) {d b : ℕ}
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
          * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2))) := by
  set v := Fintype.card V with hv
  have hv1 : 1 ≤ v := by omega
  have hv1' : (1 : ℝ) ≤ v := by exact_mod_cast hv1
  have hn1N : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1N
  have hn0 : (0 : ℝ) < n := by linarith
  have hp0 := q.pos
  have hp2 := q.le_half
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h1 : 1 ≤ (n : ℝ) * q.p := by
    have := Real.log_nonneg hn1
    have : (0 : ℝ) ≤ (tailExp d + 1) * Real.log n := by positivity
    linarith
  -- the forest hypotheses at the cap family (E5), and planting at `θ_P` (E2)
  have hF := forestPivotHyp_partnersGood_pow T hE q hH hn1N hc0 hc1 hp hK (tailExp d) hk hN
  have hr := rC_le_four_capFamily T H hE hH q hn1N hc0 hc hp hmp
  set u := scaleD n q d with hu_def
  have hu1 : 1 ≤ u := (one_le_scaleMin d v).trans hu
  have hDu : (n : ℝ) * q.p = u ^ (d + 2) := (scaleD_pow q d).symm
  have hRu : radiusD n q d = u ^ (d + 1) := radiusD_eq q d
  have hR1 : 1 ≤ radiusD n q d := by rw [hRu]; exact one_le_pow₀ hu1
  -- `a ≤ 12 v D`
  have hdT := dThr_le (n := n) (q := q) h1
  have ha0 : 0 ≤ aD v n q := by unfold aD; positivity
  have ha : aD v n q ≤ 12 * v * ((n : ℝ) * q.p) := by
    unfold aD
    have : (v : ℝ) * (dThr n q : ℝ) ≤ v * (5 * n * q.p) := by gcongr
    nlinarith
  obtain ⟨hRabs, hmix, hsc⟩ := closing_conds hd1 hv1 hu ha0 (by rw [← hDu]; exact ha)
  rw [← hRu] at hRabs hmix
  have hνeq : nuD v n q d = 1 + (aD v n q + 1) / u ^ (d + 1) := by rw [nuD, hRu]
  rw [← hνeq, ← hRu] at hsc
  -- the comparison criterion, under the forest pivot hypotheses (E6a)
  have hcb := Extra.compBound_upsilonD_pivot hF hac hdm (by omega) hdb hr hn1
    (le_mul_of_one_le_left hn0.le hv1') hR1 hRabs hmix le_rfl hsc Y
  refine ⟨hcb, ?_⟩
  -- the closing condition
  have := Host.nonempty_slot (T := T) hE
  rw [ciSup_const]
  have hα : alphaPar T H q d b ≤ closingConstD H d b cM * (((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹) :=
    alphaD_le_closing hdv hcM hM q hu1 hDu hRu ha0 ha
  have hX1 : (1 : ℝ) ≤ (12 * (v : ℝ) + 2) * n :=
    one_le_mul_of_one_le_of_one_le (by linarith) hn1
  have hvn : (v : ℝ) * n ≤ (12 * (v : ℝ) + 2) * n :=
    mul_le_mul_of_nonneg_right (by linarith) hn0.le
  have h6 : 12 * (v : ℝ) * ((n : ℝ) * q.p) ≤ 6 * v * n := by
    calc 12 * (v : ℝ) * ((n : ℝ) * q.p) ≤ 12 * (v : ℝ) * ((n : ℝ) * (1 / 2)) := by gcongr
      _ = 6 * v * n := by ring
  have h7 : 6 * (v : ℝ) * n + 2 * n ≤ (12 * (v : ℝ) + 2) * n := by
    have : 6 * (v : ℝ) * n ≤ 12 * (v : ℝ) * n := by
      have : (0 : ℝ) ≤ 6 * (v : ℝ) * n := by positivity
      linarith
    linarith
  have hnpn : (n : ℝ) * q.p ≤ n := mul_le_of_le_one_right hn0.le (by linarith)
  have hnX : (n : ℝ) ≤ (12 * (v : ℝ) + 2) * n := le_mul_of_one_le_left hn0.le (by linarith)
  -- the count of E5 is nonnegative and at most `v n`
  have hdI0 : 0 ≤ min (2 * pivotCount H (partnerConst H c / q.p)) ((v : ℝ) * n) :=
    (hF.star ∅ (by simp)).d_nonneg
  have hTS : TailScale q.p ((v : ℝ) * n) (2 * n * Real.exp (-(cTail * n * q.p)))
      ((v : ℝ) * (dThr n q : ℝ)) ((n : ℝ) ^ tailExp d)⁻¹
      (min (2 * pivotCount H (partnerConst H c / q.p)) ((v : ℝ) * n)) (nuD v n q d)
      (radiusD n q d) n ((12 * (v : ℝ) + 2) * n) ((n : ℝ) ^ tailExp d)⁻¹ := {
    one_le := hX1
    p_nonneg := hp0.le
    p_le := by linarith
    w_nonneg := by positivity
    w_le := hvn
    occ_nonneg := by positivity
    a_le := by
      change aD v n q ≤ _
      have : (0 : ℝ) ≤ 2 * n := by positivity
      linarith
    dI_nonneg := hdI0
    dI_le := (min_le_right _ _).trans hvn
    one_le_nu := by
      unfold nuD
      have : 0 ≤ (aD v n q + 1) / radiusD n q d := by positivity
      linarith
    nu_le := by
      unfold nuD
      have : (aD v n q + 1) / radiusD n q d ≤ aD v n q + 1 := div_le_self (by positivity) hR1
      linarith
    one_le_R := hR1
    R_le := by
      rw [hRu]
      calc u ^ (d + 1) ≤ u ^ (d + 2) := pow_le_pow_right₀ hu1 (by omega)
        _ = (n : ℝ) * q.p := hDu.symm
        _ ≤ n := hnpn
        _ ≤ _ := hnX
    n_le := hnX
    b'_nonneg := by positivity
    b'_le := (two_mul_exp_le_of_log_le (tailExp d) (by omega) hD).trans
      (half_le_self (by positivity))
    bm_nonneg := by positivity
    bm_le := le_rfl }
  have hβ : ∑ _e : ι, betaParEndpoint T H q c d b ≤ ((n : ℝ) ^ (d + 2))⁻¹ :=
    sum_betaD_le_closing hdv hcM hM q hn1 h1 hTS le_rfl le_rfl hKβ
  have hun : u ≤ n := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (d + 2) := pow_le_pow_right₀ hu1 (by omega)
      _ = (n : ℝ) * q.p := hDu.symm
      _ ≤ n := hnpn
  have hβ' : ((n : ℝ) ^ (d + 2))⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc (n : ℝ) ^ 2 * u ^ d ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ d := by
          have : 0 ≤ u := by linarith
          gcongr
      _ = (n : ℝ) ^ (d + 2) := by ring
  rw [rpow_neg_eq_scaleD q d (by linarith), ← hu_def]
  calc _ ≤ closingConstD H d b cM * (((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹)
        + ((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹ := add_le_add hα (hβ.trans hβ')
    _ = _ := by ring

/-- A pattern under `EndpointHyp` has an edge (it has at least three). -/
theorem EndpointHyp.edgeFinset_nonempty {d : ℕ} (hH : EndpointHyp H d) : H.edgeFinset.Nonempty :=
  Finset.card_pos.mp (by have := hH.three_le_card_edgeFinset; omega)

/-- **The closing step at `θ_P` under `EndpointHyp H d`**: `queryBoundD_closing_endpoint` with
the shape hypotheses read off the structure of the plan's section 1 (no isolated vertex, every
set of at most `d + 1` edges acyclic, `1 ≤ d < m` and `d + 2 ≤ v`; an edge exists by
`EndpointHyp.edgeFinset_nonempty`). -/
theorem EndpointHyp.closing_endpoint {d : ℕ} (hH : EndpointHyp H d)
    [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty) (q : Density) {b : ℕ} (hdb : d ≤ 2 * b)
    (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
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
  queryBoundD_closing_endpoint hE hH.noIsolated q hH.acyclic hH.one_le hH.lt_card_edgeFinset
    hH.add_two_le_card hdb hn hc0 hc1 hc hp hmp hK hk hN hD hu hcM hM hKβ Y

end Closing

end QuantumQueryProblems.FourCycle.Subgraph
