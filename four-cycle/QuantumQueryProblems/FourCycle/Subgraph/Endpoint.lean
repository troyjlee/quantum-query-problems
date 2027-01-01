import QuantumQueryProblems.FourCycle.Subgraph.EndpointClosing
import QuantumQueryProblems.FourCycle.Subgraph.EndpointParams

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the interpolation theorem at the critical planting density

Sub-milestone E6d of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (section 4, "E6d. The
statements"): the general interpolation theorem of `Subgraph.GeneralTheta` at the critical
planting density `θ_P = thetaP H`. It is the least planting exponent with the weak overlap
condition (`thetaP_le_iff`), so at a fixed prefactor the largest planting density
`p = c n^{−θ}`, and at it the overlap condition holds only with equality for the critical edge
sets. The source is the working notes `cyclic-patterns.tex`: the page "At the critical planting
density" (bookmarked `critical`) builds the laws at `θ_P` and proves the affine case, exponent
`1 + (1 − θ_P)/6`; the next page, "Higher degrees and partial stars" (bookmarked `powers`), gives
the exponent (7), `1 + (1 − θ)d/(2(d + 2))` for either law, which at `θ = θ_P` is the exponent
here. Additive: no existing declaration changes.

**The hypotheses** (`EndpointHyp H d`, milestone E0): `H` connected, of minimum degree at least
two, `1 ≤ d`, and every set of at most `d + 1` edges acyclic. That is `InterpHypTheta H d θ`
without the overlap condition and the bounds on `θ`: at `θ = θ_P` the weak half of the overlap
condition holds for every pattern (`weakOverlap_thetaP`), `0 < θ_P < 1` follows from the rest
(`EndpointHyp.thetaP_pos`, `EndpointHyp.thetaP_lt_one`), and the strict half fails exactly at the
critical proper edge sets with at least two edges (`overlapHyp_thetaP_iff`), as for two squares
sharing an edge. **The exponent** is `expoTheta (thetaP H) d = 1 + (1 − θ_P) d/(2(d + 2))`, the
exponent of `GeneralTheta` at `θ_P`; under `InterpHypTheta H d θ` it is at least the exponent at
`θ` (`InterpHypTheta.expoTheta_le_thetaP`), so these statements are at least as strong as those
of `GeneralTheta` for every admissible `θ`.

**The proof** is that of `GeneralTheta` with the three inputs at `θ` replaced by their forms at
`θ_P` (milestones E6b and E6c):
* the laws are those with the cap witnesses as extra forbidden family, `Fc = capFamily T H`
  (milestone E1b: the negative law is the prior conditioned on legality, no copy of `H` and at most
  `L_* = 2^m` present critical copies through every slot), and the comparison map is
  `Extra.upsilonD T hE (capFamily T H) q R d b`;
* the closing step is `EndpointHyp.closing_endpoint` (E6b's `queryBoundD_closing_endpoint`) in
  place of `queryBoundD_closing`, with `β = betaParEndpoint` in place of `betaPar` (`α = alphaPar`
  is unchanged);
* the parameters are `DegParamsEndpoint H d κ n` and `EndpointHyp.exists_degParams` (E6c) in place
  of `DegParamsTheta` and `InterpHypTheta.exists_degParams`; `DegParamsEndpoint.closing_hyps`
  supplies every numerical hypothesis of the closing step, and
  `DegParamsEndpoint.copies_complete`, `DegParamsEndpoint.copies_square` the copies of the hosts.
The finder (`Extra.promised_finding_bound_of_forall`, which holds for every extra family), the map
(`Extra.upsilonD_mulVec_ket`), the nonnegativity of the coefficients (`alphaD_nonneg`,
`betaParEndpoint_nonneg`), the square root of the closing bound (`sqrt_closing_eq_d` at `θ_P`),
the arithmetic of the endpoints (`lower_of_promised`) and the reductions to the complete host and
to the square host apply as they are. The promise is the same: the decider is asked to be correct
on the graphs with at most one copy of `H`, whatever the cap family; the cap family enters only the
laws, which the finder compares.

**The statements.**
* `deg_contract_endpoint`: at the parameters, `Υ|μ⟩ = |ν⟩`, `α, β ≥ 0`, `CompBound` on every
  finite workspace and `√(sup α + ∑ β) ≤ √K_H/(√(κ^d) n^{r})`, `r = expoTheta θ_P d`;
* `promised_bound_endpoint`, `promised_square_bound_endpoint`: the promised decision bound on any
  host with `M ≥ c_M n^v` copies, and on the square host for `H` with a proper 2-colouring;
* `interpolation_lower_endpoint`: on `Fin N`, every XOR decider with error at most `1/3` on the
  graphs with at most one copy of `H` makes `t ≥ c N^{r}` queries for `N ≥ N₀`;
* `interpolation_detection_lower_endpoint`: the same on all graphs;
* `interpolation_bipartite_lower_endpoint`: for `H` with a proper 2-colouring, the promised
  public-bipartition form on parts `Fin (N / 2)` and `Fin (N − N / 2)` (`BipLowerBound`).
The constants `c > 0` and `N₀` are existential (decision E-D5), as in `GeneralTheta`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open scoped Matrix

/-! ## The bounds at the parameters -/

section Bounds

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **The closing step at the parameters at `θ_P`** (the form of `deg_contract_theta`): under
`EndpointHyp H d` and `DegParamsEndpoint H d κ n`, in a host with a copy and `M ≥ c_M n^v` copies
(`c_M = copyConst v`), at a density with `q.p = κ^{d+2} n^{−θ_P}`, for the laws at the cap family
and `b = resPow d`: `Υ|μ⟩ = |ν⟩`, `α ≥ 0`, `β ≥ 0`, `CompBound` with `αₑ = alphaPar` and
`βₑ = betaParEndpoint` (at `c = κ^{d+2}`) on every finite workspace, and
`√(sup α + ∑ β) ≤ √(degConst H d)/(√(κ^d) n^{r})` with `r = expoTheta (thetaP H) d`. -/
theorem deg_contract_endpoint {d : ℕ} (hH : EndpointHyp H d) {κ : ℝ}
    (hP : DegParamsEndpoint H d κ n)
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
          / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expoTheta (thetaP H) d) := by
  obtain ⟨hdm, -, hdb, hn2, hc0, hc1, hplant, hp, hmp, hK, hk, hN, hD, hu, hcM, hKβ⟩ :=
    hP.closing_hyps hq
  have hn1 := hP.one_le
  have hκ := hP.pos
  have aux := hH.closing_endpoint hE q hdb hn2 hc0 hc1 hplant hp hmp hK hk hN hD hu hcM hM hKβ
  have hD1 := hP.one_le_np hq
  have hD0 : 0 < (n : ℝ) * q.p := by linarith
  have hR0 : 0 < radiusD n q d := Real.rpow_pos_of_pos hD0 _
  have ha0 : 0 ≤ aD (Fintype.card V) n q := by unfold aD; have := q.pos; positivity
  refine ⟨Extra.upsilonD_mulVec_ket hdm hR0 _, alphaD_nonneg q hR0 d _ ha0,
    betaParEndpoint_nonneg q hc0 d _, fun Y _ _ => (aux Y).1, ?_⟩
  calc _ ≤ Real.sqrt (degConst H d
        * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2)))) :=
        Real.sqrt_le_sqrt (aux Unit).2
    _ = _ := sqrt_closing_eq_d (degConst_nonneg H d) hκ hn1 hq

/-- **The promised decision bound at the parameters at `θ_P`** (the form of
`promised_bound_theta`): under `EndpointHyp H d` and `DegParamsEndpoint H d κ n`, in a host with a
copy and `M ≥ c_M n^v` copies, every XOR decider `A` with error at most `1/3` in `t` queries on
the promised inputs (at most one copy of `H`) has
`(3/2)·2^{−v} ≤ (192(v + 2)t + v²)·√(degConst H d)/(√(κ^d) n^{r})`, `r = expoTheta (thetaP H) d`:
the finder at the cap family (`Extra.promised_finding_bound_of_forall`) with the bounds of
`deg_contract_endpoint`. -/
theorem promised_bound_endpoint {d : ℕ} (hH : EndpointHyp H d) {κ : ℝ}
    (hP : DegParamsEndpoint H d κ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    {X : Type} [Fintype X] [DecidableEq X] (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d)
          / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expoTheta (thetaP H) d)) := by
  have hE := hH.edgeFinset_nonempty
  obtain ⟨q, hq⟩ := hP.exists_density
  obtain ⟨hU, hα, hβ, h41, hS⟩ := deg_contract_endpoint hH hP T hM hE q hq
  exact (Extra.promised_finding_bound_of_forall T H hE (capFamily T H) q _ hU (fun _ => hα)
    (fun _ => hβ) h41 A t hA).trans (mul_le_mul_of_nonneg_left hS (by positivity))

/-- **The promised square bound at `θ_P`** (the form of `promised_square_bound_theta`): for `H`
with a proper 2-colouring, the promised decision bound on the square host `Fin n × Fin n`, whose
copies `DegParamsEndpoint.copies_square` supplies. -/
theorem promised_square_bound_endpoint {d : ℕ} (hH : EndpointHyp H d)
    (col : H.Coloring Bool) {κ : ℝ} (hP : DegParamsEndpoint H d κ n)
    {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg (Fin n × Fin n) Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d)
          / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expoTheta (thetaP H) d)) := by
  obtain ⟨hne, hcount⟩ := hP.copies_square hH.noIsolated col
  exact promised_bound_endpoint hH hP (Host.square n) hcount A t (Host.xorComputes_square hA)

end Bounds

/-! ## The theorems at the critical planting density -/

section Endpoint

/-- **The interpolation theorem at the critical planting density** (the exponent (7) of the
working notes `cyclic-patterns.tex`, page `powers`, at `θ = θ_P`, with the laws of page
`critical`; with the promise): under `EndpointHyp H d` there are
`c > 0` and `N₀` such that for `N ≥ N₀`, every XOR decider on `Fin N` with error at most `1/3` on
the graphs with at most one copy of `H` makes `t ≥ c N^{r}` queries,
`r = expoTheta (thetaP H) d = 1 + (1 − θ_P) d/(2(d + 2))`. -/
theorem interpolation_lower_endpoint {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hH : EndpointHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies H G).card ≤ 1} => adjRead G.1)
        (fun G => answer H G.1) (1 / 3) →
      c * (N : ℝ) ^ expoTheta (thetaP H) d ≤ t := by
  obtain ⟨κ, n₀, hP⟩ := hH.exists_degParams
  have hκ := (hP n₀ le_rfl).pos
  set v := Fintype.card V with hvdef
  set a : ℝ := 3 / 2 * (1 / 2) ^ v with hadef
  set S : ℝ := Real.sqrt (degConst H d) with hSdef
  set κ' : ℝ := Real.sqrt (κ ^ d) with hκ'def
  set b : ℝ := 192 * ((v : ℝ) + 2) with hbdef
  set c : ℝ := (v : ℝ) ^ 2 with hcdef
  have hK : 0 < degConst H d := by
    unfold degConst
    have := closingConstD_nonneg (H := H) d (resPow d) (copyConst_pos v).le
    linarith
  have hS : 0 < S := Real.sqrt_pos.2 hK
  have hκ' : 0 < κ' := Real.sqrt_pos.2 (pow_pos hκ d)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 ≤ c := by positivity
  refine ⟨a * κ' / ((b + c) * S), by positivity, max n₀ (⌈c * S / (a * κ')⌉₊ + 1), ?_⟩
  intro N hN W _ _ A t hA
  have hPN := hP N (le_trans (le_max_left _ _) hN)
  have hNc : ⌈c * S / (a * κ')⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hne, hM⟩ := hPN.copies_complete hH.noIsolated
  have hA' : XorComputesWithErrorOn (A.restrictIdx Plain.offIdx) t
      (fun x : (Host.complete N).Promised H => x.1)
      (fun x => answer H ((Host.complete N).graph x.1)) (1 / 3) :=
    Lower.xorComputes_restrictIdx A Plain.offIdx t hA fun y =>
      ⟨⟨(Host.complete N).graph y.1, y.2⟩, Host.adjRead_complete_graph y.1, rfl⟩
  have key := promised_bound_endpoint hH hPN (Host.complete N) hM (A.restrictIdx Plain.offIdx) t
    hA'
  have hbig : c * S < a * κ' * N := by
    have h1 := Nat.le_ceil (c * S / (a * κ'))
    have h' : ((⌈c * S / (a * κ')⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNc
    push_cast at h'
    have haκ : 0 < a * κ' := by positivity
    rw [div_le_iff₀ haκ] at h1
    have := mul_le_mul_of_nonneg_left h' haκ.le
    nlinarith
  exact lower_of_promised ha hb hc hS hκ' hH.one_le_expoTheta hbig key

/-- **The unrestricted corollary at the critical planting density**: the same bound on all
graphs. -/
theorem interpolation_detection_lower_endpoint {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hH : EndpointHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G) (1 / 3) →
      c * (N : ℝ) ^ expoTheta (thetaP H) d ≤ t := by
  obtain ⟨c, hc, N₀, h⟩ := interpolation_lower_endpoint H hH
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN W _ _ A t hA
  exact h hN A t fun G => hA G.1

/-- **The bipartite form at the critical planting density** (the exponent (7) of the working
notes at `θ = θ_P`, known bipartition): for `H` with a proper 2-colouring and `EndpointHyp H d`
there are
`c > 0` and `N₀` such that for `N ≥ N₀`, every XOR decider for the graphs on the public parts
`Fin (N / 2)` and `Fin (N − N / 2)` with at most one copy of `H` makes at least `c N^{r}` queries
(`BipLowerBound H N (c N^r)`), `r = expoTheta (thetaP H) d`. -/
theorem interpolation_bipartite_lower_endpoint {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (col : H.Coloring Bool) {d : ℕ}
    (hH : EndpointHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      BipLowerBound H N (c * (N : ℝ) ^ expoTheta (thetaP H) d) := by
  obtain ⟨κ, n₀, hP⟩ := hH.exists_degParams
  have hκ := (hP n₀ le_rfl).pos
  set v := Fintype.card V with hvdef
  set a : ℝ := 3 / 2 * (1 / 2) ^ v with hadef
  set S : ℝ := Real.sqrt (degConst H d) with hSdef
  set κ' : ℝ := Real.sqrt (κ ^ d) with hκ'def
  set b : ℝ := 192 * ((v : ℝ) + 2) with hbdef
  set c : ℝ := (v : ℝ) ^ 2 with hcdef
  have hK : 0 < degConst H d := by
    unfold degConst
    have := closingConstD_nonneg (H := H) d (resPow d) (copyConst_pos v).le
    linarith
  have hS : 0 < S := Real.sqrt_pos.2 hK
  have hκ' : 0 < κ' := Real.sqrt_pos.2 (pow_pos hκ d)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 ≤ c := by positivity
  have hr1 := hH.one_le_expoTheta
  have hr2 : expoTheta (thetaP H) d ≤ 2 := by
    unfold expoTheta
    have := hH.thetaP_pos
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    nlinarith
  -- the constant for `n = N / 2`, and the loss `(N/2)^r ≥ N^r/3^2` for `N ≥ 2`
  set c₀ : ℝ := a * κ' / ((b + c) * S) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨c₀ / 9, by positivity, max (2 * n₀ + 2) (2 * ⌈c * S / (a * κ')⌉₊ + 4), ?_⟩
  intro N hN
  have hN1 : 2 * n₀ + 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 * ⌈c * S / (a * κ')⌉₊ + 4 ≤ N := le_trans (le_max_right _ _) hN
  have hn₀ : n₀ ≤ N / 2 := by omega
  have hPN := hP (N / 2) hn₀
  refine BipLowerBound.of_square hH.noIsolated fun A t hA => ?_
  have key := promised_square_bound_endpoint hH col hPN A t hA
  have hbig : c * S < a * κ' * ((N / 2 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (c * S / (a * κ'))
    have h' : ((⌈c * S / (a * κ')⌉₊ + 1 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈c * S / (a * κ')⌉₊ + 1 ≤ N / 2 by omega)
    push_cast at h'
    have haκ : 0 < a * κ' := by positivity
    rw [div_le_iff₀ haκ] at h1
    have := mul_le_mul_of_nonneg_left h' haκ.le
    nlinarith
  have hlow := lower_of_promised (t := t) ha hb hc hS hκ' hr1 hbig key
  -- `N ≤ 3 (N / 2)`, so `N^r ≤ 3^r (N/2)^r ≤ 9 (N/2)^r`
  have h3 : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 3 * (N / 2) by omega)
  have hr0 : 0 ≤ expoTheta (thetaP H) d := by linarith
  have hpow : (N : ℝ) ^ expoTheta (thetaP H) d
      ≤ 9 * ((N / 2 : ℕ) : ℝ) ^ expoTheta (thetaP H) d := by
    calc (N : ℝ) ^ expoTheta (thetaP H) d
        ≤ (3 * ((N / 2 : ℕ) : ℝ)) ^ expoTheta (thetaP H) d :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h3 hr0
      _ = (3 : ℝ) ^ expoTheta (thetaP H) d * ((N / 2 : ℕ) : ℝ) ^ expoTheta (thetaP H) d :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      _ ≤ (3 : ℝ) ^ (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ^ expoTheta (thetaP H) d := by
          gcongr
          · norm_num
      _ = 9 * ((N / 2 : ℕ) : ℝ) ^ expoTheta (thetaP H) d := by norm_num
  calc c₀ / 9 * (N : ℝ) ^ expoTheta (thetaP H) d
      ≤ c₀ / 9 * (9 * ((N / 2 : ℕ) : ℝ) ^ expoTheta (thetaP H) d) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = c₀ * ((N / 2 : ℕ) : ℝ) ^ expoTheta (thetaP H) d := by ring
    _ ≤ t := hlow

end Endpoint

end QuantumQueryProblems.FourCycle.Subgraph
