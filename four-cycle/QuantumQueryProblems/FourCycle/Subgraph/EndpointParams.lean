import QuantumQueryProblems.FourCycle.Subgraph.EndpointPivot
import QuantumQueryProblems.FourCycle.Subgraph.EndpointPlant

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the parameters at the critical planting density

Sub-milestone E6c of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (section 4, "E6c. The parameters
at `θ_P`"): the choice of parameters for the closing step at `θ = θ_P = thetaP H`, the counterpart
of `DegParamsTheta` and `InterpHypTheta.exists_degParams` of `Subgraph.GeneralTheta`, which it does
not change. Throughout `m = |E(H)|`, `v = |V|`, `θ_P = thetaP H` and `γ = criticalGap H`
(milestone E0).

**Why not `DegParamsTheta` at `θ_P`.** `DegParamsTheta H d θ κ γ n` carries the overlap gap
`OverlapGap H θ γ` with a `γ` that its moment field forces to be positive, so it implies the strict
half of `OverlapHyp H θ`; at `θ_P` that fails exactly when a proper edge set of at least two edges
is critical (`overlapHyp_thetaP_iff`), as for two squares sharing an edge, which admit no
`DegParamsTheta` at `θ_P` for any `κ`, `γ`, `n` (the driver proves it; the E6a audit, finding F1).
At `θ_P` the gap is E0's critical gap, which bounds the noncritical sets only, and the count of the
single-slot estimate is E5's `PivotBound` at the cap family in place of S2's `InteractionBound`.

**The parameters** (`DegParamsEndpoint H d κ n`). The density is `p = κ^{d+2} n^{−θ_P}`, so
`c = κ^{d+2}` is the constant of `p ≤ c n^{−θ_P}` in E2, E4 and E5, and `D = np = u^{d+2}` with the
scale `u = κ n^{(1−θ_P)/(d+2)}` (`n_mul_p_eq_d`, `scaleD_eq_d` of `Subgraph.ParametersD`); the
resolvent power is `b = resPow d = ⌈d/2⌉` and the copy constant `c_M = copyConst v = (2^v v!)⁻¹`.
The fields:
* `verts : d + 2 ≤ v`, `edges : d < m`, `pos : 0 < κ`, `size : 2v ≤ n`;
* `plant : 2^{2m+v+1} v^v κ^{d+2} ≤ 1`, E2's planting condition
  (`half_le_probOf_plantOK_capFamily`, `rC_le_four_capFamily`);
* `pivot : pivotConst H (κ^{d+2}) ≤ 2/5`, E5's smallness condition on `c`. It gives `p d_I ≤ 2/5`
  for E5's interaction bound `d_I = min(2 · pivotCount H (K_T/p), v n)` (not the degree `d`), since
  `p d_I ≤ pivotConst H c`, and it is strictly stronger than `p d_I ≤ 2/5`;
* `moment : (v · momentOrder (tailExp d + v) n)^v ≤ n^{criticalGap H}`, E4's moment threshold at
  the tail `n^{−A}`, `A = tailExp d = 11d + 8`, at the moment order of decision E-D4;
* `cube : 2^{m+v} m² ≤ n³`, E4's threshold for the failure bound `n^{−A}`
  (`partnerFailure_le_pow`);
* `degree : (A + 1) log n + log 4 ≤ u^{d+2}`, the degree tail of S8's `TailScale`;
* `scale : scaleMin d v ≤ u` and `tail : tailConstD H d b c_M ≤ n`, as in `DegParamsTheta`.
There is no gap field and no moment constant `momentConst H c ≤ 1/10` (S2's count, which `pivot`
replaces).

**The consequences.** `DegParamsEndpoint.plant_consequences`: `κ^{d+2} ≤ 1/2` and
`m κ^{d+2} ≤ 1/2` (the form of `plant_consequences`, from `2m ≤ 2^{2m+v+1} v^v`). At a density with
`q.p = κ^{d+2} n^{−θ_P}` (one exists, `DegParamsEndpoint.exists_density`),
`DegParamsEndpoint.closing_hyps` gives, at `c = κ^{d+2}`, `b = resPow d` and `c_M = copyConst v`,
every numerical hypothesis of E6b's `queryBoundD_closing_endpoint` in the plan's list: `d < m`,
`d + 2 ≤ v`, `d ≤ 2b`, `2 ≤ n`, `0 ≤ c ≤ 1`, `2^{2m+v+1} v^v c ≤ 1`, `q.p ≤ c n^{−θ_P}`,
`m q.p ≤ 1/2`, `pivotConst H c ≤ 2/5`, the moment threshold, `2^{m+v} m² ≤ n³`,
`(A + 1) log n + log 4 ≤ np`, `scaleMin d v ≤ scaleD n q d`, `c_M > 0` and
`tailConstD H d b c_M ≤ n` (also `np ≥ 1`, `DegParamsEndpoint.one_le_np`). The rest of that list
is structural: an edge and no isolated vertex, `1 ≤ d` and the acyclicity of small edge sets come
from `EndpointHyp H d`, and the copies from the host: `DegParamsEndpoint.copies_complete` and
`DegParamsEndpoint.copies_square` give `Nonempty (T.Copy H)` and `c_M n^v ≤ #copies` on the
complete host, and on the square host for a pattern with a proper 2-colouring, from `size`. To
show that the fields meet the inputs of E5 and E2 directly, `DegParamsEndpoint.forestPivotHyp` is
E5's `forestPivotHyp_partnersGood_pow` at `A = tailExp d` (the forest pivot hypotheses at the cap
family, on E4's partner event, failure bound `n^{−A}`), and
`DegParamsEndpoint.half_le_probOf_plantOK` and `DegParamsEndpoint.rC_le_four` are E2's
`μ(G'_C) ≥ 1/2` and `r_C ≤ 4` at the cap family.

**The parameters exist for large `n`** (`EndpointHyp.exists_degParams`, the form of
`InterpHypTheta.exists_degParams`). First `κ` (`exists_kappa_endpoint`):
`κ = min(c₀, (2^{2m+v+1} v^v)⁻¹)` with `c₀ ∈ (0, 1]` from `exists_pivotConst_le`; since `κ ≤ 1`,
`κ^{d+2} ≤ κ`, and `pivotConst` is linear in `c` (`pivotConst_eq_mul`), both `plant` and `pivot`
hold. Then for every such `κ` the other fields hold for all large `n`
(`EndpointHyp.eventually_degParams`): `moment` by `moment_threshold_order` at `tailExp d + v` with
`γ = criticalGap H > 0` (`criticalGap_pos`), `cube` from `n ≥ 2^{m+v} m²`, `degree` by
`degree_threshold_d` with `ρ = (1 − θ_P)/(d + 2) > 0` (`θ_P < 1`, `EndpointHyp.thetaP_lt_one`), and
`scale` and `tail` as at `θ`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset

/-! ## The parameters -/

section Params

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The hypotheses on the parameters at the critical density** at degree `d`, constant `κ`
(density `p = κ^{d+2} n^{−θ_P}`) and side length `n`; see the module docstring. -/
structure DegParamsEndpoint (d : ℕ) (κ : ℝ) (n : ℕ) : Prop where
  /-- `d + 2 ≤ v` (the level counts of `Subgraph.QueryBoundD`). -/
  verts : d + 2 ≤ Fintype.card V
  /-- `d < m` (the local map at degree `d`). -/
  edges : d < H.edgeFinset.card
  /-- `κ > 0`. -/
  pos : 0 < κ
  /-- The planting condition of E2, `2^{2m+v+1} v^v κ^{d+2} ≤ 1`. -/
  plant : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
    * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1
  /-- E5's smallness condition `pivotConst H (κ^{d+2}) ≤ 2/5`, which gives `p d_I ≤ 2/5` for E5's
  interaction bound `d_I` (strictly stronger than that; `d_I` is not the degree `d`). -/
  pivot : pivotConst H (κ ^ (d + 2)) ≤ 2 / 5
  /-- The size `n ≥ 2v` (with it, the complete host has a copy and `M ≥ n^v/(2^v v!)` when `H` has
  no isolated vertex, and so has the square host for such an `H` with a proper 2-colouring;
  `copies_complete`, `copies_square`). -/
  size : 2 * Fintype.card V ≤ n
  /-- The moment threshold of E4 at the tail `n^{−A}`, `A = tailExp d = 11d + 8`, at the moment
  order `momentOrder (A + v) n` (E-D4), against the critical gap. -/
  moment : ((Fintype.card V * momentOrder (tailExp d + Fintype.card V) n : ℕ) : ℝ)
      ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H
  /-- The threshold `2^{m+v} m² ≤ n³` of E4's failure bound `n^{−A}`. -/
  cube : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 ≤ (n : ℝ) ^ 3
  /-- The degree threshold at the tail `n^{−A}`: `(A + 1) log n + log 4 ≤ np = u^{d+2}`, with
  `u = κ n^{(1−θ_P)/(d+2)}`. -/
  degree : (tailExp d + 1) * Real.log n + Real.log 4
    ≤ (κ * (n : ℝ) ^ ((1 - thetaP H) / ((d : ℝ) + 2))) ^ (d + 2)
  /-- The scale `u ≥ scaleMin d v` (the absorption conditions of (14) and (15)). -/
  scale : scaleMin d (Fintype.card V) ≤ κ * (n : ℝ) ^ ((1 - thetaP H) / ((d : ℝ) + 2))
  /-- `n ≥ tailConstD H d b c_M` at `b = resPow d`, `c_M = copyConst v` (the tails are absorbed). -/
  tail : tailConstD H d (resPow d) (copyConst (Fintype.card V)) ≤ n

variable {H}

/-- **The planting condition of E2 gives `κ^{d+2} ≤ 1/2` and `m κ^{d+2} ≤ 1/2`** (the form of
`plant_consequences` with E2's constant `2^{2m+v+1} v^v`, at least S1's `2^{m+v+1} v^v`). -/
theorem plant_consequences_endpoint {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (hv : 1 ≤ Fintype.card V)
    (hm : 1 ≤ H.edgeFinset.card)
    (hplant : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1) :
    κ ^ (d + 2) ≤ 1 / 2 ∧ (H.edgeFinset.card : ℝ) * κ ^ (d + 2) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ^ (H.edgeFinset.card + Fintype.card V + 1)
      ≤ 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  refine plant_consequences (H := H) hκ hv hm (le_trans ?_ hplant)
  have hvv : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by positivity
  have hk : (0 : ℝ) ≤ κ ^ (d + 2) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hvv) hk

variable {d : ℕ} {κ : ℝ} {n : ℕ}

/-- **The consequences of the planting condition**: `κ^{d+2} ≤ 1/2` and `m κ^{d+2} ≤ 1/2`. -/
theorem DegParamsEndpoint.plant_consequences (hP : DegParamsEndpoint H d κ n) :
    κ ^ (d + 2) ≤ 1 / 2 ∧ (H.edgeFinset.card : ℝ) * κ ^ (d + 2) ≤ 1 / 2 :=
  plant_consequences_endpoint hP.pos (by have := hP.verts; omega) (by have := hP.edges; omega)
    hP.plant

theorem DegParamsEndpoint.two_le (hP : DegParamsEndpoint H d κ n) : 2 ≤ n := by
  have := hP.size
  have := hP.verts
  omega

theorem DegParamsEndpoint.one_le (hP : DegParamsEndpoint H d κ n) : 1 ≤ n := by
  have := hP.two_le
  omega

/-- `H` has an edge (`d < m`). -/
theorem DegParamsEndpoint.edgeFinset_nonempty (hP : DegParamsEndpoint H d κ n) :
    H.edgeFinset.Nonempty :=
  Finset.card_pos.1 (by have := hP.edges; omega)

/-- `c = κ^{d+2} ≥ 0`. -/
theorem DegParamsEndpoint.c_nonneg (hP : DegParamsEndpoint H d κ n) : 0 ≤ κ ^ (d + 2) :=
  pow_nonneg hP.pos.le _

/-- `c = κ^{d+2} ≤ 1`. -/
theorem DegParamsEndpoint.c_le_one (hP : DegParamsEndpoint H d κ n) : κ ^ (d + 2) ≤ 1 := by
  have := hP.plant_consequences.1
  linarith

/-- **A density at the parameters**: there is a `q : Density` with `q.p = κ^{d+2} n^{−θ_P}`. -/
theorem DegParamsEndpoint.exists_density (hP : DegParamsEndpoint H d κ n) :
    ∃ q : Density, q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H) :=
  exists_density_d hP.pos hP.plant_consequences.1 thetaP_nonneg hP.one_le

/-- `m p ≤ 1/2` at `p = κ^{d+2} n^{−θ_P}`. -/
theorem DegParamsEndpoint.mp_le (hP : DegParamsEndpoint H d κ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) :
    (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hP.one_le
  have hrp : (n : ℝ) ^ (-thetaP H) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.2 thetaP_nonneg)
  have hc := hP.c_nonneg
  rw [hq]
  calc (H.edgeFinset.card : ℝ) * (κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H))
      ≤ (H.edgeFinset.card : ℝ) * (κ ^ (d + 2) * 1) := by gcongr
    _ ≤ 1 / 2 := by rw [mul_one]; exact hP.plant_consequences.2

/-- **The degree threshold at the density**: `(A + 1) log n + log 4 ≤ np`, `A = tailExp d`. -/
theorem DegParamsEndpoint.degree_le (hP : DegParamsEndpoint H d κ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) :
    (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p := by
  rw [n_mul_p_eq_d hP.one_le hq]
  exact hP.degree

/-- **`np ≥ 1`**: from the degree threshold, since `log n ≥ 0` and `log 4 ≥ 1`. -/
theorem DegParamsEndpoint.one_le_np (hP : DegParamsEndpoint H d κ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) : 1 ≤ (n : ℝ) * q.p := by
  have h := hP.degree_le hq
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hP.one_le)
  have h4 : 1 ≤ Real.log 4 := by
    have h2 : 1 / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this ⊢
      linarith
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hA : (0 : ℝ) ≤ ((tailExp d : ℕ) : ℝ) + 1 := by positivity
  have := mul_nonneg hA hlog
  linarith

/-- **The scale at the density**: `scaleMin d v ≤ scaleD n q d`. -/
theorem DegParamsEndpoint.scale_le (hP : DegParamsEndpoint H d κ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) :
    scaleMin d (Fintype.card V) ≤ scaleD n q d := by
  rw [scaleD_eq_d hP.pos.le hP.one_le hq]
  exact hP.scale

/-- **The numerical hypotheses of the closing step at `θ_P`** (the list of E6b's
`queryBoundD_closing_endpoint` in section 4 of the plan, at `c = κ^{d+2}`, `b = resPow d` and
`c_M = copyConst v`), at a density with `q.p = κ^{d+2} n^{−θ_P}`: `d < m`, `d + 2 ≤ v`, `d ≤ 2b`,
`2 ≤ n`, `0 ≤ c`, `c ≤ 1`, `2^{2m+v+1} v^v c ≤ 1`, `q.p ≤ c n^{−θ_P}`, `m q.p ≤ 1/2`,
`pivotConst H c ≤ 2/5`, `(v · momentOrder (tailExp d + v) n)^v ≤ n^{criticalGap H}`,
`2^{m+v} m² ≤ n³`, `(tailExp d + 1) log n + log 4 ≤ np`, `scaleMin d v ≤ scaleD n q d`, `c_M > 0`
and `tailConstD H d b c_M ≤ n`. -/
theorem DegParamsEndpoint.closing_hyps (hP : DegParamsEndpoint H d κ n) {q : Density}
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
  ⟨hP.edges, hP.verts, le_two_mul_resPow d, hP.two_le, hP.c_nonneg, hP.c_le_one, hP.plant, hq.le,
    hP.mp_le hq, hP.pivot, hP.moment, hP.cube, hP.degree_le hq, hP.scale_le hq,
    copyConst_pos _, hP.tail⟩

/-- **The copies of the complete host** (from `size`): for `H` without isolated vertices, the
complete host on `n` vertices has a copy of `H`, and `c_M n^v ≤ M`, `c_M = copyConst v`. -/
theorem DegParamsEndpoint.copies_complete (hP : DegParamsEndpoint H d κ n)
    (hH : ∀ u, ∃ w, H.Adj u w) :
    Nonempty ((Host.complete n).Copy H)
      ∧ copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V
        ≤ Fintype.card ((Host.complete n).Copy H) := by
  refine ⟨Host.nonempty_copy_complete hH hP.size, ?_⟩
  unfold copyConst
  rw [inv_mul_le_iff₀ (by positivity)]
  unfold Host.Copy
  rw [Fintype.card_coe]
  exact_mod_cast (Host.card_slotCopies_complete_bounds hH hP.size).1

/-- **The copies of the square host** (from `size`): for `H` without isolated vertices and with a
proper 2-colouring, the square host `Fin n × Fin n` has a copy of `H`, and `c_M n^v ≤ M`. -/
theorem DegParamsEndpoint.copies_square (hP : DegParamsEndpoint H d κ n)
    (hH : ∀ u, ∃ w, H.Adj u w) (col : H.Coloring Bool) :
    Nonempty ((Host.square n).Copy H)
      ∧ copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V
        ≤ Fintype.card ((Host.square n).Copy H) := by
  refine ⟨Host.nonempty_copy_square col hH hP.size, ?_⟩
  unfold copyConst
  rw [inv_mul_le_iff₀ (by positivity)]
  unfold Host.Copy
  rw [Fintype.card_coe]
  exact_mod_cast (Host.card_slotCopies_square_bounds col hH hP.size).1

end Params

/-! ## The inputs of E5 and E2 at the parameters -/

section Inputs

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} {κ : ℝ}

/-- **The forest pivot hypotheses at the parameters** (E5's `forestPivotHyp_partnersGood_pow` at
`A = tailExp d` and `c = κ^{d+2}`): for `H` without isolated vertices and `q.p = κ^{d+2} n^{−θ_P}`,
the law conditioned on legality satisfies `Extra.ForestPivotHyp` with total weight at most `v n`,
E4's partner event at level `K_T/p` (`K_T = partnerConst H (κ^{d+2})`), S3's degree event at
`⌈4np⌉`, failure bounds `n^{−A}` and `2n e^{−c₀ np}`,
`d' = min(2 · pivotCount H (K_T/p), v n)` and `Λ = v ⌈4np⌉`. -/
theorem DegParamsEndpoint.forestPivotHyp (hP : DegParamsEndpoint H d κ n)
    (hH : ∀ u, ∃ w, H.Adj u w) (T : Host ι W n) (hE : H.edgeFinset.Nonempty) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) :
    Extra.ForestPivotHyp T hE (capFamily T H) q (Fintype.card V * n)
      (PartnersGood T H (partnerConst H (κ ^ (d + 2)) / q.p))
      (fun x => ∀ w, T.degIn x w ≤ dThr n q)
      ((n : ℝ) ^ tailExp d)⁻¹ (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (2 * pivotCount H (partnerConst H (κ ^ (d + 2)) / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) :=
  forestPivotHyp_partnersGood_pow T hE q hH hP.one_le hP.c_nonneg hP.c_le_one hq.le hP.pivot
    (tailExp d) hP.moment hP.cube

/-- **Planting at the parameters** (E2's `half_le_probOf_plantOK_capFamily` at `c = κ^{d+2}`):
`μ(G'_C) ≥ 1/2` for every copy `C`. -/
theorem DegParamsEndpoint.half_le_probOf_plantOK (hP : DegParamsEndpoint H d κ n)
    (hH : ∀ u, ∃ w, H.Adj u w) (T : Host ι W n) (hE : H.edgeFinset.Nonempty) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) (C : T.Copy H) :
    1 / 2 ≤ (Extra.negDist T H hE (capFamily T H) q).probOf
      (Extra.PlantOK T H (capFamily T H) C.1) :=
  half_le_probOf_plantOK_capFamily T H hE hH q hP.one_le hP.c_nonneg hP.plant hq.le C

/-- **`r_C ≤ 4` at the parameters** (E2's `rC_le_four_capFamily` at `c = κ^{d+2}`, with
`m p ≤ 1/2` from `DegParamsEndpoint.mp_le`). -/
theorem DegParamsEndpoint.rC_le_four (hP : DegParamsEndpoint H d κ n)
    (hH : ∀ u, ∃ w, H.Adj u w) (T : Host ι W n) (hE : H.edgeFinset.Nonempty) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaP H)) (C : T.Copy H) :
    Extra.rC T H hE (capFamily T H) q C ≤ 4 :=
  rC_le_four_capFamily T H hE hH q hP.one_le hP.c_nonneg hP.plant hq.le (hP.mp_le hq) C

end Inputs

/-! ## The parameters for large `n` -/

section Exists

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {d : ℕ}

variable (H) in
/-- **The constant `κ`**: there is `κ ∈ (0, 1]` with E2's planting condition
`2^{2m+v+1} v^v κ^{d+2} ≤ 1` and E5's `pivotConst H (κ^{d+2}) ≤ 2/5`, namely
`κ = min(c₀, (2^{2m+v+1} v^v)⁻¹)` with `c₀` from `exists_pivotConst_le`. -/
theorem exists_kappa_endpoint (d : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1
      ∧ 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
          * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1
      ∧ pivotConst H (κ ^ (d + 2)) ≤ 2 / 5 := by
  obtain ⟨c₀, hc₀, hc₁, hK⟩ := exists_pivotConst_le (H := H)
  set P : ℝ := 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
    * (Fintype.card V : ℝ) ^ Fintype.card V with hPdef
  have hvv : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
    · simp [h0]
    · exact one_le_pow₀ (by exact_mod_cast h0)
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hvv
  have hP0 : 0 < P := by linarith
  have hK1 : 0 ≤ pivotConst H 1 := by
    unfold pivotConst partnerConst completionConst
    positivity
  set κ : ℝ := min c₀ P⁻¹ with hκdef
  have hκ0 : 0 < κ := lt_min hc₀ (inv_pos.2 hP0)
  have hκc : κ ≤ c₀ := min_le_left _ _
  have hκP : κ ≤ P⁻¹ := min_le_right _ _
  have hκ1 : κ ≤ 1 := hκc.trans hc₁
  have hκe : κ ^ (d + 2) ≤ κ := pow_le_of_le_one hκ0.le hκ1 (by omega)
  refine ⟨κ, hκ0, hκ1, ?_, ?_⟩
  · calc P * κ ^ (d + 2) ≤ P * P⁻¹ :=
          mul_le_mul_of_nonneg_left (hκe.trans hκP) hP0.le
      _ = 1 := mul_inv_cancel₀ hP0.ne'
  · rw [pivotConst_eq_mul]
    calc κ ^ (d + 2) * pivotConst H 1 ≤ c₀ * pivotConst H 1 :=
          mul_le_mul_of_nonneg_right (hκe.trans hκc) hK1
      _ = pivotConst H c₀ := (pivotConst_eq_mul c₀).symm
      _ ≤ 2 / 5 := hK

/-- **The parameters hold for large `n` at every admissible `κ`**: under `EndpointHyp H d`, for
every `κ > 0` with E2's planting condition and E5's `pivotConst H (κ^{d+2}) ≤ 2/5`, there is `n₀`
with `DegParamsEndpoint H d κ n` for every `n ≥ n₀`. -/
theorem EndpointHyp.eventually_degParams (hH : EndpointHyp H d) {κ : ℝ} (hκ0 : 0 < κ)
    (hplant : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * κ ^ (d + 2) ≤ 1)
    (hpivot : pivotConst H (κ ^ (d + 2)) ≤ 2 / 5) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → DegParamsEndpoint H d κ n := by
  have hv := hH.add_two_le_card
  have hdm := hH.lt_card_edgeFinset
  have hθ1 := hH.thetaP_lt_one
  set v := Fintype.card V with hvdef
  set m := H.edgeFinset.card with hmdef
  obtain ⟨γ, hγeq⟩ : ∃ γ : ℝ, criticalGap H = γ := ⟨_, rfl⟩
  have hγ : 0 < γ := hγeq ▸ criticalGap_pos
  set A := tailExp d with hAdef
  obtain ⟨g, hg⟩ : ∃ g : ℕ, 1 ≤ γ * g := ⟨⌈1 / γ⌉₊, by
    calc (1 : ℝ) = γ * (1 / γ) := (mul_one_div_cancel hγ.ne').symm
      _ ≤ γ * ⌈1 / γ⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hγ.le⟩
  have hve : (v : ℝ) ≤ γ * ((v * g : ℕ) : ℝ) := by
    push_cast
    calc (v : ℝ) = v * 1 := (mul_one _).symm
      _ ≤ v * (γ * g) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = γ * (v * g) := by ring
  obtain ⟨k₀, hk1, hke, hk⟩ := exists_pow_le_two_pow (v * (A + v + 3)) (v * g)
  set ρ : ℝ := (1 - thetaP H) / ((d : ℝ) + 2) with hρdef
  have hρ : 0 < ρ := div_pos (by linarith) (by positivity)
  have hκd : 0 < κ ^ (d + 2) := pow_pos hκ0 _
  set L : ℝ := max (max (((((A : ℕ) : ℝ) + 1) / ρ + 3) / κ ^ (d + 2))
    (scaleMin d v / κ)) 1 with hLdef
  have hL1 : 1 ≤ L := le_max_right _ _
  set N₃ : ℕ := 2 ^ (m + v) * m ^ 2 with hN₃def
  refine ⟨max (max (2 * v) (2 ^ k₀))
    (max ⌈L ^ ρ⁻¹⌉₊ (max ⌈tailConstD H d (resPow d) (copyConst v)⌉₊ N₃)), fun n hn => ?_⟩
  have hn2v : 2 * v ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnk : 2 ^ k₀ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnL : ⌈L ^ ρ⁻¹⌉₊ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnT : ⌈tailConstD H d (resPow d) (copyConst v)⌉₊ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hnN : N₃ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hnk
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hρL : L ≤ (n : ℝ) ^ ρ := by
    have h1 : L ^ ρ⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnL)
    calc L = (L ^ ρ⁻¹) ^ ρ := (Real.rpow_inv_rpow (by linarith) hρ.ne').symm
      _ ≤ (n : ℝ) ^ ρ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hρ.le
  have hρ1 : 1 ≤ (n : ℝ) ^ ρ := hL1.trans hρL
  exact {
    verts := hv
    edges := hdm
    pos := hκ0
    plant := hplant
    pivot := hpivot
    size := hn2v
    moment := hγeq ▸ moment_threshold_order (v := v) (A := A + v) (e := v * g) (k₀ := k₀)
      (by omega) hk1 hke hk hnk hγ.le hve
    cube := by
      have hN : ((N₃ : ℕ) : ℝ) = (2 : ℝ) ^ (m + v) * (m : ℝ) ^ 2 := by
        rw [hN₃def]; push_cast; ring
      calc (2 : ℝ) ^ (m + v) * (m : ℝ) ^ 2 = ((N₃ : ℕ) : ℝ) := hN.symm
        _ ≤ (n : ℝ) := by exact_mod_cast hnN
        _ ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1' (by norm_num)
    degree := by
      refine degree_threshold_d hρ hn1 (by omega) ?_
      have hT : ((((A : ℕ) : ℝ) + 1) / ρ + 3) / κ ^ (d + 2) ≤ (n : ℝ) ^ ρ :=
        (le_trans (le_max_left _ _) (le_max_left _ _)).trans hρL
      have hpow : (n : ℝ) ^ ρ ≤ ((n : ℝ) ^ ρ) ^ (d + 2 - 1) := le_self_pow₀ hρ1 (by omega)
      calc (((A : ℕ) : ℝ) + 1) / ρ + 3
          = κ ^ (d + 2) * (((((A : ℕ) : ℝ) + 1) / ρ + 3) / κ ^ (d + 2)) := by
            field_simp
        _ ≤ κ ^ (d + 2) * ((n : ℝ) ^ ρ) ^ (d + 2 - 1) :=
            mul_le_mul_of_nonneg_left (hT.trans hpow) hκd.le
    scale := by
      have hT : scaleMin d v / κ ≤ (n : ℝ) ^ ρ :=
        (le_trans (le_max_right _ _) (le_max_left _ _)).trans hρL
      calc scaleMin d v = κ * (scaleMin d v / κ) := by field_simp
        _ ≤ κ * (n : ℝ) ^ ρ := mul_le_mul_of_nonneg_left hT hκ0.le
    tail := (Nat.le_ceil _).trans (by exact_mod_cast hnT) }

/-- **The parameters exist for large `n`** (the form of `InterpHypTheta.exists_degParams` at the
critical density): under `EndpointHyp H d` there are `κ` and `n₀` with
`DegParamsEndpoint H d κ n` for every `n ≥ n₀`. -/
theorem EndpointHyp.exists_degParams (hH : EndpointHyp H d) :
    ∃ κ : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → DegParamsEndpoint H d κ n := by
  obtain ⟨κ, hκ0, -, hplant, hpivot⟩ := exists_kappa_endpoint H d
  obtain ⟨n₀, h⟩ := hH.eventually_degParams hκ0 hplant hpivot
  exact ⟨κ, n₀, h⟩

end Exists

end QuantumQueryProblems.FourCycle.Subgraph
