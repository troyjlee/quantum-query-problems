import QuantumQueryProblems.FourCycle.Quadratic.Pivot
import QuantumQueryProblems.FourCycle.Subgraph.Forests

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the single-slot estimate under `PivotBound`

Milestone E3 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`, third part: the single-slot
estimate of the law of copies (S4's `copyAvg_move`, `Subgraph/Smoothing.lean`), S3's (7) in the
form of CGZ (4.29) (`jNormSq_varOp_comm_condDiff_le_of_degreeBound`, `Subgraph/TwoSlot.lean`), and
the producers of S4's star hypotheses `StarHyp` and S7's forest hypotheses `ForestHyp`, restated
with `Quadratic.PivotBound` (the count of the non-product indicator `Nᵢⱼ`, `Quadratic.NonProd`) in
place of `Quadratic.InteractionBound` (the count of `Aᵢⱼ = CondBern.Interact`).
`Quadratic.Pivot` explains why the endpoint plan needs the new count. Additive: `StarHyp`,
`ForestHyp` and their consumers are unchanged.

**Notation** (as in `Subgraph.Smoothing`). `μ = subCB T H hE q`,
`Dᵢ = (negDist T H hE q).condDiff i`, `F_C = copyAvg T hE q R C = (I + B_{V(C)}/R)⁻¹` with
`B_U = ∑ᵢ vertWeight U i · Dᵢ`.

## Main results

* **The hypotheses.** `StarPivotHyp T hE q wmax G b d`: for every set `U` of at most `v = |V(H)|`
  host vertices, the star weights `vertWeight U` satisfy `PivotBound` with total weight at most
  `wmax`, event `G`, failure bound `b` and count bound `d` (the shape of `StarHyp`).
  `ForestPivotHyp T hE q wmax G G' b b' d Λ`: `StarPivotHyp` and S3's degree events
  `DegreeBound` for the same weights (the shape of `ForestHyp`).
* **The old hypotheses imply the new ones** with the same data: `StarHyp.toPivot` and
  `ForestHyp.toPivot` (through `Quadratic.InteractionBound.toPivot`).
* **The producers.** `starPivotHyp_of_pow` and `forestPivotHyp_of_pow`: the hypotheses of
  `starHyp_of_pow` and `forestHyp_of_pow` (S2's tails at a planting exponent with a positive
  overlap gap) give `StarPivotHyp` and `ForestPivotHyp` with the same parameters. At the critical
  density the new hypotheses are to come from milestone E5 instead.
* **The single-slot estimate** (`copyAvg_move_pivot`, S4's `copyAvg_move` under
  `StarPivotHyp`): for every copy `C`, slot `i` and `R ≥ 1`, on every finite workspace,
  `‖Dᵢ F_C g‖² ≤ 4‖F_C Dᵢ g‖² + (p/R)‖g‖² + (64 p² wmax² b / R²)‖g‖∞²`.
* **(7) in the form of CGZ (4.29)** (`jNormSq_varOp_comm_condDiff_le_of_degreeBound_pivot`, S3's
  form under `PivotBound`), with the degree event of (6) (`DegreeBound.of_pivotBound` builds one
  from the data of a `PivotBound`).

**Not restated here.** The rest of the calculus of S3–S8 takes `InteractionBound`; it reads the
count only through the three gateways that `Quadratic.Pivot` restates under `PivotBound` ((13),
the first step of [Ta, (16)], and Lemma 4.6), and Lemma 4.3 with `Aᵢⱼ`, which
`Quadratic.lemma_4_3_nonProd` restates with `Nᵢⱼ`. Switching the endpoint pipeline to the new
forms is milestone E6 of the plan.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Quadratic (InteractionBound PivotBound)
open scoped Matrix MatrixOrder ComplexOrder

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-! ## The degree event and (7) under `PivotBound` -/

section Seven

variable {A : Type} [Fintype A] {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ}
  {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G'] {b b' d Λ : ℝ}

/-- **The degree event of a `PivotBound`**: its weights, total and failure bound, with an occupancy
bound on its event (as `DegreeBound.of_interactionBound`). -/
theorem DegreeBound.of_pivotBound (hP : PivotBound μ w wmax G b d) (hΛ : 0 ≤ Λ)
    (hocc : ∀ x : μ.dist.Supp, G x.1 → ∑ j, w j * (if x.1 j then 1 else 0) ≤ Λ) :
    DegreeBound μ w wmax G b Λ where
  weight_nonneg := hP.weight_nonneg
  sum_weight_le := hP.sum_weight_le
  prob_le := hP.prob_le
  occ_nonneg := hΛ
  occ_le := hocc

/-- **(7) in the form of CGZ (4.29) under `PivotBound`** (S3's
`jNormSq_varOp_comm_condDiff_le_of_degreeBound` with the count of `Nᵢⱼ`): CGZ (4.29)
(`Quadratic.jNormSq_varOp_comm_condDiff_le_pivot`) with the energy bounded by (6) on a degree
event (which may differ from the event of the count bound):
`‖[H, Dᵢ] g‖² ≤ (1+p)(pd)² ‖Dᵢ g‖² + (1+p)p²d (2Λ + 2p wmax) ‖g‖²
  + ((1+p)p²d · 2 wmax b' + 16 p² wmax² b) ‖g‖∞²`. -/
theorem jNormSq_varOp_comm_condDiff_le_of_degreeBound_pivot (hP : PivotBound μ w wmax G b d)
    (hD : DegreeBound μ w wmax G' b' Λ) (i : ι) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ (1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (μ.dist.condDiff i * g)
        + (1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax) * jNormSq g
        + ((1 + μ.p) * μ.p ^ 2 * d * (2 * wmax * b') + 16 * μ.p ^ 2 * wmax ^ 2 * b)
          * μ.dist.infNormSq g := by
  have h1 := Quadratic.jNormSq_varOp_comm_condDiff_le_pivot hP i g
  have h2 := energy_le_of_degreeBound hD g
  have hc : 0 ≤ (1 + μ.p) * μ.p ^ 2 * d := by
    have := μ.p_pos
    have := hP.d_nonneg
    positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  nlinarith

end Seven

/-! ## The star hypotheses -/

section Star

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The star hypotheses with the non-product indicator**: for every set `U` of at most `v` host
vertices, the star weights `vertWeight U` satisfy `PivotBound` with total weight at most `wmax`
(a uniform bound, not the total itself), event `G`, failure bound `b` and count bound `d`. -/
def StarPivotHyp (wmax : ℝ) (G : (ι → Bool) → Prop) [DecidablePred G] (b d : ℝ) : Prop :=
  ∀ U : Finset W, U.card ≤ Fintype.card V →
    PivotBound (subCB T H hE q) (T.vertWeight U) wmax G b d

variable {T hE q} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}

/-- **S4's star hypotheses give the new ones**, with the same data. -/
theorem StarHyp.toPivot (hS : StarHyp T hE q wmax G b d) : StarPivotHyp T hE q wmax G b d :=
  fun U hU => (hS U hU).toPivot

/-- **The hypotheses for a copy**: the weights `h_C = vertWeight V(C)`. -/
theorem StarPivotHyp.copy (hS : StarPivotHyp T hE q wmax G b d) (C : T.Copy H) :
    PivotBound (subCB T H hE q) (T.vertWeight (T.verts C.1)) wmax G b d :=
  hS _ (Host.card_verts_le C.2)

theorem StarPivotHyp.b_nonneg (hS : StarPivotHyp T hE q wmax G b d) : 0 ≤ b :=
  (hS ∅ (by simp)).b_nonneg

end Star

section StarPower

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The star hypotheses from S2** (`starHyp_of_pow` through `StarHyp.toPivot`): with
`w = v n`, the good event `Good` at `y = 2K/p`, the failure bound `n^{−A}` and
`d = min(4K/p, v n)`. -/
theorem starPivotHyp_of_pow {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 2 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder A n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    StarPivotHyp T hE q (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q)
      ((n : ℝ) ^ A)⁻¹ (min (4 * (momentConst H c / q.p)) (Fintype.card V * n)) :=
  (starHyp_of_pow T hE q hθ hγ hn hc0 hc1 hp hK A hk hD).toPivot

end StarPower

/-! ## The single-slot estimate -/

section Move

variable {A : Type} [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
  [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
  {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ}

/-- **Moving one difference through `F_C` under `StarPivotHyp`** (S4's `copyAvg_move`, from
Lemma 4.6 with the non-product indicator, `Quadratic.PivotBound.lemma_4_6`):
`‖Dᵢ F_C g‖² ≤ 4‖F_C Dᵢ g‖² + (p/R)‖g‖² + (64 p² wmax² b / R²)‖g‖∞²`. -/
theorem copyAvg_move_pivot (hS : StarPivotHyp T hE q wmax G b d) (C : T.Copy H) (i : ι)
    (hR : 1 ≤ R) (g : JVec (negDist T H hE q).Supp A) :
    jNormSq ((negDist T H hE q).condDiff i * (copyAvg T hE q R C * g))
      ≤ 4 * jNormSq (copyAvg T hE q R C * ((negDist T H hE q).condDiff i * g))
        + q.p / R * jNormSq g
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE q).infNormSq g :=
  (hS.copy C).lemma_4_6 i hR g

end Move

/-! ## The forest hypotheses -/

section Forest

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The forest hypotheses with the non-product indicator**: the star hypotheses
`StarPivotHyp` and, for the same weights `vertWeight U` (`|U| ≤ v`), S3's degree event with one
occupancy bound `Λ` (the shape of S7's `ForestHyp`). -/
structure ForestPivotHyp (wmax : ℝ) (G G' : (ι → Bool) → Prop) [DecidablePred G]
    [DecidablePred G'] (b b' d Λ : ℝ) : Prop where
  /-- The count bounds of the non-product indicator. -/
  star : StarPivotHyp T hE q wmax G b d
  /-- The degree events (S3). -/
  degree : ∀ U : Finset W, U.card ≤ Fintype.card V →
    DegreeBound (subCB T H hE q) (T.vertWeight U) wmax G' b' Λ

variable {T hE q}

/-- **S7's forest hypotheses give the new ones**, with the same data. -/
theorem ForestHyp.toPivot {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
    [DecidablePred G'] {b b' d Λ : ℝ} (hF : ForestHyp T hE q wmax G G' b b' d Λ) :
    ForestPivotHyp T hE q wmax G G' b b' d Λ :=
  ⟨hF.star.toPivot, hF.degree⟩

/-- The count bound for the stars of a set of at most `v` vertices. -/
theorem ForestPivotHyp.pivot {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
    [DecidablePred G'] {b b' d Λ : ℝ} (hF : ForestPivotHyp T hE q wmax G G' b b' d Λ)
    {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    PivotBound (subCB T H hE q) (T.vertWeight U) wmax G b d :=
  hF.star U hU

variable (T hE q)

/-- **The forest hypotheses from S2 and S3** (`forestHyp_of_pow` through `ForestHyp.toPivot`),
with `Λ = v ⌈4np⌉`. -/
theorem forestPivotHyp_of_pow {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ)
    (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (A' : ℕ)
    (hk : ((Fintype.card V * momentOrder A' n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A' + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    ForestPivotHyp T hE q (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q)
      (fun x => ∀ w, T.degIn x w ≤ dThr n q) ((n : ℝ) ^ A')⁻¹
      (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (4 * (momentConst H c / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) :=
  (forestHyp_of_pow T hE q hθ hγ hn hc0 hc1 hp hK A' hk hD).toPivot

end Forest

end QuantumQueryProblems.FourCycle.Subgraph
