import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone E3 of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointPivot.lean

Each `example` restates a statement of milestone E3 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`
in full, with nothing abbreviated, and proves it by the library theorem, so that a change of
statement fails this file; the first section pins the new definitions:

* the definitions: the fibre points, the non-product indicator `NonProd` and its operator
  `nonProdOp`, `PivotBound` (both directions of its fields), `StarPivotHyp` and
  `ForestPivotHyp` (both directions);
* `NonProd` against `CondBern.Interact`: `Nᵢⱼ` implies `Aᵢⱼ`, and a kernel-checked example on three
  coordinates where `Aᵢⱼ` holds and `Nᵢⱼ` does not (the vacant slot `0`, whose insertion is
  illegal, interacts with `1` but is not in a non-product pair with it);
* Lemma 4.3 with `Nᵢⱼ`, Lemma 4.6 with `Nᵢⱼ`, the gateways under `PivotBound` ((13), the first
  step of [Ta, (16)], CGZ (4.29)), and `InteractionBound.toPivot`;
* the law of copies: `StarHyp.toPivot`, `starPivotHyp_of_pow`, the single-slot estimate
  `copyAvg_move_pivot`, (7) in the form of CGZ (4.29), `ForestHyp.toPivot` and
  `forestPivotHyp_of_pow`.
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density cTail dThr)
open QuantumQueryProblems.FourCycle.Quadratic (energy InteractionBound PivotBound NonProd nonProdOp
  fibrePt)
open scoped Matrix MatrixOrder ComplexOrder

/-! ## The definitions -/

section Definitions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

example (i j : ι) (w : ι → Bool) (a b : Bool) :
    fibrePt i j w a b = Function.update (Function.update w i a) j b :=
  rfl

example (μ : CondBern ι) (i j : ι) (x : ι → Bool) :
    NonProd μ i j x ↔ (Avoids μ.forbidden (fibrePt i j x true false)
      ∧ Avoids μ.forbidden (fibrePt i j x false true)
      ∧ ¬ Avoids μ.forbidden (fibrePt i j x true true)) :=
  Iff.rfl

example (μ : CondBern ι) (i j : ι) :
    nonProdOp μ i j = Matrix.diagonal fun x : μ.dist.Supp => if NonProd μ i j x.1 then 1 else 0 :=
  rfl

example (μ : CondBern ι) (w : ι → ℝ) (wmax : ℝ) (G : (ι → Bool) → Prop) [DecidablePred G]
    (b d : ℝ) (h1 : ∀ j, 0 ≤ w j) (h2 : ∑ j, w j ≤ wmax)
    (h3 : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (h4 : ∀ (i : ι) (x : μ.dist.Supp), G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if NonProd μ i j x.1 then 1 else 0) ≤ d)
    (h5 : 0 ≤ d) (h6 : d ≤ wmax) (h7 : μ.p * d ≤ 2 / 5) :
    PivotBound μ w wmax G b d :=
  ⟨h1, h2, h3, h4, h5, h6, h7⟩

example (μ : CondBern ι) (w : ι → ℝ) (wmax : ℝ) (G : (ι → Bool) → Prop) [DecidablePred G]
    (b d : ℝ) (h : PivotBound μ w wmax G b d) :
    (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ wmax
      ∧ μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b
      ∧ (∀ (i : ι) (x : μ.dist.Supp), G x.1 →
        ∑ j ∈ Finset.univ.erase i, w j * (if NonProd μ i j x.1 then 1 else 0) ≤ d)
      ∧ 0 ≤ d ∧ d ≤ wmax ∧ μ.p * d ≤ 2 / 5 :=
  ⟨h.weight_nonneg, h.sum_weight_le, h.prob_le, h.nonProd_le, h.d_nonneg, h.d_le, h.p_mul_d_le⟩

variable {W V : Type} [Fintype W] [DecidableEq W] {n : ℕ} [Fintype V] [DecidableEq V]

example (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) (wmax : ℝ) (G : (ι → Bool) → Prop) [DecidablePred G] (b d : ℝ) :
    StarPivotHyp T hE q wmax G b d ↔ ∀ U : Finset W, U.card ≤ Fintype.card V →
      PivotBound (subCB T H hE q) (T.vertWeight U) wmax G b d :=
  Iff.rfl

example (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) (wmax : ℝ) (G G' : (ι → Bool) → Prop) [DecidablePred G] [DecidablePred G']
    (b b' d Λ : ℝ) (h1 : StarPivotHyp T hE q wmax G b d)
    (h2 : ∀ U : Finset W, U.card ≤ Fintype.card V →
      DegreeBound (subCB T H hE q) (T.vertWeight U) wmax G' b' Λ) :
    ForestPivotHyp T hE q wmax G G' b b' d Λ :=
  ⟨h1, h2⟩

example (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) (wmax : ℝ) (G G' : (ι → Bool) → Prop) [DecidablePred G] [DecidablePred G']
    (b b' d Λ : ℝ) (h : ForestPivotHyp T hE q wmax G G' b b' d Λ) :
    StarPivotHyp T hE q wmax G b d ∧ ∀ U : Finset W, U.card ≤ Fintype.card V →
      DegreeBound (subCB T H hE q) (T.vertWeight U) wmax G' b' Λ :=
  ⟨h.star, h.degree⟩

end Definitions

/-! ## `NonProd` against `Interact` -/

section Compare

example {ι : Type} [Fintype ι] [DecidableEq ι] {μ : CondBern ι} {i j : ι} (hij : i ≠ j)
    {x : ι → Bool} (h : NonProd μ i j x) : μ.Interact i j x :=
  QuantumQueryProblems.FourCycle.Quadratic.interact_of_nonProd hij h

/-- The forbidden family `{{0, 1}, {0, 2}}` on three coordinates. -/
private noncomputable def μ3 : CondBern (Fin 3) where
  forbidden := {{0, 1}, {0, 2}}
  forbidden_nonempty := by decide
  p := 1 / 2
  p_pos := by norm_num
  p_le_half := le_rfl

/-- At `x = (0, 0, 1)` the vacant slot `0` cannot be inserted (it would complete `{0, 2}`), yet
`{0, 1}` is a forbidden set through `0` and `1` that is one elsewhere: `A₀₁(x)` holds. `N₀₁(x)`
fails, as its first setting `x + 0` is illegal. -/
example : μ3.Interact 0 1 ![false, false, true] ∧ ¬ NonProd μ3 0 1 ![false, false, true] := by
  refine ⟨⟨{0, 1}, by simp [μ3], by simp, by simp, by decide⟩, fun h => ?_⟩
  exact absurd (h.1 {0, 2} (by simp [μ3])) (by decide)

end Compare

/-! ## Lemma 4.3 and Lemma 4.6 with `Nᵢⱼ`, and the gateways -/

section Quadratic

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

example (μ : CondBern ι) {i j : ι} (hij : i ≠ j) :
    (μ.diffComm i j)ᴴ * μ.diffComm i j ≤ ((μ.p ^ 2 : ℝ) : ℂ) • nonProdOp μ i j ∧
    (μ.diffComm i j)ᴴ * μ.diffComm i j ≤ ((μ.p ^ 2 * (1 + μ.p) : ℝ) : ℂ) •
      ((nonProdOp μ i j * μ.dist.condDiff i)ᴴ * (nonProdOp μ i j * μ.dist.condDiff i)
        + (nonProdOp μ i j * μ.dist.condDiff j)ᴴ * (nonProdOp μ i j * μ.dist.condDiff j)) ∧
    -(((μ.p : ℝ) : ℂ) • (nonProdOp μ i j * (μ.dist.condDiff i + μ.dist.condDiff j)))
      ≤ μ.dist.condDiff i * μ.dist.condDiff j + μ.dist.condDiff j * μ.dist.condDiff i ∧
    (∀ (A : Type) [Fintype A] (f : JVec μ.dist.Supp A) (x : μ.dist.Supp),
      qNormSq (μ.dist.wvec (μ.diffComm i j * f) x)
        ≤ 4 * μ.p ^ 2 * (if NonProd μ i j x.1 then 1 else 0) * μ.dist.infNormSq f) :=
  QuantumQueryProblems.FourCycle.Quadratic.lemma_4_3_nonProd μ hij

example (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ} (hW : ∑ j, w j ≤ wmax)
    (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G] {b d R : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if NonProd μ i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (hdW : d ≤ wmax) (hpd : μ.p * d ≤ 2 / 5) (hR : 1 ≤ R)
    (f : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * f))
      ≤ 4 * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * f))
        + μ.p / R * jNormSq f + 64 * μ.p ^ 2 * wmax ^ 2 * b / R ^ 2 * μ.dist.infNormSq f :=
  QuantumQueryProblems.FourCycle.Quadratic.lemma_4_6_nonProd μ w hw hW i G hb hd hd0 hdW hpd hR f

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
  {b d : ℝ}

example (h : InteractionBound μ w wmax G b d) : PivotBound μ w wmax G b d :=
  h.toPivot

example (hP : PivotBound μ w wmax G b d) (i : ι) {R : ℝ} (hR : 1 ≤ R)
    (f : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * f))
      ≤ 4 * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * f))
        + μ.p / R * jNormSq f + 64 * μ.p ^ 2 * wmax ^ 2 * b / R ^ 2 * μ.dist.infNormSq f :=
  hP.lemma_4_6 i hR f

example (hP : PivotBound μ w wmax G b d) {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hvw : ∀ j, v j ≤ w j) (i : ι) (h : JVec μ.dist.Supp A) :
    ∑ j ∈ Finset.univ.erase i, v j * jNormSq (nonProdOp μ i j * h)
      ≤ d * jNormSq h + wmax * b * μ.dist.infNormSq h :=
  QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_nonProdOp_le hP hv hvw i h

example (hP : PivotBound μ w wmax G b d) (i : ι) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
        + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g :=
  QuantumQueryProblems.FourCycle.Quadratic.jNormSq_varOp_comm_condDiff_le_sum_pivot hP i g

example (hP : PivotBound μ w wmax G b d) (i : ι) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ (1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (μ.dist.condDiff i * g)
        + (1 + μ.p) * μ.p ^ 2 * d * energy μ.dist w g
        + 16 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g :=
  QuantumQueryProblems.FourCycle.Quadratic.jNormSq_varOp_comm_condDiff_le_pivot hP i g

end Quadratic

/-! ## The law of copies -/

section Copies

variable {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

example {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
    {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}
    (hS : StarHyp T hE q wmax G b d) : StarPivotHyp T hE q wmax G b d :=
  hS.toPivot

example (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 2 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (A' : ℕ)
    (hk : ((Fintype.card V * momentOrder A' n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A' + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    StarPivotHyp T hE q (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q)
      ((n : ℝ) ^ A')⁻¹ (min (4 * (momentConst H c / q.p)) (Fintype.card V * n)) :=
  starPivotHyp_of_pow T hE q hθ hγ hn hc0 hc1 hp hK A' hk hD

example {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
    {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ}
    (hS : StarPivotHyp T hE q wmax G b d) (C : T.Copy H) (i : ι) (hR : 1 ≤ R)
    (g : JVec (negDist T H hE q).Supp A) :
    jNormSq ((negDist T H hE q).condDiff i * (copyAvg T hE q R C * g))
      ≤ 4 * jNormSq (copyAvg T hE q R C * ((negDist T H hE q).condDiff i * g))
        + q.p / R * jNormSq g
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE q).infNormSq g :=
  copyAvg_move_pivot hS C i hR g

example {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
    [DecidablePred G'] {b b' d Λ : ℝ} (hP : PivotBound μ w wmax G b d)
    (hD : DegreeBound μ w wmax G' b' Λ) (i : ι) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ (1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (μ.dist.condDiff i * g)
        + (1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax) * jNormSq g
        + ((1 + μ.p) * μ.p ^ 2 * d * (2 * wmax * b') + 16 * μ.p ^ 2 * wmax ^ 2 * b)
          * μ.dist.infNormSq g :=
  jNormSq_varOp_comm_condDiff_le_of_degreeBound_pivot hP hD i g

example {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
    {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
    {b b' d Λ : ℝ} (hF : ForestHyp T hE q wmax G G' b b' d Λ) :
    ForestPivotHyp T hE q wmax G G' b b' d Λ :=
  hF.toPivot

example (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 2 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (A' : ℕ)
    (hk : ((Fintype.card V * momentOrder A' n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A' + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    ForestPivotHyp T hE q (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q)
      (fun x => ∀ w, T.degIn x w ≤ dThr n q) ((n : ℝ) ^ A')⁻¹
      (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (4 * (momentConst H c / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) :=
  forestPivotHyp_of_pow T hE q hθ hγ hn hc0 hc1 hp hK A' hk hD

end Copies
