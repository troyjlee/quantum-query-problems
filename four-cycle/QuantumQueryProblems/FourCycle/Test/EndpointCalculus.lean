import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone E6a of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 \
      four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointCalculus.lean

Milestone E6a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (modules `Quadratic.PivotTranslate`
and `Subgraph.EndpointCalculus`) restates the bounds of S3–S8 on the path to the comparison bound
of `Υ` under `Quadratic.PivotBound`, the count of the non-product indicator `Nᵢⱼ`, by translating
their proofs (`pivot_translate`). This file checks, with every statement written out in full:

* **the headline translations**, from [Ta, (15)] to `CompBound` for every extra family, with
  `PivotBound`, `Extra.StarPivotHyp` and `Extra.ForestPivotHyp` in their hypotheses, and the
  symmetry `nonProdOp_symm`;
* **the statements are the old ones with the count replaced**, by a substitution written here,
  independently of the tool: for each of the 66 entries of the dictionary, the type of the
  counterpart is the type of the source with the six carriers (`CondBern.Interact`, its
  decidability instance, `CondBern.interactOp`, `InteractionBound`, `Extra.StarHyp`,
  `Extra.ForestHyp`) and the two structure constructors replaced by theirs, symbol for symbol (for
  the adapter of S3's (7), the type of the adapter); and no translated statement reaches a
  carrier, through the values of definitions either (while `Extra.compBound_upsilonD` does);
* **the path is complete**: walking from `Extra.compBound_upsilonD` through the translated
  proofs, every declaration used that reaches a carrier is in the dictionary, and the translated
  theorems reached are exactly the 33 listed here, which are all the translated sources;
* **where the statements at `θ` meet the count**: walking from the statements of
  `Subgraph.GeneralTheta` and `Subgraph.Blocks.GirthUniform` through every declaration whose
  statement reaches no carrier, the only one that uses a carrier-reaching declaration is
  `queryBoundD_closing`, through `Subgraph.ForestHyp`, `forestHyp_of_pow` and
  `Subgraph.compBound_upsilonD`, which E6b replaces;
* **the old statements follow**: `Extra.compBound_upsilonD` and [Ta, (15)] from their
  translations and `Extra.ForestHyp.toPivot`, `InteractionBound.toPivot`;
* **the tool on new input**: a theorem written here, with a field and a projection of
  `InteractionBound`, translates, and the tool refuses a mismatched pair, a repeated source, a
  definition, a proof that uses an untranslated theorem ((25), `jNormSq_varOp_partial_le`), and a
  source with a universe parameter, paired through an adapter with a counterpart without one,
  used above universe `0` (it translates at universe `0`).
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density)
open QuantumQueryProblems.FourCycle.Quadratic (energy InteractionBound PivotBound NonProd
  nonProdOp)
open scoped Matrix MatrixOrder ComplexOrder

/-! ## The headline translations -/

section Generic

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {μ : CondBern ι}
  {w l : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
  {b b' d Λ R ν a c : ℝ}

/-- `Nᵢⱼ = Nⱼᵢ` as operators, for all `i, j`. -/
example (μ : CondBern ι) (i j : ι) : nonProdOp μ i j = nonProdOp μ j i :=
  QuantumQueryProblems.FourCycle.Quadratic.nonProdOp_symm μ i j

/-- [Ta, (15)] under `PivotBound`. -/
example (hI : PivotBound μ w wmax G b d) (g : JVec μ.dist.Supp A) :
    ∑ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
        - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ 3 * (μ.p * d) ^ 2 * energy μ.dist w g
        + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq g :=
  QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_varOp_comm_condDiff_le_pivot hI g

/-- [Ta, (22)] under `PivotBound`. -/
example (hI : PivotBound μ w wmax G b d) (hR : 1 ≤ R) (g : JVec μ.dist.Supp A) :
    ∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
      ≤ 3 * energy μ.dist w (resolvent R (μ.dist.varOp w) * g)
        + 32 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 * μ.dist.infNormSq g :=
  QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_resolvent_condDiff_le_pivot hI hR g

/-- (11) at `k = 1` under `PivotBound`. -/
example (hI : PivotBound μ w wmax G b d) (hR : 1 ≤ R) (f : JVec μ.dist.Supp A) :
    ∑ i, w i * (jInner (μ.dist.condDiff i * f)
        (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * f))).re
      ≤ 3 * R * jNormSq f + 16 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 * μ.dist.infNormSq f :=
  sum_re_jInner_condDiff_resolvent_le_pivot hI hR f

/-- The first bound of (13) under `PivotBound`. -/
example (hI : PivotBound μ w wmax G b d) (hD : DegreeBound μ w wmax G' b' Λ)
    (hw2 : ∀ j, w j ≤ 2) {L : List ι} (hL : L.Nodup) (h : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * ordProd μ.dist.condDiff L
        - ordProd μ.dist.condDiff L * μ.dist.varOp w) * h)
      ≤ 3 * L.length ^ 2 * 8 ^ L.length
          * ((1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (ordProd μ.dist.condDiff L * h)
            + mixConst (2 * Λ + 2 * μ.p * wmax) L.length * properSum μ L h)
        + 3 * L.length ^ 2 * 4 ^ L.length * mixTail μ.p wmax b' b d * μ.dist.infNormSq h :=
  jNormSq_varOp_comm_ordProd_le_pivot hI hD hw2 hL h

/-- (11) in the index form `S_{k+1}` under `PivotBound`. -/
example (hI : PivotBound μ w wmax G b d) (hR : 1 ≤ R) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hE : ∀ g : JVec μ.dist.Supp A, energy μ.dist w g ≤ a * jNormSq g + c * μ.dist.infNormSq g)
    (k : ℕ) (hscale : (1 + a / R) ^ (k - 1) ≤ R ^ 2) (h : JVec μ.dist.Supp A) :
    sPow μ.dist R w (k + 1) h
      ≤ (2 ^ (k / 2 + 2) - 1) * R * (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
        + 2 ^ k * (k + 1) * (1 + a / R) ^ k
          * ((32 * μ.p ^ 2 * wmax ^ 3 * b + c) / R ^ 2) * μ.dist.infNormSq h :=
  sPow_succ_le_pivot hI hR ha hc hE k hscale h

/-- The partial-sum consequence of (10) (the forms `J_k` of a partial sum, by induction from the
two directions of (10), `jPow_succ_le_pivot` and `le_jPow_succ_pivot`), under `PivotBound`. -/
example (hD : DegreeBound μ w wmax G' b' Λ) (hI : PivotBound μ w wmax G b d)
    (hl : ∀ i, 0 ≤ l i) (hlw : ∀ i, l i ≤ w i) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ) (hsc : ν ^ (k - 2) ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp l) k h
      ≤ 2 ^ (k * (k + 2)) * jPow R (μ.dist.varOp w) k h
        + 2 ^ (k * (k + 2)) * nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h :=
  jPow_partial_le_pivot hD hI hl hlw hR hν k hsc h

/-- (9) under `PivotBound`. -/
example (hD : DegreeBound μ w wmax G' b' Λ) (hI : PivotBound μ w wmax G b d)
    (hl : ∀ i, 0 ≤ l i) (hlw : ∀ i, l i ≤ w i) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ) (hsc : ν ^ (k - 2) ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
      ≤ 2 ^ (k * (k + 2)) * (jInner h (resolvent R (μ.dist.varOp l) ^ k * h)).re
        + nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h :=
  re_jInner_resolvent_pow_le_partial_pivot hD hI hl hlw hR hν k hsc h

/-- (11) under a degree bound and `PivotBound`. -/
example (hD : DegreeBound μ w wmax G' b' Λ) (hI : PivotBound μ w wmax G b d) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ) (hsc : ν ^ (k - 1) ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    sPow μ.dist R w (k + 1) h
      ≤ (2 ^ (k / 2 + 2) - 1) * R * (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
        + 2 ^ k * (k + 1) * ν ^ k
          * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2) * μ.dist.infNormSq h :=
  sPow_succ_le_of_degreeBound_pivot hD hI hR hν k hsc h

/-- One smoothing step under `PivotBound`. -/
example (hI : PivotBound μ w wmax G b d) (hD : DegreeBound μ w wmax G' b' Λ)
    (hw2 : ∀ j, w j ≤ 2) (hR : 0 < R) {J : List ι} (hJ : J.Nodup)
    (hRabs : 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length ≤ R ^ 2) (u : JVec μ.dist.Supp A) :
    jNormSq (ordProd μ.dist.condDiff J * (resolvent R (μ.dist.varOp w) * u))
      ≤ 4 * jNormSq (ordProd μ.dist.condDiff J * u)
        + 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
          * (mixConst (2 * Λ + 2 * μ.p * wmax) J.length / R ^ 2)
          * properSum μ J (resolvent R (μ.dist.varOp w) * u)
        + 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length * (mixTail μ.p wmax b' b d / R ^ 2)
          * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * u) :=
  jNormSq_ordProd_resolvent_mul_le_pivot hI hD hw2 hR hJ hRabs u

end Generic

section Family

variable {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
  [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {Fc : ExtraFamily T H} {q : Density}
  {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
  {b b' d Λ R ν : ℝ}

/-- (12), second estimate, under `Extra.ForestPivotHyp`. -/
example {r : ℕ} (F : ForestFamily T H r)
    (hF : Extra.ForestPivotHyp T hE Fc q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hn : 1 ≤ (n : ℝ))
    (hr : r ≤ Fintype.card V) (hsc : ν ^ (r - 2) ≤ R ^ 2) {c : ℕ} (hc : r ≤ 2 * c)
    (f : JVec (Extra.negDist T H hE Fc q).Supp A) :
    ∑ m ∈ F.mem, jNormSq (Extra.copyAvg T hE Fc q R m.1 ^ c
        * (ordProd (Extra.negDist T H hE Fc q).condDiff m.2 * f))
      ≤ forestConst r * R ^ r * jNormSq f
        + forestTail q.p wmax b' Λ b ν R n r * (Extra.negDist T H hE Fc q).infNormSq f :=
  Extra.ForestFamily.sum_jNormSq_copyAvg_pow_le_pivot F hF hR hν hn hr hsc hc f

/-- (14), second bound, under `Extra.ForestPivotHyp`. -/
example {r : ℕ} (Fm : ForestFamily T H r)
    (hF : Extra.ForestPivotHyp T hE Fc q wmax G G' b b' d Λ) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hr : r ≤ Fintype.card V)
    (hsc : ν ^ (r - 2) ≤ R ^ 2) {c : ℕ} (hc : r ≤ 2 * c)
    (f : JVec (Extra.negDist T H hE Fc q).Supp A) :
    ∑ m ∈ Fm.mem, jNormSq (ordProd (Extra.negDist T H hE Fc q).condDiff m.2
        * (Extra.copyAvg T hE Fc q R m.1 ^ c * f))
      ≤ smoothConst (2 * Λ + 2 * q.p * wmax) R r c * jNormSq f
        + smoothTailB q.p wmax b' Λ b d ν R n r c * (Extra.negDist T H hE Fc q).infNormSq f :=
  Extra.ForestFamily.sum_jNormSq_ordProd_smooth_le_pivot Fm hF hn hnw hR hRabs hmix hν hr hsc hc f

/-- (15) under `Extra.ForestPivotHyp`. -/
example {r : ℕ} (Fm : ForestFamily T H r)
    (hF : Extra.ForestPivotHyp T hE Fc q wmax G G' b b' d Λ) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) {e : ι} (he : ∀ m ∈ Fm.mem, e ∉ m.2)
    (f : JVec (Extra.negDist T H hE Fc q).Supp A) (l : ℕ) {t : ℕ} (ht : t ≤ r) :
    Extra.famLev hE Fc q Fm (fun C => Extra.queryErrPow T hE Fc q R e l f C) t
      ≤ queryY r ^ (l + t) * ((q.p * (128 * (r + 1) * 16 ^ r * smoothY r)
          * (2 ^ r * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t * jNormSq f
            + smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r
              * (Extra.negDist T H hE Fc q).infNormSq f)
        + 48 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d
          * (Extra.negDist T H hE Fc q).infNormSq f) / R ^ 2) :=
  Extra.ForestFamily.famLev_queryErrPow_le_pivot Fm hF hn hnw hR hRabs hmix he f l ht

/-- (15) at `r = t = k`, in the form of the coefficients, under `Extra.ForestPivotHyp`. -/
example {bm bd dI : ℝ} {k : ℕ} (Fm : ForestFamily T H k)
    (hF : Extra.ForestPivotHyp T hE Fc q wmax G G' bm bd dI Λ) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) {R : ℝ} (hR : 1 ≤ R) (hRabs : 12 * (k : ℝ) ^ 2 * 8 ^ k ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) k ≤ R ^ 2) {e : ι} (he : ∀ m ∈ Fm.mem, e ∉ m.2)
    (f : JVec (Extra.negDist T H hE Fc q).Supp A) (b : ℕ) :
    Extra.famLev hE Fc q Fm (fun C => Extra.queryErrPow T hE Fc q R e b f C) k
      ≤ qCoefD q.p (2 * Λ + 2 * q.p * wmax) R b k * jNormSq f
        + qTailD q.p wmax bd bm dI (2 * Λ + 2 * q.p * wmax) R n b k
          * (Extra.negDist T H hE Fc q).infNormSq f :=
  Extra.famLev_queryErrPow_le_coef_pivot Fm hF hn hnw hR hRabs hmix he f b

/-- **`CompBound` for `Υ` at degree `d`, for every extra family, under `Extra.ForestPivotHyp`**:
the hypotheses of S8's `Extra.compBound_upsilonD` with the forest pivot hypotheses in place of
the forest hypotheses; the map, the laws and the coefficients `alphaD`, `betaD` are S8's. -/
example [Nonempty (T.Copy H)] {bm bd dI : ℝ}
    (hF : Extra.ForestPivotHyp T hE Fc q wmax G G' bm bd dI Λ)
    {d b : ℕ} (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hd : d < H.edgeFinset.card) (hdv : d ≤ Fintype.card V) (hdb : d ≤ 2 * b)
    (hr : ∀ C, Extra.rC T H hE Fc q C ≤ 4) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) {R ν : ℝ}
    (hR : 1 ≤ R) (hRabs : 12 * (d : ℝ) ^ 2 * 8 ^ d ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) d ≤ R ^ 2)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hsc : ν ^ (d - 2) ≤ R ^ 2)
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (Extra.negDist T H hE Fc q)
      (fun cy : (Extra.posMix T H hE Fc q).Supp => cy.1.2) (fun x => x)
      (Extra.upsilonD T hE Fc q R d b)
      (fun _ => alphaD T H q R d b (2 * Λ + 2 * q.p * wmax))
      (fun _ => betaD T H q R d b wmax bd bm dI Λ ν) Y :=
  Extra.compBound_upsilonD_pivot hF hac hd hdv hdb hr hn hnw hR hRabs hmix hν hsc Y

/-! ## The old statements follow from the translations -/

/-- S8's `Extra.compBound_upsilonD`, from its translation and `Extra.ForestHyp.toPivot`. -/
example [Nonempty (T.Copy H)] {bm bd dI : ℝ}
    (hF : Extra.ForestHyp T hE Fc q wmax G G' bm bd dI Λ)
    {d b : ℕ} (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hd : d < H.edgeFinset.card) (hdv : d ≤ Fintype.card V) (hdb : d ≤ 2 * b)
    (hr : ∀ C, Extra.rC T H hE Fc q C ≤ 4) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) {R ν : ℝ}
    (hR : 1 ≤ R) (hRabs : 12 * (d : ℝ) ^ 2 * 8 ^ d ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) d ≤ R ^ 2)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hsc : ν ^ (d - 2) ≤ R ^ 2)
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (Extra.negDist T H hE Fc q)
      (fun cy : (Extra.posMix T H hE Fc q).Supp => cy.1.2) (fun x => x)
      (Extra.upsilonD T hE Fc q R d b)
      (fun _ => alphaD T H q R d b (2 * Λ + 2 * q.p * wmax))
      (fun _ => betaD T H q R d b wmax bd bm dI Λ ν) Y :=
  Extra.compBound_upsilonD_pivot hF.toPivot hac hd hdv hdb hr hn hnw hR hRabs hmix hν hsc Y

end Family

section Old

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι}
  {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}

/-- [Ta, (15)], from its translation and `InteractionBound.toPivot`. -/
example (hI : InteractionBound μ w wmax G b d) (g : JVec μ.dist.Supp A) :
    ∑ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
        - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ 3 * (μ.p * d) ^ 2 * energy μ.dist w g
        + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq g :=
  QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_varOp_comm_condDiff_le_pivot hI.toPivot g

end Old

/-! ## The statements are the old ones with the count replaced

The checks below are metaprograms over the environment; they fail the file (`throwError`) if a
check fails. The substitution is written here, not taken from the tool. -/

namespace EndpointCalculusTest

open Lean Meta Elab Command
open QuantumQueryProblems.FourCycle.PivotTranslate (dict Entry)

/-- The six carriers of the count and their counterparts, written independently of the tool. -/
def carriers : List (Name × Name) :=
  [(``CondBern.Interact, ``QuantumQueryProblems.FourCycle.Quadratic.NonProd),
   (``CondBern.instDecidablePredForallBoolInteract,
     ``QuantumQueryProblems.FourCycle.Quadratic.instDecidablePredForallBoolNonProd),
   (``CondBern.interactOp, ``QuantumQueryProblems.FourCycle.Quadratic.nonProdOp),
   (``QuantumQueryProblems.FourCycle.Quadratic.InteractionBound,
     ``QuantumQueryProblems.FourCycle.Quadratic.PivotBound),
   (``QuantumQueryProblems.FourCycle.Subgraph.Extra.StarHyp,
     ``QuantumQueryProblems.FourCycle.Subgraph.Extra.StarPivotHyp),
   (``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestHyp,
     ``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestPivotHyp)]

/-- The 33 theorems of the path, as the milestone lists them (private ones by their names). -/
def pathTheorems : List Name :=
  [``QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_varOp_comm_condDiff_le,
   ``QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_resolvent_condDiff_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.sum_re_jInner_condDiff_resolvent_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.mixTail_nonneg,
   ``QuantumQueryProblems.FourCycle.Subgraph.sqrt_jNormSq_varOp_comm_condDiff_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.sqrt_jNormSq_ordProd_varOp_comm_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.jNormSq_split_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.jNormSq_varOp_comm_ordProd_le,
   `QuantumQueryProblems.FourCycle.Subgraph.sPow_one_le,
   `QuantumQueryProblems.FourCycle.Subgraph.sPow_two_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.sPow_succ_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.sum_jNormSq_comm_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.sum_jNormSq_commErr_le,
   `QuantumQueryProblems.FourCycle.Subgraph.ten_even,
   `QuantumQueryProblems.FourCycle.Subgraph.ten_odd,
   ``QuantumQueryProblems.FourCycle.Subgraph.jPow_succ_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.le_jPow_succ,
   ``QuantumQueryProblems.FourCycle.Subgraph.jPow_partial_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.re_jInner_resolvent_pow_le_partial,
   ``QuantumQueryProblems.FourCycle.Subgraph.sPow_succ_le_of_degreeBound,
   ``QuantumQueryProblems.FourCycle.Subgraph.c1_le_one,
   ``QuantumQueryProblems.FourCycle.Subgraph.jNormSq_ordProd_resolvent_mul_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.sum_admLists_re_jInner_succ_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.sum_admLists_re_jInner_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestFamily.sum_jNormSq_copyAvg_pow_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.levSum_copyAvg_step_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.famLev_copyAvg_step_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestFamily.famLev_smooth_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestFamily.sum_jNormSq_ordProd_smooth_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.levSum_queryErrPow_step_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestFamily.famLev_queryErrPow_le,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.famLev_queryErrPow_le_coef,
   ``QuantumQueryProblems.FourCycle.Subgraph.Extra.compBound_upsilonD]

/-- The declarations of the two packages (this library and `QuantumQueryComplexity`). -/
def inPkg (n : Name) : Bool :=
  let u := privateToUserName n
  (`QuantumQueryProblems).isPrefixOf u || (`QuantumQueryComplexity).isPrefixOf u

/-- The carriers and the constructors of the two structures among them (which occur in the
types of their recursors). -/
def substitution : List (Name × Name) :=
  carriers ++
  [(``QuantumQueryProblems.FourCycle.Quadratic.InteractionBound.mk,
     ``QuantumQueryProblems.FourCycle.Quadratic.PivotBound.mk),
   (``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestHyp.mk,
     ``QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestPivotHyp.mk)]

/-- Replace the carriers in `e` (and the two constructors), at the counterpart's universe
levels. -/
def substCarriers (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const c us =>
      (substitution.lookup c).map fun c' =>
        let n := (env.find? c').map (·.levelParams.length) |>.getD 0
        .const c' (if n = us.length then us else [])
    | .proj s k x => (carriers.lookup s).map fun s' => .proj s' k x
    | _ => none

/-- Whether the declaration `c` reaches a carrier through its type and, for a definition or an
inductive type, its value or constructors (not through the proofs of theorems), within the two
packages; memoized. -/
partial def reaches (env : Environment) (c : Name) : StateM (NameMap Bool) Bool := do
  if (carriers.map (·.1)).contains c then return true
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
    if ← reaches env c' then
      r := true
      break
  modify (·.insert c r)
  return r

/-- The private declaration of an imported module named `n`, or `n`. -/
def resolve (env : Environment) (n : Name) : Name :=
  if env.contains n then n else
    (env.allImportedModuleNames.toList.filterMap fun m =>
      let p := Name.mkNum (`_private ++ m) 0 ++ n
      if env.contains p then some p else none).headD n

/-! The check of the substitution: for every entry, the counterpart's type (or the adapter's) is
the source's type with the carriers replaced, and a translated statement reaches no carrier. -/

run_cmd liftTermElabM do
  let env ← getEnv
  let d := dict env
  let mut memo : NameMap Bool := {}
  let mut n : Nat := 0
  for (src, ent) in d do
    let srcInfo ← getConstInfo src
    let tgtLvls := (← getConstInfo ent.tgt).levelParams
    let srcTy := if tgtLvls.isEmpty && !srcInfo.levelParams.isEmpty then
      srcInfo.type.instantiateLevelParams srcInfo.levelParams
        (srcInfo.levelParams.map fun _ => Level.zero) else srcInfo.type
    let expected := substCarriers env srcTy
    let actual ← match ent.adapter with
      | some a => inferType a
      | none => pure (← getConstInfo ent.tgt).type
    unless actual == expected do
      throwError "the type of the counterpart of {src} is not the substituted type"
    if ent.translated then
      let (r, m) := (actual.getUsedConstants.toList.anyM (reaches env)).run memo
      memo := m
      if r then
        throwError "the translated statement {ent.tgt} still reaches a carrier"
    n := n + 1
  unless n == 66 do
    throwError "the dictionary has {n} entries, not 66"

/-! The original `Extra.compBound_upsilonD` does reach the carriers through its hypotheses (so
the last check is not vacuous). -/

run_cmd liftTermElabM do
  let env ← getEnv
  let ty := (← getConstInfo
    ``QuantumQueryProblems.FourCycle.Subgraph.Extra.compBound_upsilonD).type
  let (r, _) := (ty.getUsedConstants.toList.anyM (reaches env)).run {}
  unless r do
    throwError "compBound_upsilonD does not reach a carrier"

/-! ## The path is complete

Walking from `Extra.compBound_upsilonD` through the statements and proofs of the translated
theorems: every declaration they use that reaches a carrier is in the dictionary, and the
translated theorems reached are exactly the 33 of `pathTheorems`, which are all the translated
sources. (A theorem they use whose statement reaches no carrier holds as it is, whatever its
proof uses: the walk does not enter it. A paired entry has its own proof: the walk stops there.)
-/

run_cmd liftTermElabM do
  let env ← getEnv
  let d := dict env
  let path := pathTheorems.map (resolve env)
  let translated := d.toList.filterMap fun (s, e) => if e.translated then some s else none
  unless translated.length == path.length && path.all translated.contains do
    throwError "the translated sources are not the 33 theorems of the path"
  let mut memo : NameMap Bool := {}
  let mut seen : NameSet := {}
  let mut todo := [``QuantumQueryProblems.FourCycle.Subgraph.Extra.compBound_upsilonD]
  let mut missing : Array Name := #[]
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      let used := ci.type.getUsedConstants.toList ++
        (match ci with
         | .thmInfo v => v.value.getUsedConstants.toList
         | _ => [])
      for k in used do
        match d.find? k with
        | some ent => if ent.translated then todo := k :: todo
        | none =>
          let (r, m) := (reaches env k).run memo
          memo := m
          if r && !(carriers.map (·.1)).contains k then missing := missing.push k
  unless missing.isEmpty do
    throwError "used on the path, reaching a carrier, not in the dictionary: {missing}"
  unless path.all seen.contains && seen.size == path.length do
    throwError "the translated theorems reached are not those of the path"

/-! ## Where the statements at `θ` meet the count

Walking from the statements at `θ` of `Subgraph.GeneralTheta` and from the block bound of
`Subgraph.Blocks.GirthUniform` through every declaration of the two packages whose statement
reaches no carrier (stopping at the dictionary): exactly one of them uses declarations that reach
a carrier, the closing step `queryBoundD_closing`, and those are S7's forest hypotheses at the
empty family, their producer and S8's `CompBound` at the empty family. These are what E6b replaces
(by `forestPivotHyp_partnersGood_pow` of E5 and `Extra.compBound_upsilonD_pivot` at the cap
family); nothing else on the way to the statements of section 1 of the plan depends on the
count. -/

run_cmd liftTermElabM do
  let env ← getEnv
  let d := dict env
  let mut memo : NameMap Bool := {}
  let mut seen : NameSet := {}
  let mut todo := [``QuantumQueryProblems.FourCycle.Subgraph.interpolation_lower_theta,
    ``QuantumQueryProblems.FourCycle.Subgraph.interpolation_detection_lower_theta,
    ``QuantumQueryProblems.FourCycle.Subgraph.interpolation_bipartite_lower_theta,
    ``QuantumQueryProblems.FourCycle.Subgraph.Blocks.girth_block_lower_uniform]
  let mut boundary : Array (Name × List Name) := #[]
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c || !inPkg c then continue
      seen := seen.insert c
      if d.contains c then continue
      let (r, m) := (reaches env c).run memo
      memo := m
      if r then continue
      let some ci := env.find? c | continue
      let kids := match ci with
        | .thmInfo v => v.value.getUsedConstants.toList
        | .defnInfo v => v.value.getUsedConstants.toList
        | _ => []
      let mut hits := []
      for k in kids do
        let (r, m) := (reaches env k).run memo
        memo := m
        if r && inPkg k then hits := hits ++ [k]
      unless hits.isEmpty do boundary := boundary.push (c, hits)
      todo := kids ++ todo
  let expected : Array (Name × List Name) :=
    #[(``QuantumQueryProblems.FourCycle.Subgraph.queryBoundD_closing,
      [``QuantumQueryProblems.FourCycle.Subgraph.ForestHyp,
       ``QuantumQueryProblems.FourCycle.Subgraph.forestHyp_of_pow,
       ``QuantumQueryProblems.FourCycle.Subgraph.compBound_upsilonD])]
  unless boundary == expected do
    throwError "the declarations at θ meeting the count are {boundary}"

end EndpointCalculusTest

/-! ## The tool on new input -/

namespace EndpointCalculusTest

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι}
  {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}

/-- A new theorem under `InteractionBound`, through `b_nonneg`, a field, a case analysis on the
structure and [Ta, (15)]. -/
theorem demo (hI : InteractionBound μ w wmax G b d) (g : JVec μ.dist.Supp A) :
    ((0 ≤ b ∧ ∀ i, 0 ≤ w i) ∧ 0 ≤ d) ∧
    ∑ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
        - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ 3 * (μ.p * d) ^ 2 * energy μ.dist w g
        + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq g :=
  ⟨⟨⟨hI.b_nonneg, hI.1⟩, by obtain ⟨-, -, -, -, hd, -⟩ := hI; exact hd⟩,
    QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_varOp_comm_condDiff_le hI g⟩

end EndpointCalculusTest

pivot_translate EndpointCalculusTest.demo

namespace EndpointCalculusTest

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι}
  {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}

example (hI : PivotBound μ w wmax G b d) (g : JVec μ.dist.Supp A) :
    ((0 ≤ b ∧ ∀ i, 0 ≤ w i) ∧ 0 ≤ d) ∧
    ∑ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
        - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ 3 * (μ.p * d) ^ 2 * energy μ.dist w g
        + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq g :=
  demo_pivot hI g

end EndpointCalculusTest

/-! The tool refuses a pair whose types do not match. -/

/--
error: pivot_map: the conclusion of `QuantumQueryProblems.FourCycle.Quadratic.PivotBound.b_nonneg`
  0 ≤ b
does not match the translated one
  PivotBound μ w wmax G b d
-/
#guard_msgs in
pivot_map QuantumQueryProblems.FourCycle.Quadratic.InteractionBound.toPivot =>
  QuantumQueryProblems.FourCycle.Quadratic.PivotBound.b_nonneg

/-! A repeated source. -/

/--
error: pivot_map: `QuantumQueryProblems.FourCycle.Quadratic.InteractionBound` is already in the
dictionary
-/
#guard_msgs (whitespace := lax) in
pivot_map QuantumQueryProblems.FourCycle.Quadratic.InteractionBound =>
  QuantumQueryProblems.FourCycle.Quadratic.PivotBound

/-! A definition. -/

/--
error: pivot_translate: `QuantumQueryProblems.FourCycle.Subgraph.Extra.upsilonD` is not a theorem
-/
#guard_msgs in
pivot_translate QuantumQueryProblems.FourCycle.Subgraph.Extra.upsilonD

/-! A proof that uses a theorem under `InteractionBound` outside the dictionary: (25), in the
proof of `jNormSq_resolvent_le_partial`. -/

/--
error: pivot_translate: the proof of
`QuantumQueryProblems.FourCycle.Quadratic.jNormSq_resolvent_le_partial` uses
[QuantumQueryProblems.FourCycle.Quadratic.jNormSq_varOp_partial_le], which mention a source of the
dictionary and are not in it: translate them first
-/
#guard_msgs (whitespace := lax) in
pivot_translate QuantumQueryProblems.FourCycle.Quadratic.jNormSq_resolvent_le_partial

/-! A source with a universe parameter, paired through an adapter with a counterpart without one:
the adapter is built at universe `0`, and a use of the source at universe `0` translates, while a
use at universe `1` is refused (the universe check runs on the adapter branch too). -/

namespace EndpointCalculusTest

theorem polySrc.{u} {_α : Type u} (P : Prop) (h : P) : P := h

theorem monoTgt (P : Prop) (h : P) : P := h

theorem usesPolyZero : True := @polySrc.{0} Nat True True.intro

theorem usesPolyOne : True := @polySrc.{1} Type True True.intro

end EndpointCalculusTest

pivot_map EndpointCalculusTest.polySrc => EndpointCalculusTest.monoTgt

pivot_translate EndpointCalculusTest.usesPolyZero

example : True := EndpointCalculusTest.usesPolyZero_pivot

/--
error: pivot_translate: `EndpointCalculusTest.polySrc` is used at universes [1], but its
counterpart `EndpointCalculusTest.monoTgt` has universe parameters []
-/
#guard_msgs (whitespace := lax) in
pivot_translate EndpointCalculusTest.usesPolyOne

/-! ## Axioms -/

/--
info: 'QuantumQueryProblems.FourCycle.Subgraph.Extra.compBound_upsilonD_pivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumQueryProblems.FourCycle.Subgraph.Extra.compBound_upsilonD_pivot
