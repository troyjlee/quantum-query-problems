import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone S4 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphQueryBound.lean

Each `example` restates a statement of milestone S4 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
(the quadratic query bound: `Subgraph.Families`, `Smoothing`, `QueryError`, `QueryBound`) in full,
with nothing abbreviated, and proves it by the library theorem, so that a change of statement
fails this file. The analytic definitions the statements use are pinned by `rfl`: the star
hypothesis, the partial and copy averages, the five family sums (the three squared norms and the
two energies), the query error, the map `Υ`, the per-copy discrepancy, the family brackets, the
labelled family of an index, `α`, `β`, the radius, `K_H` and the two classes of copies
(`classA`, `classB`, against their `Finset.univ.filter` definitions). The admissibility and
labelled-family definitions themselves (`AdmFamily`, `labFamily`, `famIdx`) are not unfolded
here; they are checked through the statements about them (the size and star
bound of a family, the family counts and the coverage lemmas):

* the families: the size of an admissible family and its star bound (a)–(b), neither slot of a
  labelled family is the query, the two family counts, `v ≥ 4` for a triangle-free pattern with
  `m ≥ 3` edges, the two coverage lemmas, the cover sum over pairs, and triangle-freeness from
  `InterpHyp H d`, `d ≥ 2`;
* the smoothing: the partial averages `F_U`, `F_C` and the star hypothesis, `F_{U'} ⪯ F_U`, the
  star hypothesis from S2, (27′) and (26′), and Proposition 16′ (orders zero to two and the two
  energies);
* the query error: `[Qₑ, F_C] = (h_C(e)/R) F_C Kₑ F_C` and Proposition 17′ (orders zero to two);
* the query bound: the map `Υ`, its constant preservation, the split (45) and its vanishing away
  from the query, the per-copy bounds, the class sums, the family brackets, the coefficients `α`,
  `β` and the comparison bound `CompBound`;
* the closing condition: `R = D^{3/4}`, `R⁴ = D³`, `D/R² = D^{−1/2}`, the constant `K_H`, the
  bounds on `α` and on `∑ₑ β`, `closing_le`, the check at `C₄` against `queryBound13`, and
  `queryBound_closing` (S2's star hypothesis at `A = 8`, gap a).
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density Rect)
open QuantumQueryProblems.FourCycle.Quadratic (InteractionBound energy)
open scoped Matrix MatrixOrder ComplexOrder

/-! ## The families -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    (J : AdmFamily T H) : J.triples.card ≤ n ^ 2 :=
  J.card_le

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    (J : AdmFamily T H) (ψ : ι → ι → ℝ) (hψ : ∀ i ∈ T.star J.u, ∀ j ∈ T.star (J.v i), 0 ≤ ψ i j) :
    ∑ t ∈ J.triples, ψ t.2.1 t.2.2 ≤ ∑ i ∈ T.star J.u, ∑ j ∈ T.star (J.v i), ψ i j :=
  J.sum_le_sum_star ψ hψ

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {e : ι} {r : Role V} {σ : V → W} {t : T.Copy H × ι × ι}
    (ht : t ∈ (labFamily T H e r σ).triples) : t.2.1 ≠ e ∧ t.2.2 ≠ e :=
  labFamily_ne ht

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (e : ι) :
    (famIdx T H e (pinsA H)).card
      ≤ 16 * Fintype.card V ^ 6 * Fintype.card W ^ (Fintype.card V - 4) :=
  card_famIdx_pinsA_le e

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (e : ι) :
    (famIdx T H e (pinsB V)).card
      ≤ 8 * Fintype.card V ^ 5 * Fintype.card W ^ (Fintype.card V - 3) :=
  card_famIdx_pinsB_le e

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hT : H.CliqueFree 3) (hm : 3 ≤ H.edgeFinset.card) : 4 ≤ Fintype.card V :=
  four_le_card_of_cliqueFree hT hm

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hT : H.CliqueFree 3) {e : ι} {C : T.Copy H} (heC : e ∈ C.1) {S : Finset ι}
    (hS : S ∈ (C.1.erase e).powersetCard 2) :
    ∃ x ∈ famIdx T H e (pinsA H), ∃ t ∈ (labFamily T H e x.1.1 x.2).triples,
      t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S :=
  cover_classA hT heC hS

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {e : ι} {C : T.Copy H} (heC : e ∉ C.1) {w : W} (hw : w ∈ T.ends e)
    (hwC : w ∈ T.verts C.1) {S : Finset ι} (hS : S ∈ C.1.powersetCard 2) :
    ∃ x ∈ famIdx T H e (pinsB V), ∃ t ∈ (labFamily T H e x.1.1 x.2).triples,
      t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S :=
  cover_classB heC hw hwC hS

example {ι W V κ : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    (I : Finset κ) (F : κ → AdmFamily T H) (𝒦 : Finset (T.Copy H)) (U : T.Copy H → Finset ι)
    (hcov : ∀ C ∈ 𝒦, ∀ S ∈ (U C).powersetCard 2, ∃ k ∈ I, ∃ t ∈ (F k).triples,
      t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S)
    (χ : T.Copy H → Finset ι → ℝ) (φ : T.Copy H × ι × ι → ℝ) (hφ : ∀ t, 0 ≤ φ t)
    (hχφ : ∀ k ∈ I, ∀ t ∈ (F k).triples, χ t.1 {t.2.1, t.2.2} ≤ φ t) :
    ∑ C ∈ 𝒦, ∑ S ∈ (U C).powersetCard 2, χ C S ≤ ∑ k ∈ I, ∑ t ∈ (F k).triples, φ t :=
  sum_coverPairs_le I F 𝒦 U hcov χ φ hφ hχφ

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hH : InterpHyp H d) (hd : 2 ≤ d) : H.CliqueFree 3 :=
  hH.cliqueFree_three hd

/-! ## The smoothing -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (R : ℝ) (U : Finset W) :
    vertAvg T hE q R U = resolvent R ((negDist T H hE q).varOp (T.vertWeight U)) :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (R : ℝ) (C : T.Copy H) :
    copyAvg T hE q R C = vertAvg T hE q R (T.verts C.1) :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (wmax : ℝ) (G : (ι → Bool) → Prop)
    [DecidablePred G] (b d : ℝ) :
    StarHyp T hE q wmax G b d
      = ∀ U : Finset W, U.card ≤ Fintype.card V →
          InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d :=
  rfl

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) (J : AdmFamily T H)
    (y : T.Copy H → JVec (negDist T H hE q).Supp A) :
    famNormSq hE q J y = ∑ t ∈ J.triples, jNormSq (y t.1)
      ∧ famDiffSq hE q J y = ∑ t ∈ J.triples, (jNormSq ((negDist T H hE q).condDiff t.2.1 * y t.1)
          + jNormSq ((negDist T H hE q).condDiff t.2.2 * y t.1))
      ∧ famMixSq hE q J y = ∑ t ∈ J.triples, jNormSq ((negDist T H hE q).condDiff t.2.2
          * ((negDist T H hE q).condDiff t.2.1 * y t.1)) :=
  ⟨rfl, rfl, rfl⟩

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) (J : AdmFamily T H)
    (y : T.Copy H → JVec (negDist T H hE q).Supp A) :
    famEnergy hE q J y
        = ∑ t ∈ J.triples, energy (negDist T H hE q) (T.vertWeight (T.verts t.1.1)) (y t.1)
      ∧ famDiffEnergy hE q J y
        = ∑ t ∈ J.triples, (energy (negDist T H hE q) (T.vertWeight (T.verts t.1.1))
              ((negDist T H hE q).condDiff t.2.1 * y t.1)
            + energy (negDist T H hE q) (T.vertWeight (T.verts t.1.1))
              ((negDist T H hE q).condDiff t.2.2 * y t.1)) :=
  ⟨rfl, rfl⟩

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {hE : H.edgeFinset.Nonempty} {q : Density} {R : ℝ} (hR : 0 < R) {U U' : Finset W}
    (h : U ⊆ U') : vertAvg T hE q R U' ≤ vertAvg T hE q R U :=
  vertAvg_anti hR h

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder A n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    StarHyp T hE q (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q)
      ((n : ℝ) ^ A)⁻¹ (min (4 * (momentConst H c / q.p)) (Fintype.card V * n)) :=
  starHyp_of_pow T hE q hθ hγ hn hc0 hc1 hp hK A hk hD

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ} (hS : StarHyp T hE q wmax G b d)
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (J : AdmFamily T H) (f : JVec (negDist T H hE q).Supp A) :
    ∑ t ∈ J.triples, ((jInner ((negDist T H hE q).condDiff t.2.1 * f)
          (copyAvg T hE q R t.1 * ((negDist T H hE q).condDiff t.2.1 * f))).re
        + (jInner ((negDist T H hE q).condDiff t.2.2 * f)
          (copyAvg T hE q R t.1 * ((negDist T H hE q).condDiff t.2.2 * f))).re)
      ≤ 6 * n * R * jNormSq f + 8 * wmax ^ 4 * b / R ^ 2 * (negDist T H hE q).infNormSq f :=
  sum_re_jInner_copyAvg_condDiff_le hS hnw hR J f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ} (hS : StarHyp T hE q wmax G b d)
    (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (J : AdmFamily T H)
    (f : JVec (negDist T H hE q).Supp A) :
    ∑ t ∈ J.triples, jNormSq (copyAvg T hE q R t.1
        * ((negDist T H hE q).condDiff t.2.2 * ((negDist T H hE q).condDiff t.2.1 * f)))
      ≤ 45 * R ^ 2 * jNormSq f + 11000 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f :=
  sum_jNormSq_copyAvg_condDiff_condDiff_le hS hn hnw hR J f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {R : ℝ} (hR : 0 < R)
    (J : AdmFamily T H) (f : JVec (negDist T H hE q).Supp A) :
    famNormSq hE q J (fun C => copyAvg T hE q R C * f) ≤ n ^ 2 * jNormSq f :=
  famNormSq_smoothed_le hR J f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {R : ℝ} (hR : 0 < R)
    (J : AdmFamily T H) (f : JVec (negDist T H hE q).Supp A) :
    famEnergy hE q J (fun C => copyAvg T hE q R C * f) ≤ R / 4 * n ^ 2 * jNormSq f :=
  famEnergy_smoothed_le hR J f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ} (hS : StarHyp T hE q wmax G b d)
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H)
    (f : JVec (negDist T H hE q).Supp A) :
    famDiffSq hE q J (fun C => copyAvg T hE q R C * f)
      ≤ 26 * n * R * jNormSq f + 520 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f :=
  famDiffSq_smoothed_le hS hnw hR hnp J f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ} (hS : StarHyp T hE q wmax G b d)
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H)
    (f : JVec (negDist T H hE q).Supp A) :
    famDiffEnergy hE q J (fun C => copyAvg T hE q R C * f)
      ≤ 16 * n * R ^ 2 * jNormSq f + 200 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f :=
  famDiffEnergy_smoothed_le hS hnw hR hnp J f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ} (hS : StarHyp T hE q wmax G b d)
    (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) (f : JVec (negDist T H hE q).Supp A) :
    famMixSq hE q J (fun C => copyAvg T hE q R C * f)
      ≤ 2000 * R ^ 2 * jNormSq f + 120000 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f :=
  famMixSq_smoothed_le hS hn hnw hR hR12 hnp J f

/-! ## The query error -/

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (T : Host ι W n) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) (R : ℝ) (e : ι)
    (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    queryErr T hE q R e f C
      = (readPhase (fun x : (negDist T H hE q).Supp => x.1) e * copyAvg T hE q R C
        - copyAvg T hE q R C * readPhase (fun x : (negDist T H hE q).Supp => x.1) e) * f :=
  rfl

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {R : ℝ} (hR : 0 < R) (e : ι)
    (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    queryErr T hE q R e f C = ((T.vertWeight (T.verts C.1) e / R : ℝ) : ℂ) •
      (copyAvg T hE q R C * ((negDist T H hE q).recordComm e * (copyAvg T hE q R C * f))) :=
  queryErr_eq hR e f C

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {R : ℝ} (hR : 0 < R)
    (J : AdmFamily T H) (e : ι) (f : JVec (negDist T H hE q).Supp A) :
    famNormSq hE q J (queryErr T hE q R e f) ≤ 16 * q.p * n ^ 2 / R ^ 2 * jNormSq f :=
  famNormSq_queryErr_le hR J e f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ} (hS : StarHyp T hE q wmax G b d)
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H)
    {e : ι} (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE q).Supp A) :
    famDiffSq hE q J (queryErr T hE q R e f)
      ≤ (3328 * q.p * n / R + 288 * q.p ^ 2 * n ^ 2 / R ^ 2) * jNormSq f
        + 42000 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f :=
  famDiffSq_queryErr_le hS hnw hR hnp J he f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ} (hS : StarHyp T hE q wmax G b d)
    (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE q).Supp A) :
    famMixSq hE q J (queryErr T hE q R e f)
      ≤ (520000 * q.p + 160000 * q.p ^ 2 * n / R + 24000 * q.p ^ 3 * n ^ 2 / R ^ 2) * jNormSq f
        + 20000000 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f :=
  famMixSq_queryErr_le hS hn hnw hR hR12 hnp J he f

/-! ## The query bound -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) [Nonempty (T.Copy H)] (R : ℝ) :
    upsilonS T hE q R = stackMap T H hE q fun C => localMap T H hE q C 2 * copyAvg T hE q R C :=
  rfl

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (T : Host ι W n) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) (R : ℝ) (e : ι)
    (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    copyErr T hE q R e f C
      = phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
          (fun x : (negDist T H hE q).Supp => x.1)
          (localMap T H hE q C 2 * copyAvg T hE q R C) e * f :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {hE : H.edgeFinset.Nonempty} {q : Density} [Nonempty (T.Copy H)]
    (hm : 3 ≤ H.edgeFinset.card) {R : ℝ} (hR : 0 < R) :
    upsilonS T hE q R *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket :=
  upsilonS_mulVec_ket hm hR

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} (R : ℝ) (e : ι)
    (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    copyErr T hE q R e f C
      = phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
          (fun x : (negDist T H hE q).Supp => x.1) (localMap T H hE q C 2) e
          * (copyAvg T hE q R C * f)
        + localMap T H hE q C 2 * queryErr T hE q R e f C :=
  copyErr_eq R e f C

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {R : ℝ} (hR : 0 < R) {e : ι}
    (f : JVec (negDist T H hE q).Supp A) {C : T.Copy H} (heC : e ∉ C.1)
    (hw : ∀ w ∈ T.ends e, w ∉ T.verts C.1) :
    copyErr T hE q R e f C = 0 :=
  copyErr_eq_zero hR f heC hw

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} (C : T.Copy H)
    (hm : 3 ≤ H.edgeFinset.card) (hr : rC T H hE q C ≤ 4) {R : ℝ} {e : ι} (he : e ∈ C.1)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (copyErr T hE q R e f C)
      ≤ 8 * 2 ^ H.edgeFinset.card * ∑ S ∈ (C.1.erase e).powersetCard 2,
            jNormSq (mixDiff T H hE q C S (copyAvg T hE q R C * f))
        + 2 * 2 ^ H.edgeFinset.card * ((4 + 4 / q.p) * jNormSq (queryErr T hE q R e f C)
          + (4 / q.p + 4 / q.p ^ 2) * ∑ i ∈ C.1.erase e,
              jNormSq ((negDist T H hE q).condDiff i * queryErr T hE q R e f C)
          + ∑ S ∈ (C.1.erase e).powersetCard 2,
              jNormSq (mixDiff T H hE q C S (queryErr T hE q R e f C))) :=
  jNormSq_copyErr_le_of_mem C hm hr he f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} (C : T.Copy H)
    (hm : 3 ≤ H.edgeFinset.card) (hr : rC T H hE q C ≤ 4) {R : ℝ} {e : ι} (he : e ∉ C.1)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (copyErr T hE q R e f C)
      ≤ 2 ^ H.edgeFinset.card * (4 * jNormSq (queryErr T hE q R e f C)
        + 4 / q.p * ∑ i ∈ C.1,
            jNormSq ((negDist T H hE q).condDiff i * queryErr T hE q R e f C)
        + ∑ S ∈ C.1.powersetCard 2, jNormSq (mixDiff T H hE q C S (queryErr T hE q R e f C))) :=
  jNormSq_copyErr_le_of_not_mem C hm hr he f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) (J : AdmFamily T H) (R : ℝ)
    (e : ι) (f : JVec (negDist T H hE q).Supp A) :
    famBracketA hE q J R e f
        = 32 / q.p ^ 2 * famMixSq hE q J (fun C => copyAvg T hE q R C * f)
          + (8 + 8 / q.p) * famNormSq hE q J (queryErr T hE q R e f)
          + (8 / q.p + 8 / q.p ^ 2) * famDiffSq hE q J (queryErr T hE q R e f)
          + 8 / q.p ^ 2 * famMixSq hE q J (queryErr T hE q R e f)
      ∧ famBracketB hE q J R e f
        = 4 * famNormSq hE q J (queryErr T hE q R e f)
          + 4 / q.p * famDiffSq hE q J (queryErr T hE q R e f)
          + 4 / q.p ^ 2 * famMixSq hE q J (queryErr T hE q R e f) :=
  ⟨rfl, rfl⟩

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (e : ι) (x : Σ _ : Role V × Finset V, V → W) :
    famOf T H e x = labFamily T H e x.1.1 x.2 :=
  rfl

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} (hT : H.CliqueFree 3)
    (hm : 3 ≤ H.edgeFinset.card) (hr : ∀ C, rC T H hE q C ≤ 4) (R : ℝ) (e : ι)
    (f : JVec (negDist T H hE q).Supp A) :
    ∑ C ∈ classA T H e, jNormSq (copyErr T hE q R e f C)
      ≤ 2 ^ H.edgeFinset.card * ∑ x ∈ famIdx T H e (pinsA H),
          famBracketA hE q (famOf T H e x) R e f :=
  sum_classA_le hT hm hr R e f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} (hm : 3 ≤ H.edgeFinset.card)
    (hr : ∀ C, rC T H hE q C ≤ 4) (R : ℝ) (e : ι) (f : JVec (negDist T H hE q).Supp A) :
    ∑ C ∈ classB T H e, jNormSq (copyErr T hE q R e f C)
      ≤ 2 ^ H.edgeFinset.card * ∑ x ∈ famIdx T H e (pinsB V),
          famBracketB hE q (famOf T H e x) R e f :=
  sum_classB_le hm hr R e f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {R : ℝ} (hR : 0 < R) (e : ι)
    (f : JVec (negDist T H hE q).Supp A) :
    ∑ C : T.Copy H, jNormSq (copyErr T hE q R e f C)
      ≤ ∑ C ∈ classA T H e, jNormSq (copyErr T hE q R e f C)
        + ∑ C ∈ classB T H e, jNormSq (copyErr T hE q R e f C) :=
  sum_copyErr_le_classes hR e f

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (e : ι) :
    classA T H e = Finset.univ.filter (fun C => e ∈ C.1)
      ∧ classB T H e = Finset.univ.filter (fun C => e ∉ C.1 ∧ ∃ w ∈ T.ends e, w ∈ T.verts C.1) :=
  ⟨rfl, rfl⟩

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ} (hS : StarHyp T hE q wmax G b d)
    (h1 : 1 ≤ (n : ℝ) * q.p) (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE q).Supp A) :
    famBracketA hE q J R e f
      ≤ (4224000 * (R ^ 2 / q.p ^ 2) + 1530112 * ((n : ℝ) ^ 2 / R)) * jNormSq f
        + 164512000 * (n : ℝ) ^ 2 * (wmax ^ 4 * b * (negDist T H hE q).infNormSq f) :=
  famBracketA_le hS h1 hnw hR hR12 hnp J he f

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ} (hS : StarHyp T hE q wmax G b d)
    (h1 : 1 ≤ (n : ℝ) * q.p) (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE q).Supp A) :
    (n : ℝ) * famBracketB hE q J R e f
      ≤ (2080000 * (R ^ 2 / q.p ^ 2) + 653312 * ((n : ℝ) ^ 2 / R)
          + 97216 * ((n : ℝ) ^ 3 * q.p / R ^ 2)) * jNormSq f
        + 80168000 * (n : ℝ) ^ 3 * (wmax ^ 4 * b * (negDist T H hE q).infNormSq f) :=
  famBracketB_le hS h1 hnw hR hR12 hnp J he f

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (q : Density) (R wmax b : ℝ) :
    alphaS T H q R
        = 10 ^ 7 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6
            * (n : ℝ) ^ (Fintype.card V - 4) / Fintype.card (T.Copy H)
          * (R ^ 2 / q.p ^ 2 + (n : ℝ) ^ 2 / R + (n : ℝ) ^ 3 * q.p / R ^ 2)
      ∧ betaS T H wmax b
        = 10 ^ 9 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6
          * (n : ℝ) ^ (Fintype.card V - 1) * wmax ^ 4 * b / Fintype.card (T.Copy H) :=
  ⟨rfl, rfl⟩

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    (q : Density) {R : ℝ} (hR : 0 < R) (wmax : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ alphaS T H q R ∧ 0 ≤ betaS T H wmax b :=
  ⟨alphaS_nonneg q hR, betaS_nonneg wmax hb⟩

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop}
    [DecidablePred G] {b d : ℝ} [Nonempty (T.Copy H)] (hS : StarHyp T hE q wmax G b d)
    (hT : H.CliqueFree 3) (hm : 3 ≤ H.edgeFinset.card) (hr : ∀ C, rC T H hE q C ≤ 4)
    (h1 : 1 ≤ (n : ℝ) * q.p) (hnw : (n : ℝ) ≤ wmax) {R : ℝ} (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
      (upsilonS T hE q R) (fun _ => alphaS T H q R) (fun _ => betaS T H wmax b) Y :=
  compBound_upsilonS hS hT hm hr h1 hnw hR hR12 hnp Y

/-! ## The closing condition -/

example (n : ℕ) (q : Density) : radiusS n q = ((n : ℝ) * q.p) ^ ((3 : ℝ) / 4) :=
  rfl

example (n : ℕ) (q : Density) : radiusS n q ^ 4 = ((n : ℝ) * q.p) ^ 3 :=
  radiusS_pow_four n q

example {n : ℕ} (q : Density) (h0 : 0 < (n : ℝ) * q.p) :
    (n : ℝ) * q.p / radiusS n q ^ 2 = ((n : ℝ) * q.p) ^ (-(1 : ℝ) / 2) :=
  div_radiusS_sq q h0

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (cM : ℝ) :
    closingConst H cM
      = (3 * 10 ^ 7 + 10 ^ 9 * (Fintype.card V : ℝ) ^ 4) * 2 ^ H.edgeFinset.card
        * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6 / cM :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {q : Density} [Nonempty (T.Copy H)] (hv : 4 ≤ Fintype.card V) {cM : ℝ} (hcM : 0 < cM)
    (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H)) (h1 : 1 ≤ (n : ℝ) * q.p)
    {R : ℝ} (hR : 0 < R) (hR4 : R ^ 4 = ((n : ℝ) * q.p) ^ 3) :
    alphaS T H q R
      ≤ 3 * 10 ^ 7 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6 / cM
        * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p / R ^ 2)) :=
  alphaS_le_closing hv hcM hM h1 hR hR4

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {q : Density} [Nonempty (T.Copy H)] (hv : 4 ≤ Fintype.card V) {cM : ℝ} (hcM : 0 < cM)
    (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H)) (h1 : 1 ≤ (n : ℝ) * q.p)
    {R : ℝ} (hR : 0 < R) (hR4 : R ^ 4 = ((n : ℝ) * q.p) ^ 3) {A : ℕ} (hA : 8 ≤ A) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ ((n : ℝ) ^ A)⁻¹) :
    ∑ _e : ι, betaS T H ((Fintype.card V : ℝ) * n) b
      ≤ 10 ^ 9 * (Fintype.card V : ℝ) ^ 4 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V
          * (Fintype.card V : ℝ) ^ 6 / cM * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p / R ^ 2)) :=
  sum_betaS_le_closing hv hcM hM h1 hR hR4 hA hb0 hb

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {q : Density} [Nonempty (T.Copy H)] (hT : H.CliqueFree 3) (hm : 3 ≤ H.edgeFinset.card)
    {cM : ℝ} (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (h1 : 1 ≤ (n : ℝ) * q.p) {R : ℝ} (hR : 0 < R) (hR4 : R ^ 4 = ((n : ℝ) * q.p) ^ 3)
    {A : ℕ} (hA : 8 ≤ A) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ ((n : ℝ) ^ A)⁻¹) :
    (⨆ _e : ι, alphaS T H q R) + ∑ _e : ι, betaS T H ((Fintype.card V : ℝ) * n) b
      ≤ closingConst H cM * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p / R ^ 2)) :=
  closing_le hT hm hcM hM h1 hR hR4 hA hb0 hb

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    [Nonempty (T.Copy H)] [Nonempty (Rect (Fin n) (Fin n))] (hv : Fintype.card V = 4)
    (q : Density) (R : ℝ) :
    alphaS T H q R * Fintype.card (T.Copy H)
      = 10 ^ 7 * 2 ^ H.edgeFinset.card * 2 ^ 16 / QuantumQueryProblems.FourCycle.Quadratic.qb13K₁
        * (QuantumQueryProblems.FourCycle.Quadratic.alpha13
            QuantumQueryProblems.FourCycle.Quadratic.qb13K₁ n q R
          * Fintype.card (Rect (Fin n) (Fin n))) :=
  alphaS_card_four hv q R

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ}
    (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hT : H.CliqueFree 3)
    (hm : 3 ≤ H.edgeFinset.card) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (hK : momentConst H c ≤ 1 / 10)
    (hk : ((Fintype.card V * momentOrder 8 n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : 9 * Real.log n + Real.log 4 ≤ n * q.p) (hR12 : 12 ≤ radiusS n q ^ 2) {cM : ℝ}
    (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
        (upsilonS T hE q (radiusS n q)) (fun _ => alphaS T H q (radiusS n q))
        (fun _ => betaS T H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹) Y
      ∧ (⨆ _e : ι, alphaS T H q (radiusS n q))
          + ∑ _e : ι, betaS T H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹
        ≤ closingConst H cM * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(1 : ℝ) / 2)) :=
  queryBound_closing hE q hθ hγ hT hm hn hc0 hc1 hc hp hmp hK hk hD hR12 hcM hM Y
