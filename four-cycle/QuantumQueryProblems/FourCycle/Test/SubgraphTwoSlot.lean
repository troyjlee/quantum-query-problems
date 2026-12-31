import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone S3 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphTwoSlot.lean

Each `example` restates a statement of milestone S3 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
in full, with nothing abbreviated, and proves it by the library theorem, so that a change of
statement fails this file; the first section pins the new definitions:

* the definitions: the degree event `DegreeBound` (both directions of its fields), the ordered
  products, the sublist sums, `W_A` and its `X` form;
* (6): the occupancy on the degree event, the energy bound, the sup norm of `H h` and
  `‖H h‖² ≤ O(D²) ‖h‖² + c ‖h‖∞²` (main coefficient `O(D²)`, with the exceptional `‖h‖∞²` term
  of the degree event's failure probability); (7) in the form of CGZ (4.29);
* the `X/Z` expansion and its reverse, the sublist count, the comparability of `W_A` with its `X`
  form, and the second bound of (13);
* (11) at `k = 1` from `InteractionBound`;
* the law of copies: `condDiffs` as an ordered product, the weights of one star, the degree event
  (alone and on the good event of S2), (6) and (11) at `k = 1`.
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density cTail dThr)
open QuantumQueryProblems.FourCycle.Quadratic (energy InteractionBound xOp zOp)
open scoped Matrix

/-! ## The definitions -/

example {ι : Type} [Fintype ι] [DecidableEq ι] (μ : CondBern ι) (w : ι → ℝ) (wmax : ℝ)
    (G : (ι → Bool) → Prop) [DecidablePred G] (b Λ : ℝ) (h1 : ∀ j, 0 ≤ w j)
    (h2 : ∑ j, w j ≤ wmax)
    (h3 : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b) (h4 : 0 ≤ Λ)
    (h5 : ∀ x : μ.dist.Supp, G x.1 → ∑ j, w j * (if x.1 j then 1 else 0) ≤ Λ) :
    DegreeBound μ w wmax G b Λ :=
  ⟨h1, h2, h3, h4, h5⟩

example {ι : Type} [Fintype ι] [DecidableEq ι] (μ : CondBern ι) (w : ι → ℝ) (wmax : ℝ)
    (G : (ι → Bool) → Prop) [DecidablePred G] (b Λ : ℝ) (h : DegreeBound μ w wmax G b Λ) :
    (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ wmax
      ∧ μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b ∧ 0 ≤ Λ
      ∧ ∀ x : μ.dist.Supp, G x.1 → ∑ j, w j * (if x.1 j then 1 else 0) ≤ Λ :=
  ⟨h.weight_nonneg, h.sum_weight_le, h.prob_le, h.occ_nonneg, h.occ_le⟩

example {ι X : Type} [Fintype X] [DecidableEq X] (O : ι → Matrix X X ℂ) (L : List ι) :
    ordProd O L = (L.map O).prod :=
  rfl

example {ι X A : Type} [Fintype X] [DecidableEq X] [Fintype A] (r : ℝ) (O : ι → Matrix X X ℂ)
    (L : List ι) (h : Matrix X A ℂ) :
    sublistNorm r O L h
      = (L.sublists.map fun J => r ^ (L.length - J.length) * √(jNormSq (ordProd O J * h))).sum :=
  rfl

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (μ : CondBern ι) (L : List ι)
    (h : JVec μ.dist.Supp A) :
    wA μ L h = sublistNorm (√μ.p) μ.dist.condDiff L h :=
  rfl

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (μ : CondBern ι) (L : List ι)
    (h : JVec μ.dist.Supp A) :
    wAX μ L h = sublistNorm (√μ.p) (xOp μ.dist) L h :=
  rfl

/-! ## (6) and (7) -/

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b Λ : ℝ}
    (hD : DegreeBound μ w wmax G b Λ) (h : JVec μ.dist.Supp A) :
    ∑ j, w j * jNormSq (xOp μ.dist j * h)
      ≤ Λ * jNormSq h + wmax * b * μ.dist.infNormSq h :=
  sum_jNormSq_xOp_mul_le hD h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b Λ : ℝ}
    (hD : DegreeBound μ w wmax G b Λ) (h : JVec μ.dist.Supp A) :
    energy μ.dist w h
      ≤ (2 * Λ + 2 * μ.p * wmax) * jNormSq h + 2 * wmax * b * μ.dist.infNormSq h :=
  energy_le_of_degreeBound hD h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {w : ι → ℝ} {wmax : ℝ}
    (ρ : FinDist (ι → Bool)) (hw : ∀ j, 0 ≤ w j) (hW : ∑ j, w j ≤ wmax) (h : JVec ρ.Supp A) :
    ρ.infNormSq (ρ.varOp w * h) ≤ 4 * wmax ^ 2 * ρ.infNormSq h :=
  infNormSq_varOp_mul_le ρ hw hW h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b Λ : ℝ}
    (hD : DegreeBound μ w wmax G b Λ) (h : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.varOp w * h)
      ≤ (2 * Λ + 2 * μ.p * wmax + 1) ^ 2 * jNormSq h
        + ((2 * Λ + 2 * μ.p * wmax + 1) * (2 * wmax * b) + 2 * wmax ^ 2 * (2 * wmax * b))
          * μ.dist.infNormSq h :=
  jNormSq_varOp_mul_le_of_degreeBound hD h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G'] {b b' d Λ : ℝ}
    (hI : InteractionBound μ w wmax G b d) (hD : DegreeBound μ w wmax G' b' Λ) (i : ι)
    (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ (1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (μ.dist.condDiff i * g)
        + (1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax) * jNormSq g
        + ((1 + μ.p) * μ.p ^ 2 * d * (2 * wmax * b') + 16 * μ.p ^ 2 * wmax ^ 2 * b)
          * μ.dist.infNormSq g :=
  jNormSq_varOp_comm_condDiff_le_of_degreeBound hI hD i g

/-! ## The `X/Z` expansion and (13) -/

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (μ : CondBern ι) {L : List ι}
    (hL : L.Nodup) (g : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd μ.dist.condDiff L * g)) ≤ wAX μ L g :=
  sqrt_jNormSq_ordProd_condDiff_le μ hL g

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (μ : CondBern ι) {L : List ι}
    (hL : L.Nodup) (g : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd (xOp μ.dist) L * g)) ≤ wA μ L g :=
  sqrt_jNormSq_ordProd_xOp_le μ hL g

example {ι : Type} (φ : List ι → ℝ) (hφ : ∀ T, 0 ≤ φ T) (L : List ι) :
    (L.sublists.map fun J => (J.sublists.map φ).sum).sum
      ≤ 2 ^ L.length * (L.sublists.map φ).sum :=
  sum_sublists_sublists_le φ hφ L

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (μ : CondBern ι) {L : List ι}
    (hL : L.Nodup) (h : JVec μ.dist.Supp A) :
    wA μ L h ≤ 2 ^ L.length * wAX μ L h :=
  wA_le_wAX μ hL h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (μ : CondBern ι) {L : List ι}
    (hL : L.Nodup) (h : JVec μ.dist.Supp A) :
    wAX μ L h ≤ 2 ^ L.length * wA μ L h :=
  wAX_le_wA μ hL h

example {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : FinDist (ι → Bool)) {j e : ι}
    (hje : j ≠ e) :
    Commute (xOp ρ j) (ρ.recordComm e) :=
  commute_xOp_recordComm ρ hje

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (μ : CondBern ι) {L : List ι}
    (hL : L.Nodup) {e : ι} (he : e ∉ L) (h : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd μ.dist.condDiff L * (μ.dist.recordComm e * h)))
      ≤ 2 * √μ.p * wAX μ L h :=
  sqrt_jNormSq_ordProd_recordComm_le_wAX μ hL he h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (μ : CondBern ι) {L : List ι}
    (hL : L.Nodup) {e : ι} (he : e ∉ L) (h : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd μ.dist.condDiff L * (μ.dist.recordComm e * h)))
      ≤ 2 ^ (L.length + 1) * √μ.p * wA μ L h :=
  sqrt_jNormSq_ordProd_recordComm_le μ hL he h

/-! ## (11) at `k = 1` -/

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ}
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R) (f : JVec μ.dist.Supp A) :
    ∑ i, w i * (jInner (μ.dist.condDiff i * f)
        (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * f))).re
      ≤ 3 * R * jNormSq f + 16 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 * μ.dist.infNormSq f :=
  sum_re_jInner_condDiff_resolvent_le hI hR f

/-! ## The law of copies -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (L : List ι) :
    condDiffs T H hE q L = ordProd (negDist T H hE q).condDiff L :=
  condDiffs_eq_ordProd T hE q L

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (w : W) (j : ι) :
    T.vertWeight {w} j = if j ∈ T.star w then 1 else 0 :=
  vertWeight_singleton T w j

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    DegreeBound (subCB T H hE q) (T.vertWeight U) (Fintype.card V * n)
      (fun x => ∀ w, T.degIn x w ≤ dThr n q) (2 * n * Real.exp (-(cTail * n * q.p)))
      (U.card * dThr n q) :=
  degreeBound_vertWeight T hE q hU

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    DegreeBound (subCB T H hE q) (T.vertWeight U) (Fintype.card V * n)
      (Good T H (2 * (momentConst H c / q.p)) q)
      (n ^ 2 / 2 ^ k + 2 * n * Real.exp (-(cTail * n * q.p))) (U.card * dThr n q) :=
  degreeBound_vertWeight_good T hE q hθ hγ hn hc0 hc1 hp hK k hk hU

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] (T : Host ι W n) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) (h : JVec (negDist T H hE q).Supp A) :
    energy (negDist T H hE q) (T.vertWeight U) h
      ≤ (2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n)) * jNormSq h
        + 2 * (Fintype.card V * n) * (2 * n * Real.exp (-(cTail * n * q.p)))
          * (negDist T H hE q).infNormSq h :=
  energy_vertWeight_le T hE q hU h

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] (T : Host ι W n) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) (h : JVec (negDist T H hE q).Supp A) :
    jNormSq ((negDist T H hE q).varOp (T.vertWeight U) * h)
      ≤ (2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n) + 1) ^ 2 * jNormSq h
        + ((2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n) + 1)
            * (2 * (Fintype.card V * n) * (2 * n * Real.exp (-(cTail * n * q.p))))
          + 2 * (Fintype.card V * n) ^ 2
            * (2 * (Fintype.card V * n) * (2 * n * Real.exp (-(cTail * n * q.p)))))
          * (negDist T H hE q).infNormSq h :=
  jNormSq_varOp_vertWeight_mul_le T hE q hU h

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] (T : Host ι W n) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ}
    (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) {R : ℝ} (hR : 1 ≤ R) (f : JVec (negDist T H hE q).Supp A) :
    ∑ j, T.vertWeight U j * (jInner ((negDist T H hE q).condDiff j * f)
        (resolvent R ((negDist T H hE q).varOp (T.vertWeight U))
          * ((negDist T H hE q).condDiff j * f))).re
      ≤ 3 * R * jNormSq f
        + 16 * q.p ^ 2 * (Fintype.card V * n) ^ 3
            * (n ^ 2 / 2 ^ k + 2 * n * Real.exp (-(cTail * n * q.p))) / R ^ 2
          * (negDist T H hE q).infNormSq f :=
  sum_re_jInner_condDiff_resolvent_vertWeight_le T hE q hθ hγ hn hc0 hc1 hp hK k hk hU hR f
