import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone S7 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphForests.lean

Each `example` restates a statement of milestone S7 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
(forests and smoothing for degree `d`: `Subgraph.Mixed`, `Forests`, `SmoothingD`) in full, with
nothing abbreviated, and proves it by the library theorem, so that a change of statement fails
this file; the first section pins the new definitions with every constant written out:

* the definitions: the level sums `levSum`, the constants and tail of (13) (`mixConst`,
  `mixTail`), the proper-sublist sum `properSum`, the admissible lists and parent sets of a
  rooted forest, the fields of `ForestFamily` and `ForestHyp`, the tails and constants of (12)
  (`levTail`, `forestKernel`, `forestConst`, `forestTail`), and those of (14) and (15) (`cutSum`,
  `famLev`, `smoothY`, `queryY`, `smoothTail`, `smoothConst`, `smoothTailB`, `queryErrPow`);
* the first bound of (13): the sublist identities, `W_A² ≤ 2^|L| ∑ p^{|L|−|J|} ‖D_J g‖²`, the
  bound for one `Aᵢ` behind a product of differences (Lemma T′), and (13) for `[B, D_L]`;
* (12): the count of admissible lists and of members, the forest hypothesis from the powers of
  S2 and S3, the first estimate of (12) at every level, the induction over the generations of
  the forest, and the second estimate of (12);
* (14): the resolvent identity, one smoothing step for a list and for a family, the first bound
  of (14) at every power and level, the iteration of the identity, and the second bound of (14);
* (15): the query error of a power (`q₀ = 0`, `q₁` = S4's query error, the recursion, the sup
  norm), the second bound of (13) squared, and (15);
* the tests at `r = 2` against S4: the two shapes of S4's labelled families (a two-edge path,
  `pb = ca`, and two disjoint edges, `pb ≠ ca`) as forest families, (12) at levels `1` and `2`
  on S4's `famDiffSq` and `famMixSq`, the second estimate of (12) beside S4's (26′), the second
  bound of (14) beside S4's smoothed `famMixSq` bound with the constant evaluated, and (15) on a
  labelled family;
* the tests at `r = 3, 4`: the constants evaluated and the second estimate of (12) at `c = 2`.
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density cTail dThr)
open QuantumQueryProblems.FourCycle.Quadratic (InteractionBound)
open scoped Matrix MatrixOrder ComplexOrder

/-! ## The definitions -/

example {κ : Type*} (φ : List κ → ℝ) (L : List κ) (t : ℕ) :
    levSum φ L t = (L.sublists.map fun J => if J.length = t then φ J else 0).sum :=
  rfl

example (a : ℝ) (s : ℕ) : mixConst a s = 1 + 2 * a + 32 * (s : ℝ) ^ 2 :=
  rfl

example (p wmax b' b d : ℝ) :
    mixTail p wmax b' b d = (1 + p) * p ^ 2 * d * (2 * wmax * b') + 16 * p ^ 2 * wmax ^ 2 * b :=
  rfl

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (μ : CondBern ι) (L : List ι)
    (h : JVec μ.dist.Supp A) :
    properSum μ L h = (L.sublists.map fun J => if J.length < L.length then
      μ.p ^ (L.length - J.length) * jNormSq (ordProd μ.dist.condDiff J * h) else 0).sum :=
  rfl

section Forest

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

example (T : Host ι W n) (par : List ι → W) : admLists T par 0 = {[]} :=
  rfl

example (T : Host ι W n) (par : List ι → W) (k : ℕ) :
    admLists T par (k + 1)
      = (admLists T par k).biUnion fun L => (T.star (par L)).image fun i => i :: L :=
  rfl

example (par : List ι → W) : parSet par [] = ∅ :=
  rfl

example (par : List ι → W) (i : ι) (L : List ι) :
    parSet par (i :: L) = insert (par L) (parSet par L) :=
  rfl

example (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] {r : ℕ}
    (F : ForestFamily T H r) :
    (∀ m ∈ F.mem, m.2 ∈ admLists T F.par r) ∧ (∀ m ∈ F.mem, ∀ i ∈ m.2, i ∈ m.1.1)
      ∧ (∀ m ∈ F.mem, m.2.Nodup) ∧ Set.InjOn (fun m : T.Copy H × List ι => m.2) F.mem :=
  ⟨F.adm, F.sub, F.nodup, F.injOn⟩

example (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) (wmax : ℝ) (G G' : (ι → Bool) → Prop) [DecidablePred G] [DecidablePred G']
    (b b' d Λ : ℝ) :
    ForestHyp T hE q wmax G G' b b' d Λ
      ↔ StarHyp T hE q wmax G b d ∧ ∀ U : Finset W, U.card ≤ Fintype.card V →
          DegreeBound (subCB T H hE q) (T.vertWeight U) wmax G' b' Λ :=
  ⟨fun h => ⟨h.star, h.degree⟩, fun h => ⟨h.1, h.2⟩⟩

example {H : SimpleGraph V} {T : Host ι W n} (J : AdmFamily T H) :
    J.toForest.mem = J.triples.image (fun t => (t.1, [t.2.2, t.2.1]))
      ∧ J.toForest.par = J.forestPar :=
  ⟨rfl, rfl⟩

example {H : SimpleGraph V} {T : Host ι W n} (J : AdmFamily T H) (i : ι) (L : List ι) :
    J.forestPar [] = J.u ∧ J.forestPar (i :: L) = J.v i :=
  ⟨rfl, rfl⟩

end Forest

example (wmax b' : ℝ) (n : ℕ) (a : ℝ) (k : ℕ) :
    levTail wmax b' n a k = 2 * wmax * b' * (k * 8 ^ k * ((n : ℝ) + a) ^ k) :=
  rfl

example (p wmax b' Λ b ν : ℝ) (r : ℕ) :
    forestKernel p wmax b' Λ b ν r
      = nineTail p wmax b' Λ b ν r
        + 2 ^ r * (r + 1) * ν ^ r * (32 * p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') :=
  rfl

example (r : ℕ) : forestConst r = 2 ^ (r * (r + 1) * (r + 2)) :=
  rfl

example (p wmax b' Λ b ν R : ℝ) (n r : ℕ) :
    forestTail p wmax b' Λ b ν R n r
      = (r + 1) * forestConst r * 2 ^ (r + 1) * R ^ r * (4 * (n : ℝ)) ^ r
        * forestKernel p wmax b' Λ b ν r :=
  rfl

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] (μ : CondBern ι)
    (s t : ℕ) (g : JVec μ.dist.Supp A) (J' : List ι) :
    cutSum μ s t g J'
      = if J'.length < s then μ.p ^ (t - J'.length) * jNormSq (ordProd μ.dist.condDiff J' * g)
        else 0 :=
  rfl

example (r : ℕ) : smoothY r = 5 + 12 * (r : ℝ) ^ 3 * 16 ^ r :=
  rfl

example (r : ℕ) : queryY r = 16 + 24 * (r : ℝ) ^ 3 * 16 ^ r :=
  rfl

example (p wmax b' b d : ℝ) (n : ℕ) (a : ℝ) (r : ℕ) :
    smoothTail p wmax b' b d n a r
      = levTail wmax b' n a r + 12 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail p wmax b' b d :=
  rfl

example (a R : ℝ) (r c : ℕ) :
    smoothConst a R r c
      = 2 * forestConst r * R ^ r
        + 6 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2 * 16 ^ r * (1 + r * mixConst a r) * smoothY r ^ (c + r)
          * (a ^ r / R ^ 2) :=
  rfl

example (p wmax b' Λ b d ν R : ℝ) (n r c : ℕ) :
    smoothTailB p wmax b' Λ b d ν R n r c
      = 2 * forestTail p wmax b' Λ b ν R n r
        + 6 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((1 + r) * 8 ^ r * smoothY r ^ (c + r)
            * smoothTail p wmax b' b d n (2 * Λ + 2 * p * wmax) r
          + 4 ^ r * (n : ℝ) ^ r * mixTail p wmax b' b d) :=
  rfl

section Families

variable {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

example {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) {r : ℕ} (F : ForestFamily T H r) (y : T.Copy H → JVec (negDist T H hE q).Supp A)
    (t : ℕ) :
    famLev hE q F y t
      = ∑ m ∈ F.mem,
          levSum (fun J => jNormSq (ordProd (negDist T H hE q).condDiff J * y m.1)) m.2 t :=
  rfl

example (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) (R : ℝ) (e : ι) (l : ℕ) (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    queryErrPow T hE q R e l f C
      = (readPhase (fun x : (negDist T H hE q).Supp => x.1) e * copyAvg T hE q R C ^ l
        - copyAvg T hE q R C ^ l * readPhase (fun x : (negDist T H hE q).Supp => x.1) e) * f :=
  rfl

end Families

/-! ## The first bound of (13) -/

example {κ : Type*} (c : ℕ → ℝ) (φ : List κ → ℝ) (L : List κ) (s : ℕ) :
    (L.sublists.map fun J => if J.length < s then c J.length * φ J else 0).sum
      = ∑ t ∈ Finset.range s, c t * levSum φ L t :=
  sum_sublists_ite_lt_eq c φ L s

section Thirteen

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
  {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G'] {b b' d Λ : ℝ}

example (μ : CondBern ι) (L : List ι) (h : JVec μ.dist.Supp A) :
    (L.sublists.map fun J =>
        μ.p ^ (L.length - J.length) * jNormSq (ordProd μ.dist.condDiff J * h)).sum
      = jNormSq (ordProd μ.dist.condDiff L * h) + properSum μ L h :=
  sum_sublists_eq_add_properSum μ L h

example (μ : CondBern ι) (L : List ι) (g : JVec μ.dist.Supp A) :
    wA μ L g ^ 2 ≤ 2 ^ L.length * (L.sublists.map fun J =>
      μ.p ^ (L.length - J.length) * jNormSq (ordProd μ.dist.condDiff J * g)).sum :=
  sq_wA_le μ L g

example (hI : InteractionBound μ w wmax G b d) (hD : DegreeBound μ w wmax G' b' Λ)
    (hw2 : ∀ j, w j ≤ 2) {i : ι} {P : List ι} (hP : P.Nodup) (hiP : i ∉ P)
    (g : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd μ.dist.condDiff P
        * ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)))
      ≤ √((1 + μ.p) * (μ.p * d) ^ 2) * wAX μ P (μ.dist.condDiff i * g)
        + (√((1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax)) + 4 * P.length * √μ.p)
          * wAX μ P g
        + √(mixTail μ.p wmax b' b d) * 2 ^ P.length * √(μ.dist.infNormSq g) :=
  sqrt_jNormSq_ordProd_varOp_comm_le hI hD hw2 hP hiP g

example (hI : InteractionBound μ w wmax G b d) (hD : DegreeBound μ w wmax G' b' Λ)
    (hw2 : ∀ j, w j ≤ 2) {L : List ι} (hL : L.Nodup) (h : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * ordProd μ.dist.condDiff L
        - ordProd μ.dist.condDiff L * μ.dist.varOp w) * h)
      ≤ 3 * L.length ^ 2 * 8 ^ L.length
          * ((1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (ordProd μ.dist.condDiff L * h)
            + mixConst (2 * Λ + 2 * μ.p * wmax) L.length * properSum μ L h)
        + 3 * L.length ^ 2 * 4 ^ L.length * mixTail μ.p wmax b' b d * μ.dist.infNormSq h :=
  jNormSq_varOp_comm_ordProd_le hI hD hw2 hL h

end Thirteen

/-! ## (12) -/

section Twelve

variable {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

example (T : Host ι W n) (par : List ι → W) (k : ℕ) : (admLists T par k).card ≤ n ^ k :=
  card_admLists_le par k

example {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {r : ℕ}
    (F : ForestFamily T H r) : (F.mem.card : ℝ) ≤ (n : ℝ) ^ r :=
  F.card_le

example (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 2 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (A' : ℕ)
    (hk : ((Fintype.card V * momentOrder A' n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A' + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    ForestHyp T hE q (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q)
      (fun x => ∀ w, T.degIn x w ≤ dThr n q) ((n : ℝ) ^ A')⁻¹
      (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (4 * (momentConst H c / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) :=
  forestHyp_of_pow T hE q hθ hγ hn hc0 hc1 hp hK A' hk hD

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
  {b b' d Λ R ν : ℝ}

example {r : ℕ} (F : ForestFamily T H r)
    (hD : ∀ w : W, DegreeBound (subCB T H hE q) (T.vertWeight {w}) wmax G' b' Λ)
    (hn : 1 ≤ (n : ℝ)) (f : JVec (negDist T H hE q).Supp A) (s : ℕ) :
    ∑ m ∈ F.mem, levSum (fun J => jNormSq (ordProd (negDist T H hE q).condDiff J * f)) m.2 s
      ≤ r.choose s * (n : ℝ) ^ (r - s) * (2 * Λ + 2 * q.p * wmax) ^ s * jNormSq f
        + levTail wmax b' n (2 * Λ + 2 * q.p * wmax) r * (negDist T H hE q).infNormSq f :=
  F.sum_levSum_le hD hn f s

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hn : 1 ≤ (n : ℝ)) {r : ℕ}
    (hr : r ≤ Fintype.card V) (hsc : ν ^ (r - 2) ≤ R ^ 2) (par : List ι → W)
    (f : JVec (negDist T H hE q).Supp A) {k : ℕ} (hk : k ≤ r) :
    ∑ L ∈ admLists T par k, (jInner (ordProd (negDist T H hE q).condDiff L * f)
        (vertAvg T hE q R (parSet par L) ^ k * (ordProd (negDist T H hE q).condDiff L * f))).re
      ≤ (2 ^ (r * (r + 1))) ^ k * R ^ k * jNormSq f
        + k * (2 ^ (r * (r + 1))) ^ k * R ^ k * (4 * (n : ℝ)) ^ k * 2 ^ (r + 1)
          * forestKernel q.p wmax b' Λ b ν r * (negDist T H hE q).infNormSq f :=
  sum_admLists_re_jInner_le hF hR hν hn hr hsc par f hk

example {r : ℕ} (F : ForestFamily T H r) (hF : ForestHyp T hE q wmax G G' b b' d Λ)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hn : 1 ≤ (n : ℝ))
    (hr : r ≤ Fintype.card V) (hsc : ν ^ (r - 2) ≤ R ^ 2) {c : ℕ} (hc : r ≤ 2 * c)
    (f : JVec (negDist T H hE q).Supp A) :
    ∑ m ∈ F.mem, jNormSq (copyAvg T hE q R m.1 ^ c
        * (ordProd (negDist T H hE q).condDiff m.2 * f))
      ≤ forestConst r * R ^ r * jNormSq f
        + forestTail q.p wmax b' Λ b ν R n r * (negDist T H hE q).infNormSq f :=
  F.sum_jNormSq_copyAvg_pow_le hF hR hν hn hr hsc hc f

end Twelve

/-! ## (14) -/

section Fourteen

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {μ : CondBern ι}
  {w : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
  {b b' d Λ R : ℝ}

example (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (J : List ι) :
    ordProd μ.dist.condDiff J * resolvent R (μ.dist.varOp w)
      = resolvent R (μ.dist.varOp w) * ordProd μ.dist.condDiff J
        + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * (μ.dist.varOp w * ordProd μ.dist.condDiff J
            - ordProd μ.dist.condDiff J * μ.dist.varOp w)
          * resolvent R (μ.dist.varOp w)) :=
  ordProd_mul_resolvent_eq hR hw J

example (hI : InteractionBound μ w wmax G b d) (hD : DegreeBound μ w wmax G' b' Λ)
    (hw2 : ∀ j, w j ≤ 2) (hR : 0 < R) {J : List ι} (hJ : J.Nodup)
    (hRabs : 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length ≤ R ^ 2) (u : JVec μ.dist.Supp A) :
    jNormSq (ordProd μ.dist.condDiff J * (resolvent R (μ.dist.varOp w) * u))
      ≤ 4 * jNormSq (ordProd μ.dist.condDiff J * u)
        + 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
          * (mixConst (2 * Λ + 2 * μ.p * wmax) J.length / R ^ 2)
          * properSum μ J (resolvent R (μ.dist.varOp w) * u)
        + 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length * (mixTail μ.p wmax b' b d / R ^ 2)
          * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * u) :=
  jNormSq_ordProd_resolvent_mul_le hI hD hw2 hR hJ hRabs u

example (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (L : List ι) (u : JVec μ.dist.Supp A) (c : ℕ) :
    jNormSq (ordProd μ.dist.condDiff L * (resolvent R (μ.dist.varOp w) ^ c * u))
      ≤ 2 * jNormSq (resolvent R (μ.dist.varOp w) ^ c * (ordProd μ.dist.condDiff L * u))
        + 2 * c * ∑ j ∈ Finset.range c, (R ^ 2)⁻¹
          * jNormSq ((μ.dist.varOp w * ordProd μ.dist.condDiff L
            - ordProd μ.dist.condDiff L * μ.dist.varOp w)
            * (resolvent R (μ.dist.varOp w) ^ (j + 1) * u)) :=
  jNormSq_ordProd_resolvent_pow_le hR hw L u c

end Fourteen

section FourteenFamilies

variable {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
  {b b' d Λ R ν : ℝ}

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hR : 1 ≤ R) {r : ℕ}
    (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) (Fm : ForestFamily T H r)
    (y : T.Copy H → JVec (negDist T H hE q).Supp A) {X : ℝ} (hX : 0 ≤ X)
    (hy : ∀ m ∈ Fm.mem, (negDist T H hE q).infNormSq (copyAvg T hE q R m.1 * y m.1) ≤ X)
    {t : ℕ} (ht : t ≤ r) :
    famLev hE q Fm (fun C => copyAvg T hE q R C * y C) t
      ≤ 4 * famLev hE q Fm y t
        + 12 * (r : ℝ) ^ 2 * 8 ^ r * (2 ^ r * ∑ t' ∈ Finset.range t, q.p ^ (t - t')
          * famLev hE q Fm (fun C => copyAvg T hE q R C * y C) t')
        + 12 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d * X :=
  famLev_copyAvg_step_le hF hR hRabs hmix Fm y hX hy ht

example {r : ℕ} (Fm : ForestFamily T H r) (hF : ForestHyp T hE q wmax G G' b b' d Λ)
    (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R)
    (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) (f : JVec (negDist T H hE q).Supp A)
    (l : ℕ) {t : ℕ} (ht : t ≤ r) :
    famLev hE q Fm (fun C => copyAvg T hE q R C ^ l * f) t
      ≤ smoothY r ^ (l + t) * (2 ^ r * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t
          * jNormSq f
        + smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r
          * (negDist T H hE q).infNormSq f) :=
  Fm.famLev_smooth_le hF hn hnw hR hRabs hmix f l ht

example {r : ℕ} (Fm : ForestFamily T H r) (hF : ForestHyp T hE q wmax G G' b b' d Λ)
    (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R)
    (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hr : r ≤ Fintype.card V)
    (hsc : ν ^ (r - 2) ≤ R ^ 2) {c : ℕ} (hc : r ≤ 2 * c) (f : JVec (negDist T H hE q).Supp A) :
    ∑ m ∈ Fm.mem, jNormSq (ordProd (negDist T H hE q).condDiff m.2
        * (copyAvg T hE q R m.1 ^ c * f))
      ≤ smoothConst (2 * Λ + 2 * q.p * wmax) R r c * jNormSq f
        + smoothTailB q.p wmax b' Λ b d ν R n r c * (negDist T H hE q).infNormSq f :=
  Fm.sum_jNormSq_ordProd_smooth_le hF hn hnw hR hRabs hmix hν hr hsc hc f

/-! ## (15) -/

example (R : ℝ) (e : ι) (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    queryErrPow T hE q R e 0 f C = 0 ∧ queryErrPow T hE q R e 1 f C = queryErr T hE q R e f C :=
  ⟨queryErrPow_zero R e f C, queryErrPow_one R e f C⟩

example (hR : 0 < R) (e : ι) (l : ℕ) (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    queryErrPow T hE q R e (l + 1) f C
      = copyAvg T hE q R C * (queryErrPow T hE q R e l f C
        + ((T.vertWeight (T.verts C.1) e / R : ℝ) : ℂ) •
          ((negDist T H hE q).recordComm e * (copyAvg T hE q R C ^ (l + 1) * f))) :=
  queryErrPow_succ hR e l f C

example (hR : 0 < R) (e : ι) (l : ℕ) (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    (negDist T H hE q).infNormSq (queryErrPow T hE q R e l f C)
      ≤ 4 * (negDist T H hE q).infNormSq f :=
  infNormSq_queryErrPow_le hR e l f C

example (μ : CondBern ι) {L : List ι} (hL : L.Nodup) {e : ι} (he : e ∉ L)
    (h : JVec μ.dist.Supp A) :
    jNormSq (ordProd μ.dist.condDiff L * (μ.dist.recordComm e * h))
      ≤ 4 * μ.p * 8 ^ L.length * (L.sublists.map fun J => μ.p ^ (L.length - J.length)
          * jNormSq (ordProd μ.dist.condDiff J * h)).sum :=
  jNormSq_ordProd_recordComm_le μ hL he h

example {r : ℕ} (Fm : ForestFamily T H r) (hF : ForestHyp T hE q wmax G G' b b' d Λ)
    (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R)
    (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) {e : ι} (he : ∀ m ∈ Fm.mem, e ∉ m.2)
    (f : JVec (negDist T H hE q).Supp A) (l : ℕ) {t : ℕ} (ht : t ≤ r) :
    famLev hE q Fm (fun C => queryErrPow T hE q R e l f C) t
      ≤ queryY r ^ (l + t) * ((q.p * (128 * (r + 1) * 16 ^ r * smoothY r)
          * (2 ^ r * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t * jNormSq f
            + smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r
              * (negDist T H hE q).infNormSq f)
        + 48 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d
          * (negDist T H hE q).infNormSq f) / R ^ 2) :=
  Fm.famLev_queryErrPow_le hF hn hnw hR hRabs hmix he f l ht

/-! ## The tests at `r = 2` against S4

S4's labelled families have two shapes: a two-edge path (`pb = ca`: the second slot is at the
other end of the first) and two disjoint edges (`pb ≠ ca`: the second slot is at a fixed vertex).
Both are forest families with `r = 2` (`AdmFamily.toForest`), with the lists `[j, i]`. -/

/-- The two-edge path: the parent of `[i]` is the other end of `i`. -/
example (e : ι) (r : Role V) (σ : V → W) (hpath : r.2.2.1 = r.2.1) (i : ι) :
    (labFamily T H e r σ).toForest.par [] = σ r.1
      ∧ (labFamily T H e r σ).toForest.par [i] = T.otherEnd (σ r.1) i := by
  refine ⟨rfl, ?_⟩
  change (if r.2.2.1 = r.2.1 then T.otherEnd (σ r.1) i else σ r.2.2.1) = _
  simp [hpath]

/-- Two disjoint edges: the parent of `[i]` is the fixed vertex `σ(pb)`. -/
example (e : ι) (r : Role V) (σ : V → W) (hdisj : r.2.2.1 ≠ r.2.1) (i : ι) :
    (labFamily T H e r σ).toForest.par [] = σ r.1
      ∧ (labFamily T H e r σ).toForest.par [i] = σ r.2.2.1 := by
  refine ⟨rfl, ?_⟩
  change (if r.2.2.1 = r.2.1 then T.otherEnd (σ r.1) i else σ r.2.2.1) = _
  simp [hdisj]

omit [DecidableEq A] in
/-- The level sums of the list `[j, i]`: level `1` is `‖Dᵢ g‖² + ‖Dⱼ g‖²`, level `2` is
`‖Dⱼ Dᵢ g‖²`. -/
theorem levSum_pair (g : JVec (negDist T H hE q).Supp A) (i j : ι) :
    levSum (fun J => jNormSq (ordProd (negDist T H hE q).condDiff J * g)) [j, i] 1
        = jNormSq ((negDist T H hE q).condDiff i * g)
          + jNormSq ((negDist T H hE q).condDiff j * g)
      ∧ levSum (fun J => jNormSq (ordProd (negDist T H hE q).condDiff J * g)) [j, i] 2
        = jNormSq ((negDist T H hE q).condDiff j * ((negDist T H hE q).condDiff i * g)) := by
  refine ⟨?_, ?_⟩
  · simp [levSum, List.sublists, ordProd_cons, ordProd_nil, add_comm]
  · simp [levSum, List.sublists, ordProd_cons, ordProd_nil, Matrix.mul_assoc]

/-- **(12), first estimate, at `r = 2` on S4's family norms**: `P₁(f)² ≤ 2 n a ‖f‖² + …` and
`P₂(f)² ≤ a² ‖f‖² + …`, `a = 2Λ + 2pW`. -/
example (J : AdmFamily T H)
    (hD : ∀ w : W, DegreeBound (subCB T H hE q) (T.vertWeight {w}) wmax G' b' Λ)
    (hn : 1 ≤ (n : ℝ)) (f : JVec (negDist T H hE q).Supp A) :
    famDiffSq hE q J (fun _ => f)
        ≤ 2 * (n : ℝ) * (2 * Λ + 2 * q.p * wmax) * jNormSq f
          + levTail wmax b' n (2 * Λ + 2 * q.p * wmax) 2 * (negDist T H hE q).infNormSq f
      ∧ famMixSq hE q J (fun _ => f)
        ≤ (2 * Λ + 2 * q.p * wmax) ^ 2 * jNormSq f
          + levTail wmax b' n (2 * Λ + 2 * q.p * wmax) 2 * (negDist T H hE q).infNormSq f := by
  have h1 := J.toForest.sum_levSum_le hD hn f 1
  have h2 := J.toForest.sum_levSum_le hD hn f 2
  rw [AdmFamily.sum_toForest] at h1 h2
  simp only [fun t : T.Copy H × ι × ι => (levSum_pair (hE := hE) (q := q) f t.2.1 t.2.2).1,
    fun t : T.Copy H × ι × ι => (levSum_pair (hE := hE) (q := q) f t.2.1 t.2.2).2] at h1 h2
  refine ⟨?_, ?_⟩
  · unfold famDiffSq
    norm_num at h1
    linarith
  · unfold famMixSq
    norm_num at h2
    exact h2

/-- **(12), second estimate, at `r = 2`, `c = 1`, beside S4's (26′)**: on every admissible family
of S4, `∑_𝒥 ‖F_C Dⱼ Dᵢ f‖² ≤ 2^24 R² ‖f‖² + forestTail ‖f‖∞²` (S7, through `toForest`) and
`≤ 45 R² ‖f‖² + 11000 W⁴ b ‖f‖∞²` (S4): the same shape `R² ‖f‖²`, with S7's general constant
`forestConst 2 = 2^24`. -/
example (J : AdmFamily T H) (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax)
    (hV : 2 ≤ Fintype.card V) (f : JVec (negDist T H hE q).Supp A) :
    ∑ t ∈ J.triples, jNormSq (copyAvg T hE q R t.1
        * ((negDist T H hE q).condDiff t.2.2 * ((negDist T H hE q).condDiff t.2.1 * f)))
      ≤ 2 ^ 24 * R ^ 2 * jNormSq f
        + forestTail q.p wmax b' Λ b ν R n 2 * (negDist T H hE q).infNormSq f
    ∧ ∑ t ∈ J.triples, jNormSq (copyAvg T hE q R t.1
        * ((negDist T H hE q).condDiff t.2.2 * ((negDist T H hE q).condDiff t.2.1 * f)))
      ≤ 45 * R ^ 2 * jNormSq f + 11000 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f := by
  refine ⟨?_, sum_jNormSq_copyAvg_condDiff_condDiff_le hF.star hn hnw hR J f⟩
  have hsc : ν ^ (2 - 2) ≤ R ^ 2 := by rw [Nat.sub_self, pow_zero]; exact one_le_pow₀ hR
  have h := J.toForest.sum_jNormSq_copyAvg_pow_le hF hR hν hn hV hsc (c := 1) le_rfl f
  rw [AdmFamily.sum_toForest] at h
  simp only [pow_one, ordProd_pair] at h
  have e : forestConst 2 = 2 ^ 24 := by norm_num [forestConst]
  rwa [e] at h

/-- The constant of the second bound of (14) at `r = 2`, `c = 1`: under the notes' size condition
`a² (1 + 2 mixConst a 2) ≤ R⁴` (at `d = 2`, `R = D^{3/4}` and `a, mixConst a 2 = O(D)`), it is
`O(R²)`, the shape of S4's smoothed `famMixSq` bound. -/
theorem smoothConst_two_le {a R : ℝ} (hR : 0 < R) (ha : a ^ 2 * (1 + 2 * mixConst a 2) ≤ R ^ 4) :
    smoothConst a R 2 1 ≤ (2 ^ 25 + 6144 * 24581 ^ 3) * R ^ 2 := by
  have hY : smoothY 2 = 24581 := by norm_num [smoothY]
  have hc : forestConst 2 = 2 ^ 24 := by norm_num [forestConst]
  have hR2 : 0 < R ^ 2 := by positivity
  have hq : (1 + 2 * mixConst a 2) * (a ^ 2 / R ^ 2) ≤ R ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hR2]
    nlinarith
  unfold smoothConst
  rw [hY, hc]
  norm_num
  nlinarith

/-- **(14), second bound, at `r = 2`, `c = 1`, beside S4's smoothed `famMixSq` bound**: on every
admissible family of S4, `P₂(F_C f)² ≤ smoothConst a R 2 1 · ‖f‖² + …` (S7) and
`≤ 2000 R² ‖f‖² + 120000 W⁴ b ‖f‖∞²` (S4), and under `a² (1 + 2 mixConst a 2) ≤ R⁴`,
`smoothConst a R 2 1 ≤ (2^25 + 6144 · 24581³) R²`. -/
example (J : AdmFamily T H) (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 3072 ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) 2 ≤ R ^ 2)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hV : 2 ≤ Fintype.card V)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (ha : (2 * Λ + 2 * q.p * wmax) ^ 2 * (1 + 2 * mixConst (2 * Λ + 2 * q.p * wmax) 2) ≤ R ^ 4)
    (f : JVec (negDist T H hE q).Supp A) :
    famMixSq hE q J (fun C => copyAvg T hE q R C * f)
        ≤ (2 ^ 25 + 6144 * 24581 ^ 3) * R ^ 2 * jNormSq f
          + smoothTailB q.p wmax b' Λ b d ν R n 2 1 * (negDist T H hE q).infNormSq f
      ∧ famMixSq hE q J (fun C => copyAvg T hE q R C * f)
        ≤ 2000 * R ^ 2 * jNormSq f + 120000 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f := by
  refine ⟨?_, famMixSq_smoothed_le hF.star hn hnw hR (by linarith) hnp J f⟩
  have hRabs : 12 * ((2 : ℕ) : ℝ) ^ 2 * 8 ^ 2 ≤ R ^ 2 := by norm_num; linarith
  have hsc : ν ^ (2 - 2) ≤ R ^ 2 := by rw [Nat.sub_self, pow_zero]; exact one_le_pow₀ hR
  have h := J.toForest.sum_jNormSq_ordProd_smooth_le hF hn hnw hR hRabs hmix hν hV hsc
    (c := 1) (by norm_num) f
  rw [AdmFamily.sum_toForest] at h
  simp only [pow_one, ordProd_pair] at h
  have hK := smoothConst_two_le (by linarith : (0 : ℝ) < R) ha
  have hN := jNormSq_nonneg f
  unfold famMixSq
  calc _ ≤ _ := h
    _ ≤ _ := by gcongr

/-- **(15) on a labelled family of S4**: its lists avoid the queried slot `e`, so (15) applies to
`toForest`. -/
example (e : ι) (r : Role V) (σ : V → W) :
    ∀ m ∈ (labFamily T H e r σ).toForest.mem, e ∉ m.2 := by
  intro m hm
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hm
  have h := labFamily_ne ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨fun h' => h.2 h'.symm, fun h' => h.1 h'.symm⟩

/-! ## The tests at `r = 3, 4` -/

example : forestConst 3 = 2 ^ 60 ∧ forestConst 4 = 2 ^ 120 := by
  norm_num [forestConst]

example : smoothY 2 = 24581 ∧ smoothY 3 = 1327109 ∧ smoothY 4 = 50331653 := by
  norm_num [smoothY]

example : queryY 2 = 49168 ∧ queryY 3 = 2654224 ∧ queryY 4 = 100663312 := by
  norm_num [queryY]

/-- The size conditions of (14) and (15) at `r = 3, 4`: `12 r² 8^r ≤ R²` is `55296 ≤ R²` and
`786432 ≤ R²`. -/
example : 12 * ((3 : ℕ) : ℝ) ^ 2 * 8 ^ 3 = 55296 ∧ 12 * ((4 : ℕ) : ℝ) ^ 2 * 8 ^ 4 = 786432 := by
  norm_num

/-- **(12), second estimate, at `r = 3` and `r = 4` with `c = 2`.** -/
example (F₃ : ForestFamily T H 3) (F₄ : ForestFamily T H 4)
    (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hn : 1 ≤ (n : ℝ))
    (hV : 4 ≤ Fintype.card V) (hsc : ν ^ 2 ≤ R ^ 2) (f : JVec (negDist T H hE q).Supp A) :
    ∑ m ∈ F₃.mem, jNormSq (copyAvg T hE q R m.1 ^ 2
        * (ordProd (negDist T H hE q).condDiff m.2 * f))
      ≤ 2 ^ 60 * R ^ 3 * jNormSq f
        + forestTail q.p wmax b' Λ b ν R n 3 * (negDist T H hE q).infNormSq f
    ∧ ∑ m ∈ F₄.mem, jNormSq (copyAvg T hE q R m.1 ^ 2
        * (ordProd (negDist T H hE q).condDiff m.2 * f))
      ≤ 2 ^ 120 * R ^ 4 * jNormSq f
        + forestTail q.p wmax b' Λ b ν R n 4 * (negDist T H hE q).infNormSq f := by
  have hν1 : 1 ≤ ν := by
    have hD := hF.degree ∅ (by simp)
    have := hD.occ_nonneg; have := hD.wmax_nonneg; have := q.pos
    have : 0 ≤ (2 * Λ + 2 * q.p * wmax + 1) / R := by
      have : (0 : ℝ) < R := by linarith
      positivity
    linarith
  have hsc3 : ν ^ (3 - 2) ≤ R ^ 2 := by
    rw [show 3 - 2 = 1 by rfl, pow_one]
    nlinarith
  have hsc4 : ν ^ (4 - 2) ≤ R ^ 2 := by simpa using hsc
  have h3 := F₃.sum_jNormSq_copyAvg_pow_le hF hR hν hn (by omega) hsc3 (c := 2) (by norm_num) f
  have h4 := F₄.sum_jNormSq_copyAvg_pow_le hF hR hν hn hV hsc4 (c := 2) (by norm_num) f
  have e3 : forestConst 3 = 2 ^ 60 := by norm_num [forestConst]
  have e4 : forestConst 4 = 2 ^ 120 := by norm_num [forestConst]
  rw [e3] at h3
  rw [e4] at h4
  exact ⟨h3, h4⟩

end FourteenFamilies
