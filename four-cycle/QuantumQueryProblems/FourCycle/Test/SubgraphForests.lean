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
  S2 and S3, the first estimate of (12) over the admissible lists and at every level of a family,
  one generation step and the induction over the generations of the forest, and the second
  estimate of (12);
* (14): the resolvent identity, one smoothing step for a list (`D_J F`, and summed by level) and
  for a family, the regrouping of the cut sums, the first bound of (14) at every power and level,
  the iteration of the identity (with square roots and squared), and the second bound of (14);
* (15): the query error of a power (`q₀ = 0`, `q₁` = S4's query error, the recursion, the sup
  norm), the second bound of (13) squared, one step of the query error, and (15);
* the tests at `r = 2` against S4: sums over `toForest`; the two kinds of second parent of S4's
  labelled families (dependent, `pb = ca`; fixed, `pb ≠ ca`) as forest families (with distinct
  children: a two-edge path rooted at an end; two disjoint edges, or two edges with a shared
  root); (12) at levels `1`
  and `2` on S4's `famDiffSq` and `famMixSq`; the second estimate of (12) beside S4's (26′); the
  size condition at S4's radius (it fails as `a² (1 + 2 mixConst a 2) ≤ R⁴`, and is replaced by
  `a ≤ M np`), the constant of the second bound of (14) at S4's radius, and that bound beside
  S4's smoothed `famMixSq` bound at `R = radiusS n q`; (15) applied to every labelled family
  beside S4's `famMixSq_queryErr_le`;
* concrete fixtures at `r = 2`: in the square host with `H = K_{2,2}`, a two-edge path, two
  disjoint edges and two edges with a shared root, each a member of a labelled family's forest;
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

example (hD : ∀ w : W, DegreeBound (subCB T H hE q) (T.vertWeight {w}) wmax G' b' Λ)
    (hn : 1 ≤ (n : ℝ)) (par : List ι → W) (f : JVec (negDist T H hE q).Supp A) (k t : ℕ) :
    ∑ L ∈ admLists T par k,
        levSum (fun J => jNormSq (ordProd (negDist T H hE q).condDiff J * f)) L t
      ≤ k.choose t * (n : ℝ) ^ (k - t) * (2 * Λ + 2 * q.p * wmax) ^ t * jNormSq f
        + levTail wmax b' n (2 * Λ + 2 * q.p * wmax) k * (negDist T H hE q).infNormSq f :=
  sum_admLists_levSum_le hD hn par f k t

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) {r : ℕ} (hr : r ≤ Fintype.card V)
    (hsc : ν ^ (r - 2) ≤ R ^ 2) (par : List ι → W) (f : JVec (negDist T H hE q).Supp A) {k : ℕ}
    (hk : k + 1 ≤ r) :
    ∑ L ∈ admLists T par (k + 1), (jInner (ordProd (negDist T H hE q).condDiff L * f)
        (vertAvg T hE q R (parSet par L) ^ (k + 1)
          * (ordProd (negDist T H hE q).condDiff L * f))).re
      ≤ 2 ^ (r * (r + 1)) * R * ∑ L ∈ admLists T par k,
          (jInner (ordProd (negDist T H hE q).condDiff L * f)
            (vertAvg T hE q R (parSet par L) ^ k * (ordProd (negDist T H hE q).condDiff L * f))).re
        + 2 ^ (r + 1) * R * forestKernel q.p wmax b' Λ b ν r * (4 * (n : ℝ)) ^ k
          * (negDist T H hE q).infNormSq f :=
  sum_admLists_re_jInner_succ_le hF hR hν hr hsc par f hk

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

example (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (L : List ι) (u : JVec μ.dist.Supp A) (c : ℕ) :
    √(jNormSq (ordProd μ.dist.condDiff L * (resolvent R (μ.dist.varOp w) ^ c * u)
        - resolvent R (μ.dist.varOp w) ^ c * (ordProd μ.dist.condDiff L * u)))
      ≤ ∑ j ∈ Finset.range c, R⁻¹ * √(jNormSq ((μ.dist.varOp w * ordProd μ.dist.condDiff L
          - ordProd μ.dist.condDiff L * μ.dist.varOp w)
          * (resolvent R (μ.dist.varOp w) ^ (j + 1) * u))) :=
  sqrt_jNormSq_ordProd_resolvent_pow_sub_le hR hw L u c

end Fourteen

section FourteenFamilies

variable {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
  {b b' d Λ R ν : ℝ}

example {r : ℕ} (F : ForestFamily T H r) (y : T.Copy H → JVec (negDist T H hE q).Supp A)
    (s t : ℕ) :
    ∑ m ∈ F.mem, levSum (fun J => (J.sublists.map (cutSum (subCB T H hE q) s t (y m.1))).sum)
        m.2 t
      ≤ 2 ^ r * ∑ t' ∈ Finset.range s, q.p ^ (t - t') * famLev hE q F y t' :=
  sum_levSum_cutSum_le F y s t

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    {r : ℕ} (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) (Fm : ForestFamily T H r)
    {m : T.Copy H × List ι} (hm : m ∈ Fm.mem) (y : JVec (negDist T H hE q).Supp A) {t : ℕ}
    (ht : t ≤ r) :
    levSum (fun J => jNormSq (ordProd (negDist T H hE q).condDiff J
        * (copyAvg T hE q R m.1 * y))) m.2 t
      ≤ 4 * levSum (fun J => jNormSq (ordProd (negDist T H hE q).condDiff J * y)) m.2 t
        + 12 * (r : ℝ) ^ 2 * 8 ^ r
          * levSum (fun J => properSum (subCB T H hE q) J (copyAvg T hE q R m.1 * y)) m.2 t
        + 2 ^ r * (12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d
          * (negDist T H hE q).infNormSq (copyAvg T hE q R m.1 * y)) :=
  levSum_copyAvg_step_le hF hR hRabs hmix Fm hm y ht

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

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    {r : ℕ} (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) (Fm : ForestFamily T H r)
    {m : T.Copy H × List ι} (hm : m ∈ Fm.mem) {e : ι} (he : e ∉ m.2)
    (f : JVec (negDist T H hE q).Supp A) (l : ℕ) {t : ℕ} (ht : t ≤ r) :
    levSum (fun J => jNormSq (ordProd (negDist T H hE q).condDiff J
        * queryErrPow T hE q R e (l + 1) f m.1)) m.2 t
      ≤ 8 * levSum (fun J => jNormSq (ordProd (negDist T H hE q).condDiff J
          * queryErrPow T hE q R e l f m.1)) m.2 t
        + 128 * q.p * 8 ^ r / R ^ 2 * levSum (fun J => (J.sublists.map
            (cutSum (subCB T H hE q) (t + 1) t (copyAvg T hE q R m.1 ^ (l + 1) * f))).sum) m.2 t
        + 12 * (r : ℝ) ^ 2 * 8 ^ r * levSum (fun J => properSum (subCB T H hE q) J
            (queryErrPow T hE q R e (l + 1) f m.1)) m.2 t
        + 2 ^ r * (48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2
          * (negDist T H hE q).infNormSq f) :=
  levSum_queryErrPow_step_le hF hR hRabs hmix Fm hm he f l ht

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

The second parent of S4's labelled family with role `(pa, ca, pb, cb)` is of one of two kinds:
dependent (`pb = ca`: the second slot is at the other end of the first) or fixed (`pb ≠ ca`: the
second slot is in the star of the vertex `σ(pb)`). When the children `ca` and `cb` are distinct,
the dependent kind is a two-edge path rooted at an end, and the fixed kind is two disjoint edges
(`pb ∉ {pa, ca}`, four distinct endpoints) or two edges with a shared root (`pb = pa`); a fixed
second parent with a shared child (`cb = ca`, as the role `(u, x, v, x)`) is allowed by `RoleOK`
and excluded by S4's `roleSet`. Both kinds are forest families with `r = 2`
(`AdmFamily.toForest`), with the lists `[j, i]`; concrete members of each are at the end of this
file. -/

example (J : AdmFamily T H) (φ : T.Copy H × List ι → ℝ) :
    ∑ m ∈ J.toForest.mem, φ m = ∑ t ∈ J.triples, φ (t.1, [t.2.2, t.2.1]) :=
  J.sum_toForest φ

/-- The dependent second parent (`pb = ca`, a two-edge path): the parent of `[i]` is the other end
of `i`. -/
example (e : ι) (r : Role V) (σ : V → W) (hpath : r.2.2.1 = r.2.1) (i : ι) :
    (labFamily T H e r σ).toForest.par [] = σ r.1
      ∧ (labFamily T H e r σ).toForest.par [i] = T.otherEnd (σ r.1) i := by
  refine ⟨rfl, ?_⟩
  change (if r.2.2.1 = r.2.1 then T.otherEnd (σ r.1) i else σ r.2.2.1) = _
  simp [hpath]

/-- The fixed second parent (`pb ≠ ca`: two disjoint edges, or a shared root): the parent of
`[i]` is the vertex `σ(pb)`. -/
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

/-- **The size condition at S4's radius.** At `R⁴ = D³` (`D = np`, S4's `radiusS_pow_four`) the
condition `a² (1 + 2 mixConst a 2) ≤ R⁴` fails for every `a ≥ 2D`, and `a = 2Λ + 2pW ≥ 2D`
whenever `Λ ≥ 0` and `W ≥ n`. The constant of the second bound of (14) is therefore compared with
S4's through `a ≤ M D` (below). -/
theorem sizeCond_fails {D a R : ℝ} (hD : 0 < D) (ha : 2 * D ≤ a) (hscale : R ^ 4 = D ^ 3) :
    ¬ a ^ 2 * (1 + 2 * mixConst a 2) ≤ R ^ 4 := by
  have ha0 : 0 < a := by linarith
  have hc := pow_le_pow_left₀ (show 0 ≤ 2 * D by positivity) ha 3
  have hgap : 32 * D ^ 3 < a ^ 2 * (1 + 2 * mixConst a 2) := by
    unfold mixConst
    norm_num
    nlinarith [sq_pos_of_pos ha0]
  rw [hscale]
  intro h
  linarith [pow_pos hD 3]

/-- **The constant of the second bound of (14) at `r = 2`, `c = 1`, at S4's radius**: for
`R⁴ = D³`, `D ≥ 1` and `0 ≤ a ≤ M D`,
`smoothConst a R 2 1 ≤ (2^25 + 6144 · 24581³ · M² (259 + 4M)) R²`: the shape `O(R²)` of S4's
smoothed `famMixSq` bound, with a pattern-dependent constant. -/
theorem smoothConst_two_le {D a M R : ℝ} (hD : 1 ≤ D) (ha0 : 0 ≤ a) (ha : a ≤ M * D)
    (hR : 0 < R) (hscale : R ^ 4 = D ^ 3) :
    smoothConst a R 2 1 ≤ (2 ^ 25 + 6144 * 24581 ^ 3 * (M ^ 2 * (259 + 4 * M))) * R ^ 2 := by
  have h1 : 1 + 2 * mixConst a 2 ≤ (259 + 4 * M) * D := by
    norm_num [mixConst]
    linarith
  have ha1 : 0 ≤ 1 + 2 * mixConst a 2 := by unfold mixConst; positivity
  have h2 : a ^ 2 * (1 + 2 * mixConst a 2) ≤ M ^ 2 * (259 + 4 * M) * R ^ 4 := by
    calc _ ≤ (M * D) ^ 2 * ((259 + 4 * M) * D) :=
          mul_le_mul (pow_le_pow_left₀ ha0 ha 2) h1 ha1 (sq_nonneg _)
      _ = _ := by rw [hscale]; ring
  have h3 : (1 + 2 * mixConst a 2) * (a ^ 2 / R ^ 2) ≤ M ^ 2 * (259 + 4 * M) * R ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < R ^ 2)]
    linarith
  norm_num [smoothConst, forestConst, smoothY]
  linarith

/-- At the copy parameters of S2 and S3 (`W = vn`, `Λ = v ⌈4np⌉ ≤ 5v np`, `forestHyp_of_pow`),
`a ≤ 12v · np`, so `M = 12v`. -/
example {n : ℕ} (v : ℕ) (q : Density) (hD : 1 ≤ (n : ℝ) * q.p) :
    smoothConst (2 * ((v : ℝ) * dThr n q) + 2 * q.p * (v * (n : ℝ))) (radiusS n q) 2 1
      ≤ (2 ^ 25 + 6144 * 24581 ^ 3 * ((12 * (v : ℝ)) ^ 2 * (259 + 4 * (12 * v))))
        * radiusS n q ^ 2 := by
  have hp := q.pos
  have hR : 0 < radiusS n q := by
    unfold radiusS
    exact Real.rpow_pos_of_pos (by linarith) _
  refine smoothConst_two_le hD (by positivity) ?_ hR (radiusS_pow_four n q)
  linarith [mul_le_mul_of_nonneg_left (QuantumQueryProblems.FourCycle.dThr_le hD)
    (Nat.cast_nonneg v : 0 ≤ (v : ℝ))]

/-- **(14), second bound, at `r = 2`, `c = 1`, beside S4's smoothed `famMixSq` bound, at S4's
radius `R = radiusS n q`**: on every admissible family of S4, with `a = 2Λ + 2pW ≤ M np`,
`P₂(F_C f)² ≤ (2^25 + 6144 · 24581³ · M² (259 + 4M)) R² ‖f‖² + smoothTailB ‖f‖∞²` (S7) and
`≤ 2000 R² ‖f‖² + 120000 W⁴ b ‖f‖∞²` (S4). -/
example (J : AdmFamily T H) (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) (hD : 1 ≤ (n : ℝ) * q.p) (hscale : R = radiusS n q)
    (hR12 : 3072 ≤ R ^ 2) (hmix : mixConst (2 * Λ + 2 * q.p * wmax) 2 ≤ R ^ 2)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (M : ℝ)
    (hM : 2 * Λ + 2 * q.p * wmax ≤ M * ((n : ℝ) * q.p)) (f : JVec (negDist T H hE q).Supp A) :
    famMixSq hE q J (fun C => copyAvg T hE q R C * f)
        ≤ (2 ^ 25 + 6144 * 24581 ^ 3 * (M ^ 2 * (259 + 4 * M))) * R ^ 2 * jNormSq f
          + smoothTailB q.p wmax b' Λ b d ν R n 2 1 * (negDist T H hE q).infNormSq f
      ∧ famMixSq hE q J (fun C => copyAvg T hE q R C * f)
        ≤ 2000 * R ^ 2 * jNormSq f + 120000 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f := by
  have hR : 1 ≤ R := by rw [hscale]; exact Real.one_le_rpow hD (by norm_num)
  have hR4 : R ^ 4 = ((n : ℝ) * q.p) ^ 3 := by rw [hscale, radiusS_pow_four]
  have hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    calc _ = ((n : ℝ) * q.p) ^ 8 := by ring
      _ ≤ ((n : ℝ) * q.p) ^ 9 := pow_le_pow_right₀ hD (by norm_num)
      _ = (R ^ 3) ^ 4 := by rw [show (R ^ 3) ^ 4 = (R ^ 4) ^ 3 by ring, hR4]; ring
  refine ⟨?_, famMixSq_smoothed_le hF.star hn hnw hR (by linarith) hnp J f⟩
  have hRabs : 12 * ((2 : ℕ) : ℝ) ^ 2 * 8 ^ 2 ≤ R ^ 2 := by norm_num; linarith
  have hsc : ν ^ (2 - 2) ≤ R ^ 2 := by rw [Nat.sub_self, pow_zero]; exact one_le_pow₀ hR
  have h := J.toForest.sum_jNormSq_ordProd_smooth_le hF hn hnw hR hRabs hmix hν
    (two_le_card_of_edge hE) hsc (c := 1) (by norm_num) f
  rw [AdmFamily.sum_toForest] at h
  simp only [pow_one, ordProd_pair] at h
  have hΛ := (hF.degree ∅ (by simp)).occ_nonneg
  have hw : 0 ≤ wmax := by linarith
  have hp := q.pos
  have hK := smoothConst_two_le hD (by positivity) hM (by linarith : (0 : ℝ) < R) hR4
  have hN := jNormSq_nonneg f
  unfold famMixSq
  calc _ ≤ _ := h
    _ ≤ _ := by gcongr

/-- **(15) applied to every labelled family of S4, beside S4's query-error bound**: the lists of
`labFamily T H e r σ` avoid the queried slot `e`, so (15) at `r = 2`, `t = 2` and `l = 1` (`q₁`
is S4's `queryErr`) bounds `P₂(q₁)²`, as does S4's `famMixSq_queryErr_le`. With `a = O(np)` and
`R = O(np)` (as at S4's radius `R = (np)^{3/4}`, `np ≥ 1`) both main coefficients have the order
`p³n²/R²`: S4's is `p³n²/R²` times `520000 (R/D)² + 160000 (R/D) + 24000`, `D = np`, which is
unbounded at larger radii such as `R = D²`. -/
example (hF : ForestHyp T hE q wmax G G' b b' d Λ) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hR12 : 3072 ≤ R ^ 2) (hmix : mixConst (2 * Λ + 2 * q.p * wmax) 2 ≤ R ^ 2)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (e : ι) (r : Role V) (σ : V → W)
    (f : JVec (negDist T H hE q).Supp A) :
    famMixSq hE q (labFamily T H e r σ) (queryErr T hE q R e f)
      ≤ queryY 2 ^ 3 * ((q.p * (128 * 3 * 16 ^ 2 * smoothY 2)
          * (2 ^ 2 * (2 * Λ + 2 * q.p * wmax) ^ 2 * jNormSq f
            + smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) 2
              * (negDist T H hE q).infNormSq f)
          + 48 * 2 ^ 2 * 8 ^ 2 * (n : ℝ) ^ 2 * mixTail q.p wmax b' b d
            * (negDist T H hE q).infNormSq f) / R ^ 2)
    ∧ famMixSq hE q (labFamily T H e r σ) (queryErr T hE q R e f)
      ≤ (520000 * q.p + 160000 * q.p ^ 2 * n / R + 24000 * q.p ^ 3 * n ^ 2 / R ^ 2) * jNormSq f
        + 20000000 * wmax ^ 4 * b * (negDist T H hE q).infNormSq f := by
  have havoid : ∀ t ∈ (labFamily T H e r σ).triples, t.2.1 ≠ e ∧ t.2.2 ≠ e :=
    fun _ h => labFamily_ne h
  refine ⟨?_, famMixSq_queryErr_le hF.star hn hnw hR (by linarith) hnp _ havoid f⟩
  have he : ∀ m ∈ (labFamily T H e r σ).toForest.mem, e ∉ m.2 := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hm
    have h := havoid t ht
    simp [Ne.symm h.1, Ne.symm h.2]
  have h := (labFamily T H e r σ).toForest.famLev_queryErrPow_le hF hn hnw hR
    (by norm_num; exact hR12) hmix he f 1 (le_refl 2)
  rw [famLev_full, AdmFamily.sum_toForest] at h
  simp only [ordProd_pair, queryErrPow_one, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_ofNat] at h
  unfold famMixSq
  norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.reduceAdd, Nat.reduceSub,
    pow_zero, mul_one] at h
  convert h using 1
  ring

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

/-! ## Concrete fixtures at `r = 2`

In the square host `Host.square 2` (the slot `(i, j)` has ends `inl i` and `inr j`) with the
pattern `H = K_{2,2}` (`Host.square_top`), its identity copy `C₀` and the queried slot
`e = (1, 1)`: a two-edge path rooted at an end (dependent second parent, `pb = ca`), two disjoint
edges with four distinct endpoints (fixed second parent) and two edges with a shared root (fixed
second parent, `pb = pa`), each a member of `toForest` of a labelled family. -/

namespace SquareFixture

open Host

abbrev Vx := Fin 2 ⊕ Fin 2
abbrev Slot := Fin 2 × Fin 2
abbrev Sq := square 2
abbrev K := completeBipartiteGraph (Fin 2) (Fin 2)

local instance : DecidableRel K.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft)))

abbrev u : Vx := Sum.inl 0
abbrev v : Vx := Sum.inl 1
abbrev x : Vx := Sum.inr 0
abbrev y : Vx := Sum.inr 1
abbrev e : Slot := (1, 1)

theorem id_mem_labelings : Function.Embedding.refl Vx ∈ labelings K Sq.top := by
  rw [square_top]; exact mem_labelings.2 (fun _ _ h => h)

/-- The identity copy of `K_{2,2}` in the square host. -/
noncomputable def C₀ : Sq.Copy K :=
  ⟨Sq.pull (copyOf K (Function.Embedding.refl Vx)), mem_slotCopies.2 ⟨_, id_mem_labelings, rfl⟩⟩

theorem mem_toForest {r : Role Vx} {i j : Slot} (hi : i ≠ e) (hj : j ≠ e) (hr : RoleOK K r)
    (hai : Sq.ends i = s(r.1, r.2.1)) (hbj : Sq.ends j = s(r.2.2.1, r.2.2.2)) :
    (C₀, [j, i]) ∈ (labFamily Sq K e r id).toForest.mem := by
  have h : (C₀, i, j) ∈ (labFamily Sq K e r id).triples := by
    rw [mem_labFamily, mem_labTriples]
    exact ⟨hi, hj, hr, Function.Embedding.refl Vx, id_mem_labelings, fun _ _ _ => rfl, rfl, hai,
      hbj⟩
  exact Finset.mem_image_of_mem (fun t : Sq.Copy K × Slot × Slot => (t.1, [t.2.2, t.2.1])) h

/-- A two-edge path `u – x – v` rooted at the end `u`: the second parent is the other end `x` of
the first slot `(0, 0)` (`pb = ca`). -/
example :
    let r : Role Vx := (u, x, x, v)
    r.2.2.1 = r.2.1 ∧ (C₀, [(1, 0), (0, 0)]) ∈ (labFamily Sq K e r id).toForest.mem :=
  ⟨rfl, mem_toForest (by decide) (by decide) (by decide) rfl Sym2.eq_swap⟩

/-- Two disjoint edges `u – y` and `v – x`, four distinct endpoints: the second parent `v` is
fixed (`pb ≠ ca`). -/
example :
    let r : Role Vx := (u, y, v, x)
    r.2.2.1 ≠ r.2.1 ∧ (∀ z, z ∈ Sq.ends (0, 1) → z ∉ Sq.ends (1, 0))
      ∧ (C₀, [(1, 0), (0, 1)]) ∈ (labFamily Sq K e r id).toForest.mem :=
  ⟨by decide, by decide, mem_toForest (by decide) (by decide) (by decide) rfl rfl⟩

/-- Two edges `u – x` and `u – y` with the shared root `u`: the second parent `u` is fixed
(`pb = pa ≠ ca`), with distinct children. -/
example :
    let r : Role Vx := (u, x, u, y)
    r.2.2.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2.2 ∧ u ∈ Sq.ends (0, 1) ∧ u ∈ Sq.ends (0, 0)
      ∧ (C₀, [(0, 1), (0, 0)]) ∈ (labFamily Sq K e r id).toForest.mem :=
  ⟨by decide, by decide, by decide, by decide,
    mem_toForest (by decide) (by decide) (by decide) rfl rfl⟩

end SquareFixture
