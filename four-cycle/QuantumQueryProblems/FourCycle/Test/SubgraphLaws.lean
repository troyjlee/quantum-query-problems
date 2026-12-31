import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone S1 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphLaws.lean

Each `example` restates a statement of milestone S1 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
in full, with nothing abbreviated, and proves it by the library theorem, so that a change of
statement fails this file:

* the abstract host: the copies of `H` in the graph of an input are the present slot copies, a
  slot copy has `m` slots and spans at most `v` vertices, and the square host (its graphs are the
  bipartite graphs of the four-cycle library, its full graph is `K_{n,n}`, and its number of
  copies lies between multiples of `n^v`);
* the laws: the supports of `μ` and `ν_C` against the copies and the answer, the masses, the
  mass identity `ν_C(z, C) = r_C μ(z, ∅)` and the formulas for `μ(G_C)` and `r_C`;
* planting: `μ(G_C) ≥ 1 − plantErr`, the bound on `plantErr` at a planting exponent `θ`,
  `μ(G_C) ≥ 1/2` and `r_C ≤ 4` at the parameters, strict 2-balance as the overlap hypothesis at
  `θ = (v − 2)/(m − 1)`, and the law of `C₄` on the square host as the rectangle law;
* the local map: its expansion and coefficients (with the values of `fiveMap` and `elevenMap`),
  constant preservation, the query commutator (16), the fibre formula, (5) and the
  Cauchy–Schwarz forms.
-/

open QuantumQueryComplexity
open scoped SimpleGraph Matrix
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density negCB bipGraph)

/-! ## The host -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : ι → Bool) :
    (copies H (T.graph x)).card =
      ((T.slotCopies H).filter fun S => ∀ i ∈ S, x i = true).card :=
  Host.card_copies_graph x

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : ι → Bool) :
    answer H (T.graph x) = true ↔ ∃ S ∈ T.slotCopies H, ∀ i ∈ S, x i = true :=
  Host.answer_graph x

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] :
    (T.slotCopies H).card = (copies H T.top).card :=
  Host.card_slotCopies

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    C.card = H.edgeFinset.card :=
  Host.card_of_mem_slotCopies hC

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    (T.verts C).card ≤ Fintype.card V :=
  Host.card_verts_le hC

example {n : ℕ} (x : Fin n × Fin n → Bool) : (Host.square n).graph x = bipGraph x :=
  Host.square_graph x

example (n : ℕ) : (Host.square n).top = completeBipartiteGraph (Fin n) (Fin n) :=
  Host.square_top n

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : H.Coloring Bool) (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ} (hn : 2 * Fintype.card V ≤ n) :
    n ^ Fintype.card V ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial *
        ((Host.square n).slotCopies H).card ∧
      ((Host.square n).slotCopies H).card ≤ 2 ^ Fintype.card V * n ^ Fintype.card V :=
  Host.card_slotCopies_square_bounds c hH hn

/-! ## The laws -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (x : ι → Bool) :
    0 < (negDist T H hE q).mass x ↔ copies H (T.graph x) = ∅ :=
  mass_pos_negDist_iff T H hE q x

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (x : (negDist T H hE q).Supp) :
    answer H (T.graph x.1) = false :=
  answer_negDist T H hE q x

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H) (y : ι → Bool) :
    0 < (posDist T H hE q C).mass y ↔ UniqueCopy T H C.1 y :=
  mass_pos_posDist_iff T H hE q C y

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H) (y : (posDist T H hE q C).Supp) :
    (copies H (T.graph y.1)).card = 1 :=
  card_copies_posDist T H hE q C y

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H) (y : (posDist T H hE q C).Supp) :
    answer H (T.graph y.1) = true :=
  answer_posDist T H hE q C y

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H) (y : ι → Bool) :
    (posDist T H hE q C).mass y
      = if UniqueCopy T H C.1 y then
          (∏ i ∈ C.1ᶜ, if y i then q.p else 1 - q.p) / ZC T H hE q C
        else 0 :=
  posDist_mass T H hE q C y

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H) :
    (negDist T H hE q).probOf (PlantOK T H C.1)
      = (1 - q.p ^ H.edgeFinset.card) * ZC T H hE q C / Z T H hE q :=
  probOf_plantOK_eq T H hE q C

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H) :
    rC T H hE q C = (1 - q.p ^ H.edgeFinset.card)
      / ((1 - q.p) ^ H.edgeFinset.card * (negDist T H hE q).probOf (PlantOK T H C.1)) :=
  rC_eq T H hE q C

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {C : T.Copy H} {y : ι → Bool}
    (hy : UniqueCopy T H C.1 y) {U : Finset ι} (hU : U ⊂ C.1) :
    0 < (negDist T H hE q).mass (setC C.1 U y) :=
  mass_pos_negDist_setC T H hE q hy hU

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {C : T.Copy H} {y : ι → Bool}
    (hy : UniqueCopy T H C.1 y) {U : Finset ι} (hU : U ⊂ C.1) :
    (negDist T H hE q).mass (setC C.1 U y)
      = (∏ i ∈ C.1, if i ∈ U then q.p else 1 - q.p)
        * (∏ i ∈ C.1ᶜ, if y i then q.p else 1 - q.p) / Z T H hE q :=
  negDist_mass_setC T H hE q hy hU

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {C : T.Copy H} {y : ι → Bool}
    (hy : UniqueCopy T H C.1 y) :
    (posDist T H hE q C).mass y = rC T H hE q C * (negDist T H hE q).mass (setC C.1 ∅ y) :=
  posDist_mass_eq T H hE q hy

/-! ## Planting -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H) :
    1 - plantErr H (Fintype.card W) q.p ≤ (negDist T H hE q).probOf (PlantOK T H C.1) :=
  one_sub_plantErr_le T H hE q C

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {n : ℕ} {θ : ℝ} (hθ : OverlapHyp H θ) {N : ℕ} (hN : N ≤ 2 * n) (hn : 1 ≤ n)
    {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-θ)) :
    plantErr H N p ≤ 2 ^ H.edgeFinset.card * (Fintype.card V : ℝ) ^ Fintype.card V
      * 2 ^ Fintype.card V * c :=
  plantErr_le hθ hN hn hc0 hc1 hp0 hp

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ : ℝ} (hθ : OverlapHyp H θ) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (C : T.Copy H) :
    1 / 2 ≤ (negDist T H hE q).probOf (PlantOK T H C.1) :=
  half_le_probOf_plantOK T H hE q hθ hn hc0 hc hp C

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H)
    (hG : 1 / 2 ≤ (negDist T H hE q).probOf (PlantOK T H C.1))
    (hp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2) : rC T H hE q C ≤ 4 :=
  rC_le_four T H hE q C hG hp

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ : ℝ} (hθ : OverlapHyp H θ) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (C : T.Copy H) : rC T H hE q C ≤ 4 :=
  rC_le_four_of T H hE q hθ hn hc0 hc hp hmp C

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hm : 2 ≤ H.edgeFinset.card)
    (hs : ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    OverlapHyp H (((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)) :=
  overlapHyp_of_strict2bal hm hs

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {d : ℕ} (hH : InterpHyp H d) :
    OverlapHyp H (((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)) :=
  hH.overlapHyp

example {n : ℕ} (hE : (SimpleGraph.cycleGraph 4).edgeFinset.Nonempty) (q : Density) :
    subCB (Host.square n) (SimpleGraph.cycleGraph 4) hE q = negCB n q :=
  subCB_square_C4 hE q

/-! ## The local map -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {A : Type} [Fintype A] [DecidableEq A]
    (C : T.Copy H) (d : ℕ) (f : JVec (negDist T H hE q).Supp A) :
    localMap T H hE q C d * f
      = ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ d), mixDiff T H hE q C S f :=
  localMap_mul_eq T H hE q C d f

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {A : Type} [Fintype A] [DecidableEq A]
    (C : T.Copy H) (d : ℕ) (f : JVec (negDist T H hE q).Supp A)
    (y : (posDist T H hE q C).Supp) :
    (posDist T H hE q C).wvec (localMap T H hE q C d * f) y
      = ∑ J ∈ C.1.powerset.filter (fun J => J.card ≤ d),
          ((localCoef H.edgeFinset.card d J.card : ℤ) : ℂ)
            • (negDist T H hE q).wvecAt f (setC C.1 J y.1) :=
  wvec_localMap_mul_eq_coef T H hE q C d f y

example : localCoef 4 1 0 = -3 ∧ localCoef 4 1 1 = 1 := localCoef_four_one

example : localCoef 4 2 0 = 3 ∧ localCoef 4 2 1 = -2 ∧ localCoef 4 2 2 = 1 := localCoef_four_two

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H) {d : ℕ}
    (hd : d < H.edgeFinset.card) :
    localMap T H hE q C d *ᵥ (negDist T H hE q).ket = (posDist T H hE q C).ket :=
  localMap_mulVec_ket T H hE q C hd

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (C : T.Copy H) (d : ℕ) {e : ι} (he : e ∉ C.1) :
    phaseComm (fun y : (posDist T H hE q C).Supp => y.1) (fun x : (negDist T H hE q).Supp => x.1)
      (localMap T H hE q C d) e = 0 :=
  phaseComm_localMap_of_not_mem T H hE q C d he

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {A : Type} [Fintype A] [DecidableEq A]
    (C : T.Copy H) (d : ℕ) {e : ι} (he : e ∈ C.1) (f : JVec (negDist T H hE q).Supp A) :
    phaseComm (fun y : (posDist T H hE q C).Supp => y.1) (fun x : (negDist T H hE q).Supp => x.1)
        (localMap T H hE q C d) e * f
      = (-2 : ℂ) • ∑ S ∈ (C.1.erase e).powersetCard d, mixDiff T H hE q C S f :=
  phaseComm_localMap_mul_of_mem T H hE q C d he f

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {A : Type} [Fintype A] [DecidableEq A]
    (C : T.Copy H) (y : (posDist T H hE q C).Supp)
    (f : JVec (negDist T H hE q).Supp A) (L : List ι) (hL : L.Nodup) (B : Finset ι)
    (hB : Disjoint B L.toFinset) (hBC : B ∪ L.toFinset ⊂ C.1) {J : Finset ι}
    (hJ : J ⊆ L.toFinset) :
    (negDist T H hE q).wvecAt (condDiffs T H hE q L * f) (setC C.1 (B ∪ J) y.1)
      = ((∏ i ∈ L.toFinset, (if i ∈ J then 1 - q.p else -q.p) : ℝ) : ℂ) •
          ∑ K ∈ L.toFinset.powerset, ((-1 : ℂ) ^ (L.toFinset \ K).card) •
            (negDist T H hE q).wvecAt f (setC C.1 (B ∪ K) y.1) :=
  wvecAt_condDiffs_setC T H hE q C y f L hL B hB hBC hJ

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {A : Type} [Fintype A] [DecidableEq A]
    (C : T.Copy H) {S : Finset ι} (hS : S ⊂ C.1) {L : List ι}
    (hL : L.Nodup) (hLS : L.toFinset = S) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (mixDiff T H hE q C S f)
      ≤ rC T H hE q C / q.p ^ S.card * jNormSq (condDiffs T H hE q L * f) :=
  jNormSq_mixDiff_le T H hE q C hS hL hLS f

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {A : Type} [Fintype A] [DecidableEq A]
    (C : T.Copy H) {d : ℕ} (hd : d < H.edgeFinset.card)
    (o : Finset ι → List ι)
    (ho : ∀ S ∈ C.1.powerset.filter (fun S => S.card ≤ d), (o S).Nodup ∧ (o S).toFinset = S)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (localMap T H hE q C d * f)
      ≤ (C.1.powerset.filter fun S => S.card ≤ d).card
          * ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ d),
              rC T H hE q C / q.p ^ S.card * jNormSq (condDiffs T H hE q (o S) * f) :=
  jNormSq_localMap_mul_le T H hE q C hd o ho f

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {A : Type} [Fintype A] [DecidableEq A]
    (C : T.Copy H) (d : ℕ) {e : ι} (he : e ∈ C.1)
    (o : Finset ι → List ι)
    (ho : ∀ S ∈ (C.1.erase e).powersetCard d, (o S).Nodup ∧ (o S).toFinset = S)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (localMap T H hE q C d) e * f)
      ≤ 4 * ((H.edgeFinset.card - 1).choose d : ℝ) * (rC T H hE q C / q.p ^ d)
          * ∑ S ∈ (C.1.erase e).powersetCard d, jNormSq (condDiffs T H hE q (o S) * f) :=
  jNormSq_phaseComm_localMap_mul_le T H hE q C d he o ho f
