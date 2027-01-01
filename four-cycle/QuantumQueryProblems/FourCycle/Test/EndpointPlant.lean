import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone E2 of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointPlant.lean

Milestone E2 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (module `Subgraph.EndpointPlant`)
proves planting at the critical density `p ≤ c n^{−θ_P}` for the laws of milestone E1a at the family
of cap witnesses of milestone E1b, following the working notes (`cyclic-patterns.tex`, "At the
critical planting density", "Modify the negative law"). This file checks, with every statement
written out in full:

* **the overlap counts**: the cost of an overlap type, `plantErr` as the sum of the costs of the
  overlap types of `H` against a copy, the count of the labellings of one type, the sums over the
  copies of a pattern meeting and crossing a slot set, and the vertex bound `|V(X)| ≤ 2|X|`;
* **weak density**: its definition, the cost `O(c^{e(G) − |J|})` of one type and `O(c)` of a
  proper one, the gap form, the weak density of the critical patterns at `θ_P` and of `H` itself,
  the critical gap for the noncritical types of a critical pattern;
* **crossing critical copies**: the crossing copies and the crossing error, its bound by the
  crossing types and at the critical density;
* **filling a copy**: the caps survive filling when no crossing critical copy appears, and then
  `G'_C` holds from a legal input;
* **planting**: `μ(G'_C) ≥ 1 − crossErr`, `μ(G'_C) ≥ 1/2` and `r_C ≤ 4` at the critical density;
* **the planting error of the cap family**: E1a's term `famErr` at the cap witnesses, the
  decomposition of the cap witnesses meeting a copy, the union bound over tuples through one slot,
  the count of the critical copies through a slot, `famErr = O(c)`, `plantErr = O(c)` at `θ_P`, and
  E1a's planting bound at the cap witnesses;
* **two squares sharing an edge** (`squaresSharingEdge`, milestone E0, `θ_P = 2/3`, `m = 7`,
  `v = 6`): S1's planting theorem does not apply at `θ_P` (`OverlapHyp` fails there), while
  E2's does: for every host, `n ≥ 1` and `p ≤ n^{−2/3}/97844723712` (the constant
  `2^{2m+v+1} v^v = 2^{21} · 6^6`), `μ(G'_C) ≥ 1/2` for every copy, and `r_C ≤ 4` when also
  `7p ≤ 1/2`;
* **the crossing error is not zero**: in `K_{n,n}` with `n ≥ 4`, the rectangle on rows `0, 3` and
  columns `0, 1` is a critical copy crossing the copy of the parity labelling (through the slot
  `(0, 0)`; its slots in row `3` lie outside the copy, whose rows are `0, 1, 2`), so the crossing
  error of that copy is positive for every `p > 0`.
-/

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density Rect rectSets mem_rectSets crossEdge)

/-! ## The general statements -/

section General

variable {ι W V U : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] (T : Host ι W n) (H : SimpleGraph V)
  [DecidableRel H.Adj] (G : SimpleGraph U) [DecidableRel G.Adj]

/-! ### Overlap counts -/

example (M N : ℕ) (p : ℝ) (J : Finset (Sym2 U)) :
    overlapTerm G M N p J
      = (M : ℝ) ^ (support J).card * (N : ℝ) ^ (Fintype.card U - (support J).card)
        * p ^ (G.edgeFinset.card - J.card) :=
  rfl

/-- `plantErr` is the sum of the costs of the nonempty proper types of `H`, with `M = v`. -/
example (N : ℕ) (p : ℝ) :
    plantErr H N p
      = ∑ J ∈ H.edgeFinset.ssubsets.filter Finset.Nonempty, overlapTerm H (Fintype.card V) N p J :=
  rfl

example (Y : Finset ι) (J : Finset (Sym2 U)) :
    ((labelings G T.top).filter fun f => overlapType T G Y f = J).card
      ≤ (T.verts Y).card ^ (support J).card
        * Fintype.card W ^ (Fintype.card U - (support J).card) :=
  card_labelings_overlapType_le T G Y J

example (Y : Finset ι) {p : ℝ} (hp : 0 ≤ p) (Q : Finset ι → Prop) [DecidablePred Q]
    (𝒥 : Finset (Finset (Sym2 U)))
    (hQ : ∀ f ∈ labelings G T.top, Q (T.pull (copyOf G f)) → overlapType T G Y f ∈ 𝒥) :
    ∑ S ∈ (T.slotCopies G).filter Q, p ^ (S \ Y).card
      ≤ ∑ J ∈ 𝒥, overlapTerm G (T.verts Y).card (Fintype.card W) p J :=
  sum_slotCopies_le_of_types T G Y hp Q 𝒥 hQ

example (Y : Finset ι) {p : ℝ} (hp : 0 ≤ p) :
    ∑ S ∈ (T.slotCopies G).filter (fun S => (S ∩ Y).Nonempty), p ^ (S \ Y).card
      ≤ ∑ J ∈ G.edgeFinset.powerset.filter Finset.Nonempty,
          overlapTerm G (T.verts Y).card (Fintype.card W) p J :=
  sum_slotCopies_meet_le T G Y hp

example (Y : Finset ι) {p : ℝ} (hp : 0 ≤ p) :
    ∑ S ∈ (T.slotCopies G).filter (fun S => (S ∩ Y).Nonempty ∧ ¬ S ⊆ Y), p ^ (S \ Y).card
      ≤ ∑ J ∈ G.edgeFinset.ssubsets.filter Finset.Nonempty,
          overlapTerm G (T.verts Y).card (Fintype.card W) p J :=
  sum_slotCopies_cross_le T G Y hp

example (X : Finset ι) : (T.verts X).card ≤ 2 * X.card := T.card_verts_le_two_mul X

/-! ### Weak density and the cost of one type -/

example (θ : ℝ) :
    WeakDense G θ ↔ ∀ J ⊆ G.edgeFinset, J.Nonempty →
      (Fintype.card U : ℝ) - (support J).card ≤ θ * ((G.edgeFinset.card : ℝ) - J.card) :=
  Iff.rfl

example {θ : ℝ} (hG : WeakDense G θ) {M N : ℕ} (hM : 1 ≤ M) (hN : N ≤ 2 * n) (hn : 1 ≤ n)
    {c p : ℝ} (hc0 : 0 ≤ c) (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-θ))
    {J : Finset (Sym2 U)} (hJ : J ⊆ G.edgeFinset) (hne : J.Nonempty) :
    overlapTerm G M N p J
      ≤ (M : ℝ) ^ Fintype.card U * 2 ^ Fintype.card U * c ^ (G.edgeFinset.card - J.card) :=
  overlapTerm_le G hG hM hN hn hc0 hp0 hp hJ hne

/-- **The two-pattern overlap count of the notes**: a crossing type costs `O(c)`. -/
example {θ : ℝ} (hG : WeakDense G θ) {M N : ℕ} (hM : 1 ≤ M) (hN : N ≤ 2 * n) (hn : 1 ≤ n)
    {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-θ))
    {J : Finset (Sym2 U)} (hJ : J ⊂ G.edgeFinset) (hne : J.Nonempty) :
    overlapTerm G M N p J ≤ (M : ℝ) ^ Fintype.card U * 2 ^ Fintype.card U * c :=
  overlapTerm_le_of_ssubset G hG hM hN hn hc0 hc1 hp0 hp hJ hne

example {θ γ : ℝ} {M N : ℕ} (hM : 1 ≤ M) (hN : N ≤ 2 * n) (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c)
    (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-θ)) {J : Finset (Sym2 U)} (hJ : J ⊆ G.edgeFinset)
    (hγ : (Fintype.card U : ℝ) - (support J).card + γ
      ≤ θ * ((G.edgeFinset.card : ℝ) - J.card)) :
    overlapTerm G M N p J
      ≤ (M : ℝ) ^ Fintype.card U * 2 ^ Fintype.card U * c ^ (G.edgeFinset.card - J.card)
        * (n : ℝ) ^ (-γ) :=
  overlapTerm_le_gap G hM hN hn hc0 hp0 hp hJ hγ

example {P : Finset (Sym2 V)} (hP : Critical H P) : WeakDense (edgeGraph P) (thetaP H) :=
  weakDense_edgeGraph hP

example (h : ∀ u, ∃ w, H.Adj u w) : WeakDense H (thetaP H) := weakDense_thetaP h

example {P : Finset (Sym2 V)} (hP : Critical H P) {J : Finset (Sym2 (support P))}
    (hJ : J ⊆ (edgeGraph P).edgeFinset) (hne : J.Nonempty)
    (hnc : ¬ Critical H (J.image (Sym2.map Subtype.val))) :
    (Fintype.card (support P) : ℝ) - (support J).card + criticalGap H
      ≤ thetaP H * (((edgeGraph P).edgeFinset.card : ℝ) - J.card) :=
  add_criticalGap_le_edgeGraph hP hJ hne hnc

example {P : Finset (Sym2 V)} (hP : Critical H P) {M N : ℕ} (hM : 1 ≤ M) (hN : N ≤ 2 * n)
    (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-thetaP H))
    {J : Finset (Sym2 (support P))} (hJ : J ⊆ (edgeGraph P).edgeFinset) (hne : J.Nonempty)
    (hnc : ¬ Critical H (J.image (Sym2.map Subtype.val))) :
    overlapTerm (edgeGraph P) M N p J
      ≤ (M : ℝ) ^ Fintype.card (support P) * 2 ^ Fintype.card (support P)
        * c ^ ((edgeGraph P).edgeFinset.card - J.card) * (n : ℝ) ^ (-criticalGap H) :=
  overlapTerm_le_gap_critical hP hM hN hn hc0 hp0 hp hJ hne hnc

/-! ### Crossing critical copies -/

example (C S : Finset ι) :
    S ∈ crossCopies T H C ↔ S ∈ critCopies T H ∧ (S ∩ C).Nonempty ∧ ¬ S ⊆ C :=
  mem_crossCopies

example (C : Finset ι) (p : ℝ) : crossErr T H C p = ∑ S ∈ crossCopies T H C, p ^ (S \ C).card :=
  rfl

example (C : Finset ι) {p : ℝ} (hp : 0 ≤ p) :
    crossErr T H C p
      ≤ ∑ P ∈ critSets H, ∑ J ∈ (edgeGraph P).edgeFinset.ssubsets.filter Finset.Nonempty,
          overlapTerm (edgeGraph P) (T.verts C).card (Fintype.card W) p J :=
  crossErr_le_sum T H C hp

example (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    crossErr T H C p
      ≤ 2 ^ (2 * H.edgeFinset.card) * (Fintype.card V : ℝ) ^ Fintype.card V
        * 2 ^ Fintype.card V * c :=
  crossErr_le T H hn hc0 hc1 hp0 hp hC

/-! ### Filling a copy from a legal input -/

example {C : Finset ι} (hC : C.card ≤ H.edgeFinset.card) {x : ι → Bool}
    (hx : ∀ a, critCount T H x a ≤ Lstar H)
    (hcross : ∀ S ∈ crossCopies T H C, ¬ Present S (setC C C x)) (a : ι) :
    critCount T H (setC C C x) a ≤ Lstar H :=
  critCount_setC_le T H hC hx hcross a

example (hE : H.edgeFinset.Nonempty) (h : ∀ u, ∃ w, H.Adj u w) {C : Finset ι}
    (hC : C ∈ T.slotCopies H) {x : ι → Bool} (hx : Legal T H x)
    (hcross : ∀ S ∈ crossCopies T H C, ¬ Present S (setC C C x)) :
    UniqueCopy T H C (setC C C x) ∧ ∀ a, critCount T H (setC C C x) a ≤ Lstar H :=
  (plantOK_capFamily_iff C x).1 (plantOK_capFamily_of_noCross T H hE h hC hx hcross)

/-! ### Planting at the cap witnesses -/

variable (hE : H.edgeFinset.Nonempty) (q : Density)

example (h : ∀ u, ∃ w, H.Adj u w) (C : T.Copy H) :
    1 - crossErr T H C.1 q.p
      ≤ (Extra.negDist T H hE (capFamily T H) q).probOf
          (Extra.PlantOK T H (capFamily T H) C.1) :=
  one_sub_crossErr_le T H hE h q C

example (h : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (C : T.Copy H) :
    1 / 2 ≤ (Extra.negDist T H hE (capFamily T H) q).probOf
      (Extra.PlantOK T H (capFamily T H) C.1) :=
  half_le_probOf_plantOK_capFamily T H hE h q hn hc0 hc hp C

example (h : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (C : T.Copy H) :
    Extra.rC T H hE (capFamily T H) q C ≤ 4 :=
  rC_le_four_capFamily T H hE h q hn hc0 hc hp hmp C

/-! ### The planting error of the cap family -/

example (C : Finset ι) (p : ℝ) :
    Extra.famErr (capFamily T H) C p
      = ∑ U ∈ (capWitnesses T H).filter (fun U => (U ∩ C).Nonempty), p ^ (U \ C).card :=
  rfl

example (s : ℕ) :
    capK H s = 2 ^ (2 * H.edgeFinset.card) * (2 * (s : ℝ)) ^ Fintype.card V * 2 ^ Fintype.card V :=
  rfl

example {k : ℕ} (t : Fin k → Finset ι) : tupleUnion t = univ.biUnion t := rfl

example {C : Finset ι} (hC : C.card ≤ H.edgeFinset.card) :
    (capWitnesses T H).filter (fun U => (U ∩ C).Nonempty) ⊆
      (crossCopies T H C).biUnion fun S' => S'.biUnion fun a =>
        (Fintype.piFinset fun _ : Fin (Lstar H) => critCopiesAt T H a).image
          fun t => S' ∪ tupleUnion t :=
  capWitnesses_meet_subset hC

example (A : Finset (Finset ι)) (a : ι) {p : ℝ} (hp : 0 ≤ p) {K : ℕ → ℝ}
    (hK0 : ∀ s, 0 ≤ K s) (hKm : Monotone K) {m : ℕ} (hAm : ∀ S ∈ A, S.card ≤ m)
    (hA : ∀ X : Finset ι, a ∈ X → ∑ S ∈ A, p ^ (S \ X).card ≤ K X.card) (k : ℕ)
    (X : Finset ι) (ha : a ∈ X) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), p ^ (tupleUnion t \ X).card
      ≤ K (X.card + k * m) ^ k :=
  sum_tupleUnion_le A a hp hK0 hKm hAm hA k X ha

example (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {a : ι} {X : Finset ι} (ha : a ∈ X) :
    ∑ S ∈ critCopiesAt T H a, p ^ (S \ X).card ≤ capK H X.card :=
  sum_critCopiesAt_le T H hn hc0 hc1 hp0 hp ha

example (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    Extra.famErr (capFamily T H) C p
      ≤ H.edgeFinset.card * capK H ((Lstar H + 2) * H.edgeFinset.card) ^ Lstar H
        * crossErr T H C p :=
  famErr_capFamily_le T H hn hc0 hc1 hp0 hp hC

example (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    Extra.famErr (capFamily T H) C p
      ≤ H.edgeFinset.card * capK H ((Lstar H + 2) * H.edgeFinset.card) ^ Lstar H
        * (2 ^ (2 * H.edgeFinset.card) * (Fintype.card V : ℝ) ^ Fintype.card V
          * 2 ^ Fintype.card V * c) :=
  famErr_capFamily_le_of T H hn hc0 hc1 hp0 hp hC

example (h : ∀ u, ∃ w, H.Adj u w) {N : ℕ} (hN : N ≤ 2 * n) (hn : 1 ≤ n) {c p : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) :
    plantErr H N p
      ≤ 2 ^ H.edgeFinset.card * (Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c :=
  plantErr_le_thetaP hE h hN hn hc0 hc1 hp0 hp

example (h : ∀ u, ∃ w, H.Adj u w) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (C : T.Copy H) :
    1 - 2 ^ H.edgeFinset.card * (Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c
      - H.edgeFinset.card * capK H ((Lstar H + 2) * H.edgeFinset.card) ^ Lstar H
        * (2 ^ (2 * H.edgeFinset.card) * (Fintype.card V : ℝ) ^ Fintype.card V
          * 2 ^ Fintype.card V * c)
      ≤ (Extra.negDist T H hE (capFamily T H) q).probOf
          (Extra.PlantOK T H (capFamily T H) C.1) :=
  one_sub_le_probOf_plantOK_capFamily T H hE h q hn hc0 hc1 hp C

end General

/-! ## Two squares sharing an edge -/

namespace EndpointPlantTest

/-- **The planting constant** `2^{2m+v+1} v^v = 2^{21} · 6^6` of two squares sharing an edge. -/
theorem plantConst_squaresSharingEdge :
    (2 : ℝ) ^ (2 * squaresSharingEdge.edgeFinset.card + Fintype.card (Fin 6) + 1)
      * (Fintype.card (Fin 6) : ℝ) ^ Fintype.card (Fin 6) = 97844723712 := by
  rw [card_edgeFinset_squaresSharingEdge, Fintype.card_fin]
  norm_num

/-- S1's planting theorem does not reach the critical density of the pattern: `OverlapHyp` fails
at `θ_P` (E0). -/
example : ¬ OverlapHyp squaresSharingEdge (thetaP squaresSharingEdge) :=
  not_overlapHyp_thetaP_squaresSharingEdge

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  (T : Host ι W n) (hE : squaresSharingEdge.edgeFinset.Nonempty) (q : Density)

/-- **Planting at `θ_P = 2/3`** for two squares sharing an edge, in every host: for `n ≥ 1` and
`p ≤ n^{−2/3}/97844723712`, `μ(G'_C) ≥ 1/2` for every copy `C`. -/
theorem half_le_probOf_plantOK_squaresSharingEdge (hn : 1 ≤ n)
    (hp : q.p ≤ 1 / 97844723712 * (n : ℝ) ^ (-(2 / 3 : ℝ))) (C : T.Copy squaresSharingEdge) :
    1 / 2 ≤ (Extra.negDist T squaresSharingEdge hE (capFamily T squaresSharingEdge) q).probOf
      (Extra.PlantOK T squaresSharingEdge (capFamily T squaresSharingEdge) C.1) := by
  refine half_le_probOf_plantOK_capFamily T squaresSharingEdge hE
    endpointHyp_squaresSharingEdge.noIsolated q hn (c := 1 / 97844723712) (by norm_num) ?_ ?_ C
  · rw [plantConst_squaresSharingEdge]
    norm_num
  · rwa [thetaP_squaresSharingEdge]

/-- **`r_C ≤ 4` at `θ_P = 2/3`**, when also `7p ≤ 1/2`. -/
example (hn : 1 ≤ n) (hp : q.p ≤ 1 / 97844723712 * (n : ℝ) ^ (-(2 / 3 : ℝ)))
    (hmp : 7 * q.p ≤ 1 / 2) (C : T.Copy squaresSharingEdge) :
    Extra.rC T squaresSharingEdge hE (capFamily T squaresSharingEdge) q C ≤ 4 :=
  Extra.rC_le_four T squaresSharingEdge hE _ q C
    (half_le_probOf_plantOK_squaresSharingEdge T hE q hn hp C)
    (by rw [card_edgeFinset_squaresSharingEdge]; exact_mod_cast hmp)

/-! ### A crossing critical copy in `K_{n,n}` -/

/-- **The parity labelling** of the pattern in `K_{n,n}`, `n ≥ 3` (as in `Test/EndpointLegal.lean`):
the vertex `v` to row `v / 2` when `v` is even and to column `v / 2` when `v` is odd. -/
def parityEmb {n : ℕ} (hn : 3 ≤ n) : Fin 6 ↪ Fin n ⊕ Fin n where
  toFun v := if v.val % 2 = 0 then .inl ⟨v.val / 2, by omega⟩ else .inr ⟨v.val / 2, by omega⟩
  inj' a b h := by
    simp only at h
    split_ifs at h with ha hb hb <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at h
      <;> exact Fin.ext (by omega)

theorem parityEmb_apply {n : ℕ} (hn : 3 ≤ n) (v : Fin 6) :
    parityEmb hn v =
      if v.val % 2 = 0 then .inl ⟨v.val / 2, by omega⟩ else .inr ⟨v.val / 2, by omega⟩ :=
  rfl

theorem parity_ne_of_adj : ∀ u w : Fin 6, squaresSharingEdge.Adj u w → u.val % 2 ≠ w.val % 2 := by
  decide

/-- **The copy of the parity labelling**, with rows `0, 1, 2` and columns `0, 1, 2`. -/
noncomputable def parityCopy {n : ℕ} (hn : 3 ≤ n) : Finset (Fin n × Fin n) :=
  (Host.square n).pull (copyOf squaresSharingEdge (parityEmb hn))

theorem parityCopy_mem {n : ℕ} (hn : 3 ≤ n) :
    parityCopy hn ∈ (Host.square n).slotCopies squaresSharingEdge := by
  refine Host.mem_slotCopies.2 ⟨parityEmb hn, mem_labelings.2 fun u w huw => ?_, rfl⟩
  rw [Host.square_top, completeBipartite_adj_iff]
  have := parity_ne_of_adj u w huw
  rw [parityEmb_apply, parityEmb_apply]
  split_ifs <;> simp_all

theorem zero_mem_parityCopy {n : ℕ} (hn : 3 ≤ n) :
    ((⟨0, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n)) ∈ parityCopy hn := by
  rw [parityCopy, Host.mem_pull, Host.square_ends]
  have h01 := copyOf_mem_edge (f := parityEmb hn) (by decide : squaresSharingEdge.Adj 0 1)
  convert h01 using 1
  rw [parityEmb_apply, parityEmb_apply]
  rfl

/-- The slots of the parity copy lie in rows `0, 1, 2`. -/
theorem row_lt_three_of_mem_parityCopy {n : ℕ} (hn : 3 ≤ n) {i : Fin n × Fin n}
    (hi : i ∈ parityCopy hn) : i.1.val < 3 := by
  rw [parityCopy, Host.mem_pull, Host.square_ends] at hi
  obtain ⟨e, -, he⟩ := mem_copyOf.1 hi
  have hmem : (Sum.inl i.1 : Fin n ⊕ Fin n) ∈ Sym2.map (parityEmb hn) e := by
    rw [he]
    exact Sym2.mem_mk_left _ _
  obtain ⟨u, -, hu⟩ := Sym2.mem_map.1 hmem
  rw [parityEmb_apply] at hu
  split_ifs at hu with h
  · simp only [Sum.inl.injEq] at hu
    rw [← hu]
    change u.val / 2 < 3
    omega

/-- The numbering of the square `0, 1, 2, 3` as the four-cycle. -/
def squareAEmb : Fin 4 ↪ Fin 6 := ⟨![0, 1, 2, 3], by decide⟩

/-- **The graph of the square `0, 1, 2, 3` is the four-cycle.** -/
noncomputable def squareAIso : SimpleGraph.cycleGraph 4 ≃g edgeGraph squareA :=
  edgeGraphIso squareAEmb (by decide) (by decide)

/-- **The rectangles of `K_{n,n}` are critical copies** of the pattern: copies of the critical
square `0, 1, 2, 3`. -/
theorem rect_mem_critCopies {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : S ∈ rectSets n) :
    S ∈ critCopies (Host.square n) squaresSharingEdge := by
  have hcrit : squareA.card = 4 := by decide
  have hA : (Host.square n).slotCopies (edgeGraph squareA)
      = (Host.square n).slotCopies (SimpleGraph.cycleGraph 4) :=
    ((Host.square n).slotCopies_eq_of_iso squareAIso).symm
  simp only [mem_critCopies]
  refine ⟨squareA, (critical_squaresSharingEdge_iff (by omega)).2 (Or.inl rfl), ?_⟩
  rw [hA, slotCopies_square_C4]
  exact hS

/-- The rectangle on rows `0, 3` and columns `0, 1`. -/
def crossRect {n : ℕ} (hn : 4 ≤ n) : Finset (Fin n × Fin n) :=
  ({⟨0, by omega⟩, ⟨3, hn⟩} : Finset (Fin n)) ×ˢ {⟨0, by omega⟩, ⟨1, by omega⟩}

/-- **A critical copy crossing the parity copy**: the rectangle on rows `0, 3` and columns
`0, 1` shares the slot `(0, 0)` with the parity copy and has the slot `(3, 0)` outside it. -/
theorem crossRect_mem_crossCopies {n : ℕ} (hn : 4 ≤ n) :
    crossRect hn ∈ crossCopies (Host.square n) squaresSharingEdge (parityCopy (by omega)) := by
  have hrect : crossRect hn ∈ rectSets n :=
    (mem_rectSets n).2 ⟨(⟨_, card_pair (by simp [Fin.ext_iff])⟩,
      ⟨_, card_pair (by simp [Fin.ext_iff])⟩), rfl⟩
  rw [mem_crossCopies]
  refine ⟨rect_mem_critCopies hrect,
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), mem_inter.2 ⟨by simp [crossRect],
      zero_mem_parityCopy (by omega)⟩⟩, fun hsub => ?_⟩
  have h30 : ((⟨3, hn⟩ : Fin n), (⟨0, by omega⟩ : Fin n)) ∈ crossRect hn := by
    simp [crossRect]
  have := row_lt_three_of_mem_parityCopy (by omega) (hsub h30)
  simp at this

/-- **The crossing error is not zero**: in `K_{n,n}`, `n ≥ 4`, the crossing error of the parity copy
is positive for every `p > 0`. -/
theorem crossErr_parityCopy_pos {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) :
    0 < crossErr (Host.square n) squaresSharingEdge (parityCopy (by omega)) p :=
  lt_of_lt_of_le (pow_pos hp _)
    (single_le_sum (fun _ _ => pow_nonneg hp.le _) (crossRect_mem_crossCopies hn))

end EndpointPlantTest
