import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone E1a of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointLaws.lean

Milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` states the laws of
`Subgraph.Laws`, and the pipeline built on them, for an extra forbidden family
`Fc : ExtraFamily T H` (namespace `Subgraph.Extra`), and keeps the names of S1–S8 as the case
`Fc = ∅`. This file checks, with every statement written out in full:

* **the empty family**: each of the 28 definitions made by `empty_family` (the laws and the
  threaded definitions of the pipeline, with the instance deciding `PlantOK`) is its general form
  at `Fc = ∅`, by `rfl`, and the content of the laws at `Fc = ∅` is that of S1 (the forbidden
  sets are the slot copies, `G_C` is "`C` is the only copy after filling in `C`", and `ν_C` is
  the prior conditioned on "`C` is the only copy");
* **the interface before E1a**: `PlantOK` and its instance without a decision procedure for
  `H.Adj`, and `ForestHyp` through its constructor (as a term and as a pattern), its projections
  and its eliminators `rec`, `recOn` and `casesOn`;
* **the general laws**: the allowed inputs and the support of `μ` (no copy and no set of `Fc`),
  the support and the masses of `ν_C` (only `C` and no set of `Fc`), the masses of the inputs
  `(z, U)`, `U ⊊ C`, the mass identity `ν_C(z, C) = r_C μ(z, ∅)`, the formula for `μ(G_C)`, and
  planting `1 − plantErr − famErr ≤ μ(G_C)`;
* **a nonempty family**: on the square host `Host.square 3` with `H = C₄`, the diagonal
  `{(0,0), (1,1), (2,2)}` (three slots in three rows, so inside no rectangle) is an extra family,
  and its indicator, which has no four-cycle, has positive mass under the law of S1 and mass `0`
  under the law with the diagonal forbidden.
-/

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density Rect rectSets mem_rectSets)

/-! ## The empty family -/

section Empty

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
  (hE : H.edgeFinset.Nonempty) (q : Density)

example : subCB T H hE q = Extra.subCB T H hE ∅ q := rfl

example : negDist T H hE q = Extra.negDist T H hE ∅ q := rfl

example (C : T.Copy H) : posDist T H hE q C = Extra.posDist T H hE ∅ q C := rfl

example (C : Finset ι) : PlantOK T H C = Extra.PlantOK T H ∅ C := rfl

example [Nonempty (T.Copy H)] : posMix T H hE q = Extra.posMix T H hE ∅ q := rfl

example (C : T.Copy H) : rC T H hE q C = Extra.rC T H hE ∅ q C := rfl

example : (subCB T H hE q).forbidden = T.slotCopies H := subCB_forbidden T H hE q

example (C : Finset ι) (x : ι → Bool) :
    PlantOK T H C x ↔ UniqueCopy T H C (setC C C x) :=
  plantOK_iff_uniqueCopy T H C x

example (C : T.Copy H) :
    posDist T H hE q C
      = (prior T H hE q).condOn (UniqueCopy T H C.1) (probOf_uniqueCopy_pos T H hE q C) :=
  posDist_eq_condOn T H hE q C

example (C : T.Copy H) (d : ℕ) : localMap T H hE q C d = Extra.localMap T H hE ∅ q C d := rfl

example (L : List ι) : condDiffs T H hE q L = Extra.condDiffs T H hE ∅ q L := rfl

example (R : ℝ) (C : T.Copy H) : copyAvg T hE q R C = Extra.copyAvg T hE ∅ q R C := rfl

example (wmax : ℝ) (G : (ι → Bool) → Prop) [DecidablePred G] (b d : ℝ) :
    StarHyp T hE q wmax G b d = Extra.StarHyp T hE ∅ q wmax G b d := rfl

example (wmax : ℝ) (G G' : (ι → Bool) → Prop) [DecidablePred G] [DecidablePred G']
    (b b' d Λ : ℝ) :
    ForestHyp T hE q wmax G G' b b' d Λ = Extra.ForestHyp T hE ∅ q wmax G G' b b' d Λ := rfl

example {A : Type} [Fintype A] [DecidableEq A] (R : ℝ) (e : ι) (l : ℕ)
    (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    queryErrPow T hE q R e l f C = Extra.queryErrPow T hE ∅ q R e l f C := rfl

example [Nonempty (T.Copy H)] (R : ℝ) (d b : ℕ) :
    upsilonD T hE q R d b = Extra.upsilonD T hE ∅ q R d b := rfl

example : Z T H hE q = Extra.Z T H hE ∅ q := rfl

example (C : T.Copy H) : ZC T H hE q C = Extra.ZC T H hE ∅ q C := rfl

example (C : Finset ι) :
    instDecidablePredForallBoolPlantOK T H C = Extra.instDecidablePredForallBoolPlantOK T H ∅ C :=
  rfl

example {A : Type} (C : T.Copy H) (S : Finset ι) (f : JVec (negDist T H hE q).Supp A) :
    fSet T H hE q C S f = Extra.fSet T H hE ∅ q C S f := rfl

example {A : Type} (C : T.Copy H) (S : Finset ι) (f : JVec (negDist T H hE q).Supp A) :
    mixDiff T H hE q C S f = Extra.mixDiff T H hE ∅ q C S f := rfl

example (R : ℝ) (U : Finset W) : vertAvg T hE q R U = Extra.vertAvg T hE ∅ q R U := rfl

example {A : Type} [Fintype A] (F : AdmFamily T H)
    (h : T.Copy H → JVec (negDist T H hE q).Supp A) :
    famNormSq hE q F h = Extra.famNormSq hE ∅ q F h
      ∧ famDiffSq hE q F h = Extra.famDiffSq hE ∅ q F h
      ∧ famMixSq hE q F h = Extra.famMixSq hE ∅ q F h
      ∧ famEnergy hE q F h = Extra.famEnergy hE ∅ q F h
      ∧ famDiffEnergy hE q F h = Extra.famDiffEnergy hE ∅ q F h :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example {A : Type} [Fintype A] {r : ℕ} (F : ForestFamily T H r)
    (h : T.Copy H → JVec (negDist T H hE q).Supp A) (t : ℕ) :
    famLev hE q F h t = Extra.famLev hE ∅ q F h t := rfl

example {A : Type} (R : ℝ) (e : ι) (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    queryErr T hE q R e f C = Extra.queryErr T hE ∅ q R e f C := rfl

example {A : Type} (R : ℝ) (d b : ℕ) (e : ι) (f : JVec (negDist T H hE q).Supp A)
    (C : T.Copy H) :
    copyErrD T hE q R d b e f C = Extra.copyErrD T hE ∅ q R d b e f C := rfl

example [Nonempty (T.Copy H)]
    (Φ : (C : T.Copy H) → Matrix (posDist T H hE q C).Supp (negDist T H hE q).Supp ℂ) :
    stackMap T H hE q Φ = Extra.stackMap T H hE ∅ q Φ := rfl

end Empty

/-! ## The interface before E1a

`PlantOK` and its decision procedure need no decision procedure for the adjacency of `H` (nor
`DecidableEq V`), as before E1a. `ForestHyp` keeps its projections, its constructor (also as a
pattern) and its eliminators. -/

section Interface

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] (T : Host ι W n) (H : SimpleGraph V)

example (C : Finset ι) (x : ι → Bool) : Prop := PlantOK T H C x

noncomputable example (C : Finset ι) : DecidablePred (PlantOK T H C) := inferInstance

variable [DecidableEq V] [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty} {q : Density}
  {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G'] {b b' d Λ : ℝ}

example (hS : StarHyp T hE q wmax G b d)
    (hD : ∀ U : Finset W, U.card ≤ Fintype.card V →
      DegreeBound (subCB T H hE q) (T.vertWeight U) wmax G' b' Λ) :
    ForestHyp T hE q wmax G G' b b' d Λ :=
  ForestHyp.mk hS hD

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) : StarHyp T hE q wmax G b d :=
  match hF with
  | ForestHyp.mk hS _ => hS

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) : StarHyp T hE q wmax G b d :=
  ForestHyp.casesOn hF fun hS _ => hS

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) : StarHyp T hE q wmax G b d :=
  ForestHyp.recOn hF fun hS _ => hS

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) : StarHyp T hE q wmax G b d :=
  ForestHyp.rec (fun hS _ => hS) hF

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) :
    hF.star = ForestHyp.star hF ∧ ForestHyp.mk hF.star hF.degree = hF :=
  ⟨rfl, rfl⟩

example (hF : ForestHyp T hE q wmax G G' b b' d Λ) : StarHyp T hE q wmax G b d := by
  obtain ⟨hS, _⟩ := hF
  exact hS

end Interface

/-! ## The general laws -/

section General

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
  (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H) (q : Density)

example : (Extra.subCB T H hE Fc q).forbidden = T.slotCopies H ∪ Fc.sets := rfl

example (x : ι → Bool) :
    Avoids (Extra.subCB T H hE Fc q).forbidden x
      ↔ (∀ C ∈ T.slotCopies H, ¬ Present C x) ∧ Avoids Fc.sets x :=
  Extra.avoids_subCB_iff T H hE Fc q x

example (x : ι → Bool) :
    0 < (Extra.negDist T H hE Fc q).mass x ↔ copies H (T.graph x) = ∅ ∧ Avoids Fc.sets x :=
  Extra.mass_pos_negDist_iff T H hE Fc q x

example (C : T.Copy H) (y : ι → Bool) :
    0 < (Extra.posDist T H hE Fc q C).mass y ↔ UniqueCopy T H C.1 y ∧ Avoids Fc.sets y :=
  Extra.mass_pos_posDist_iff T H hE Fc q C y

example (C : Finset ι) (x : ι → Bool) :
    Extra.PlantOK T H Fc C x ↔ UniqueCopy T H C (setC C C x) ∧ Avoids Fc.sets (setC C C x) :=
  Iff.rfl

example (C : T.Copy H) (y : ι → Bool) :
    (Extra.posDist T H hE Fc q C).mass y
      = if UniqueCopy T H C.1 y ∧ Avoids Fc.sets y then
          (∏ i ∈ C.1ᶜ, if y i then q.p else 1 - q.p) / Extra.ZC T H hE Fc q C
        else 0 :=
  Extra.posDist_mass T H hE Fc q C y

example {C : T.Copy H} {y : ι → Bool} (hy : UniqueCopy T H C.1 y ∧ Avoids Fc.sets y)
    {U : Finset ι} (hU : U ⊂ C.1) :
    0 < (Extra.negDist T H hE Fc q).mass (setC C.1 U y) :=
  Extra.mass_pos_negDist_setC T H hE Fc q hy hU

example {C : T.Copy H} {y : ι → Bool} (hy : UniqueCopy T H C.1 y ∧ Avoids Fc.sets y)
    {U : Finset ι} (hU : U ⊂ C.1) :
    (Extra.negDist T H hE Fc q).mass (setC C.1 U y)
      = (∏ i ∈ C.1, if i ∈ U then q.p else 1 - q.p)
        * (∏ i ∈ C.1ᶜ, if y i then q.p else 1 - q.p) / Extra.Z T H hE Fc q :=
  Extra.negDist_mass_setC T H hE Fc q hy hU

example {C : T.Copy H} {y : ι → Bool} (hy : UniqueCopy T H C.1 y ∧ Avoids Fc.sets y) :
    (Extra.posDist T H hE Fc q C).mass y
      = Extra.rC T H hE Fc q C * (Extra.negDist T H hE Fc q).mass (setC C.1 ∅ y) :=
  Extra.posDist_mass_eq T H hE Fc q hy

example (C : T.Copy H) :
    (Extra.negDist T H hE Fc q).probOf (Extra.PlantOK T H Fc C.1)
      = (1 - q.p ^ H.edgeFinset.card) * Extra.ZC T H hE Fc q C / Extra.Z T H hE Fc q :=
  Extra.probOf_plantOK_eq T H hE Fc q C

example (C : T.Copy H) :
    1 - plantErr H (Fintype.card W) q.p - Extra.famErr Fc C.1 q.p
      ≤ (Extra.negDist T H hE Fc q).probOf (Extra.PlantOK T H Fc C.1) :=
  Extra.one_sub_plantErr_le T H hE Fc q C

example (C : Finset ι) (p : ℝ) :
    Extra.famErr Fc C p = ∑ S ∈ Fc.sets.filter (fun S => (S ∩ C).Nonempty), p ^ (S \ C).card :=
  rfl

end General

/-! ## A nonempty family: the diagonal of `Host.square 3` -/

section Diagonal

/-- The diagonal slots of `Host.square 3`. -/
private def diagSlots : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}

/-- The diagonal meets three rows, so it lies inside no rectangle. -/
private theorem diagSlots_not_subset (C : Rect (Fin 3) (Fin 3)) : ¬ diagSlots ⊆ C.edges := by
  intro h
  have hrows : diagSlots.image Prod.fst ⊆ C.rows := fun a ha => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 ha
    exact (Rect.mem_edges.1 (h he)).1
  have h3 : (diagSlots.image Prod.fst).card = 3 := by decide
  have := card_le_card hrows
  rw [h3, C.1.2] at this
  omega

/-- **The diagonal as an extra family** for the copies of `C₄` in `Host.square 3`. -/
private def diagFamily : ExtraFamily (Host.square 3) (SimpleGraph.cycleGraph 4) where
  sets := {diagSlots}
  nonempty S hS := by
    rw [mem_singleton.1 hS]
    exact ⟨(0, 0), by decide⟩
  not_subset S hS C hC := by
    rw [mem_singleton.1 hS]
    rw [slotCopies_square_C4, mem_rectSets] at hC
    obtain ⟨R, rfl⟩ := hC
    exact diagSlots_not_subset R

/-- The indicator of the diagonal has no four-cycle: a rectangle has four slots. -/
private theorem copies_diagSlots :
    copies (SimpleGraph.cycleGraph 4) ((Host.square 3).graph fun i => decide (i ∈ diagSlots))
      = ∅ := by
  rw [← card_eq_zero, Host.card_copies_graph, card_eq_zero, filter_eq_empty_iff]
  intro S hS hP
  rw [slotCopies_square_C4, mem_rectSets] at hS
  obtain ⟨R, rfl⟩ := hS
  have hsub : R.edges ⊆ diagSlots := fun i hi => by simpa using hP i hi
  have h4 : R.edges.card = 4 := by rw [Rect.edges, card_product, R.1.2, R.2.2]
  have := card_le_card hsub
  rw [h4] at this
  exact absurd this (by decide)

variable (hE : (SimpleGraph.cycleGraph 4).edgeFinset.Nonempty) (q : Density)

/-- Under the law of S1 the indicator of the diagonal is a negative input. -/
example : 0 < (negDist (Host.square 3) (SimpleGraph.cycleGraph 4) hE q).mass
    (fun i => decide (i ∈ diagSlots)) :=
  (mass_pos_negDist_iff _ _ hE q _).2 copies_diagSlots

/-- With the diagonal forbidden it has mass `0`. -/
example : (Extra.negDist (Host.square 3) (SimpleGraph.cycleGraph 4) hE diagFamily q).mass
    (fun i => decide (i ∈ diagSlots)) = 0 := by
  refine le_antisymm (not_lt.1 fun h => ?_) (FinDist.mass_nonneg _ _)
  obtain ⟨k, hk, hx⟩ :=
    ((Extra.mass_pos_negDist_iff _ _ hE _ q _).1 h).2 diagSlots (mem_singleton_self _)
  simp [hk] at hx

/-- The planted laws of the diagonal family are defined: the indicator of a copy avoids it. -/
example (C : (Host.square 3).Copy (SimpleGraph.cycleGraph 4)) :
    0 < (Extra.posDist (Host.square 3) (SimpleGraph.cycleGraph 4) hE diagFamily q C).mass
      (fun i => decide (i ∈ C.1)) :=
  (Extra.mass_pos_posDist_iff _ _ hE _ q C _).2
    ⟨uniqueCopy_indicator C.2, diagFamily.avoids_indicator C.2⟩

end Diagonal
