import QuantumQueryProblems.FourCycle.Subgraph.ExtraFamily

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the input laws and planting

Milestone S1 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`: the generalization of
`Lower.Distributions` from rectangles to the copies of a pattern `H` (on `v` vertices, with
`m ≥ 1` edges) in a host `T : Host ι W n`. Notation of the notes (`subgraph-interpolation.tex`,
pp. 2–3): `π` the product law, `μ` its conditioning on no copy, `ν_C` the planted law of a copy
`C`, `(z, U)` the input with exterior `z` and exactly the slots of `U ⊆ C` set inside `C`.

**An extra forbidden family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`,
decision E-D2). The laws are stated once, in the namespace `Subgraph.Extra`, for an extra
forbidden family `Fc : ExtraFamily T H` (`Subgraph.ExtraFamily`: nonempty slot sets, none inside
a copy): the negative law forbids the copies and the sets of `Fc`, and the planted law of `C`
conditions the prior on "`C` is the only copy and no set of `Fc` is present". The names of S1
(`subCB`, `negDist`, `posDist`, `PlantOK`, `Z`, `ZC`, `rC`, …) are the case `Fc = ∅`: they are
declared by `empty_family` as the general declarations at the empty family, with the statements
they had before, and the lemmas whose statement gains a conjunct with `Fc` (the supports and the
masses below) are derived by hand from their general forms. `subCB_forbidden`,
`plantOK_iff_uniqueCopy` and `posDist_eq_condOn` record that at `Fc = ∅` the definitions are
those of S1.

* `subCB T H hE q` is the library's conditioned Bernoulli law (`CondBern`) whose forbidden sets
  are the copies of `H` in the host (`slotCopies`), at the density `q.p` (`0 < p ≤ 1/2`). Its
  prior is `π = prior T H hE q` and its law `μ = negDist T H hE q`, so the library's resampling
  results (domination, the two-point formulas, the interaction operators) apply. The support of
  `μ` is the set of inputs whose graph has no copy of `H` (`mass_pos_negDist_iff`), on which the
  frozen `answer` is `false` (`answer_negDist`). With the family, `Extra.subCB T H hE Fc q`
  forbids `slotCopies ∪ Fc`, and the support of `Extra.negDist` is "no copy, and no set of `Fc`
  present" (`Extra.mass_pos_negDist_iff`).
* `posDist T H hE q C` is the planted law `ν_C`: `π` conditioned on "`C` is the only copy present"
  (`UniqueCopy`). Its support is exactly that event (`mass_pos_posDist_iff`); there the graph has
  exactly one copy of `H` (`card_copies_posDist`) and `answer` is `true` (`answer_posDist`).
  `posMix` draws `C` uniformly among the copies and keeps it as a hidden label. With the family,
  `Extra.posDist` conditions on `UniqueCopy ∧ Avoids Fc`, which has positive prior probability
  because the indicator of `C` avoids `Fc` (`ExtraFamily.avoids_indicator`).
* `G_C` (`PlantOK T H C`) says that filling in `C` gives an input whose only copy is `C` (and, with
  the family, in which no set of `Fc` is present); it depends on the slots outside `C` only.
  `Z = π(no copy)`, `Z_C = π(G_C)`, `r_C = Z / ((1 − p)^m Z_C)`. Then `μ(G_C) = (1 − p^m) Z_C / Z`
  (`probOf_plantOK_eq`) and `r_C = (1 − p^m)/((1 − p)^m μ(G_C))` (`rC_eq`). The point masses
  below are those of an input `(z, C)` in which `C` is the only copy (`UniqueCopy`; equivalently,
  the exterior `z` satisfies `G_C`), and only those: `ν_C(z, C) = (∏_{i ∉ C} π_i(z_i)) / Z_C`
  (`posDist_mass`, which gives `0` off that event); every proper `U ⊊ C` gives a negative input
  `(z, U)` (`mass_pos_negDist_setC`) with mass `μ(z, U) = (∏_{i∈C} p^{[i∈U]}(1 − p)^{[i∉U]})
  (∏_{i∉C} π_i(z_i)) / Z` (`negDist_mass_setC`); and the **mass identity**
  `ν_C(z, C) = r_C μ(z, ∅)` holds (`posDist_mass_eq`). With the family the same holds on the
  planted event `UniqueCopy ∧ Avoids Fc`: the event "no set of `Fc` is present" is decreasing,
  so it passes from `(z, C)` to every `(z, U)`, `U ⊆ C`. For an exterior that fails `G_C` the
  identity can fail: filling `C` then creates a further copy or, with the family, completes a set
  of `Fc` (while `C` may stay the only copy), so `ν_C(z, C) = 0`, while emptying `C` may still give
  a negative input of positive mass. It need not fail: on `square 4`, take two
  disjoint rectangles and the all-ones exterior of the first; emptying the first keeps the second,
  so both masses are `0` and the identity holds although `G_C` fails.

**Planting.** `one_sub_plantErr_le`: for every copy `C`,
`μ(G_C) ≥ 1 − ∑_J v^{a_J} |W|^{v − a_J} p^{m − ℓ_J}` (`plantErr`), the sum over the nonempty
proper edge sets `J` of `H` (the overlap types), with `ℓ_J = |J|` and `a_J` the number of
endpoints of `J`. Under `μ` no copy is present, so if filling `C` creates a copy `C' ≠ C` then
`C'` meets `C` and all of its slots outside `C` are set; domination bounds the `μ`-probability of
this increasing event by its `π`-probability, and a union bound gives
`∑_{C'} p^{|C' ∖ C|}`. Each `C'` has a labelling `λ'`; the pattern edges that `λ'` sends into `C`
form an overlap type `J` (nonempty since `C'` meets `C`, proper since `C' ≠ C`), the endpoints
of `J` go to the at most `v` vertices of `C`, and `|C' ∖ C| = m − |J|`, so the labellings of type
`J` number at most `v^{a_J} |W|^{v − a_J}`. With the family (`Extra.one_sub_plantErr_le`),
filling `C` may also complete a set `S` of `Fc`; then `S` meets `C` and its slots outside `C` are
set, which costs the further `∑_{S ∈ Fc, S ∩ C ≠ ∅} p^{|S ∖ C|}` (`Extra.famErr`).

**The planting exponent as a parameter** (the coordination point of
`four-cycle/BLOCK_TRANSFER_PLAN.md`, A1). `OverlapHyp H θ`: for every nonempty proper edge set
`J` with `ℓ` edges and `a` endpoints, `v − a ≤ θ(m − ℓ)`, strictly when `ℓ ≥ 2`. If it holds,
`|W| ≤ 2n`, `n ≥ 1` and `p ≤ c n^{−θ}` with `0 ≤ c ≤ 1`, then each overlap type costs at most
`v^v 2^v c^{m−ℓ} n^{(v − a) − θ(m − ℓ)} ≤ v^v 2^v c` and `plantErr ≤ 2^m v^v 2^v c`
(`plantErr_le`); for `2^{m+v+1} v^v c ≤ 1`, `μ(G_C) ≥ 1/2` (`half_le_probOf_plantOK`), and if
also `mp ≤ 1/2`, `r_C ≤ 4` (`rC_le_four`, `rC_le_four_of`). Strict 2-balance is the case
`θ = (v − 2)/(m − 1)` (`overlapHyp_of_strict2bal`, `InterpHyp.overlapHyp`): for `ℓ = 1` both sides
are `v − 2`, and for `ℓ ≥ 2` the strict inequality is (1) of the notes. Only the weak inequality
is used here; the strict one is for the moments of S2.

**Regression** (`subCB_square_C4`): for `C₄ = cycleGraph 4` on the square host the law of
copies is the rectangle law `negCB n q` of the four-cycle library, since the slot copies of
`C₄` in `K_{n,n}` are the rectangles' edge sets.
-/

open QuantumQueryComplexity
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph

open Finset Host

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-! ## The inputs `(z, U)` -/

/-- `x` with the slots of `C` replaced by the indicator of `U`: the input `(z, U)` of the notes,
where `z` is the restriction of `x` to the slots outside `C`. -/
def setC (C U : Finset ι) (x : ι → Bool) : ι → Bool :=
  fun i => if i ∈ C then decide (i ∈ U) else x i

/-- All slots of `S` are set to one in `x`. -/
def Present (S : Finset ι) (x : ι → Bool) : Prop := ∀ i ∈ S, x i = true

instance (S : Finset ι) : DecidablePred (Present S) := fun _ => by
  unfold Present; infer_instance

section SetC

variable {C U : Finset ι} {x y : ι → Bool} {i : ι}

theorem setC_of_mem (hi : i ∈ C) (U : Finset ι) (x : ι → Bool) :
    setC C U x i = decide (i ∈ U) := by
  simp [setC, hi]

theorem setC_of_not_mem (hi : i ∉ C) (U : Finset ι) (x : ι → Bool) : setC C U x i = x i := by
  simp [setC, hi]

theorem setC_self_of_present (h : Present C y) : setC C C y = y := by
  funext i
  by_cases hi : i ∈ C
  · simp [setC, hi, h i hi]
  · simp [setC, hi]

theorem present_setC_self (C : Finset ι) (x : ι → Bool) : Present C (setC C C x) :=
  fun i hi => by simp [setC, hi]

theorem setC_setC (C U U' : Finset ι) (x : ι → Bool) : setC C U (setC C U' x) = setC C U x := by
  funext i
  by_cases hi : i ∈ C <;> simp [setC, hi]

theorem setC_self_of_true (C : Finset ι) (hx : x i = true) : setC C C x i = true := by
  by_cases hi : i ∈ C <;> simp [setC, hi, hx]

/-- Inside a present `C`, removing slots only removes ones. -/
theorem of_setC_of_present (h : Present C y) (U : Finset ι) (hi : setC C U y i = true) :
    y i = true := by
  by_cases hi' : i ∈ C
  · exact h i hi'
  · simpa [setC, hi'] using hi


/-- Avoiding a union of families is avoiding each. -/
theorem avoids_union_iff {F G : Finset (Finset ι)} {x : ι → Bool} :
    Avoids (F ∪ G) x ↔ Avoids F x ∧ Avoids G x := by
  simp only [Avoids, mem_union, or_imp, forall_and]

end SetC

/-! ## The law of copies -/

namespace Extra

section Laws

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The law of copies** ([CGZ, (4.11)] for the copies of `H`), with the extra family `Fc`:
Bernoulli(`p`) slots conditioned to avoid every copy of `H` in the host and every set of `Fc`.
Its forbidden sets are the slot copies, nonempty since `H` has an edge, and the sets of `Fc`,
nonempty by `Fc.nonempty`. At `Fc = ∅` this is the law of copies of S1 (`subCB_forbidden`). -/
noncomputable def subCB : CondBern ι where
  forbidden := T.slotCopies H ∪ Fc.sets
  forbidden_nonempty S hS := (mem_union.1 hS).elim
    (fun hS => card_pos.mp (by rw [card_of_mem_slotCopies hS]; exact hE.card_pos))
    (Fc.nonempty S)
  p := q.p
  p_pos := q.pos
  p_le_half := q.le_half

end Laws

end Extra

empty_family subCB

section Laws

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The product law** `π = Bernoulli(p)^{⊗ι}`. -/
noncomputable def prior : FinDist (ι → Bool) := (subCB T H hE q).prior

/-- **At the empty family the law of copies is that of S1**: its forbidden sets are exactly the
slot copies. -/
theorem subCB_forbidden : (subCB T H hE q).forbidden = T.slotCopies H := union_empty _

/-- `C` is **the only copy present** in `y`: the slot copies present in `y` are exactly `C`. This
reading needs `C` to be a slot copy (`C ∈ T.slotCopies H`, as for the `C : T.Copy H` of the laws
below); for a slot set `C` that is not a copy, `UniqueCopy T H C y` says that no copy is present. -/
def UniqueCopy (C : Finset ι) (y : ι → Bool) : Prop :=
  ∀ C' ∈ T.slotCopies H, Present C' y ↔ C' = C

noncomputable instance (C : Finset ι) : DecidablePred (UniqueCopy T H C) := fun _ => by
  unfold UniqueCopy; infer_instance

variable {T H}

private lemma one_sub_p_pos : 0 < 1 - q.p := by linarith [q.le_half]

private lemma bernMass_pos' (x : ι → Bool) : 0 < bernMass q.p x :=
  Finset.prod_pos fun i _ => by
    split_ifs
    exacts [q.pos, one_sub_p_pos q]

variable (T H)

theorem prior_mass (x : ι → Bool) : (prior T H hE q).mass x = bernMass q.p x := rfl

theorem prior_mass_pos (x : ι → Bool) : 0 < (prior T H hE q).mass x := bernMass_pos' q x

/-- The prior of the law with any extra family is the product law. -/
theorem prior_extra (Fc : ExtraFamily T H) : (Extra.subCB T H hE Fc q).prior = prior T H hE q :=
  rfl

variable {T H}

private lemma present_congr (C : Finset ι) {x y : ι → Bool} (h : ∀ i ∈ C, x i = y i) :
    Present C x ↔ Present C y :=
  forall₂_congr fun i hi => by rw [h i hi]

/-- A copy whose slots lie in another copy is that copy. -/
theorem eq_of_subset_of_mem {C C' : Finset ι} (hC : C ∈ T.slotCopies H)
    (hC' : C' ∈ T.slotCopies H) (h : C' ⊆ C) : C' = C :=
  eq_of_subset_of_card_le h (by rw [card_of_mem_slotCopies hC, card_of_mem_slotCopies hC'])

/-- The indicator of a copy has that copy as its only copy. -/
theorem uniqueCopy_indicator {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    UniqueCopy T H C (fun i => decide (i ∈ C)) := by
  intro C' hC'
  constructor
  · intro h
    exact eq_of_subset_of_mem hC hC' fun i hi => by simpa using h i hi
  · rintro rfl i hi
    simpa using hi

variable (T H)

/-- `C` is the only copy with positive prior probability at the indicator of `C`. -/
theorem probOf_uniqueCopy_pos (C : T.Copy H) :
    0 < (prior T H hE q).probOf (UniqueCopy T H C.1) :=
  FinDist.probOf_pos_of_mem _ (uniqueCopy_indicator C.2) (prior_mass_pos T H hE q _)

private lemma probOf_present (C : T.Copy H) :
    (prior T H hE q).probOf (Present C.1) = q.p ^ H.edgeFinset.card := by
  rw [← card_of_mem_slotCopies C.2]
  exact sum_bernMass_eq_pow_card q.p C.1 (Present C.1) fun _ => Iff.rfl

private lemma probOf_prior_and (C : Finset ι) (a b : (ι → Bool) → Prop)
    [DecidablePred a] [DecidablePred b]
    (ha : ∀ x y, (∀ i ∈ C, x i = y i) → (a x ↔ a y))
    (hb : ∀ x y, (∀ i ∉ C, x i = y i) → (b x ↔ b y)) :
    (prior T H hE q).probOf (fun x => a x ∧ b x)
      = (prior T H hE q).probOf a * (prior T H hE q).probOf b :=
  sum_bernMass_and_eq_mul q.p C a b ha hb

/-- The product weight of `setC C U y` splits into the slots of `C` and the others. -/
theorem bernMass_setC (C U : Finset ι) (y : ι → Bool) :
    bernMass q.p (setC C U y)
      = (∏ i ∈ C, if i ∈ U then q.p else 1 - q.p)
        * ∏ i ∈ Cᶜ, if y i then q.p else 1 - q.p := by
  rw [bernMass, ← Finset.prod_mul_prod_compl C]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    by_cases hU : i ∈ U <;> simp [setC, hi, hU]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_compl] at hi
    simp [setC, hi]

/-! ## Planting -/

/-- **The planting error** `∑_J v^{a_J} N^{v − a_J} p^{m − |J|}` over the overlap types `J` (the
nonempty proper edge sets of `H`, with `a_J` endpoints), for a host with `N` vertices. -/
noncomputable def plantErr (N : ℕ) (p : ℝ) : ℝ :=
  ∑ J ∈ H.edgeFinset.ssubsets.filter Finset.Nonempty,
    (Fintype.card V : ℝ) ^ (support J).card * (N : ℝ) ^ (Fintype.card V - (support J).card)
      * p ^ (H.edgeFinset.card - J.card)

/-- **The overlap type** of a labelling `f` against a set `C` of slots: the pattern edges that
`f` sends to slots of `C`. -/
noncomputable def overlapType (C : Finset ι) (f : V ↪ W) : Finset (Sym2 V) :=
  H.edgeFinset.filter fun e => Sym2.map f e ∈ C.image T.ends

omit [DecidableEq V] in
private lemma mem_copyOf_iff {f : V ↪ W} {s : Sym2 W} :
    s ∈ copyOf H f ↔ ∃ e ∈ H.edgeFinset, Sym2.map f e = s := by
  rw [copyOf_eq, mem_image]

/-- The slots of a copy that lie in `C` correspond to its overlap type. -/
theorem card_pull_inter_eq_card_overlapType (C : Finset ι) (f : V ↪ W) :
    (T.pull (copyOf H f) ∩ C).card = (overlapType T H C f).card := by
  have himg : (T.pull (copyOf H f) ∩ C).image T.ends
      = (overlapType T H C f).image (Sym2.map f) := by
    ext s
    simp only [mem_image, mem_inter, mem_pull, overlapType, mem_filter]
    constructor
    · rintro ⟨i, ⟨hi, hiC⟩, rfl⟩
      obtain ⟨e, he, hes⟩ := (mem_copyOf_iff H).1 hi
      exact ⟨e, ⟨he, i, hiC, hes.symm⟩, hes⟩
    · rintro ⟨e, ⟨he, i, hiC, hie⟩, rfl⟩
      exact ⟨i, ⟨by rw [hie]; exact (mem_copyOf_iff H).2 ⟨e, he, rfl⟩, hiC⟩, hie⟩
  have h1 := card_image_of_injective (T.pull (copyOf H f) ∩ C) T.ends_injective
  have h2 := card_image_of_injective (overlapType T H C f) (Sym2.map.injective f.injective)
  rw [← h1, ← h2, himg]

/-- The endpoints of an overlap type go to vertices of `C`. -/
theorem map_mem_verts_of_mem_support_overlapType {C : Finset ι} {f : V ↪ W} {u : V}
    (hu : u ∈ support (overlapType T H C f)) : f u ∈ T.verts C := by
  simp only [support, mem_filter, mem_univ, true_and] at hu
  obtain ⟨e, he, hue⟩ := hu
  obtain ⟨-, hmap⟩ := mem_filter.1 he
  obtain ⟨i, hiC, hie⟩ := mem_image.1 hmap
  exact T.mem_verts.2 ⟨i, hiC, hie ▸ Sym2.mem_map.2 ⟨u, hue, rfl⟩⟩

/-- **The overlap count.** For a copy `C`, the sum of `p^{|C' ∖ C|}` over the copies `C' ≠ C`
that meet `C` is at most the planting error. -/
private lemma sum_overlap_le {C : Finset ι} (hC : C ∈ T.slotCopies H) {p : ℝ} (hp : 0 ≤ p) :
    ∑ C' ∈ (T.slotCopies H).filter (fun C' => C' ≠ C ∧ (C' ∩ C).Nonempty),
        p ^ (C' \ C).card
      ≤ plantErr H (Fintype.card W) p := by
  classical
  set L := labelings H T.top with hL
  set g : (V ↪ W) → Finset ι := fun f => T.pull (copyOf H f) with hg
  set P : Finset ι → Prop := fun C' => C' ≠ C ∧ (C' ∩ C).Nonempty with hP
  set S := H.edgeFinset.ssubsets.filter Finset.Nonempty with hS
  have hslot : T.slotCopies H = L.image g := by
    rw [slotCopies, copies_eq_image, image_image]
    rfl
  have hm : ∀ f ∈ L, (g f).card = H.edgeFinset.card := fun f hf => by
    rw [hg, card_pull (mem_copies.2 ⟨f, hf, rfl⟩), card_copyOf]
  have hmC : C.card = H.edgeFinset.card := card_of_mem_slotCopies hC
  -- the three facts about the overlap type of a labelling whose copy meets `C`
  have hdiff : ∀ f ∈ L, (g f \ C).card = H.edgeFinset.card - (overlapType T H C f).card := by
    intro f hf
    have h := card_sdiff_add_card_inter (g f) C
    rw [card_pull_inter_eq_card_overlapType T H C f, hm f hf] at h
    omega
  have htype : ∀ f ∈ L.filter (fun f => P (g f)), overlapType T H C f ∈ S := by
    intro f hf
    obtain ⟨hfL, hne, hmeet⟩ := mem_filter.1 hf
    have hc : (g f ∩ C).card = (overlapType T H C f).card :=
      card_pull_inter_eq_card_overlapType T H C f
    rw [hS, mem_filter, mem_ssubsets]
    refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun heq => hne ?_⟩, ?_⟩
    · have h1 : g f ∩ C = g f := by
        refine eq_of_subset_of_card_le inter_subset_left ?_
        rw [hc, heq, hm f hfL]
      have hsub : g f ⊆ C := by rw [← h1]; exact inter_subset_right
      exact eq_of_subset_of_card_le hsub (by rw [hmC, hm f hfL])
    · exact card_pos.1 (hc ▸ card_pos.2 hmeet)
  have hverts : ∀ f, ∀ u ∈ support (overlapType T H C f), f u ∈ T.verts C :=
    fun f u hu => map_mem_verts_of_mem_support_overlapType T H hu
  -- the count of the labellings of one type
  have hfib : ∀ J ∈ S, (((L.filter fun f => P (g f)).filter fun f => overlapType T H C f = J).card
      : ℝ) ≤ (Fintype.card V : ℝ) ^ (support J).card
        * (Fintype.card W : ℝ) ^ (Fintype.card V - (support J).card) := by
    intro J _
    have hinj : (((L.filter fun f => P (g f)).filter fun f => overlapType T H C f = J).card)
        ≤ (Fintype.piFinset fun u => if u ∈ support J then T.verts C else univ).card := by
      refine card_le_card_of_injOn (fun f => ⇑f) (fun f hf => ?_)
        fun f _ f' _ h => DFunLike.coe_injective h
      rw [mem_coe, mem_filter] at hf
      rw [mem_coe, Fintype.mem_piFinset]
      intro u
      split_ifs with hu
      · exact hverts f u (by rw [hf.2]; exact hu)
      · exact mem_univ _
    have hs1 : (univ.filter fun u : V => u ∈ support J) = support J := by
      ext u
      simp
    have hs2 : (univ.filter fun u : V => ¬ u ∈ support J).card
        = Fintype.card V - (support J).card := by
      have := card_filter_add_card_filter_not (s := (univ : Finset V))
        (p := fun u => u ∈ support J)
      rw [hs1, card_univ] at this
      omega
    have hprod : (Fintype.piFinset fun u => if u ∈ support J then T.verts C else univ).card
        = (T.verts C).card ^ (support J).card
          * Fintype.card W ^ (Fintype.card V - (support J).card) := by
      rw [Fintype.card_piFinset]
      simp only [apply_ite Finset.card, card_univ]
      rw [prod_ite, prod_const, prod_const, hs1, hs2]
    have hle : (T.verts C).card ^ (support J).card
        ≤ Fintype.card V ^ (support J).card :=
      Nat.pow_le_pow_left (card_verts_le hC) _
    calc ((((L.filter fun f => P (g f)).filter fun f => overlapType T H C f = J).card : ℕ) : ℝ)
        ≤ ((Fintype.card V ^ (support J).card
            * Fintype.card W ^ (Fintype.card V - (support J).card) : ℕ) : ℝ) := by
          exact_mod_cast (hinj.trans (hprod.le.trans (Nat.mul_le_mul_right _ hle)))
      _ = _ := by push_cast; ring
  -- assemble
  have hw : ∀ C' ∈ (L.filter fun f => P (g f)).image g, 0 ≤ p ^ (C' \ C).card :=
    fun _ _ => pow_nonneg hp _
  have hfil : (T.slotCopies H).filter P = (L.filter fun f => P (g f)).image g := by
    rw [hslot, filter_image]
  calc ∑ C' ∈ (T.slotCopies H).filter P, p ^ (C' \ C).card
      = ∑ C' ∈ (L.filter fun f => P (g f)).image g, p ^ (C' \ C).card := by
        rw [hfil]
    _ ≤ ∑ f ∈ L.filter (fun f => P (g f)), p ^ (g f \ C).card :=
        sum_image_le_of_nonneg hw
    _ = ∑ f ∈ L.filter (fun f => P (g f)),
          p ^ (H.edgeFinset.card - (overlapType T H C f).card) :=
        sum_congr rfl fun f hf => by rw [hdiff f (mem_filter.1 hf).1]
    _ = ∑ J ∈ S, ∑ f ∈ (L.filter fun f => P (g f)).filter (fun f => overlapType T H C f = J),
          p ^ (H.edgeFinset.card - (overlapType T H C f).card) :=
        (sum_fiberwise_of_maps_to htype _).symm
    _ = ∑ J ∈ S, (((L.filter fun f => P (g f)).filter fun f => overlapType T H C f = J).card : ℝ)
          * p ^ (H.edgeFinset.card - J.card) := by
        refine sum_congr rfl fun J _ => ?_
        rw [sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ J ∈ S, (Fintype.card V : ℝ) ^ (support J).card
          * (Fintype.card W : ℝ) ^ (Fintype.card V - (support J).card)
          * p ^ (H.edgeFinset.card - J.card) :=
        sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right (hfib J hJ) (pow_nonneg hp _)
    _ = plantErr H (Fintype.card W) p := rfl

end Laws

/-! ## The laws with an extra family -/

namespace Extra

section Laws

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The negative law** `μ = π( · | no copy of H)`; with the extra family, `π` conditioned on no
copy of `H` and no set of `Fc` present. -/
noncomputable def negDist : FinDist (ι → Bool) := (subCB T H hE Fc q).dist

/-- **The event `G_C`**: filling in the slots of `C` gives an input whose only copy is `C` (and,
with the extra family, in which no set of `Fc` is present). As for `UniqueCopy`, this reading needs
`C ∈ T.slotCopies H`; for a slot set `C` that is not a copy, `PlantOK T H C x` says that filling in
`C` creates no copy (and, with the family, completes no set of `Fc`). With the family, `G_C` fails
in two ways: filling in `C` creates a further copy, or it completes a set of `Fc` while `C` stays
the only copy. -/
def PlantOK (C : Finset ι) (x : ι → Bool) : Prop :=
  UniqueCopy T H C (setC C C x) ∧ Avoids Fc.sets (setC C C x)

noncomputable instance (C : Finset ι) : DecidablePred (PlantOK T H Fc C) := fun _ => by
  unfold PlantOK; infer_instance

/-- The allowed inputs of `subCB` are those in which no copy is present, nor any set of `Fc`. -/
theorem avoids_subCB_iff (x : ι → Bool) :
    Avoids (subCB T H hE Fc q).forbidden x
      ↔ (∀ C ∈ T.slotCopies H, ¬ Present C x) ∧ Avoids Fc.sets x := by
  change Avoids (T.slotCopies H ∪ Fc.sets) x ↔ _
  rw [avoids_union_iff]
  refine and_congr_left' (forall₂_congr fun C _ => ?_)
  simp only [Present, not_forall, Bool.not_eq_true, exists_prop]

/-- **The support of `μ`**: the inputs whose graph has no copy of `H` and in which no set of `Fc`
is present. -/
theorem mass_pos_negDist_iff (x : ι → Bool) :
    0 < (negDist T H hE Fc q).mass x ↔ copies H (T.graph x) = ∅ ∧ Avoids Fc.sets x := by
  rw [negDist, CondBern.mass_pos_iff, avoids_subCB_iff, ← card_eq_zero, card_copies_graph,
    card_eq_zero, filter_eq_empty_iff]
  rfl

/-- On the support of `μ` the graph has no copy of `H`. -/
theorem answer_negDist (x : (negDist T H hE Fc q).Supp) : answer H (T.graph x.1) = false := by
  rw [answer_eq_false_iff]
  exact ((mass_pos_negDist_iff T H hE Fc q x.1).1 x.2).1

/-! ### The planted laws -/

variable {T H}

/-- `C` is the only copy present and no set of `Fc` is present iff `C` is present and `G_C`
holds. -/
theorem uniqueCopy_iff {C : Finset ι} (hC : C ∈ T.slotCopies H) (y : ι → Bool) :
    UniqueCopy T H C y ∧ Avoids Fc.sets y ↔ Present C y ∧ PlantOK T H Fc C y := by
  constructor
  · rintro ⟨h, hF⟩
    have hP : Present C y := (h C hC).mpr rfl
    refine ⟨hP, ?_⟩
    unfold PlantOK
    rw [setC_self_of_present hP]
    exact ⟨h, hF⟩
  · rintro ⟨hP, hOK⟩
    unfold PlantOK at hOK
    rwa [setC_self_of_present hP] at hOK

/-- `G_C` ignores the slots of `C`. -/
theorem plantOK_congr (C : Finset ι) {x y : ι → Bool} (h : ∀ i ∉ C, x i = y i) :
    PlantOK T H Fc C x ↔ PlantOK T H Fc C y := by
  have : setC C C x = setC C C y := by
    funext i
    by_cases hi : i ∈ C
    · simp [setC, hi]
    · simp [setC, hi, h i hi]
  unfold PlantOK
  rw [this]

variable (T H)

/-- The indicator of `C` is a planted input: `C` is its only copy and it avoids `Fc`. -/
theorem probOf_uniqueCopy_pos (C : T.Copy H) :
    0 < (prior T H hE q).probOf (fun y => UniqueCopy T H C.1 y ∧ Avoids Fc.sets y) :=
  FinDist.probOf_pos_of_mem _ ⟨uniqueCopy_indicator C.2, Fc.avoids_indicator C.2⟩
    (prior_mass_pos T H hE q _)

/-- **The planted law** `ν_C`: the prior conditioned on `C` being the only copy present (and, with
the extra family, on no set of `Fc` being present), that is, the slots outside `C` from the product
law conditioned on `G_C`, then `C` filled in. -/
noncomputable def posDist (C : T.Copy H) : FinDist (ι → Bool) :=
  (prior T H hE q).condOn (fun y => UniqueCopy T H C.1 y ∧ Avoids Fc.sets y)
    (probOf_uniqueCopy_pos T H hE Fc q C)

/-- **The support of `ν_C`**: the inputs whose only copy is `C` and in which no set of `Fc` is
present. -/
theorem mass_pos_posDist_iff (C : T.Copy H) (y : ι → Bool) :
    0 < (posDist T H hE Fc q C).mass y ↔ UniqueCopy T H C.1 y ∧ Avoids Fc.sets y := by
  rw [posDist, FinDist.mass_pos_condOn_iff]
  exact and_iff_left (prior_mass_pos T H hE q y)

/-- **On the support of `ν_C` the graph has exactly one copy of `H`.** -/
theorem card_copies_posDist (C : T.Copy H) (y : (posDist T H hE Fc q C).Supp) :
    (copies H (T.graph y.1)).card = 1 := by
  have hy := ((mass_pos_posDist_iff T H hE Fc q C y.1).1 y.2).1
  rw [card_copies_graph, card_eq_one]
  refine ⟨C.1, ?_⟩
  ext S
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hS, hP⟩
    exact (hy S hS).1 hP
  · rintro rfl
    exact ⟨C.2, (hy C.1 C.2).2 rfl⟩

theorem answer_posDist (C : T.Copy H) (y : (posDist T H hE Fc q C).Supp) :
    answer H (T.graph y.1) = true := by
  rw [answer_eq_true_iff_nonempty, ← card_pos, card_copies_posDist]
  exact one_pos

/-- **The labelled positive law** `ν`: a uniformly random copy `C` (kept as a hidden label),
then `y ∼ ν_C`. The algorithm only sees `y`. -/
noncomputable def posMix [Nonempty (T.Copy H)] : FinDist (T.Copy H × (ι → Bool)) :=
  FinDist.mixture (FinDist.uniform (T.Copy H)) (posDist T H hE Fc q)

theorem posDist_mass_pos_of_posMix [Nonempty (T.Copy H)] (cy : (posMix T H hE Fc q).Supp) :
    0 < (posDist T H hE Fc q cy.1.1).mass cy.1.2 :=
  ((FinDist.mass_pos_mixture_iff _ _ cy.1.1 cy.1.2).1 cy.2).2

/-! ### Normalizing constants and masses -/

/-- `Z = π(no copy)` (and, with the extra family, no set of `Fc` present). -/
noncomputable def Z : ℝ := (subCB T H hE Fc q).normConst

/-- `Z_C = π(G_C)`; since `G_C` ignores the slots of `C`, this is the exterior law's mass of
`G_C`. -/
noncomputable def ZC (C : T.Copy H) : ℝ := (prior T H hE q).probOf (PlantOK T H Fc C.1)

/-- `r_C = Z / ((1 − p)^m Z_C)`. -/
noncomputable def rC (C : T.Copy H) : ℝ :=
  Z T H hE Fc q / ((1 - q.p) ^ H.edgeFinset.card * ZC T H hE Fc q C)

theorem Z_pos : 0 < Z T H hE Fc q := (subCB T H hE Fc q).normConst_pos

theorem ZC_pos (C : T.Copy H) : 0 < ZC T H hE Fc q C :=
  FinDist.probOf_pos_of_mem _
    ((uniqueCopy_iff Fc C.2 _).mp ⟨uniqueCopy_indicator C.2, Fc.avoids_indicator C.2⟩).2
    (prior_mass_pos T H hE q _)

theorem rC_pos (C : T.Copy H) : 0 < rC T H hE Fc q C :=
  div_pos (Z_pos T H hE Fc q) (mul_pos (pow_pos (one_sub_p_pos q) _) (ZC_pos T H hE Fc q C))

theorem probOf_uniqueCopy_eq (C : T.Copy H) :
    (prior T H hE q).probOf (fun y => UniqueCopy T H C.1 y ∧ Avoids Fc.sets y)
      = q.p ^ H.edgeFinset.card * ZC T H hE Fc q C := by
  rw [FinDist.probOf_congr _ (uniqueCopy_iff Fc C.2), ZC, ← probOf_present T H hE q C]
  exact probOf_prior_and T H hE q C.1 _ _ (fun _ _ h => present_congr C.1 h)
    (fun _ _ h => plantOK_congr Fc C.1 h)

/-- **The mass of `ν_C`**: the product weight of the slots outside `C`, normalized by `Z_C`. -/
theorem posDist_mass (C : T.Copy H) (y : ι → Bool) :
    (posDist T H hE Fc q C).mass y
      = if UniqueCopy T H C.1 y ∧ Avoids Fc.sets y then
          (∏ i ∈ C.1ᶜ, if y i then q.p else 1 - q.p) / ZC T H hE Fc q C
        else 0 := by
  rw [posDist, FinDist.condOn_mass]
  by_cases h : UniqueCopy T H C.1 y ∧ Avoids Fc.sets y
  · have hP : Present C.1 y := (h.1 C.1 C.2).mpr rfl
    have hpm : q.p ^ H.edgeFinset.card ≠ 0 := (pow_pos q.pos _).ne'
    rw [ite_eq_left h, ite_eq_left h, probOf_uniqueCopy_eq, prior_mass,
      ← setC_self_of_present hP, bernMass_setC, setC_self_of_present hP,
      Finset.prod_congr rfl (g := fun _ => q.p) fun i hi => by simp [hi],
      Finset.prod_const, card_of_mem_slotCopies C.2, mul_div_mul_left _ _ hpm]
  · rw [ite_eq_right h, ite_eq_right h]

/-- `μ(G_C) = (1 − p^m) Z_C / Z`: on `G_C` an input is allowed iff `C` is not present. -/
theorem probOf_plantOK_eq (C : T.Copy H) :
    (negDist T H hE Fc q).probOf (PlantOK T H Fc C.1)
      = (1 - q.p ^ H.edgeFinset.card) * ZC T H hE Fc q C / Z T H hE Fc q := by
  have h1 : (negDist T H hE Fc q).probOf (PlantOK T H Fc C.1)
      = (prior T H hE q).probOf
          (fun x => Avoids (subCB T H hE Fc q).forbidden x ∧ PlantOK T H Fc C.1 x)
        / Z T H hE Fc q := by
    rw [negDist, CondBern.dist_eq_condOn, FinDist.probOf_condOn]
    rfl
  have h2 : (prior T H hE q).probOf
        (fun x => Avoids (subCB T H hE Fc q).forbidden x ∧ PlantOK T H Fc C.1 x)
      = (prior T H hE q).probOf (fun x => ¬ Present C.1 x ∧ PlantOK T H Fc C.1 x) := by
    refine FinDist.probOf_congr _ fun x => ?_
    rw [avoids_subCB_iff]
    constructor
    · exact fun h => ⟨h.1.1 C.1 C.2, h.2⟩
    · rintro ⟨hC, hok⟩
      refine ⟨⟨fun C' hC' hP => hC ?_, hok.2.mono fun k hk => setC_self_of_true C.1 hk⟩, hok⟩
      have := ((hok.1 C' hC').mp fun i hi => setC_self_of_true C.1 (hP i hi))
      exact this ▸ hP
  rw [h1, h2, probOf_prior_and T H hE q C.1 _ _
    (fun _ _ h => not_congr (present_congr C.1 h)) (fun _ _ h => plantOK_congr Fc C.1 h),
    FinDist.probOf_not, probOf_present, ZC]

/-- **The mass ratio** `r_C = (1 − p^m) / ((1 − p)^m μ(G_C))`. -/
theorem rC_eq (C : T.Copy H) :
    rC T H hE Fc q C = (1 - q.p ^ H.edgeFinset.card)
      / ((1 - q.p) ^ H.edgeFinset.card * (negDist T H hE Fc q).probOf (PlantOK T H Fc C.1)) := by
  have h1 : 1 - q.p ^ H.edgeFinset.card ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ q.pos.le (by linarith [q.le_half])
      (card_pos.2 hE).ne')).ne'
  have h2 := (Z_pos T H hE Fc q).ne'
  have h3 := (ZC_pos T H hE Fc q C).ne'
  have h4 := (one_sub_p_pos q).ne'
  rw [probOf_plantOK_eq, rC]
  field_simp

/-- **Every proper subset `U ⊊ C` gives a negative input** `(z, U)` of a planted input. -/
theorem mass_pos_negDist_setC {C : T.Copy H} {y : ι → Bool}
    (hy : UniqueCopy T H C.1 y ∧ Avoids Fc.sets y) {U : Finset ι} (hU : U ⊂ C.1) :
    0 < (negDist T H hE Fc q).mass (setC C.1 U y) := by
  rw [negDist, CondBern.mass_pos_iff, avoids_subCB_iff]
  have hPy : Present C.1 y := (hy.1 C.1 C.2).mpr rfl
  refine ⟨fun C' hC' hP => ?_, hy.2.mono fun k hk => of_setC_of_present hPy U hk⟩
  have hC'C : C' = C.1 :=
    (hy.1 C' hC').mp fun i hi => of_setC_of_present hPy U (hP i hi)
  subst hC'C
  obtain ⟨i, hi, hiU⟩ := exists_of_ssubset hU
  have := hP i hi
  simp [setC, hi, hiU] at this

/-- **The mass of a negative input `(z, U)`**, `U ⊊ C`: the product weight of the slots of `C`
under `U` times that of the exterior, normalized by `Z`. -/
theorem negDist_mass_setC {C : T.Copy H} {y : ι → Bool}
    (hy : UniqueCopy T H C.1 y ∧ Avoids Fc.sets y) {U : Finset ι} (hU : U ⊂ C.1) :
    (negDist T H hE Fc q).mass (setC C.1 U y)
      = (∏ i ∈ C.1, if i ∈ U then q.p else 1 - q.p)
        * (∏ i ∈ C.1ᶜ, if y i then q.p else 1 - q.p) / Z T H hE Fc q := by
  have hav : Avoids (subCB T H hE Fc q).forbidden (setC C.1 U y) :=
    ((subCB T H hE Fc q).mass_pos_iff _).mp (mass_pos_negDist_setC T H hE Fc q hy hU)
  rw [negDist, CondBern.mass_of_avoids _ hav]
  change bernMass q.p (setC C.1 U y) / Z T H hE Fc q = _
  rw [bernMass_setC]

/-- **Mass identity**: `ν_C(z, C) = r_C μ(z, ∅)` on the support of `ν_C`. -/
theorem posDist_mass_eq {C : T.Copy H} {y : ι → Bool}
    (hy : UniqueCopy T H C.1 y ∧ Avoids Fc.sets y) :
    (posDist T H hE Fc q C).mass y
      = rC T H hE Fc q C * (negDist T H hE Fc q).mass (setC C.1 ∅ y) := by
  have hne : (∅ : Finset ι) ⊂ C.1 :=
    (card_pos.1 (by rw [card_of_mem_slotCopies C.2]; exact hE.card_pos)).empty_ssubset
  have hprod : (∏ i ∈ C.1, if i ∈ (∅ : Finset ι) then q.p else 1 - q.p)
      = (1 - q.p) ^ H.edgeFinset.card := by
    simp [card_of_mem_slotCopies C.2]
  have h2 := (Z_pos T H hE Fc q).ne'
  have h3 := (ZC_pos T H hE Fc q C).ne'
  have h4 := (one_sub_p_pos q).ne'
  rw [posDist_mass, ite_eq_left hy, negDist_mass_setC T H hE Fc q hy hne, hprod, rC]
  field_simp

/-! ### Planting -/

variable {T H}

/-- **The planting error of the extra family** at a slot set `C`:
`∑_{S ∈ Fc, S ∩ C ≠ ∅} p^{|S ∖ C|}`, the sets of `Fc` that meet `C`, each weighted by the prior
probability that its slots outside `C` are set. It is `0` for the empty family
(`famErr_empty`). -/
noncomputable def famErr (C : Finset ι) (p : ℝ) : ℝ :=
  ∑ S ∈ Fc.sets.filter (fun S => (S ∩ C).Nonempty), p ^ (S \ C).card

@[simp] theorem famErr_empty (C : Finset ι) (p : ℝ) :
    famErr (∅ : ExtraFamily T H) C p = 0 := by
  simp [famErr]

theorem famErr_nonneg (C : Finset ι) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ famErr Fc C p :=
  sum_nonneg fun _ _ => pow_nonneg hp _

variable (T H)

/-- **Planting** ([notes, p. 3]), with the extra family:
`μ(G_C) ≥ 1 − plantErr − famErr`, where `plantErr` sums the cost `v^{a_J} |W|^{v − a_J} p^{m − |J|}`
of the overlap types `J` and `famErr` that of the sets of `Fc` meeting `C`. -/
theorem one_sub_plantErr_le (C : T.Copy H) :
    1 - plantErr H (Fintype.card W) q.p - famErr Fc C.1 q.p
      ≤ (negDist T H hE Fc q).probOf (PlantOK T H Fc C.1) := by
  classical
  set N := (T.slotCopies H).filter fun C' => C' ≠ C.1 ∧ (C' ∩ C.1).Nonempty with hN
  set N' := Fc.sets.filter fun S => (S ∩ C.1).Nonempty with hN'
  -- (a) on the support of `μ`, if `G_C` fails then some `S ∈ N ∪ N'` has its slots outside `C`
  -- set: filling in `C` creates a further copy, or a set of `Fc`
  have ha : ∀ x, 0 < (negDist T H hE Fc q).mass x → ¬ PlantOK T H Fc C.1 x →
      ∃ S ∈ N ∪ N', ∀ i ∈ S \ C.1, x i = true := by
    intro x hx hok
    rw [negDist, CondBern.mass_pos_iff, avoids_subCB_iff] at hx
    obtain ⟨hxC, hxF⟩ := hx
    unfold PlantOK at hok
    by_cases hU : UniqueCopy T H C.1 (setC C.1 C.1 x)
    · -- filling in `C` completes a set of `Fc`
      have hF : ¬ Avoids Fc.sets (setC C.1 C.1 x) := fun h => hok ⟨hU, h⟩
      simp only [Avoids, not_forall, not_exists, not_and, Bool.not_eq_false] at hF
      obtain ⟨S, hS, hall⟩ := hF
      have hmeet : (S ∩ C.1).Nonempty := by
        by_contra hemp
        obtain ⟨k, hk, hxk⟩ := hxF S hS
        have hkC : k ∉ C.1 := fun h => hemp ⟨k, mem_inter.mpr ⟨hk, h⟩⟩
        have := hall k hk
        simp [setC, hkC, hxk] at this
      refine ⟨S, mem_union_right _ (mem_filter.2 ⟨hS, hmeet⟩), fun i hi => ?_⟩
      rw [mem_sdiff] at hi
      simpa [setC, hi.2] using hall i hi.1
    · -- filling in `C` creates a further copy
      obtain ⟨C', hC', hne, hP⟩ : ∃ C' ∈ T.slotCopies H, C' ≠ C.1 ∧
          Present C' (setC C.1 C.1 x) := by
        by_contra! hcon
        refine hU fun C' hC' => ⟨fun hp => ?_, fun h => h ▸ present_setC_self C.1 x⟩
        by_contra hne
        exact hcon C' hC' hne hp
      have hmeet : (C' ∩ C.1).Nonempty := by
        by_contra hemp
        refine hxC C' hC' fun i hi => ?_
        have hiC : i ∉ C.1 := fun h => hemp ⟨i, mem_inter.mpr ⟨hi, h⟩⟩
        simpa [setC, hiC] using hP i hi
      refine ⟨C', mem_union_left _ (mem_filter.2 ⟨hC', hne, hmeet⟩), fun i hi => ?_⟩
      rw [mem_sdiff] at hi
      simpa [setC, hi.2] using hP i hi.1
  -- (b) the event is increasing, so domination applies
  have hup : IsUpperSet {x : ι → Bool | ∃ S ∈ N ∪ N', ∀ i ∈ S \ C.1, x i = true} := by
    intro a b hab hamem
    obtain ⟨S, hS, hE'⟩ := hamem
    refine ⟨S, hS, fun i hi => ?_⟩
    have := hab i
    rw [hE' i hi] at this
    exact top_le_iff.mp this
  -- (c) the union bound
  have hpow : ∀ S : Finset ι, (prior T H hE q).probOf
      (fun x => ∀ i ∈ S \ C.1, x i = true) = q.p ^ (S \ C.1).card := fun S =>
    sum_bernMass_eq_pow_card q.p _ _ fun _ => Iff.rfl
  have hsplit : ∑ S ∈ N ∪ N', q.p ^ (S \ C.1).card
      ≤ ∑ S ∈ N, q.p ^ (S \ C.1).card + ∑ S ∈ N', q.p ^ (S \ C.1).card := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => pow_nonneg q.pos.le _)
  have hν : (prior T H hE q).probOf (fun x => ∃ S ∈ N ∪ N', ∀ i ∈ S \ C.1, x i = true)
      ≤ plantErr H (Fintype.card W) q.p + famErr Fc C.1 q.p :=
    calc _ ≤ ∑ S ∈ N ∪ N', (prior T H hE q).probOf (fun x => ∀ i ∈ S \ C.1, x i = true) :=
          FinDist.probOf_le_sum (prior T H hE q) (N ∪ N')
            (fun S x => ∀ i ∈ S \ C.1, x i = true) fun _ hx => hx
      _ = ∑ S ∈ N ∪ N', q.p ^ (S \ C.1).card := sum_congr rfl fun S _ => hpow S
      _ ≤ _ := hsplit.trans (add_le_add (sum_overlap_le T H C.2 q.pos.le) le_rfl)
  have hμ : (negDist T H hE Fc q).probOf (fun x => ∃ S ∈ N ∪ N', ∀ i ∈ S \ C.1, x i = true)
      ≤ (prior T H hE q).probOf (fun x => ∃ S ∈ N ∪ N', ∀ i ∈ S \ C.1, x i = true) :=
    (subCB T H hE Fc q).probOf_le_prior _ hup
  have hnot := FinDist.probOf_le_of_imp (negDist T H hE Fc q) ha
  rw [FinDist.probOf_not] at hnot
  linarith

/-- **The mass ratio is at most 4** when `μ(G_C) ≥ 1/2` and `mp ≤ 1/2`. -/
theorem rC_le_four (C : T.Copy H)
    (hG : 1 / 2 ≤ (negDist T H hE Fc q).probOf (PlantOK T H Fc C.1))
    (hp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2) : rC T H hE Fc q C ≤ 4 := by
  have hp1 : (1 / 2 : ℝ) ≤ (1 - q.p) ^ H.edgeFinset.card := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q.p by linarith [q.le_half])
      H.edgeFinset.card
    rw [← sub_eq_add_neg] at h
    linarith
  have hpos : 0 < (1 - q.p) ^ H.edgeFinset.card
      * (negDist T H hE Fc q).probOf (PlantOK T H Fc C.1) :=
    mul_pos (by linarith) (by linarith)
  have hprod : (1 / 2 : ℝ) * (1 / 2)
      ≤ (1 - q.p) ^ H.edgeFinset.card * (negDist T H hE Fc q).probOf (PlantOK T H Fc C.1) :=
    mul_le_mul hp1 hG (by norm_num) (by linarith)
  have hpm : 0 ≤ q.p ^ H.edgeFinset.card := (pow_pos q.pos _).le
  rw [rC_eq, div_le_iff₀ hpos]
  linarith

end Laws

end Extra

empty_family negDist PlantOK instDecidablePredForallBoolPlantOK answer_negDist plantOK_congr posDist
  card_copies_posDist answer_posDist posMix posDist_mass_pos_of_posMix Z ZC rC Z_pos ZC_pos rC_pos
  probOf_plantOK_eq rC_eq rC_le_four

/-! ## The laws of S1: the empty family

The declarations above at `Fc = ∅` are those of S1 under their S1 names. Those whose statement
has a conjunct with `Fc` are derived here, with the S1 statements. -/

section Empty

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

private lemma condOn_congr {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    {s t : Ω → Prop} [DecidablePred s] [DecidablePred t] (h : ∀ ω, s ω ↔ t ω) (hs : 0 < ρ.probOf s)
    (ht : 0 < ρ.probOf t) : ρ.condOn s hs = ρ.condOn t ht := by
  have : s = t := funext fun ω => propext (h ω)
  subst this
  congr

/-- The allowed inputs of `subCB` are those in which no copy is present. -/
theorem avoids_subCB_iff (x : ι → Bool) :
    Avoids (subCB T H hE q).forbidden x ↔ ∀ C ∈ T.slotCopies H, ¬ Present C x :=
  (Extra.avoids_subCB_iff T H hE ∅ q x).trans (and_iff_left (avoids_empty_sets x))

/-- **The support of `μ`**: the inputs whose graph has no copy of `H`. -/
theorem mass_pos_negDist_iff (x : ι → Bool) :
    0 < (negDist T H hE q).mass x ↔ copies H (T.graph x) = ∅ :=
  (Extra.mass_pos_negDist_iff T H hE ∅ q x).trans (and_iff_left (avoids_empty_sets x))

/-- **At the empty family `G_C` is the event of S1**: filling in the slots of `C` gives an input
whose only copy is `C`. -/
theorem plantOK_iff_uniqueCopy (C : Finset ι) (x : ι → Bool) :
    PlantOK T H C x ↔ UniqueCopy T H C (setC C C x) :=
  and_iff_left (avoids_empty_sets _)

variable {T H}

/-- `C` is the only copy present iff `C` is present and `G_C` holds. -/
theorem uniqueCopy_iff {C : Finset ι} (hC : C ∈ T.slotCopies H) (y : ι → Bool) :
    UniqueCopy T H C y ↔ Present C y ∧ PlantOK T H C y :=
  (and_iff_left (avoids_empty_sets y)).symm.trans (Extra.uniqueCopy_iff ∅ hC y)

variable (T H)

/-- **At the empty family the planted law is that of S1**: the prior conditioned on `C` being the
only copy present. -/
theorem posDist_eq_condOn (C : T.Copy H) :
    posDist T H hE q C
      = (prior T H hE q).condOn (UniqueCopy T H C.1) (probOf_uniqueCopy_pos T H hE q C) :=
  condOn_congr _ (fun y => and_iff_left (avoids_empty_sets y))
    (Extra.probOf_uniqueCopy_pos T H hE ∅ q C) _

/-- **The support of `ν_C`**: the inputs whose only copy is `C`. -/
theorem mass_pos_posDist_iff (C : T.Copy H) (y : ι → Bool) :
    0 < (posDist T H hE q C).mass y ↔ UniqueCopy T H C.1 y :=
  (Extra.mass_pos_posDist_iff T H hE ∅ q C y).trans (and_iff_left (avoids_empty_sets y))

theorem probOf_uniqueCopy_eq (C : T.Copy H) :
    (prior T H hE q).probOf (UniqueCopy T H C.1) = q.p ^ H.edgeFinset.card * ZC T H hE q C :=
  (FinDist.probOf_congr _ fun y => (and_iff_left (avoids_empty_sets y)).symm).trans
    (Extra.probOf_uniqueCopy_eq T H hE ∅ q C)

/-- **The mass of `ν_C`**: the product weight of the slots outside `C`, normalized by `Z_C`. -/
theorem posDist_mass (C : T.Copy H) (y : ι → Bool) :
    (posDist T H hE q C).mass y
      = if UniqueCopy T H C.1 y then
          (∏ i ∈ C.1ᶜ, if y i then q.p else 1 - q.p) / ZC T H hE q C
        else 0 := by
  have h := Extra.posDist_mass T H hE ∅ q C y
  by_cases hy : UniqueCopy T H C.1 y
  · rw [ite_eq_left ⟨hy, avoids_empty_sets y⟩] at h
    rw [ite_eq_left hy]
    exact h
  · rw [ite_eq_right fun h' => hy h'.1] at h
    rw [ite_eq_right hy]
    exact h

/-- **Every proper subset `U ⊊ C` gives a negative input** `(z, U)` of a planted input. -/
theorem mass_pos_negDist_setC {C : T.Copy H} {y : ι → Bool} (hy : UniqueCopy T H C.1 y)
    {U : Finset ι} (hU : U ⊂ C.1) : 0 < (negDist T H hE q).mass (setC C.1 U y) :=
  Extra.mass_pos_negDist_setC T H hE ∅ q ⟨hy, avoids_empty_sets y⟩ hU

/-- **The mass of a negative input `(z, U)`**, `U ⊊ C`: the product weight of the slots of `C`
under `U` times that of the exterior, normalized by `Z`. -/
theorem negDist_mass_setC {C : T.Copy H} {y : ι → Bool} (hy : UniqueCopy T H C.1 y)
    {U : Finset ι} (hU : U ⊂ C.1) :
    (negDist T H hE q).mass (setC C.1 U y)
      = (∏ i ∈ C.1, if i ∈ U then q.p else 1 - q.p)
        * (∏ i ∈ C.1ᶜ, if y i then q.p else 1 - q.p) / Z T H hE q :=
  Extra.negDist_mass_setC T H hE ∅ q ⟨hy, avoids_empty_sets y⟩ hU

/-- **Mass identity**: `ν_C(z, C) = r_C μ(z, ∅)` on the support of `ν_C`. -/
theorem posDist_mass_eq {C : T.Copy H} {y : ι → Bool} (hy : UniqueCopy T H C.1 y) :
    (posDist T H hE q C).mass y = rC T H hE q C * (negDist T H hE q).mass (setC C.1 ∅ y) :=
  Extra.posDist_mass_eq T H hE ∅ q ⟨hy, avoids_empty_sets y⟩

/-- **Planting** ([notes, p. 3]): `μ(G_C) ≥ 1 − plantErr`, where `plantErr` sums the cost
`v^{a_J} |W|^{v − a_J} p^{m − |J|}` of the overlap types `J`. -/
theorem one_sub_plantErr_le (C : T.Copy H) :
    1 - plantErr H (Fintype.card W) q.p ≤ (negDist T H hE q).probOf (PlantOK T H C.1) := by
  have h := Extra.one_sub_plantErr_le T H hE ∅ q C
  rwa [Extra.famErr_empty, sub_zero] at h

end Empty


/-! ## The planting exponent -/

section Overlap

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The overlap hypothesis at planting exponent `θ`** (`OverlapHyp` of
`four-cycle/BLOCK_TRANSFER_PLAN.md`, A1): for every nonempty proper edge set `J` of `H` with
`ℓ = |J|` edges and `a` endpoints, `v − a ≤ θ(m − ℓ)`, strictly when `ℓ ≥ 2`. -/
def OverlapHyp (θ : ℝ) : Prop :=
  ∀ J ⊂ H.edgeFinset, J.Nonempty →
    ((Fintype.card V : ℝ) - (support J).card ≤ θ * ((H.edgeFinset.card : ℝ) - J.card)) ∧
      (2 ≤ J.card →
        (Fintype.card V : ℝ) - (support J).card < θ * ((H.edgeFinset.card : ℝ) - J.card))

variable {H}

/-- An edge has two endpoints. -/
theorem card_support_singleton {e : Sym2 V} (he : e ∈ H.edgeFinset) :
    (support ({e} : Finset (Sym2 V))).card = 2 := by
  induction e using Sym2.ind with
  | h u w =>
    have huw : u ≠ w := H.ne_of_adj (SimpleGraph.mem_edgeFinset.1 he)
    have : support ({s(u, w)} : Finset (Sym2 V)) = {u, w} := by
      ext x
      simp [support]
    rw [this, card_pair huw]

/-- **Strict 2-balance is the overlap hypothesis at `θ = (v − 2)/(m − 1)`**: for `ℓ = 1` both
sides are `v − 2`, and for `ℓ ≥ 2` the strict inequality is (1) of the notes. -/
theorem overlapHyp_of_strict2bal (hm : 2 ≤ H.edgeFinset.card)
    (hs : ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    OverlapHyp H (((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)) := by
  intro J hJ hJne
  have hm1 : (0 : ℝ) < (H.edgeFinset.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hm
    linarith
  have hstrict : 2 ≤ J.card → (Fintype.card V : ℝ) - (support J).card
      < ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)
        * ((H.edgeFinset.card : ℝ) - J.card) := by
    intro h2
    have := hs J hJ h2
    rw [div_mul_eq_mul_div, lt_div_iff₀ hm1]
    nlinarith
  refine ⟨?_, hstrict⟩
  rcases Nat.lt_or_ge J.card 2 with h1 | h2
  · have hc : J.card = 1 := by
      have := hJne.card_pos
      omega
    obtain ⟨e, rfl⟩ := card_eq_one.1 hc
    have he : e ∈ H.edgeFinset := hJ.1 (mem_singleton_self e)
    rw [card_support_singleton he, card_singleton]
    push_cast
    exact (div_mul_cancel₀ _ hm1.ne').symm.le
  · exact (hstrict h2).le

/-- Under `InterpHyp` the pattern has at least two edges: some vertex has degree at least two. -/
theorem InterpHyp.two_le_card_edgeFinset {d : ℕ} (hH : InterpHyp H d) :
    2 ≤ H.edgeFinset.card := by
  obtain ⟨u⟩ := hH.connected.nonempty
  calc 2 ≤ H.degree u := hH.two_le_degree u
    _ = (H.incidenceFinset u).card := (H.card_incidenceFinset_eq_degree u).symm
    _ ≤ H.edgeFinset.card := card_le_card (H.incidenceFinset_subset u)

/-- **Under `InterpHyp` the overlap hypothesis holds at `θ = (v − 2)/(m − 1)`.** -/
theorem InterpHyp.overlapHyp {d : ℕ} (hH : InterpHyp H d) :
    OverlapHyp H (((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)) :=
  overlapHyp_of_strict2bal hH.two_le_card_edgeFinset hH.strict2bal

/-- **The planting error at planting exponent `θ`**: under `OverlapHyp H θ`, for a host with
`N ≤ 2n` vertices, `n ≥ 1` and `0 ≤ p ≤ c n^{−θ}` with `0 ≤ c ≤ 1`, each overlap type costs at
most `v^v 2^v c`, so `plantErr ≤ 2^m v^v 2^v c`. -/
theorem plantErr_le {θ : ℝ} (hθ : OverlapHyp H θ) {N : ℕ} (hN : N ≤ 2 * n) (hn : 1 ≤ n)
    {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-θ)) :
    plantErr H N p ≤ 2 ^ H.edgeFinset.card * (Fintype.card V : ℝ) ^ Fintype.card V
      * 2 ^ Fintype.card V * c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hterm : ∀ J ∈ H.edgeFinset.ssubsets.filter Finset.Nonempty,
      (Fintype.card V : ℝ) ^ (support J).card * (N : ℝ) ^ (Fintype.card V - (support J).card)
        * p ^ (H.edgeFinset.card - J.card)
        ≤ (Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c := by
    intro J hJ
    obtain ⟨hJs, hJne⟩ := mem_filter.1 hJ
    have hJE : J ⊂ H.edgeFinset := mem_ssubsets.1 hJs
    set a := (support J).card with ha
    set ℓ := J.card with hl
    set v := Fintype.card V with hv
    set m := H.edgeFinset.card with hm
    have hav : a ≤ v := card_le_univ _
    have hlm : ℓ < m := card_lt_card hJE
    have hv1 : 1 ≤ v := by
      obtain ⟨e, he⟩ := hJne
      induction e using Sym2.ind with
      | h u _ => exact Fintype.card_pos_iff.2 ⟨u⟩
    have hθJ := (hθ J hJE hJne).1
    -- the powers of `n`
    have hexp : (n : ℝ) ^ (v - a) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
      refine Real.rpow_le_one_of_one_le_of_nonpos hn1 ?_
      have h1 : ((v - a : ℕ) : ℝ) = (v : ℝ) - a := Nat.cast_sub hav
      have h2 : ((m - ℓ : ℕ) : ℝ) = (m : ℝ) - ℓ := Nat.cast_sub hlm.le
      rw [h1, h2]
      linarith
    have hpow : p ^ (m - ℓ) ≤ c ^ (m - ℓ) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hp0 hp _
    have hNp : (N : ℝ) ^ (v - a) ≤ 2 ^ (v - a) * (n : ℝ) ^ (v - a) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hN) _
    have hva : (v : ℝ) ^ a ≤ (v : ℝ) ^ v :=
      pow_le_pow_right₀ (by exact_mod_cast hv1) hav
    have h2 : (2 : ℝ) ^ (v - a) ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) (Nat.sub_le v a)
    have hc : c ^ (m - ℓ) ≤ c := pow_le_of_le_one hc0 hc1 (by omega)
    have hnn : 0 ≤ (n : ℝ) ^ (-θ) := Real.rpow_nonneg hn0.le _
    calc (v : ℝ) ^ a * (N : ℝ) ^ (v - a) * p ^ (m - ℓ)
        ≤ (v : ℝ) ^ v * (2 ^ (v - a) * (n : ℝ) ^ (v - a))
            * (c ^ (m - ℓ) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ)) := by
          gcongr
      _ = (v : ℝ) ^ v * 2 ^ (v - a) * c ^ (m - ℓ)
            * ((n : ℝ) ^ (v - a) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ)) := by ring
      _ ≤ (v : ℝ) ^ v * 2 ^ v * c * 1 := by
          gcongr
      _ = _ := by ring
  calc plantErr H N p
      ≤ ∑ _J ∈ H.edgeFinset.ssubsets.filter Finset.Nonempty,
          (Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c :=
        sum_le_sum hterm
    _ = ((H.edgeFinset.ssubsets.filter Finset.Nonempty).card : ℝ)
          * ((Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ H.edgeFinset.card : ℝ)
          * ((Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : (H.edgeFinset.ssubsets.filter Finset.Nonempty).card
            ≤ H.edgeFinset.powerset.card :=
          (card_filter_le _ _).trans
            (card_le_card fun J hJ => mem_powerset.2 (mem_ssubsets.1 hJ).subset)
        rw [card_powerset] at h1
        exact_mod_cast h1
    _ = _ := by ring

end Overlap

/-! ## Planting at the parameters, and the mass ratio -/

section Parameters

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **Planting at the parameters**: under `OverlapHyp H θ`, for `n ≥ 1`, `p ≤ c n^{−θ}` and
`2^{m+v+1} v^v c ≤ 1`, `μ(G_C) ≥ 1/2` for every copy `C`. -/
theorem half_le_probOf_plantOK {θ : ℝ} (hθ : OverlapHyp H θ) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hc : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (C : T.Copy H) :
    1 / 2 ≤ (negDist T H hE q).probOf (PlantOK T H C.1) := by
  have hvv : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
    · simp [h0]
    · exact one_le_pow₀ (by exact_mod_cast h0)
  have h2 : (1 : ℝ) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) := one_le_pow₀ (by norm_num)
  have hAB : (1 : ℝ) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V := one_le_mul_of_one_le_of_one_le h2 hvv
  have hc1 : c ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hAB hc0]
  have hpl := plantErr_le hθ T.card_vert_le hn hc0 hc1 q.pos.le hp
  have hbig : 2 ^ H.edgeFinset.card * (Fintype.card V : ℝ) ^ Fintype.card V
      * 2 ^ Fintype.card V * c
      = (2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
        * c) / 2 := by
    rw [pow_succ, pow_add]
    ring
  have := one_sub_plantErr_le T H hE q C
  linarith


/-- **`r_C ≤ 4` at the parameters**: under `OverlapHyp H θ`, `n ≥ 1`, `p ≤ c n^{−θ}`,
`2^{m+v+1} v^v c ≤ 1` and `mp ≤ 1/2`. -/
theorem rC_le_four_of {θ : ℝ} (hθ : OverlapHyp H θ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (C : T.Copy H) : rC T H hE q C ≤ 4 :=
  rC_le_four T H hE q C (half_le_probOf_plantOK T H hE q hθ hn hc0 hc hp C) hmp

end Parameters

/-! ## Regression: four-cycles on the square host -/

/-- **The slot copies of `C₄` in the square host are the rectangles' edge sets.** -/
theorem slotCopies_square_C4 (n : ℕ) :
    (square n).slotCopies (SimpleGraph.cycleGraph 4) = rectSets n := by
  have hpull : ∀ S : Finset (Fin n × Fin n), (square n).pull (S.image crossEdge) = S := by
    intro S
    ext i
    rw [mem_pull, square_ends, mem_image]
    exact ⟨fun ⟨j, hj, hji⟩ => crossEdge_injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  rw [slotCopies, top, square_graph, copies_cycleGraph_four, fourCycles_bipGraph, rectSets,
    image_image]
  have hall : (univ.filter fun C : Rect (Fin n) (Fin n) => C.Present fun _ => true) = univ := by
    ext C
    simp [Rect.Present]
  rw [hall]
  exact image_congr fun C _ => hpull C.edges

/-- **Regression**: the law of copies of `C₄` on the square host is the rectangle law of the
four-cycle library. -/
theorem subCB_square_C4 {n : ℕ} (hE : (SimpleGraph.cycleGraph 4).edgeFinset.Nonempty)
    (q : Density) : subCB (square n) (SimpleGraph.cycleGraph 4) hE q = negCB n q := by
  unfold subCB negCB
  congr 1
  rw [ExtraFamily.sets_empty, union_empty]
  exact slotCopies_square_C4 n


end QuantumQueryProblems.FourCycle.Subgraph
