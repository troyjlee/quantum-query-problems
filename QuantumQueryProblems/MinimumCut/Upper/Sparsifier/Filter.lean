import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Packing

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Insertion and filtering: milestone 3 of the sparsifier plan, second part

The two properties of Kruskal's rule behind the random-sample filter
(`docs/minimum-cut/CUT_SPARSIFIER_PLAN.md`, milestone 3; the note `quantum-cut-sparsification.tex`,
proof of Lemma `lem:packing`), for the canonical packing `B(A) = canonOn ends L k A` of a set `A` of
slots scanned in a fixed global priority order `L`. Slots of `A` not listed in `L` (blanks) are
ignored.

* **Rejection is permanent** (`notMem_canonOn_of_subset`): for `T ⊆ A`, a slot of `T` outside
  `B(T)` is outside `B(A)`. Kruskal's rule accepts a slot exactly when the slots before it do not
  join its endpoints (`mem_kruskal_iff`), so a slot rejected from a filter of a list is rejected
  from the whole list (`notMem_kruskal_of_filter`); the residual lists of the two packings are
  nested, and the same holds for all `k` forests.
* **Deleting slots outside the packing preserves it** (`canonOn_eq_of_subset`): `B(A) ⊆ A' ⊆ A`
  implies `B(A') = B(A)`, since deleting rejected slots does not change Kruskal's forest
  (`kruskal_filter_eq`).

Together they give the note's filter identity `B(B(T) ∪ {e}) = B(T ∪ {e})` (`canonOn_insert`) and
**exact recovery** (`canonOn_recover`): for `T ⊆ A`, `B(A)` is the packing of `B(T)` together with
the slots `e ∈ A \ T` with `e ∈ B(B(T) ∪ {e})`. The packing of a set depends only on the endpoints
of its slots and their order (`canonOn_congr`), so each slot can be tested from the records of
`B(T)` and its own record.
-/

namespace QuantumQueryProblems.MinimumCut.Upper.Sparsifier

open Finset

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
variable (ends : ι → Sym2 V)

/-! ## Kruskal's rule on lists -/

/-- **Transitivity of spanning**: if `F` joins the endpoints of every slot of `G`, then `F` joins
everything `G` joins. -/
theorem spans_trans {F G : Finset ι} (hG : ∀ g ∈ G, Spans ends F (ends g)) {e : Sym2 V}
    (he : Spans ends G e) : Spans ends F e := by
  intro u v huv
  have hr := he u v huv
  have hadj : ∀ a b, (slotGraph ends G).Adj a b → (slotGraph ends F).Reachable a b := by
    intro a b hab
    rw [slotGraph, SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨⟨g, hg, hge⟩, -⟩ := hab
    exact hG g hg a b hge
  clear huv he
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact SimpleGraph.Reachable.refl u
  | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)

/-- **Acceptance**: in a list without repetition, Kruskal's rule accepts `x` exactly when the
slots before `x` do not join its endpoints. -/
theorem mem_kruskal_iff {p s : List ι} {x : ι} (hnd : (p ++ x :: s).Nodup) :
    x ∈ kruskal ends (p ++ x :: s) ↔ ¬ Spans ends p.toFinset (ends x) := by
  have hxp : x ∉ p := fun h => List.disjoint_of_nodup_append hnd h List.mem_cons_self
  have hxs : x ∉ s := ((List.nodup_append.1 hnd).2.1).notMem
  have hspan_iff : Spans ends (kruskal ends p) (ends x) ↔ Spans ends p.toFinset (ends x) :=
    ⟨fun h => spans_mono (kruskal_subset ends p) h,
      fun h => spans_trans ends (fun g hg => spans_kruskal ends p g (List.mem_toFinset.1 hg)) h⟩
  rw [← hspan_iff]
  have hk : kruskal ends (p ++ x :: s) =
      s.foldl (kruskalStep ends) (kruskalStep ends (kruskal ends p) x) := by
    unfold kruskal
    rw [List.foldl_append, List.foldl_cons]
  rw [hk]
  constructor
  · intro hx hs
    rw [kruskalStep_of_spans hs] at hx
    rcases mem_union.1 (foldl_subset s _ hx) with h | h
    · exact hxp (List.mem_toFinset.1 (kruskal_subset ends p h))
    · exact hxs (List.mem_toFinset.1 h)
  · intro hs
    rw [kruskalStep_of_not_spans hs]
    exact subset_foldl s _ (mem_insert_self x _)

private lemma foldl_filter_eq (q : ι → Bool) : ∀ (l : List ι) (F : Finset ι),
    (∀ x ∈ l, q x = false → x ∉ l.foldl (kruskalStep ends) F) →
      (l.filter q).foldl (kruskalStep ends) F = l.foldl (kruskalStep ends) F
  | [], _, _ => rfl
  | x :: l, F, h => by
    by_cases hq : q x = true
    · rw [List.filter_cons_of_pos hq, List.foldl_cons, List.foldl_cons]
      exact foldl_filter_eq q l _ fun y hy hqy => h y (List.mem_cons_of_mem _ hy) hqy
    · have hqf : q x = false := by simpa using hq
      have hx := h x List.mem_cons_self hqf
      rw [List.foldl_cons] at hx
      have hstep : kruskalStep ends F x = F := by
        by_cases hs : Spans ends F (ends x)
        · exact kruskalStep_of_spans hs
        · exfalso
          refine hx (subset_foldl l _ ?_)
          rw [kruskalStep_of_not_spans hs]
          exact mem_insert_self x F
      rw [List.filter_cons_of_neg hq, List.foldl_cons, hstep]
      refine foldl_filter_eq q l F fun y hy hqy => ?_
      have := h y (List.mem_cons_of_mem _ hy) hqy
      rwa [List.foldl_cons, hstep] at this

/-- **Deleting rejected slots** from the list does not change Kruskal's forest. -/
theorem kruskal_filter_eq (l : List ι) (q : ι → Bool)
    (h : ∀ x ∈ l, q x = false → x ∉ kruskal ends l) :
    kruskal ends (l.filter q) = kruskal ends l := by
  exact foldl_filter_eq ends q l ∅ h

/-- **Rejection is permanent**: a slot that Kruskal's rule rejects from a filter of a list without
repetition is also rejected from the whole list. -/
theorem notMem_kruskal_of_filter {l : List ι} (hnd : l.Nodup) (q : ι → Bool) {x : ι}
    (hx : x ∈ l.filter q) (hrej : x ∉ kruskal ends (l.filter q)) : x ∉ kruskal ends l := by
  have hxl := (List.mem_filter.1 hx).1
  have hqx := (List.mem_filter.1 hx).2
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hxl
  have hf : (p ++ x :: s).filter q = p.filter q ++ x :: s.filter q := by
    rw [List.filter_append, List.filter_cons_of_pos hqx]
  rw [hf] at hrej
  have hnd' : (p.filter q ++ x :: s.filter q).Nodup := hf ▸ hnd.filter q
  rw [mem_kruskal_iff ends hnd', not_not] at hrej
  rw [mem_kruskal_iff ends hnd, not_not]
  exact spans_mono (fun y hy => List.mem_toFinset.2
    (List.mem_filter.1 (List.mem_toFinset.1 hy)).1) hrej

private lemma spans_congr {ends' : ι → Sym2 V} {F : Finset ι} (h : ∀ i ∈ F, ends i = ends' i)
    (e : Sym2 V) : Spans ends F e ↔ Spans ends' F e := by
  have hg : slotGraph ends F = slotGraph ends' F := by
    unfold slotGraph
    congr 1
    ext e'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (h i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, h i hi⟩
  unfold Spans
  rw [hg]

private lemma foldl_congr {ends' : ι → Sym2 V} : ∀ (l : List ι) (F : Finset ι),
    (∀ i ∈ F, ends i = ends' i) → (∀ i ∈ l, ends i = ends' i) →
      l.foldl (kruskalStep ends) F = l.foldl (kruskalStep ends') F
  | [], _, _, _ => rfl
  | x :: l, F, hF, hl => by
    have hx := hl x List.mem_cons_self
    have hstep : kruskalStep ends F x = kruskalStep ends' F x := by
      by_cases hs : Spans ends F (ends x)
      · have hs' : Spans ends' F (ends' x) := hx ▸ (spans_congr ends hF _).1 hs
        rw [kruskalStep_of_spans hs, kruskalStep_of_spans hs']
      · have hs' : ¬ Spans ends' F (ends' x) := fun h' =>
          hs ((spans_congr ends hF _).2 (hx ▸ h'))
        rw [kruskalStep_of_not_spans hs, kruskalStep_of_not_spans hs']
    rw [List.foldl_cons, List.foldl_cons, hstep]
    refine foldl_congr l _ (fun i hi => ?_) fun i hi => hl i (List.mem_cons_of_mem _ hi)
    rcases mem_insert.1 (kruskalStep_subset (ends := ends') F x hi) with rfl | hi
    · exact hx
    · exact hF i hi

private lemma kruskal_congr {ends' : ι → Sym2 V} {l : List ι} (h : ∀ i ∈ l, ends i = ends' i) :
    kruskal ends l = kruskal ends' l :=
  foldl_congr ends l ∅ (by simp) h

private lemma resid_congr {ends' : ι → Sym2 V} {l : List ι} (h : ∀ i ∈ l, ends i = ends' i) :
    ∀ j, resid ends l j = resid ends' l j
  | 0 => rfl
  | j + 1 => by
    have ih := resid_congr h j
    have hk : kruskal ends (resid ends l j) = kruskal ends' (resid ends' l j) := by
      rw [← ih]
      exact kruskal_congr ends fun i hi => h i ((resid_sublist l j).subset hi)
    change (resid ends l j).filter (fun i => decide (i ∉ kruskal ends (resid ends l j))) =
      (resid ends' l j).filter (fun i => decide (i ∉ kruskal ends' (resid ends' l j)))
    rw [hk, ih]

/-- The packing depends only on the endpoints of the listed slots. -/
theorem packing_congr {ends' : ι → Sym2 V} {l : List ι} (h : ∀ i ∈ l, ends i = ends' i)
    (k : ℕ) : packing ends l k = packing ends' l k := by
  unfold packing forest
  refine biUnion_congr rfl fun j _ => ?_
  rw [resid_congr ends h j]
  exact kruskal_congr ends fun i hi =>
    h i ((resid_sublist l j).subset (by rwa [resid_congr ends h j]))

private lemma packing_subset_list (l : List ι) (k : ℕ) : packing ends l k ⊆ l.toFinset := by
  intro x hx
  obtain ⟨j, -, hj⟩ := mem_biUnion.1 hx
  exact forest_subset ends l j hj

private lemma filter_mem_of_sublist {L l : List ι} (hL : L.Nodup) (h : l.Sublist L) :
    L.filter (fun x => decide (x ∈ l)) = l := by
  revert hL
  induction h with
  | slnil => intro _; rfl
  | @cons l₁ l₂ a h ih =>
    intro hL
    have ha : a ∉ l₂ := (List.nodup_cons.1 hL).1
    rw [List.filter_cons_of_neg (by simpa using fun hal => ha (h.subset hal)),
      ih (List.nodup_cons.1 hL).2]
  | @cons_cons l₁ l₂ a h ih =>
    intro hL
    have ha : a ∉ l₂ := (List.nodup_cons.1 hL).1
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    conv_rhs => rw [← ih (List.nodup_cons.1 hL).2]
    refine List.filter_congr fun y hy => ?_
    have hya : y ≠ a := fun h => ha (h ▸ hy)
    simp [hya]

private lemma eq_filter_of_sublist {L l₁ l₂ : List ι} (hL : L.Nodup) (h₁ : l₁.Sublist L)
    (h₂ : l₂.Sublist L) (h : ∀ x ∈ l₁, x ∈ l₂) :
    l₁ = l₂.filter (fun x => decide (x ∈ l₁)) := by
  conv_lhs => rw [← filter_mem_of_sublist hL h₁]
  conv_rhs => rw [← filter_mem_of_sublist hL h₂]
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases hx : x ∈ l₁
  · simp [hx, h x hx]
  · simp [hx]

private lemma resid_subset_of_filter {l : List ι} (hnd : l.Nodup) (q : ι → Bool) :
    ∀ j, ∀ x ∈ resid ends (l.filter q) j, x ∈ resid ends l j
  | 0, x, hx => (List.mem_filter.1 hx).1
  | j + 1, x, hx => by
    rw [resid, List.mem_filter, decide_eq_true_iff] at hx
    have ih := resid_subset_of_filter hnd q j
    rw [resid, List.mem_filter, decide_eq_true_iff]
    refine ⟨ih x hx.1, ?_⟩
    have hsub1 : (resid ends (l.filter q) j).Sublist l :=
      (resid_sublist _ j).trans List.filter_sublist
    have hsub2 : (resid ends l j).Sublist l := resid_sublist l j
    have heq := eq_filter_of_sublist hnd hsub1 hsub2 ih
    refine notMem_kruskal_of_filter ends (hsub2.nodup hnd)
      (fun y => decide (y ∈ resid ends (l.filter q) j)) ?_ ?_
    · rw [← heq]
      exact hx.1
    · rw [← heq]
      exact hx.2

private lemma mem_resid_iff (l : List ι) (k : ℕ) (x : ι) :
    x ∈ resid ends l k ↔ x ∈ l ∧ x ∉ packing ends l k := by
  rw [mem_resid]
  simp only [packing, mem_biUnion, mem_range, not_exists, not_and]

private lemma filter_filter_mem {L : List ι} {T A : Finset ι} (h : T ⊆ A) :
    L.filter (· ∈ T) = (L.filter (· ∈ A)).filter (· ∈ T) := by
  rw [List.filter_filter]
  refine List.filter_congr fun y _ => ?_
  by_cases hy : y ∈ T
  · simp [hy, h hy]
  · simp [hy]

/-! ## The canonical packing of a set of slots -/

/-- **The canonical packing** `B(A)` of a set `A` of slots, scanned in the global priority order
`L`. Slots of `A` that are not listed in `L` (blanks) are ignored. -/
noncomputable def canonOn (L : List ι) (k : ℕ) (A : Finset ι) : Finset ι :=
  packing ends (L.filter (· ∈ A)) k

/-- `B(A) ⊆ A`. -/
theorem canonOn_subset (L : List ι) (k : ℕ) (A : Finset ι) : canonOn ends L k A ⊆ A := by
  intro x hx
  have h := List.mem_toFinset.1 (packing_subset_list ends _ k hx)
  exact of_decide_eq_true (List.mem_filter.1 h).2

/-- `|B(A)| ≤ k (n − 1)`. -/
theorem card_canonOn_le (L : List ι) (k : ℕ) (A : Finset ι) :
    (canonOn ends L k A).card ≤ k * (Fintype.card V - 1) := by
  exact card_packing_le ends _ k

/-- `B(A)` depends only on the endpoints of the slots of `A` and on the order of `A` in `L`. -/
theorem canonOn_congr {ends' : ι → Sym2 V} {L L' : List ι} (k : ℕ) {A : Finset ι}
    (h : ∀ i ∈ A, ends i = ends' i) (hL : L.filter (· ∈ A) = L'.filter (· ∈ A)) :
    canonOn ends L k A = canonOn ends' L' k A := by
  unfold canonOn
  rw [hL]
  refine packing_congr ends (fun i hi => h i ?_) k
  exact of_decide_eq_true (List.mem_filter.1 hi).2

/-- **Rejection is permanent** [the note, Lemma `lem:packing`]: for `T ⊆ A`, a slot of `T` outside
`B(T)` is outside `B(A)`. -/
theorem notMem_canonOn_of_subset {L : List ι} (hL : L.Nodup) (k : ℕ) {T A : Finset ι}
    (hTA : T ⊆ A) {x : ι} (hxT : x ∈ T) (hx : x ∉ canonOn ends L k T) :
    x ∉ canonOn ends L k A := by
  unfold canonOn at hx ⊢
  by_cases hxL : x ∈ L
  · have hxlT : x ∈ L.filter (· ∈ T) := List.mem_filter.2 ⟨hxL, by simpa using hxT⟩
    have hr := (mem_resid_iff ends _ k x).2 ⟨hxlT, hx⟩
    rw [filter_filter_mem hTA] at hr
    exact ((mem_resid_iff ends _ k x).1 (resid_subset_of_filter ends (hL.filter _) _ k x hr)).2
  · intro h
    exact hxL (List.mem_filter.1 (List.mem_toFinset.1 (packing_subset_list ends _ k h))).1

-- The hypothesis `L.Nodup` is not needed here; it is kept for uniformity with the other lemmas.
set_option linter.unusedVariables false in
/-- **Deleting slots outside the packing preserves it**: `B(A) ⊆ A' ⊆ A` implies
`B(A') = B(A)`. (This holds for every list `L`.) -/
theorem canonOn_eq_of_subset {L : List ι} (hL : L.Nodup) (k : ℕ) {A A' : Finset ι}
    (h₁ : canonOn ends L k A ⊆ A') (h₂ : A' ⊆ A) : canonOn ends L k A' = canonOn ends L k A := by
  unfold canonOn at h₁ ⊢
  rw [filter_filter_mem h₂]
  set lA := L.filter (· ∈ A) with hlA
  have hrej : ∀ j < k, ∀ x ∈ resid ends lA j, decide (x ∈ A') = false →
      x ∉ kruskal ends (resid ends lA j) := by
    intro j hj x _ hxA' hxk
    have hx : x ∈ packing ends lA k := mem_biUnion.2 ⟨j, mem_range.2 hj, hxk⟩
    simp only [decide_eq_false_iff_not] at hxA'
    exact hxA' (h₁ hx)
  have key : ∀ j, j ≤ k →
      resid ends (lA.filter (· ∈ A')) j = (resid ends lA j).filter (· ∈ A') := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hk : kruskal ends ((resid ends lA j).filter (· ∈ A')) =
          kruskal ends (resid ends lA j) :=
        kruskal_filter_eq ends _ _ (hrej j (by omega))
      rw [resid, resid, ih', hk, List.filter_filter, List.filter_filter]
      refine List.filter_congr fun y _ => ?_
      exact Bool.and_comm _ _
  unfold packing forest
  refine biUnion_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [key j hj'.le]
  exact kruskal_filter_eq ends _ _ (hrej j hj')

-- The hypothesis `e ∉ T` of the note is not needed here; it is kept as in the note.
set_option linter.unusedVariables false in
/-- **The filter identity** [the note, (`eq:filter`)]: for `e ∉ T`,
`B(B(T) ∪ {e}) = B(T ∪ {e})`. (The identity holds for every `e`.) -/
theorem canonOn_insert {L : List ι} (hL : L.Nodup) (k : ℕ) {T : Finset ι} {e : ι} (he : e ∉ T) :
    canonOn ends L k (insert e (canonOn ends L k T)) = canonOn ends L k (insert e T) := by
  refine canonOn_eq_of_subset ends hL k (fun x hx => ?_)
    (insert_subset_insert e (canonOn_subset ends L k T))
  rcases eq_or_ne x e with rfl | hxe
  · exact mem_insert_self _ _
  · have hxT : x ∈ T := (mem_insert.1 (canonOn_subset ends L k _ hx)).resolve_left hxe
    refine mem_insert_of_mem ?_
    by_contra hxD
    exact notMem_canonOn_of_subset ends hL k (subset_insert e T) hxT hxD hx

/-- **Exact recovery** [the note, Lemma `lem:packing`]: for `T ⊆ A`, mark the slots `e ∈ A \ T`
with `e ∈ B(B(T) ∪ {e})`; then `B(A)` is the packing of `B(T)` together with the marked slots. -/
theorem canonOn_recover {L : List ι} (hL : L.Nodup) (k : ℕ) {T A : Finset ι} (hTA : T ⊆ A) :
    canonOn ends L k (canonOn ends L k T ∪
        (A \ T).filter fun e => e ∈ canonOn ends L k (insert e (canonOn ends L k T))) =
      canonOn ends L k A := by
  refine canonOn_eq_of_subset ends hL k (fun x hx => ?_)
    (union_subset ((canonOn_subset ends L k T).trans hTA) ((filter_subset _ _).trans sdiff_subset))
  have hxA := canonOn_subset ends L k A hx
  by_cases hxT : x ∈ T
  · refine mem_union_left _ ?_
    by_contra hxD
    exact notMem_canonOn_of_subset ends hL k hTA hxT hxD hx
  · refine mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hxA, hxT⟩, ?_⟩)
    rw [canonOn_insert ends hL k hxT]
    by_contra hxB
    exact notMem_canonOn_of_subset ends hL k (insert_subset hxA hTA) (mem_insert_self x T) hxB hx

end QuantumQueryProblems.MinimumCut.Upper.Sparsifier
