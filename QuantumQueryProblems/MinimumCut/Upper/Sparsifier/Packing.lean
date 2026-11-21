import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Projection
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The canonical forest packing: milestone 3 of the sparsifier plan, first part

The forests of the half-sampling proof (`docs/minimum-cut/CUT_SPARSIFIER_PLAN.md`, milestone 3;
the note `quantum-cut-sparsification.tex`, Section "The algorithm"). The slots of the active graph
are listed in **priority order** `l` (in the algorithm: decreasing weight, ties broken by slot
index). Kruskal's greedy rule scans `l` and accepts a slot unless its endpoints are already joined
by accepted slots (`kruskal`); a slot is accepted at most once, so the accepted set is a forest of
at most `n − 1` slots (`card_kruskal_le`), and it joins the endpoints of every scanned slot
(`spans_kruskal`). The packing takes `k` such forests in turn, each on the slots left by the
previous ones (`resid`, `forest`, `packing`):

* the forests are pairwise disjoint (`disjoint_forest`) and the packing has at most `k (n − 1)`
  slots (`card_packing_le`);
* every residual slot, outside the packing, has its endpoints joined in every forest
  (`spans_forest_of_notMem_packing`);
* on a prefix of `l` the packing is the packing of `l` cut to the prefix (`forest_take`,
  `packing_take`). In the algorithm the slots of weight at least `t` form a prefix, so the
  residual slots of weight at least `t` are joined in every forest through slots of weight at
  least `t` (`packing_threshold_reachable`), the threshold property of the weighted argument.

Together with milestone 1 (`Projection.lean`), the cuts of the active graph crossing between `jk`
and `(j + 1) k − 1` slots have at most `k nʲ` projections on the residual slots
(`card_cutProjections_packing_le`), and cuts crossing fewer than `k` slots cross no residual slot
(`crossing_resid_eq_empty`), for the whole list and for every prefix.

The insertion and filtering properties of milestone 3 (`B(T ∪ {e}) = B(B(T) ∪ {e})`), used by
the learning algorithm of milestone 5, are in `Filter.lean`.
-/

namespace QuantumQueryProblems.MinimumCut.Upper.Sparsifier

open Finset

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
variable (ends : ι → Sym2 V)

/-- **One step of Kruskal's rule**: accept `i` unless the accepted slots `F` already join its
endpoints. -/
noncomputable def kruskalStep (F : Finset ι) (i : ι) : Finset ι :=
  @ite _ (Spans ends F (ends i)) (Classical.propDecidable _) F (insert i F)

/-- **Kruskal's greedy forest** of the slots listed in priority order. -/
noncomputable def kruskal (l : List ι) : Finset ι :=
  l.foldl (kruskalStep ends) ∅

/-- The slots left after the first `j` forests, in priority order. -/
noncomputable def resid (l : List ι) : ℕ → List ι
  | 0 => l
  | j + 1 => (resid l j).filter fun i => decide (i ∉ kruskal ends (resid l j))

/-- **The `j`-th forest of the packing** (from `0`): Kruskal's forest of the slots left by the
first `j` forests. -/
noncomputable def forest (l : List ι) (j : ℕ) : Finset ι :=
  kruskal ends (resid ends l j)

/-- **The canonical packing** of `k` forests, `𝓕_k` in the note. -/
noncomputable def packing (l : List ι) (k : ℕ) : Finset ι :=
  (range k).biUnion (forest ends l)

/-! ## Helpers -/

section Helpers

variable {ends}

/-- The slot graph is monotone in the set of slots. -/
theorem slotGraph_mono {F G : Finset ι} (h : F ⊆ G) :
    slotGraph ends F ≤ slotGraph ends G :=
  SimpleGraph.fromEdgeSet_mono fun _ ⟨i, hi, he⟩ => ⟨i, h hi, he⟩

/-- Spanning is monotone in the set of slots. -/
theorem spans_mono {F G : Finset ι} {e : Sym2 V} (h : F ⊆ G) (hF : Spans ends F e) :
    Spans ends G e :=
  fun u v huv => (hF u v huv).mono (slotGraph_mono h)

/-- A slot of `F` is spanned by `F`. -/
theorem spans_of_mem {F : Finset ι} {i : ι} (hi : i ∈ F) : Spans ends F (ends i) := by
  intro u v huv
  by_cases h : u = v
  · subst h
    exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨i, hi, huv⟩, h⟩)

/-- A spanned slot is rejected. -/
theorem kruskalStep_of_spans {F : Finset ι} {i : ι} (h : Spans ends F (ends i)) :
    kruskalStep ends F i = F := by
  simp [kruskalStep, h]

/-- A slot that is not spanned is accepted. -/
theorem kruskalStep_of_not_spans {F : Finset ι} {i : ι} (h : ¬ Spans ends F (ends i)) :
    kruskalStep ends F i = insert i F := by
  simp [kruskalStep, h]

/-- A Kruskal step only adds a slot. -/
theorem subset_kruskalStep (F : Finset ι) (i : ι) : F ⊆ kruskalStep ends F i := by
  by_cases h : Spans ends F (ends i)
  · rw [kruskalStep_of_spans h]
  · rw [kruskalStep_of_not_spans h]
    exact subset_insert i F

/-- A Kruskal step adds at most the scanned slot. -/
theorem kruskalStep_subset (F : Finset ι) (i : ι) : kruskalStep ends F i ⊆ insert i F := by
  by_cases h : Spans ends F (ends i)
  · rw [kruskalStep_of_spans h]
    exact subset_insert i F
  · rw [kruskalStep_of_not_spans h]

/-- The Kruskal scan only adds slots. -/
theorem subset_foldl : ∀ (l : List ι) (F : Finset ι), F ⊆ l.foldl (kruskalStep ends) F
  | [], _ => subset_rfl
  | i :: l, F => (subset_kruskalStep F i).trans (subset_foldl l _)

/-- The Kruskal scan adds only scanned slots. -/
theorem foldl_subset :
    ∀ (l : List ι) (F : Finset ι), l.foldl (kruskalStep ends) F ⊆ F ∪ l.toFinset
  | [], F => by simp
  | i :: l, F => by
      refine (foldl_subset l _).trans fun x hx => ?_
      rcases mem_union.1 hx with hx | hx
      · rcases mem_insert.1 (kruskalStep_subset F i hx) with rfl | hx
        · simp
        · exact mem_union_left _ hx
      · exact mem_union_right _ (by simp [List.mem_toFinset.1 hx])

/-- The Kruskal scan spans every scanned slot. -/
theorem spans_foldl :
    ∀ (l : List ι) (F : Finset ι), ∀ i ∈ l, Spans ends (l.foldl (kruskalStep ends) F) (ends i)
  | [], _, _, hi => absurd hi List.not_mem_nil
  | j :: l, F, i, hi => by
      rcases List.mem_cons.1 hi with rfl | hi
      · refine spans_mono (subset_foldl l _) ?_
        by_cases h : Spans ends F (ends i)
        · rw [kruskalStep_of_spans h]
          exact h
        · rw [kruskalStep_of_not_spans h]
          exact spans_of_mem (mem_insert_self i F)
      · exact spans_foldl l _ i hi

/-- The invariant of Kruskal's rule: an acyclic graph, one edge per slot, no loop. -/
private def KInv (F : Finset ι) : Prop :=
  (slotGraph ends F).IsAcyclic ∧ Set.InjOn ends F ∧ ∀ i ∈ F, ¬ (ends i).IsDiag

private lemma kinv_empty : KInv (ends := ends) ∅ := by
  have h : slotGraph ends (∅ : Finset ι) = ⊥ := by
    ext a b
    simp [slotGraph]
  refine ⟨?_, by simp, by simp⟩
  rw [h]
  exact SimpleGraph.isAcyclic_bot

private lemma kinv_step {F : Finset ι} (hF : KInv (ends := ends) F) (i : ι) :
    KInv (ends := ends) (kruskalStep ends F i) := by
  by_cases h : Spans ends F (ends i)
  · rw [kruskalStep_of_spans h]
    exact hF
  rw [kruskalStep_of_not_spans h]
  have h' := h
  simp only [Spans, not_forall] at h'
  obtain ⟨u, v, hu, hnr⟩ := h'
  have huv : u ≠ v := fun huv => hnr (huv ▸ SimpleGraph.Reachable.refl u)
  have hiF : i ∉ F := fun hi => h (spans_of_mem hi)
  have hne : ∀ j ∈ F, ends j ≠ ends i := fun j hj hji => h (hji ▸ spans_of_mem hj)
  refine ⟨?_, ?_, ?_⟩
  · have hset : {e | ∃ j ∈ insert i F, ends j = e} = {e | ∃ j ∈ F, ends j = e} ∪ {s(u, v)} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, mem_insert]
      constructor
      · rintro ⟨j, rfl | hj, rfl⟩
        · exact Or.inr hu
        · exact Or.inl ⟨j, hj, rfl⟩
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Or.inr hj, rfl⟩
        · exact ⟨i, Or.inl rfl, hu⟩
    have hG : slotGraph ends (insert i F) = slotGraph ends F ⊔ SimpleGraph.edge u v := by
      rw [slotGraph, hset, SimpleGraph.fromEdgeSet_union]
      rfl
    rw [hG]
    exact SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hnr hF.1
  · rw [coe_insert, Set.injOn_insert (by simpa using hiF)]
    refine ⟨hF.2.1, ?_⟩
    rintro ⟨j, hj, hji⟩
    exact hne j hj hji
  · intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · rw [hu, Sym2.mk_isDiag_iff]
      exact huv
    · exact hF.2.2 j hj

private lemma kinv_foldl :
    ∀ (l : List ι) (F : Finset ι), KInv (ends := ends) F →
      KInv (ends := ends) (l.foldl (kruskalStep ends) F)
  | [], _, h => h
  | i :: l, _, h => kinv_foldl l _ (kinv_step h i)

/-- Every finite forest has at most `n − 1` edges. -/
private lemma forest_card_le' (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e _ => by
      induction e using Sym2.ind with
      | _ a b => exact isEmptyElim a
    rw [this, card_empty]
    exact Nat.zero_le _
  · obtain ⟨T, hGT, -, hT⟩ :=
      (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hG
    have hc := hT.card_edgeFinset
    have hm := card_le_card (SimpleGraph.edgeFinset_mono hGT)
    omega

private lemma card_le_of_kinv {F : Finset ι} (h : KInv (ends := ends) F) :
    F.card ≤ Fintype.card V - 1 := by
  classical
  have hedge : (slotGraph ends F).edgeFinset = F.image ends := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, slotGraph, SimpleGraph.edgeSet_fromEdgeSet, mem_image]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, -⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, h.2.2 i hi⟩
  rw [← card_image_of_injOn h.2.1, ← hedge]
  exact forest_card_le' _ h.1

/-- Membership in the residual list. -/
theorem mem_resid (l : List ι) :
    ∀ (j : ℕ) (i : ι), i ∈ resid ends l j ↔ i ∈ l ∧ ∀ j' < j, i ∉ forest ends l j'
  | 0, i => by simp [resid]
  | j + 1, i => by
      rw [resid, List.mem_filter, mem_resid l j i, decide_eq_true_iff]
      constructor
      · rintro ⟨⟨hl, hj⟩, hk⟩
        refine ⟨hl, fun j' hj' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
        · exact hj j' hj'
        · exact hk
      · rintro ⟨hl, hj⟩
        exact ⟨⟨hl, fun j' hj' => hj j' (Nat.lt_succ_of_lt hj')⟩, hj j (Nat.lt_succ_self j)⟩

/-- The residual list is a sublist. -/
theorem resid_sublist (l : List ι) : ∀ j, (resid ends l j).Sublist l
  | 0 => List.Sublist.refl l
  | j + 1 => List.filter_sublist.trans (resid_sublist l j)

end Helpers

/-! ## Kruskal's forest -/

theorem kruskal_subset (l : List ι) : kruskal ends l ⊆ l.toFinset := by
  simpa [kruskal] using foldl_subset (ends := ends) l ∅

/-- **A Kruskal forest has at most `n − 1` slots.** -/
theorem card_kruskal_le (l : List ι) : (kruskal ends l).card ≤ Fintype.card V - 1 := by
  exact card_le_of_kinv (kinv_foldl l ∅ kinv_empty)

/-- **Kruskal's forest joins the endpoints of every scanned slot.** -/
theorem spans_kruskal (l : List ι) : ∀ i ∈ l, Spans ends (kruskal ends l) (ends i) := by
  exact spans_foldl l ∅

/-- **Kruskal's forest of a prefix is the forest of the whole list cut to the prefix.** -/
theorem kruskal_append_inter (p r : List ι) (hnd : (p ++ r).Nodup) :
    kruskal ends (p ++ r) ∩ p.toFinset = kruskal ends p := by
  have hd : ∀ x ∈ p, x ∉ r := fun x hx hxr =>
    (List.nodup_append.1 hnd).2.2 x hx x hxr rfl
  rw [kruskal, kruskal, List.foldl_append]
  set A := p.foldl (kruskalStep ends) ∅
  have hA : A ⊆ p.toFinset := by simpa using foldl_subset (ends := ends) p ∅
  ext x
  simp only [mem_inter]
  constructor
  · rintro ⟨hx, hxp⟩
    rcases mem_union.1 (foldl_subset r A hx) with hx | hx
    · exact hx
    · exact absurd (List.mem_toFinset.1 hx) (hd x (List.mem_toFinset.1 hxp))
  · intro hx
    exact ⟨subset_foldl r A hx, hA hx⟩

/-! ## The packing -/

theorem forest_subset (l : List ι) (j : ℕ) : forest ends l j ⊆ l.toFinset := by
  intro i hi
  have h := kruskal_subset ends (resid ends l j) hi
  rw [List.mem_toFinset, mem_resid] at h
  exact List.mem_toFinset.2 h.1

/-- **The forests of the packing are pairwise disjoint.** -/
theorem disjoint_forest (l : List ι) {j j' : ℕ} (h : j ≠ j') :
    Disjoint (forest ends l j) (forest ends l j') := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (forest ends l a) (forest ends l b) := by
    intro a b hab
    refine disjoint_left.2 fun x hxa hxb => ?_
    have h := kruskal_subset ends (resid ends l b) hxb
    rw [List.mem_toFinset, mem_resid] at h
    exact h.2 a hab hxa
  rcases lt_or_gt_of_ne h with h | h
  · exact key h
  · exact (key h).symm

theorem card_forest_le (l : List ι) (j : ℕ) : (forest ends l j).card ≤ Fintype.card V - 1 := by
  exact card_kruskal_le ends _

/-- **The packing has at most `k (n − 1)` slots.** -/
theorem card_packing_le (l : List ι) (k : ℕ) :
    (packing ends l k).card ≤ k * (Fintype.card V - 1) := by
  refine (card_biUnion_le).trans ?_
  calc ∑ j ∈ range k, (forest ends l j).card ≤ ∑ _j ∈ range k, (Fintype.card V - 1) :=
        sum_le_sum fun j _ => card_forest_le ends l j
    _ = k * (Fintype.card V - 1) := by rw [sum_const, card_range, smul_eq_mul]

/-- **Every residual slot is spanned by every forest.** -/
theorem spans_forest_of_notMem_packing (l : List ι) {k : ℕ} {i : ι} (hi : i ∈ l)
    (hiP : i ∉ packing ends l k) {j : ℕ} (hj : j < k) : Spans ends (forest ends l j) (ends i) := by
  have hres : i ∈ resid ends l j := by
    rw [mem_resid]
    refine ⟨hi, fun j' hj' hij => hiP ?_⟩
    exact mem_biUnion.2 ⟨j', mem_range.2 (hj'.trans hj), hij⟩
  exact spans_kruskal ends _ i hres

/-! ## Prefixes and thresholds -/

section Split

variable {ends}

/-- On a split `resid l j = resid (l.take m) j ++ s` with `s` in the rest of `l`, the forest of
`l` cut to the prefix is the forest of the prefix. -/
private lemma forest_inter_of_split {l : List ι} (hnd : l.Nodup) (m j : ℕ) {s : List ι}
    (hs : resid ends l j = resid ends (l.take m) j ++ s) (hsr : ∀ x ∈ s, x ∈ l.drop m) :
    forest ends l j ∩ (l.take m).toFinset = forest ends (l.take m) j := by
  have hd : ∀ x ∈ l.take m, x ∉ l.drop m := by
    have h := hnd
    rw [← List.take_append_drop m l] at h
    exact fun x hx hxd => (List.nodup_append.1 h).2.2 x hx x hxd rfl
  have hnd' : (resid ends (l.take m) j ++ s).Nodup := hs ▸ (resid_sublist l j).nodup hnd
  have key := kruskal_append_inter ends (resid ends (l.take m) j) s hnd'
  rw [forest, forest, hs, ← key]
  ext x
  simp only [mem_inter, List.mem_toFinset]
  refine and_congr_right fun hx => ?_
  have hx' := List.mem_toFinset.1 (kruskal_subset ends _ hx)
  rcases List.mem_append.1 hx' with ha | hs'
  · exact ⟨fun _ => ha, fun _ => ((mem_resid (l.take m) j x).1 ha).1⟩
  · exact ⟨fun ht => absurd (hsr x hs') (hd x ht),
      fun ha => ((mem_resid (l.take m) j x).1 ha).1⟩

/-- After `j` forests, the residual list of `l` is that of the prefix followed by slots of the
rest of `l`. -/
private lemma resid_split {l : List ι} (hnd : l.Nodup) (m : ℕ) :
    ∀ j, ∃ s : List ι, resid ends l j = resid ends (l.take m) j ++ s ∧ ∀ x ∈ s, x ∈ l.drop m
  | 0 => ⟨l.drop m, (List.take_append_drop m l).symm, fun _ hx => hx⟩
  | j + 1 => by
      obtain ⟨s, hs, hsr⟩ := resid_split hnd m j
      have hF := forest_inter_of_split hnd m j hs hsr
      refine ⟨s.filter fun i => decide (i ∉ kruskal ends (resid ends l j)), ?_,
        fun x hx => hsr x (List.mem_of_mem_filter hx)⟩
      have e1 : resid ends l (j + 1)
          = (resid ends l j).filter fun i => decide (i ∉ kruskal ends (resid ends l j)) := rfl
      have e2 : resid ends (l.take m) (j + 1)
          = (resid ends (l.take m) j).filter
              fun i => decide (i ∉ kruskal ends (resid ends (l.take m) j)) := rfl
      rw [e1, e2]
      set Fl := kruskal ends (resid ends l j) with hFl
      rw [hs, List.filter_append]
      congr 1
      refine List.filter_congr fun x hx => ?_
      have hxt : x ∈ l.take m := ((mem_resid (l.take m) j x).1 hx).1
      have hmem : x ∈ Fl ↔ x ∈ kruskal ends (resid ends (l.take m) j) := by
        change x ∈ forest ends l j ↔ x ∈ forest ends (l.take m) j
        rw [← hF, mem_inter, List.mem_toFinset]
        exact ⟨fun h => ⟨h, hxt⟩, fun h => h.1⟩
      simp only [hmem]

end Split

/-- **The forests of a prefix** are the forests of the whole list cut to the prefix. -/
theorem forest_take {l : List ι} (hnd : l.Nodup) (m j : ℕ) :
    forest ends (l.take m) j = forest ends l j ∩ (l.take m).toFinset := by
  obtain ⟨s, hs, hsr⟩ := resid_split (ends := ends) hnd m j
  exact (forest_inter_of_split hnd m j hs hsr).symm

theorem packing_take {l : List ι} (hnd : l.Nodup) (m k : ℕ) :
    packing ends (l.take m) k = packing ends l k ∩ (l.take m).toFinset := by
  ext x
  simp only [packing, mem_biUnion, mem_range, mem_inter, forest_take ends hnd m]
  constructor
  · rintro ⟨j, hj, hx, hxt⟩
    exact ⟨⟨j, hj, hx⟩, hxt⟩
  · rintro ⟨⟨j, hj, hx⟩, hxt⟩
    exact ⟨j, hj, hx, hxt⟩

/-- **The threshold property**: a residual slot of a prefix (in the algorithm, the slots of
weight at least `t`) has its endpoints joined in every forest through slots of the prefix. -/
theorem packing_threshold_reachable {l : List ι} (hnd : l.Nodup) (m : ℕ) {k : ℕ} {i : ι}
    (hi : i ∈ l.take m) (hiP : i ∉ packing ends l k) {j : ℕ} (hj : j < k) :
    Spans ends (forest ends l j ∩ (l.take m).toFinset) (ends i) := by
  have hiP' : i ∉ packing ends (l.take m) k := by
    rw [packing_take ends hnd]
    exact fun h => hiP (mem_inter.1 h).1
  rw [← forest_take ends hnd]
  exact spans_forest_of_notMem_packing ends (l.take m) hi hiP' hj

/-! ## Cut projections of the packing -/

/-- **Small cuts cross no residual slot**: a cut crossing fewer than `k` slots of the active set
crosses no slot outside the packing. -/
theorem crossing_resid_eq_empty (l : List ι) {k : ℕ} {S : Finset V}
    (hS : (crossing ends S l.toFinset).card < k) :
    crossing ends S (l.toFinset \ packing ends l k) = ∅ := by
  refine crossing_eq_empty_of_card_lt (fun i : Fin k => forest ends l i) ?_
    (fun i => forest_subset ends l i) ?_ hS
  · intro a b hab
    exact disjoint_forest ends l fun h => hab (Fin.ext h)
  · intro e he i
    rw [mem_sdiff, List.mem_toFinset] at he
    exact spans_forest_of_notMem_packing ends l he.1 he.2 i.2

/-- **Cut projections of the canonical packing**: for `k > 0`, the cuts crossing between `jk` and
`(j + 1) k − 1` slots of the active set have at most `k nʲ` distinct projections on the slots
outside the packing. Applied to `l.take m`, whose packing is the packing of `l` cut to the prefix
(`packing_take`), this is the count for the slots of weight at least `t`. -/
theorem card_cutProjections_packing_le (l : List ι) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    ((univ.filter fun S : Finset V =>
        j * k ≤ (crossing ends S l.toFinset).card ∧
          (crossing ends S l.toFinset).card < (j + 1) * k).image
      fun S => crossing ends S (l.toFinset \ packing ends l k)).card ≤ k * Fintype.card V ^ j := by
  refine card_cutProjections_le hk (fun i : Fin k => forest ends l i) ?_
    (fun i => card_forest_le ends l i) (fun i => forest_subset ends l i) ?_ j
  · intro a b hab
    exact disjoint_forest ends l fun h => hab (Fin.ext h)
  · intro e he i
    rw [mem_sdiff, List.mem_toFinset] at he
    exact spans_forest_of_notMem_packing ends l he.1 he.2 i.2

end QuantumQueryProblems.MinimumCut.Upper.Sparsifier
