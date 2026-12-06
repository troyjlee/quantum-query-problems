import QuantumQueryProblems.FourCycle.Upper.Histories

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The extended learning graph of the four-cycle strategy

*A superlinear quantum query lower bound for four-cycle detection*, Section 8.2 ("The learning
graph") and Lemma 29 (The learning graph). The strategy of `Upper.Histories` as an extended
learning graph of Carette, Laurière and Magniez (the library's `ExtLearningGraph`, built with path
flows by `ExtLearningGraph.ofPaths` in `Upper.Dual`).

* **Vertices** (`Vtx`): the root; a row vertex `(v, D)`, reached once the positions `D` of the row
  of `v` have been read; a continuation vertex `(v, S, u, D)`, reached once the whole row of `v`
  and the pairs `{u, w}` for `w ∈ D` have been read; and a dead end after each continuation arc
  whose position is not in `S \ {u}`.
* **Arcs** (`Arc`). The row arc `(v, w)` goes from the row vertex of the positions before `w` to
  that of the positions up to `w`; the continuation arc `(v, S, u, w)` goes from the continuation
  vertex of the positions of `S \ {u}` before `w` to that of the positions up to `w` (`Arc.tail`,
  `Arc.head`). Reading no position of a row is the root, and reading no continuation position is
  the end of the row (`rowV`, `contV`). A graph crosses an arc at the query node of
  `Upper.Histories` with its own answers read before the arc (`Arc.node`).
* **Labels** (`Vtx.label`): the pairs read so far. Each arc loads its queried pair
  (`label_head`).
* **Paths** (`posPath`): a graph `H` with a pair `(v, u)` of opposite vertices of a four-cycle reads
  the row of `v` in the scan order, then the pairs `{u, w}`, `w ∈ S \ {u}`, in the scan order, up
  to the second edge. The arcs of the path are those that `H` crosses at a node of
  `PosVisits H v u` (`mem_posPath`); it is a duplicate-free chain from the root (`posPath_nodup`,
  `posPath_isChain`, `posPath_start`), and the label of its end contains the row of `v` and two
  pairs `{u, a}`, `{u, b}` with `a, b` common neighbors of `v` and `u`, so every graph without a
  four-cycle differs from `H` there (`posPath_cert`).
* Two graphs that agree on the label of the tail of an arc cross it at the same node and visit
  that node together (`node_eq_and_negVisits_iff_of_agree`): the weights in `Upper.Dual` depend on
  an input only through its answers on the label of the head, and this gives their consistency.
-/

namespace QuantumQueryProblems.FourCycle.Upper

open QuantumQueryComplexity Finset Lower

variable {N : ℕ}

/-! ## Lists sorted by a key -/

section Sorted

variable {α β : Type} [LinearOrder β] {key : α → β}

/-- In a list sorted strictly by a key, the key order of two members is their order in the
list. -/
theorem key_lt_iff_of_sorted {F : List α} (hF : F.Pairwise fun a b => key a < key b) {i j : ℕ}
    (hi : i < F.length) (hj : j < F.length) : key F[i] < key F[j] ↔ i < j := by
  rw [List.pairwise_iff_getElem] at hF
  constructor
  · intro h
    by_contra hji
    rcases lt_or_eq_of_le (not_lt.mp hji) with hlt | heq
    · exact lt_asymm h (hF j i hj hi hlt)
    · subst heq
      exact lt_irrefl _ h
  · exact hF i j hi hj

/-- **Consecutive members of a filtered sorted list**: both satisfy the filter, they are in key
order, and no member of the list satisfying the filter lies strictly between them. -/
theorem isChain_filter_of_sorted (Q : α → Bool) {l : List α}
    (hl : l.Pairwise fun a b => key a < key b) :
    (l.filter Q).IsChain fun a b => Q a = true ∧ Q b = true ∧ key a < key b ∧
      ∀ c ∈ l, Q c = true → ¬ (key a < key c ∧ key c < key b) := by
  have hF : (l.filter Q).Pairwise fun a b => key a < key b := hl.filter Q
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i < (l.filter Q).length := by omega
  refine ⟨(List.mem_filter.mp (List.getElem_mem hi')).2,
    (List.mem_filter.mp (List.getElem_mem hi)).2,
    (key_lt_iff_of_sorted hF hi' hi).mpr (by omega), ?_⟩
  rintro c hc hQ ⟨h1, h2⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_filter.mpr ⟨hc, hQ⟩)
  have := (key_lt_iff_of_sorted hF hi' hj).mp h1
  have := (key_lt_iff_of_sorted hF hj hi).mp h2
  omega

/-- The first member of a sorted list has the least key. -/
theorem key_head_le {F : List α} (hF : F.Pairwise fun a b => key a < key b) {a c : α}
    (ha : a ∈ F.head?) (hc : c ∈ F) : key a ≤ key c := by
  cases F with
  | nil => simp at ha
  | cons x F =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
    subst ha
    rcases List.mem_cons.mp hc with rfl | hc
    · exact le_rfl
    · exact (List.rel_of_pairwise_cons hF hc).le

/-- The last member of a sorted list has the greatest key. -/
theorem key_le_getLast {F : List α} (hF : F.Pairwise fun a b => key a < key b) {b c : α}
    (hb : b ∈ F.getLast?) (hc : c ∈ F) : key c ≤ key b := by
  have hne : F ≠ [] := List.ne_nil_of_mem hc
  rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hb
  subst hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  rw [List.getLast_eq_getElem]
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hlt | heq
  · exact ((key_lt_iff_of_sorted hF hj (by omega)).mpr hlt).le
  · simp only [heq, le_refl]

end Sorted

/-! ## The scan order -/

/-- The vertices of `Fin N` in the scan order `idxRank`. -/
noncomputable def scanList : List (Fin N) :=
  List.ofFn fun k : Fin (Fintype.card (Fin N)) => (Fintype.equivFin (Fin N)).symm k

theorem mem_scanList (w : Fin N) : w ∈ scanList := by
  rw [scanList, List.mem_ofFn]
  exact ⟨Fintype.equivFin (Fin N) w, by simp⟩

theorem scanList_sorted :
    (scanList : List (Fin N)).Pairwise fun a b => idxRank a < idxRank b := by
  rw [scanList, List.pairwise_ofFn]
  intro i j hij
  simpa [idxRank] using hij

theorem scanList_nodup : (scanList : List (Fin N)).Nodup :=
  scanList_sorted.imp fun h hab => by subst hab; exact lt_irrefl _ h

/-- The positions read before `w` in the scan order. -/
noncomputable def before (w : Fin N) : Finset (Fin N) :=
  univ.filter fun w' => idxRank w' < idxRank w

/-- The positions read up to `w`. -/
noncomputable def upto (w : Fin N) : Finset (Fin N) :=
  univ.filter fun w' => idxRank w' ≤ idxRank w

theorem filter_le_eq_insert {T : Finset (Fin N)} {w : Fin N} (hw : w ∈ T) :
    T.filter (fun w' => idxRank w' ≤ idxRank w)
      = insert w (T.filter fun w' => idxRank w' < idxRank w) := by
  ext w'
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨hT, h⟩
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inr ⟨hT, h⟩
    · exact Or.inl (idxRank_inj h)
  · rintro (rfl | ⟨hT, h⟩)
    · exact ⟨hw, le_rfl⟩
    · exact ⟨hT, h.le⟩

theorem upto_eq_insert (w : Fin N) : upto w = insert w (before w) := by
  simpa [upto, before] using filter_le_eq_insert (T := univ) (mem_univ w)

/-! ## Arcs -/

/-- **The arcs** of the learning graph: the row arc `(v, w)` queries `{v, w}`, and the
continuation arc `(v, S, u, w)` queries `{u, w}`. A query node of `Upper.Histories` is an arc
together with the answers read before it. -/
abbrev Arc (N : ℕ) : Type := (Fin N × Fin N) ⊕ (Fin N × Finset (Fin N) × Fin N × Fin N)

/-- **The pair an arc queries.** -/
def Arc.edge : Arc N → Sym2 (Fin N)
  | .inl ⟨v, w⟩ => s(v, w)
  | .inr ⟨_, _, u, w⟩ => s(u, w)

/-- The arc of a query node: its answers forgotten. -/
def Node.arc : Node N → Arc N
  | .inl ⟨v, w, _⟩ => .inl (v, w)
  | .inr ⟨v, S, u, w, _⟩ => .inr (v, S, u, w)

/-- **The node at which a graph crosses an arc**: the arc with the answers of the graph read
before it. -/
noncomputable def Arc.node (G : SimpleGraph (Fin N)) : Arc N → Node N
  | .inl ⟨v, w⟩ => .inl (v, w, prefixOf (rowOf G v) w)
  | .inr ⟨v, S, u, w⟩ => .inr (v, S, u, w, prefixOf (maskRow G S u) w)

theorem Arc.arc_node (G : SimpleGraph (Fin N)) (a : Arc N) : (a.node G).arc = a := by
  rcases a with ⟨v, w⟩ | ⟨v, S, u, w⟩ <;> rfl

theorem Arc.edge_node (G : SimpleGraph (Fin N)) (a : Arc N) : (a.node G).edge = a.edge := by
  rcases a with ⟨v, w⟩ | ⟨v, S, u, w⟩ <;> rfl

theorem Arc.node_injective (G : SimpleGraph (Fin N)) : Function.Injective (Arc.node G) :=
  fun a b h => by rw [← a.arc_node G, h, b.arc_node G]

/-- A node that a graph visits is the node at which it crosses the node's arc. -/
theorem node_arc_of_negVisits {G : SimpleGraph (Fin N)} {q : Node N} (h : NegVisits G q) :
    q.arc.node G = q := by
  rcases q with ⟨v, w, p⟩ | ⟨v, S, u, w, p⟩
  · change Sum.inl (v, w, prefixOf (rowOf G v) w) = Sum.inl (v, w, p)
    rw [show p = _ from h]
  · change Sum.inr (v, S, u, w, prefixOf (maskRow G S u) w) = Sum.inr (v, S, u, w, p)
    rw [h.2.2.2.1]

/-! ## Vertices, tails, heads and labels -/

/-- **The vertices** of the learning graph. -/
inductive Vtx (N : ℕ) : Type
  /-- The root: nothing has been read. -/
  | root
  /-- The positions `D` of the row of `v` have been read. -/
  | row (v : Fin N) (D : Finset (Fin N))
  /-- The row of `v` and the pairs `{u, w}`, `w ∈ D`, have been read, for the neighborhood
  `S`. -/
  | cont (v : Fin N) (S : Finset (Fin N)) (u : Fin N) (D : Finset (Fin N))
  /-- A dead end after a continuation arc whose position is not in `S \ {u}` (no graph crosses
  such an arc at a node it visits). -/
  | dead (a : Arc N)
  deriving DecidableEq, Fintype

/-- The row vertex of the positions `D`: the root if no position has been read. -/
def rowV (v : Fin N) (D : Finset (Fin N)) : Vtx N := if D = ∅ then .root else .row v D

/-- The continuation vertex of the positions `D`: the end of the row if no position has been
read. -/
def contV (v : Fin N) (S : Finset (Fin N)) (u : Fin N) (D : Finset (Fin N)) : Vtx N :=
  if D = ∅ then .row v univ else .cont v S u D

/-- **The tail of an arc**: the vertex before its query. -/
noncomputable def Arc.tail : Arc N → Vtx N
  | .inl ⟨v, w⟩ => rowV v (before w)
  | .inr ⟨v, S, u, w⟩ => contV v S u ((S.erase u).filter fun w' => idxRank w' < idxRank w)

/-- **The head of an arc**: the vertex after its query (a dead end for a continuation arc whose
position is not in `S \ {u}`). -/
noncomputable def Arc.head : Arc N → Vtx N
  | .inl ⟨v, w⟩ => .row v (upto w)
  | .inr ⟨v, S, u, w⟩ =>
    if w ∈ S.erase u then .cont v S u ((S.erase u).filter fun w' => idxRank w' ≤ idxRank w)
    else .dead (.inr ⟨v, S, u, w⟩)

/-- The pairs `{v, w}`, `w ∈ D`. -/
noncomputable def rowLabel (v : Fin N) (D : Finset (Fin N)) : Finset (Sym2 (Fin N)) :=
  D.image fun w => s(v, w)

/-- The row of `v` and the pairs `{u, w}`, `w ∈ D`. -/
noncomputable def contLabel (v u : Fin N) (D : Finset (Fin N)) : Finset (Sym2 (Fin N)) :=
  rowLabel v univ ∪ D.image fun w => s(u, w)

/-- The pairs read before an arc's query. -/
noncomputable def Arc.tailLabel : Arc N → Finset (Sym2 (Fin N))
  | .inl ⟨v, w⟩ => rowLabel v (before w)
  | .inr ⟨v, S, u, w⟩ => contLabel v u ((S.erase u).filter fun w' => idxRank w' < idxRank w)

/-- **The label of a vertex**: the pairs read on the way to it. -/
noncomputable def Vtx.label : Vtx N → Finset (Sym2 (Fin N))
  | .root => ∅
  | .row v D => rowLabel v D
  | .cont v _ u D => contLabel v u D
  | .dead a => insert a.edge a.tailLabel

theorem label_tail (a : Arc N) : a.tail.label = a.tailLabel := by
  rcases a with ⟨v, w⟩ | ⟨v, S, u, w⟩
  · simp only [Arc.tail, Arc.tailLabel, rowV]
    split_ifs with h
    · simp [Vtx.label, rowLabel, h]
    · rfl
  · simp only [Arc.tail, Arc.tailLabel, contV]
    split_ifs with h
    · simp [Vtx.label, contLabel, h]
    · rfl

/-- **Each arc loads its queried pair.** -/
theorem label_head (a : Arc N) : a.head.label = insert a.edge a.tail.label := by
  rw [label_tail]
  rcases a with ⟨v, w⟩ | ⟨v, S, u, w⟩
  · simp only [Arc.head, Vtx.label, Arc.edge, Arc.tailLabel, rowLabel, upto_eq_insert,
      Finset.image_insert]
  · simp only [Arc.head]
    split_ifs with hw
    · simp only [Vtx.label, contLabel, Arc.edge, Arc.tailLabel]
      rw [filter_le_eq_insert hw, Finset.image_insert, Finset.union_insert]
    · rfl

/-! ## Agreement on a tail label -/

/-- **Two graphs that agree on the label of the tail of an arc cross it at the same node, and
visit that node together.** -/
theorem node_eq_and_negVisits_iff_of_agree {G H : SimpleGraph (Fin N)} {a : Arc N}
    (h : ∀ i ∈ a.tail.label, adjRead G i = adjRead H i) :
    a.node G = a.node H ∧ (NegVisits G (a.node G) ↔ NegVisits H (a.node H)) := by
  rw [label_tail] at h
  rcases a with ⟨v, w⟩ | ⟨v, S, u, w⟩
  · have hpre : prefixOf (rowOf G v) w = prefixOf (rowOf H v) w := by
      refine prefixOf_eq_iff.mpr fun w' hw' => h _ ?_
      exact Finset.mem_image.mpr ⟨w', by simp [before, hw'], rfl⟩
    simp only [Arc.node, NegVisits, hpre, true_and]
  · have hrow : rowOf G v = rowOf H v := funext fun w' =>
      h _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w', mem_univ _, rfl⟩))
    have hS : nbrs G v = nbrs H v := nbrs_eq_of_rowOf_eq hrow
    have hpre : prefixOf (maskRow G S u) w = prefixOf (maskRow H S u) w := by
      refine prefixOf_eq_iff.mpr fun w' hw' => ?_
      by_cases hT : w' ∈ S.erase u
      · rw [maskRow_of_mem hT, maskRow_of_mem hT]
        exact h _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨w', Finset.mem_filter.mpr ⟨hT, hw'⟩, rfl⟩))
      · rw [maskRow_of_not_mem hT, maskRow_of_not_mem hT]
    simp only [Arc.node, NegVisits, hS, hpre, onesBefore_eq_of_prefixOf_eq hpre, true_and]

/-- A node on the path of a pair of opposite vertices is visited by the graph. -/
theorem negVisits_of_posVisits {H : SimpleGraph (Fin N)} {v u : Fin N} (huv : u ≠ v)
    {q : Node N} (hq : PosVisits H v u q) : NegVisits H q := by
  rcases q with ⟨v', w, p⟩ | ⟨v', S, u', w, p⟩
  · exact hq.2
  · obtain ⟨rfl, rfl, hS, hw, hp, hlt⟩ := hq
    exact ⟨hS, huv, hw, hp, hlt⟩

/-! ## The path of a positive graph -/

/-- The positions of the continuation for `(v, u)` that the path reads: those of `S \ {u}` with
fewer than two earlier edges, in the scan order. -/
noncomputable def contList (H : SimpleGraph (Fin N)) (v u : Fin N) : List (Fin N) :=
  scanList.filter fun w =>
    decide (w ∈ (nbrs H v).erase u ∧ onesBefore (maskRow H (nbrs H v) u) w < 2)

theorem mem_contList {H : SimpleGraph (Fin N)} {v u w : Fin N} :
    w ∈ contList H v u ↔
      w ∈ (nbrs H v).erase u ∧ onesBefore (maskRow H (nbrs H v) u) w < 2 := by
  simp [contList, mem_scanList]

/-- **The path of `H` for the pair `(v, u)`**: the row of `v`, then the continuation for `u` up
to its second edge. -/
noncomputable def posPath (H : SimpleGraph (Fin N)) (v u : Fin N) : List (Arc N) :=
  scanList.map (fun w => (.inl (v, w) : Arc N)) ++
    (contList H v u).map fun w => .inr (v, nbrs H v, u, w)

/-- The arcs of the path are those that `H` crosses at a node of the path of `(v, u)`. -/
theorem mem_posPath {H : SimpleGraph (Fin N)} {v u : Fin N} {a : Arc N} :
    a ∈ posPath H v u ↔ PosVisits H v u (a.node H) := by
  rcases a with ⟨v', w⟩ | ⟨v', S, u', w⟩
  · simp only [posPath, List.mem_append, List.mem_map, Sum.inl.injEq, Prod.mk.injEq,
      reduceCtorEq, and_false, exists_false, or_false, PosVisits, Arc.node, and_true]
    constructor
    · rintro ⟨w', -, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨w, mem_scanList w, rfl, rfl⟩
  · simp only [posPath, List.mem_append, List.mem_map, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq, and_false, exists_false, false_or, PosVisits, Arc.node, true_and]
    constructor
    · rintro ⟨w', hw', rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, mem_contList.mp hw'⟩
    · rintro ⟨rfl, rfl, rfl, hw⟩
      exact ⟨w, mem_contList.mpr hw, rfl, rfl, rfl, rfl⟩

theorem posPath_nodup (H : SimpleGraph (Fin N)) (v u : Fin N) : (posPath H v u).Nodup := by
  rw [posPath, List.nodup_append]
  refine ⟨scanList_nodup.map fun a b h => by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2,
    (scanList_nodup.filter _).map fun a b h => by
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.2.2, ?_⟩
  intro a ha b hb hab
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr hab

theorem posPath_ne_nil (H : SimpleGraph (Fin N)) (v u : Fin N) : posPath H v u ≠ [] := by
  rw [posPath]
  exact List.append_ne_nil_of_left_ne_nil
    (by simpa using List.ne_nil_of_mem (mem_scanList v)) _

/-- The edges before a position are at most those before a later one. -/
theorem onesBefore_mono (r : Fin N → Bool) {w w' : Fin N} (h : idxRank w ≤ idxRank w') :
    onesBefore r w ≤ onesBefore r w' := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 h, hx.2⟩

/-- No position of the continuation before the first one read. -/
theorem filter_lt_contList_head {H : SimpleGraph (Fin N)} {v u w : Fin N}
    (hw : w ∈ (contList H v u).head?) :
    ((nbrs H v).erase u).filter (fun w' => idxRank w' < idxRank w) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
  obtain ⟨hcT, hcw⟩ := Finset.mem_filter.mp hc
  have hwQ := mem_contList.mp (List.mem_of_mem_head? hw)
  have hcmem : c ∈ contList H v u :=
    mem_contList.mpr ⟨hcT, lt_of_le_of_lt (onesBefore_mono _ hcw.le) hwQ.2⟩
  exact absurd hcw (not_lt.mpr (key_head_le (scanList_sorted.filter _) hw hcmem))

/-- **The path is a chain**: each arc starts where the previous one ends. -/
theorem posPath_isChain (H : SimpleGraph (Fin N)) (v u : Fin N) :
    (posPath H v u).IsChain fun e e' => e.head = e'.tail := by
  rw [posPath, List.isChain_append, List.isChain_map, List.isChain_map]
  refine ⟨?_, ?_, ?_⟩
  · -- consecutive row nodes
    have hc := isChain_filter_of_sorted (fun _ => true) (scanList_sorted (N := N))
    rw [List.filter_true] at hc
    refine hc.imp fun w w' h => ?_
    obtain ⟨-, -, hlt, hbet⟩ := h
    have hne : before w' ≠ ∅ := Finset.ne_empty_of_mem (a := w) (by simp [before, hlt])
    have heq : upto w = before w' := by
      ext c
      simp only [upto, before, mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => lt_of_le_of_lt h hlt
      · intro h
        by_contra h'
        exact hbet c (mem_scanList c) rfl ⟨not_le.mp h', h⟩
    simp only [Arc.head, Arc.tail, rowV, hne, ite_false, heq]
  · -- consecutive continuation nodes
    refine (isChain_filter_of_sorted _ (scanList_sorted (N := N))).imp fun w w' h => ?_
    obtain ⟨hQw, hQw', hlt, hbet⟩ := h
    simp only [decide_eq_true_eq] at hQw hQw'
    have hne : ((nbrs H v).erase u).filter (fun c => idxRank c < idxRank w') ≠ ∅ :=
      Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨hQw.1, hlt⟩)
    have heq : ((nbrs H v).erase u).filter (fun c => idxRank c ≤ idxRank w)
        = ((nbrs H v).erase u).filter (fun c => idxRank c < idxRank w') := by
      ext c
      simp only [mem_filter]
      constructor
      · exact fun ⟨hc, h⟩ => ⟨hc, lt_of_le_of_lt h hlt⟩
      · rintro ⟨hc, h⟩
        refine ⟨hc, ?_⟩
        by_contra h'
        exact hbet c (mem_scanList c)
          (decide_eq_true ⟨hc, lt_of_le_of_lt (onesBefore_mono _ h.le) hQw'.2⟩)
          ⟨not_le.mp h', h⟩
    simp only [Arc.head, Arc.tail, contV, hQw.1, ite_true, hne, ite_false, heq]
  · -- from the end of the row to the continuation
    intro x hx y hy
    rw [List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hx
    rw [List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hy
    obtain ⟨wl, hwl, rfl⟩ := hx
    obtain ⟨wf, hwf, rfl⟩ := hy
    have hupto : upto wl = univ := Finset.eq_univ_of_forall fun c => by
      simpa [upto] using key_le_getLast scanList_sorted hwl (mem_scanList c)
    simp only [Arc.head, Arc.tail, contV, hupto, filter_lt_contList_head hwf, ite_true]

/-- **The path starts at the root.** -/
theorem posPath_start (H : SimpleGraph (Fin N)) (v u : Fin N) :
    ∀ e ∈ (posPath H v u).head?, e.tail = Vtx.root := by
  intro e he
  obtain ⟨w, hw⟩ : ∃ w, (scanList : List (Fin N)).head? = some w :=
    ⟨_, List.head?_eq_some_head (List.ne_nil_of_mem (mem_scanList v))⟩
  rw [posPath, List.head?_append, List.head?_map, hw, Option.map_some, Option.some_or,
    Option.mem_def, Option.some.injEq] at he
  subst he
  have hb : before w = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
    simp only [before, mem_filter, mem_univ, true_and] at hc
    exact absurd hc (not_lt.mpr (key_head_le scanList_sorted (Option.mem_def.mpr hw)
      (mem_scanList c)))
  simp [Arc.tail, rowV, hb]

/-- The continuation of a pair of opposite vertices reads at least one position. -/
theorem contList_ne_nil {H : SimpleGraph (Fin N)} {v u : Fin N} (hp : IsPosPair H v u) :
    contList H v u ≠ [] := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hp.2)
  have hc' := Finset.mem_inter.mp hc
  have hcu : c ≠ u := fun h => by
    have := mem_nbrs.mp hc'.2
    rw [h] at this
    exact this.ne rfl
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image (((nbrs H v).erase u) ∩ nbrs H u) idxRank
    ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hcu, hc'.1⟩, hc'.2⟩⟩
  have hc₀' := Finset.mem_inter.mp hc₀
  have hzero : onesBefore (maskRow H (nbrs H v) u) c₀ = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w hw => ?_)
    simp only [mem_filter, mem_univ, true_and] at hw
    have hwmem : w ∈ univ.filter (fun w => maskRow H (nbrs H v) u w = true) := by simp [hw.2]
    rw [filter_maskRow] at hwmem
    have hwu : w ≠ u := fun h => by
      have := mem_nbrs.mp (Finset.mem_inter.mp hwmem).2
      rw [h] at this
      exact this.ne rfl
    have := hmin w (Finset.mem_inter.mpr
      ⟨Finset.mem_erase.mpr ⟨hwu, (Finset.mem_inter.mp hwmem).1⟩, (Finset.mem_inter.mp hwmem).2⟩)
    exact absurd hw.1 (not_lt.mpr this)
  exact List.ne_nil_of_mem (mem_contList.mpr ⟨hc₀'.1, by omega⟩)

/-- **The end of the path certifies a four-cycle**: a graph without a four-cycle differs from `H`
on the label of the end of the path of a pair of opposite vertices. -/
theorem posPath_cert {G H : SimpleGraph (Fin N)} (hG : ¬ HasFourCycle G) {v u : Fin N}
    (hp : IsPosPair H v u) :
    ∀ e ∈ (posPath H v u).getLast?, ∃ i ∈ e.head.label, adjRead H i ≠ adjRead G i := by
  intro e he
  obtain ⟨wl, hwl⟩ : ∃ wl, (contList H v u).getLast? = some wl :=
    ⟨_, List.getLast?_eq_some_getLast (contList_ne_nil hp)⟩
  rw [posPath, List.getLast?_append, List.getLast?_map, hwl, Option.map_some, Option.some_or,
    Option.mem_def, Option.some.injEq] at he
  subst he
  have hwlQ := mem_contList.mp (List.mem_of_mem_getLast? (Option.mem_def.mpr hwl))
  set S := nbrs H v
  set T := S.erase u
  set D := T.filter fun w' => idxRank w' ≤ idxRank wl
  -- the label of the end
  have hlabel : (Arc.head (.inr (v, S, u, wl)) : Vtx N).label
      = contLabel v u D := by
    simp [Arc.head, hwlQ.1, Vtx.label, D, T]
  rw [hlabel]
  by_contra hagree
  push Not at hagree
  -- the rows of `v` agree, so `G` has the same neighborhood of `v`
  have hrow : rowOf H v = rowOf G v := funext fun w' =>
    hagree _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w', mem_univ _, rfl⟩))
  have hS : nbrs G v = S := (nbrs_eq_of_rowOf_eq hrow).symm
  -- at least two common neighbors of `v` and `u` are read
  have htwo : 1 < #(D ∩ nbrs H u) := by
    by_contra hle
    push Not at hle
    have hO : 1 < #(T ∩ nbrs H u) := by
      refine lt_of_lt_of_le hp.2 (Finset.card_le_card fun c hc => ?_)
      have hc' := Finset.mem_inter.mp hc
      have hcu : c ≠ u := fun h => by
        have := mem_nbrs.mp hc'.2
        rw [h] at this
        exact this.ne rfl
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hcu, hc'.1⟩, hc'.2⟩
    obtain ⟨c, hc⟩ : ((T ∩ nbrs H u).filter fun c => ¬ idxRank c ≤ idxRank wl).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : T ∩ nbrs H u ⊆ D ∩ nbrs H u := by
        intro c hc
        have hc' := Finset.mem_inter.mp hc
        by_contra hnot
        have : c ∈ (T ∩ nbrs H u).filter fun c => ¬ idxRank c ≤ idxRank wl :=
          Finset.mem_filter.mpr ⟨hc, fun hle => hnot (Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨hc'.1, hle⟩, hc'.2⟩)⟩
        rw [hempty] at this
        exact Finset.notMem_empty c this
      exact absurd (lt_of_lt_of_le hO (Finset.card_le_card hsub)) (not_lt.mpr hle)
    obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image _ idxRank ⟨c, hc⟩
    obtain ⟨hc₀O, hc₀late⟩ := Finset.mem_filter.mp hc₀
    -- the position `c₀` has fewer than two earlier edges, so the path reads it
    have hob : onesBefore (maskRow H S u) c₀ < 2 := by
      refine lt_of_le_of_lt (Finset.card_le_card fun w hw => ?_) (Nat.lt_succ_of_le hle)
      simp only [mem_filter, mem_univ, true_and] at hw
      have hwmem : w ∈ univ.filter (fun w => maskRow H S u w = true) := by simp [hw.2]
      rw [filter_maskRow] at hwmem
      have hw' := Finset.mem_inter.mp hwmem
      have hwu : w ≠ u := fun h => by
        have := mem_nbrs.mp hw'.2
        rw [h] at this
        exact this.ne rfl
      have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hwu, hw'.1⟩
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hwT, ?_⟩, hw'.2⟩
      by_contra hlate
      exact absurd hw.1 (not_lt.mpr (hmin w (Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨hwT, hw'.2⟩, hlate⟩)))
    have hc₀mem : c₀ ∈ contList H v u := mem_contList.mpr ⟨(Finset.mem_inter.mp hc₀O).1, hob⟩
    exact hc₀late (key_le_getLast (scanList_sorted.filter _) (Option.mem_def.mpr hwl) hc₀mem)
  -- they are common neighbors in `G` too
  have hsub : D ∩ nbrs H u ⊆ nbrs G v ∩ nbrs G u := by
    intro c hc
    have hc' := Finset.mem_inter.mp hc
    have hcT := (Finset.mem_filter.mp hc'.1).1
    refine Finset.mem_inter.mpr ⟨hS ▸ (Finset.mem_erase.mp hcT).2, ?_⟩
    have hadj : adjRead H s(u, c) = adjRead G s(u, c) :=
      hagree _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc'.1, rfl⟩))
    have hH : rowOf H u c = true := (rowOf_eq_true_iff_mem).mpr hc'.2
    exact rowOf_eq_true_iff_mem.mp (by rw [← hH]; exact hadj.symm)
  exact absurd (card_inter_nbrs_le_one hG hp.1)
    (not_le.mpr (lt_of_lt_of_le htwo (Finset.card_le_card hsub)))

end QuantumQueryProblems.FourCycle.Upper
