import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone E1b of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointLegal.lean

Milestone E1b of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (module `Subgraph.Legal`) defines the
critical copies in a host, the critical count, the legal event of the working notes
(`cyclic-patterns.tex`, "At the critical planting density"), the cap witnesses as an extra family
for the laws of milestone E1a, and the legal family of minimal illegal supports. This file checks,
with every statement written out in full:

* **the general statements**: the critical copies, the count and legality in terms of `copies`;
  the two conditions of an `ExtraFamily` for the cap witnesses and their size `(L_* + 1) m`;
  legality as avoiding the cap witnesses with the copies, and as avoiding the minimal illegal
  supports; the shape and size of the minimal illegal supports; the combined identity; and the
  laws at the cap witnesses;
* **two squares sharing an edge** (`squaresSharingEdge`, milestone E0, `L_* = 2^7 = 128`): its
  critical sets are the seven single edges, the two squares and the whole pattern, so in every
  host its critical copies are the single slots, the copies of `C₄` and the copies of the pattern,
  and in `K_{n,n}` the single slots, the rectangles and the copies;
* **a small host**: in `K_{n,n}` with `n ≤ 12` the cap never binds (a slot lies in at most
  `1 + (n − 1)² ≤ 122` present critical copies when the pattern is absent), so legality is "no
  copy" and the legal family is exactly the copies;
* **the cap binds**: in `K_{n,n}` with `n ≥ 129` the input `twoRows n` made of rows `0` and `1`
  (the graph `K_{2,n}`) has no copy of the pattern (the adjacent vertices `0` and `1` of the
  pattern have three neighbours each, and one of them would need three rows), yet the slot
  `(0, 0)` lies in `n > L_*` present critical copies (itself and the `n − 1` rectangles on rows
  `0, 1` through it). So it has positive mass under the law of S1 and mass `0` under the law at
  the cap witnesses, and it contains a minimal illegal support that is a cap witness and not a
  copy. For these rows the slot needs `L_* = 128` rectangles through it besides itself, hence
  `n ≥ 129`;
* **the minimal illegal supports are fewer**: for `n ≥ 129`, the union of a copy of the pattern
  through `(0, 0)` and `L_*` present critical copies of `twoRows n` through `(0, 0)` is a cap
  witness that strictly contains a copy, so it is not a minimal illegal support. Thus
  `legalFamily` is strictly smaller than `slotCopies H ∪ capWitnesses`, and the combined identity
  is an identity of events, not of families.

The critical sets come from E0's classification, which is checked by kernel evaluation over the
numbered edges (`Subgraph.Critical`, `squares_critical_check`). The host statements are proved,
not evaluated: the copies in a host are noncomputable, criticality is decided through real
numbers, and the copy-free input on which the cap binds, `twoRows n`, needs `n ≥ 129` columns
(its slot `(0, 0)` needs `L_* = 128` rectangles on rows `0, 1` besides itself), with cap witnesses
that are unions of `129` slot sets. Cap witnesses as such exist in smaller hosts: in `K_{4,4}` the
slot `(0, 0)` lies in `136 > L_*` critical copies (itself, `9` rectangles and `126` copies of the
pattern), so the all-ones input contains cap witnesses; each contains a copy, so none is a
minimal illegal support. The statements are for a variable `n` in the stated range: with the literal
`n = 129`, elaborating the copies of `Host.square 129` exceeds Lean's default recursion depth.
-/

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density Rect rectSets mem_rectSets bipGraph card_mem_edges_fin)

/-! ## The general statements -/

section General

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

example : Lstar H = 2 ^ H.edgeFinset.card := rfl

example (P : Finset (Sym2 V)) : P ∈ critSets H ↔ Critical H P := mem_critSets

example (S : Finset ι) :
    S ∈ critCopies T H ↔ ∃ P, Critical H P ∧ S ∈ T.slotCopies (edgeGraph P) :=
  mem_critCopies

example (P : Finset (Sym2 V)) (a b : support P) :
    (edgeGraph P).Adj a b ↔ a ≠ b ∧ s(a.1, b.1) ∈ P :=
  Iff.rfl

example (S : Finset ι) (hS : S ∈ critCopies T H) : S.Nonempty ∧ S.card ≤ H.edgeFinset.card :=
  ⟨nonempty_of_mem_critCopies hS, card_le_of_mem_critCopies hS⟩

example (x : ι → Bool) (a : ι) :
    critCount T H x a = ((critCopies T H).filter fun S => a ∈ S ∧ Present S x).card := by
  rw [critCount, critCopiesAt, filter_filter]

example (x : ι → Bool) :
    Legal T H x ↔ (∀ C ∈ T.slotCopies H, ¬ Present C x) ∧ ∀ a, critCount T H x a ≤ Lstar H :=
  Iff.rfl

example (x : ι → Bool) :
    Legal T H x ↔ copies H (T.graph x) = ∅ ∧ ∀ a, critCount T H x a ≤ Lstar H :=
  legal_iff

example (x y : ι → Bool) (hx : Legal T H x) (h : ∀ i, y i = true → x i = true) : Legal T H y :=
  hx.mono h

example (hE : H.edgeFinset.Nonempty) (h : ∀ u, ∃ w, H.Adj u w) :
    T.slotCopies H ⊆ critCopies T H :=
  slotCopies_subset_critCopies hE h

/-! ### The cap witnesses -/

example (U : Finset ι) :
    U ∈ capWitnesses T H ↔
      ∃ a, ∃ 𝒮 ⊆ (critCopies T H).filter (a ∈ ·), 𝒮.card = Lstar H + 1 ∧ 𝒮.biUnion id = U :=
  mem_capWitnesses

example (U : Finset ι) (hU : U ∈ capWitnesses T H) : U.Nonempty :=
  nonempty_of_mem_capWitnesses hU

example (U : Finset ι) (hU : U ∈ capWitnesses T H) (C : Finset ι) (hC : C ∈ T.slotCopies H) :
    ¬ U ⊆ C :=
  not_subset_of_mem_capWitnesses hU hC

example (U : Finset ι) (hU : U ∈ capWitnesses T H) :
    U.card ≤ (Lstar H + 1) * H.edgeFinset.card :=
  card_le_of_mem_capWitnesses hU

example (x : ι → Bool) : Avoids (capWitnesses T H) x ↔ ∀ a, critCount T H x a ≤ Lstar H :=
  avoids_capWitnesses_iff

example : (capFamily T H).sets = capWitnesses T H := rfl

example (x : ι → Bool) : Avoids (T.slotCopies H ∪ capWitnesses T H) x ↔ Legal T H x :=
  avoids_slotCopies_union_capWitnesses_iff

/-! ### The legal family -/

example (S : Finset ι) :
    S ∈ legalFamily T H ↔
      ¬ Legal T H (fun i => decide (i ∈ S)) ∧ ∀ S' ⊂ S, Legal T H (fun i => decide (i ∈ S')) :=
  mem_legalFamily

example (x : ι → Bool) :
    Avoids (legalFamily T H) x ↔ copies H (T.graph x) = ∅ ∧ ∀ a, critCount T H x a ≤ Lstar H :=
  avoids_legalFamily_iff.trans legal_iff

example : legalFamily T H ⊆ T.slotCopies H ∪ capWitnesses T H := legalFamily_subset

example : T.slotCopies H ⊆ legalFamily T H := slotCopies_subset_legalFamily

example (S : Finset ι) (hS : S ∈ legalFamily T H) :
    S.card ≤ (Lstar H + 1) * H.edgeFinset.card :=
  card_le_of_mem_legalFamily hS

example (hE : H.edgeFinset.Nonempty) (S : Finset ι) (hS : S ∈ legalFamily T H) : S.Nonempty :=
  nonempty_of_mem_legalFamily hE hS

example (x : ι → Bool) (hx : ¬ Legal T H x) :
    ∃ S ∈ legalFamily T H, Present S x ∧ S.card ≤ (Lstar H + 1) * H.edgeFinset.card :=
  exists_witness_of_not_legal hx

/-- **The combined identity.** -/
example (x : ι → Bool) :
    Avoids (T.slotCopies H ∪ (capFamily T H).sets) x ↔ Avoids (legalFamily T H) x :=
  avoids_slotCopies_union_capFamily_iff

/-! ### The laws at the cap witnesses -/

variable (hE : H.edgeFinset.Nonempty) (q : Density)

example : (Extra.subCB T H hE (capFamily T H) q).forbidden
    = T.slotCopies H ∪ capWitnesses T H := rfl

example (x : ι → Bool) :
    0 < (Extra.negDist T H hE (capFamily T H) q).mass x ↔ Legal T H x :=
  mass_pos_negDist_capFamily_iff hE q

example (C : Finset ι) (x : ι → Bool) :
    Extra.PlantOK T H (capFamily T H) C x ↔
      UniqueCopy T H C (setC C C x) ∧ ∀ a, critCount T H (setC C C x) a ≤ Lstar H :=
  plantOK_capFamily_iff C x

example (C : T.Copy H) (y : ι → Bool) :
    0 < (Extra.posDist T H hE (capFamily T H) q C).mass y ↔
      UniqueCopy T H C.1 y ∧ ∀ a, critCount T H y a ≤ Lstar H :=
  mass_pos_posDist_capFamily_iff hE q C y

end General

/-! ## Two squares sharing an edge -/

section TwoSquares

theorem Lstar_squaresSharingEdge : Lstar squaresSharingEdge = 128 := by
  rw [Lstar, card_edgeFinset_squaresSharingEdge]
  norm_num

/-- **The critical sets of two squares sharing an edge**: the seven single edges, the two squares
and the whole pattern. -/
theorem critSets_squaresSharingEdge :
    critSets squaresSharingEdge =
      squaresSharingEdge.edgeFinset.image (fun e => {e}) ∪
        {squareA, squareB, squaresSharingEdge.edgeFinset} := by
  have hA : squareA.card = 4 := by decide
  have hB : squareB.card = 4 := by decide
  have hE := card_edgeFinset_squaresSharingEdge
  ext P
  rw [mem_critSets, mem_union, mem_image, mem_insert, mem_insert, mem_singleton]
  rcases Nat.lt_or_ge P.card 2 with h | h
  · constructor
    · intro hP
      obtain ⟨e, rfl⟩ := card_eq_one.1 (show P.card = 1 by have := hP.2.1.card_pos; omega)
      exact Or.inl ⟨e, hP.1 (mem_singleton_self e), rfl⟩
    · rintro (⟨e, he, rfl⟩ | h' | h' | h')
      · exact critical_singleton_squaresSharingEdge he
      all_goals rw [h'] at h; omega
  · rw [critical_squaresSharingEdge_iff h]
    constructor
    · exact Or.inr
    · rintro (⟨e, -, rfl⟩ | h')
      · rw [card_singleton] at h
        omega
      · exact h'

/-- The numbering of the square `0, 1, 2, 3` as the four-cycle. -/
def squareAEmb : Fin 4 ↪ Fin 6 := ⟨![0, 1, 2, 3], by decide⟩

/-- The numbering of the square `0, 1, 4, 5` as the four-cycle. -/
def squareBEmb : Fin 4 ↪ Fin 6 := ⟨![0, 1, 4, 5], by decide⟩

/-- **The graph of the square `0, 1, 2, 3` is the four-cycle.** -/
noncomputable def squareAIso : SimpleGraph.cycleGraph 4 ≃g edgeGraph squareA :=
  edgeGraphIso squareAEmb (by decide) (by decide)

/-- **The graph of the square `0, 1, 4, 5` is the four-cycle.** -/
noncomputable def squareBIso : SimpleGraph.cycleGraph 4 ≃g edgeGraph squareB :=
  edgeGraphIso squareBEmb (by decide) (by decide)

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}

/-- **The critical copies of two squares sharing an edge, in any host**: the single slots, the
copies of the four-cycle and the copies of the pattern. -/
theorem critCopies_squaresSharingEdge (T : Host ι W n) :
    critCopies T squaresSharingEdge =
      (univ.image fun i => {i}) ∪ T.slotCopies (SimpleGraph.cycleGraph 4) ∪
        T.slotCopies squaresSharingEdge := by
  have hsing : ∀ e ∈ squaresSharingEdge.edgeFinset,
      T.slotCopies (edgeGraph {e}) = univ.image fun i => {i} := fun e he =>
    T.slotCopies_edgeGraph_singleton
      (squaresSharingEdge.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he))
  have hA : T.slotCopies (edgeGraph squareA) = T.slotCopies (SimpleGraph.cycleGraph 4) :=
    (T.slotCopies_eq_of_iso squareAIso).symm
  have hB : T.slotCopies (edgeGraph squareB) = T.slotCopies (SimpleGraph.cycleGraph 4) :=
    (T.slotCopies_eq_of_iso squareBIso).symm
  have hH : T.slotCopies (edgeGraph squaresSharingEdge.edgeFinset)
      = T.slotCopies squaresSharingEdge :=
    T.slotCopies_edgeGraph_edgeFinset endpointHyp_squaresSharingEdge.noIsolated
  obtain ⟨e₀, he₀⟩ : squaresSharingEdge.edgeFinset.Nonempty := ⟨s(0, 1), by decide⟩
  ext S
  simp only [mem_critCopies, ← mem_critSets, critSets_squaresSharingEdge, mem_union, mem_image,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨P, (⟨e, he, rfl⟩ | rfl | rfl | rfl), hS⟩
    · rw [hsing e he] at hS
      exact Or.inl (Or.inl (by simpa using hS))
    · rw [hA] at hS
      exact Or.inl (Or.inr hS)
    · rw [hB] at hS
      exact Or.inl (Or.inr hS)
    · rw [hH] at hS
      exact Or.inr hS
  · rintro ((⟨i, -, rfl⟩ | h) | h)
    · refine ⟨{e₀}, Or.inl ⟨e₀, he₀, rfl⟩, ?_⟩
      rw [hsing e₀ he₀]
      exact mem_image_of_mem _ (mem_univ i)
    · exact ⟨squareA, Or.inr (Or.inl rfl), hA ▸ h⟩
    · exact ⟨squaresSharingEdge.edgeFinset, Or.inr (Or.inr (Or.inr rfl)), hH ▸ h⟩

/-- **In `K_{n,n}`**: the single slots, the rectangles and the copies of the pattern. -/
theorem critCopies_square_squaresSharingEdge (n : ℕ) :
    critCopies (Host.square n) squaresSharingEdge =
      (univ.image fun i => {i}) ∪ rectSets n ∪ (Host.square n).slotCopies squaresSharingEdge := by
  rw [critCopies_squaresSharingEdge, slotCopies_square_C4]

/-! ### A small host: the cap never binds -/

/-- **In `K_{n,n}` with `n ≤ 12` legality is "no copy"**: without a copy of the pattern, the
present critical copies through a slot are the slot and rectangles through it, at most
`1 + (n − 1)² ≤ 122 ≤ L_*`. -/
theorem legal_square_iff_of_le {n : ℕ} (hn : n ≤ 12) (x : Fin n × Fin n → Bool) :
    Legal (Host.square n) squaresSharingEdge x ↔
      ∀ C ∈ (Host.square n).slotCopies squaresSharingEdge, ¬ Present C x := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun a => ?_⟩⟩
  have hsub : (critCopiesAt (Host.square n) squaresSharingEdge a).filter (Present · x) ⊆
      insert {a} ((univ.filter fun C : Rect (Fin n) (Fin n) => a ∈ C.edges).image Rect.edges) := by
    intro S hS
    obtain ⟨hS1, hP⟩ := mem_filter.1 hS
    obtain ⟨hSc, haS⟩ := mem_critCopiesAt.1 hS1
    rw [critCopies_square_squaresSharingEdge] at hSc
    rcases mem_union.1 hSc with h' | h'
    · rcases mem_union.1 h' with h'' | h''
      · obtain ⟨i, -, rfl⟩ := mem_image.1 h''
        rw [mem_singleton.1 haS]
        exact mem_insert_self _ _
      · obtain ⟨R, rfl⟩ := (mem_rectSets _).1 h''
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, haS⟩))
    · exact absurd hP (h S h')
  have h11 : (n - 1) ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc critCount (Host.square n) squaresSharingEdge x a
      ≤ (insert {a} ((univ.filter fun C : Rect (Fin n) (Fin n) => a ∈ C.edges).image
          Rect.edges)).card := card_le_card hsub
    _ ≤ (n - 1) ^ 2 + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans
          (card_mem_edges_fin a).le) 1)
    _ ≤ Lstar squaresSharingEdge := by
        rw [Lstar_squaresSharingEdge]
        omega

/-- **In `K_{n,n}` with `n ≤ 12` the legal family is exactly the copies of the pattern.** -/
theorem legalFamily_square_of_le {n : ℕ} (hn : n ≤ 12) :
    legalFamily (Host.square n) squaresSharingEdge =
      (Host.square n).slotCopies squaresSharingEdge := by
  refine Subset.antisymm (fun S hS => ?_) slotCopies_subset_legalFamily
  obtain ⟨hill, hmin⟩ := mem_legalFamily.1 hS
  rw [legal_square_iff_of_le hn] at hill
  push Not at hill
  obtain ⟨C, hC, hP⟩ := hill
  rcases eq_or_ssubset_of_subset (present_indicator.1 hP) with rfl | hlt
  · exact hC
  · exact absurd (present_indicator.2 subset_rfl) ((hmin C hlt).1 C hC)

/-! ### The cap binds: rows `0` and `1` of `K_{n,n}`, `n ≥ 129` -/

/-- **Rows `0` and `1`** of `K_{n,n}`: the input `K_{2,n}`. -/
def twoRows (n : ℕ) : Fin n × Fin n → Bool := fun i => decide (i.1.val < 2)

/-- A vertex of the pattern with three neighbours is not sent to a column by a labelling into the
graph of `twoRows n`: its neighbours would be three distinct rows among rows `0` and `1`. -/
private theorem not_inr_of_three {n : ℕ} {f : Fin 6 ↪ Fin n ⊕ Fin n}
    (hf : ∀ u w, squaresSharingEdge.Adj u w → (bipGraph (twoRows n)).Adj (f u) (f w))
    {u w₁ w₂ w₃ : Fin 6} (h₁ : squaresSharingEdge.Adj u w₁) (h₂ : squaresSharingEdge.Adj u w₂)
    (h₃ : squaresSharingEdge.Adj u w₃) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    {c : Fin n} (hc : f u = .inr c) : False := by
  have key : ∀ w, squaresSharingEdge.Adj u w → ∃ r : Fin n, f w = .inl r ∧ r.val < 2 := by
    intro w hw
    have h := hf u w hw
    rw [hc] at h
    rcases hfw : f w with r | c'
    · rw [hfw, QuantumQueryProblems.FourCycle.bipGraph_adj_inr_inl] at h
      exact ⟨r, rfl, by simpa [twoRows] using h⟩
    · rw [hfw] at h
      exact absurd h (QuantumQueryProblems.FourCycle.bipGraph_not_adj_inr_inr _ _ _)
  obtain ⟨r₁, e₁, l₁⟩ := key w₁ h₁
  obtain ⟨r₂, e₂, l₂⟩ := key w₂ h₂
  obtain ⟨r₃, e₃, l₃⟩ := key w₃ h₃
  have hne : ∀ {w w' : Fin 6} {r r' : Fin n}, w ≠ w' → f w = .inl r → f w' = .inl r' →
      r.val ≠ r'.val := fun hww' hr hr' hv =>
    hww' (f.injective (by rw [hr, hr', Fin.ext hv]))
  have n12 := hne h12 e₁ e₂
  have n13 := hne h13 e₁ e₃
  have n23 := hne h23 e₂ e₃
  omega

/-- **Rows `0` and `1` contain no copy of two squares sharing an edge**: the adjacent vertices `0`
and `1` of the pattern both have three neighbours, and one of them is sent to a column. -/
theorem no_copy_twoRows (n : ℕ) :
    ∀ C ∈ (Host.square n).slotCopies squaresSharingEdge, ¬ Present C (twoRows n) := by
  intro C hC hP
  obtain ⟨f, hf, rfl⟩ := Host.mem_slotCopies.1 hC
  have hg : f ∈ labelings squaresSharingEdge ((Host.square n).graph (twoRows n)) :=
    Host.mem_labelings_graph.2 ⟨hf, hP⟩
  rw [Host.square_graph, mem_labelings] at hg
  rcases h0 : f 0 with r | c
  · have h01 := hg 0 1 (by decide)
    rw [h0] at h01
    rcases h1 : f 1 with r' | c'
    · rw [h1] at h01
      exact QuantumQueryProblems.FourCycle.bipGraph_not_adj_inl_inl _ _ _ h01
    · exact not_inr_of_three hg (u := 1) (w₁ := 0) (w₂ := 2) (w₃ := 4) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h1
  · exact not_inr_of_three hg (u := 0) (w₁ := 1) (w₂ := 3) (w₃ := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h0

/-- The slots of the rectangle with rows `0, 1` and columns `0, c`. -/
def bookRect {n : ℕ} (hn : 2 ≤ n) (c : Fin n) : Finset (Fin n × Fin n) :=
  ({⟨0, by omega⟩, ⟨1, hn⟩} : Finset (Fin n)) ×ˢ {⟨0, by omega⟩, c}

theorem bookRect_mem_rectSets {n : ℕ} (hn : 2 ≤ n) {c : Fin n} (hc : c ≠ ⟨0, by omega⟩) :
    bookRect hn c ∈ rectSets n :=
  (mem_rectSets n).2 ⟨(⟨_, card_pair (by simp [Fin.ext_iff])⟩, ⟨_, card_pair hc.symm⟩), rfl⟩

/-- **For `n ≥ 129` the slot `(0, 0)` lies in `n > L_*` present critical copies of `twoRows n`**:
itself and the `n − 1 ≥ 128` rectangles on rows `0, 1` through it. -/
theorem Lstar_lt_critCount_twoRows {n : ℕ} (hn : 129 ≤ n) :
    Lstar squaresSharingEdge <
      critCount (Host.square n) squaresSharingEdge (twoRows n) (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  have h2 : 2 ≤ n := by omega
  set z : Fin n := ⟨0, by omega⟩ with hz
  have hsub : insert {(z, z)} ((univ.erase z).image (bookRect h2)) ⊆
      (critCopiesAt (Host.square n) squaresSharingEdge (z, z)).filter (Present · (twoRows n)) := by
    intro S hS
    rw [mem_filter, mem_critCopiesAt, critCopies_square_squaresSharingEdge]
    rcases mem_insert.1 hS with rfl | hS
    · refine ⟨⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))),
        mem_singleton_self _⟩, fun i hi => ?_⟩
      rw [mem_singleton.1 hi]
      simp [twoRows, hz]
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hS
      refine ⟨⟨mem_union_left _ (mem_union_right _ (bookRect_mem_rectSets h2 (mem_erase.1 hc).1)),
        by simp [bookRect, hz]⟩, fun i hi => ?_⟩
      simp only [bookRect, mem_product, mem_insert, mem_singleton] at hi
      simp only [twoRows, decide_eq_true_eq]
      rcases hi.1 with h | h <;> rw [h] <;> simp
  have hcard : (insert {(z, z)} ((univ.erase z).image (bookRect h2))).card = n := by
    rw [card_insert_of_notMem, card_image_of_injOn, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    · omega
    · intro c hc c' _ h
      have hmem : (z, c) ∈ bookRect h2 c' := by
        rw [← h]
        simp [bookRect, hz]
      simp only [bookRect, mem_product, mem_insert, mem_singleton] at hmem
      rcases hmem.2 with h' | h'
      · exact absurd h' (mem_erase.1 (mem_coe.1 hc)).1
      · exact h'
    · intro h
      obtain ⟨c, hc, hEq⟩ := mem_image.1 h
      have h4 : (bookRect h2 c).card = 4 := by
        rw [bookRect, card_product, card_pair (by simp [Fin.ext_iff]),
          card_pair (mem_erase.1 hc).1.symm]
      rw [hEq, card_singleton] at h4
      omega
  have h := card_le_card hsub
  rw [hcard] at h
  rw [Lstar_squaresSharingEdge]
  exact lt_of_lt_of_le (by omega) h

/-- **For `n ≥ 129`, `twoRows n` is illegal.** -/
theorem not_legal_twoRows {n : ℕ} (hn : 129 ≤ n) :
    ¬ Legal (Host.square n) squaresSharingEdge (twoRows n) :=
  fun h => (Lstar_lt_critCount_twoRows hn).not_ge (h.2 _)

variable (hE : squaresSharingEdge.edgeFinset.Nonempty) (q : Density)

/-- Under the law of S1, `twoRows n` has positive mass: it has no copy of the pattern. -/
example (n : ℕ) : 0 < (negDist (Host.square n) squaresSharingEdge hE q).mass (twoRows n) := by
  rw [mass_pos_negDist_iff, ← card_eq_zero, Host.card_copies_graph, card_eq_zero,
    filter_eq_empty_iff]
  exact no_copy_twoRows n

/-- Under the law at the cap witnesses it has mass `0`, for `n ≥ 129`. -/
example {n : ℕ} (hn : 129 ≤ n) :
    (Extra.negDist (Host.square n) squaresSharingEdge hE
      (capFamily (Host.square n) squaresSharingEdge) q).mass (twoRows n) = 0 :=
  le_antisymm
    (not_lt.1 fun h => not_legal_twoRows hn ((mass_pos_negDist_capFamily_iff hE q).1 h))
    (FinDist.mass_nonneg _ _)

/-- **A minimal illegal support that is a cap witness and not a copy** lies in `twoRows n`, for
`n ≥ 129`. -/
example {n : ℕ} (hn : 129 ≤ n) : ∃ S ∈ legalFamily (Host.square n) squaresSharingEdge,
    S ∉ (Host.square n).slotCopies squaresSharingEdge ∧
      S ∈ capWitnesses (Host.square n) squaresSharingEdge ∧ Present S (twoRows n) := by
  obtain ⟨S, hS, hP, -⟩ := exists_witness_of_not_legal (not_legal_twoRows hn)
  have hnc : S ∉ (Host.square n).slotCopies squaresSharingEdge := fun h =>
    no_copy_twoRows n S h hP
  exact ⟨S, hS, hnc, (mem_union.1 (legalFamily_subset hS)).resolve_left hnc, hP⟩

/-! ### The minimal illegal supports are fewer than the copies and the cap witnesses -/

/-- **The parity labelling** of the pattern in `K_{n,n}`, `n ≥ 3`: the vertex `v` to row `v / 2`
when `v` is even and to column `v / 2` when `v` is odd. -/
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

/-- The pattern is bipartite with the parity classes. -/
theorem parity_ne_of_adj : ∀ u w : Fin 6, squaresSharingEdge.Adj u w → u.val % 2 ≠ w.val % 2 := by
  decide

/-- **The copy of the parity labelling**: a copy of the pattern in `K_{n,n}` through `(0, 0)`. -/
theorem parity_copy {n : ℕ} (hn : 3 ≤ n) :
    (Host.square n).pull (copyOf squaresSharingEdge (parityEmb hn))
        ∈ (Host.square n).slotCopies squaresSharingEdge ∧
      ((⟨0, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))
        ∈ (Host.square n).pull (copyOf squaresSharingEdge (parityEmb hn)) := by
  refine ⟨Host.mem_slotCopies.2 ⟨parityEmb hn, mem_labelings.2 fun u w huw => ?_, rfl⟩, ?_⟩
  · rw [Host.square_top, completeBipartite_adj_iff]
    have := parity_ne_of_adj u w huw
    rw [parityEmb_apply, parityEmb_apply]
    split_ifs <;> simp_all
  · rw [Host.mem_pull, Host.square_ends]
    have h01 := copyOf_mem_edge (f := parityEmb hn) (by decide : squaresSharingEdge.Adj 0 1)
    convert h01 using 1
    rw [parityEmb_apply, parityEmb_apply]
    rfl

/-- **A cap witness that is not a minimal illegal support**, for `n ≥ 129`: the union of the copy
of the parity labelling and `L_*` present critical copies of `twoRows n` through `(0, 0)`. It
strictly contains a copy of the pattern, so it is not minimal: `legalFamily` is strictly smaller
than `slotCopies ∪ capWitnesses`, and the combined identity is one of events. -/
theorem exists_capWitness_not_mem_legalFamily {n : ℕ} (hn : 129 ≤ n) :
    ∃ U ∈ capWitnesses (Host.square n) squaresSharingEdge,
      U ∉ legalFamily (Host.square n) squaresSharingEdge := by
  obtain ⟨hC, hzC⟩ := parity_copy (n := n) (by omega)
  set C := (Host.square n).pull (copyOf squaresSharingEdge (parityEmb (n := n) (by omega)))
  set z : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  set A := (critCopiesAt (Host.square n) squaresSharingEdge z).filter (Present · (twoRows n))
  have hA : Lstar squaresSharingEdge ≤ A.card := (Lstar_lt_critCount_twoRows hn).le
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq hA
  have hCB : C ∉ B := fun h => no_copy_twoRows n C hC (mem_filter.1 (hBA h)).2
  have hCcrit : C ∈ critCopiesAt (Host.square n) squaresSharingEdge z := by
    rw [mem_critCopiesAt, critCopies_square_squaresSharingEdge]
    exact ⟨mem_union_right _ hC, hzC⟩
  refine ⟨(insert C B).biUnion id, mem_capWitnesses.2 ⟨z, insert C B,
    insert_subset hCcrit ((hBA.trans (filter_subset _ _))), by rw [card_insert_of_notMem hCB, hB],
    rfl⟩, fun hU => ?_⟩
  have hsub : C ⊂ (insert C B).biUnion id := by
    refine Finset.ssubset_iff_subset_ne.2
      ⟨subset_biUnion_of_mem id (mem_insert_self C B), fun h => ?_⟩
    refine not_subset_of_mem_capWitnesses (mem_capWitnesses.2 ⟨z, insert C B,
      insert_subset hCcrit ((hBA.trans (filter_subset _ _))), by
        rw [card_insert_of_notMem hCB, hB], rfl⟩) hC ?_
    rw [← h]
  exact ((mem_legalFamily.1 hU).2 C hsub).1 C hC (present_indicator.2 subset_rfl)

end TwoSquares
