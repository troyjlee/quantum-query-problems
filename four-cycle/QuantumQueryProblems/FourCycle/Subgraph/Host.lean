import QuantumQueryProblems.FourCycle.Subgraph.Transport

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the abstract host

Milestone S1 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 3, "Abstract host"). The
analysis of S1–S4 and S6–S7 runs on a finite **host** with a size parameter `n`
(`Host ι W n`): a type `ι` of **slots** (the addresses of the input bits), a type `W` of vertices,
and the two distinct endpoints `ends i` of each slot, such that

* a slot is determined by its endpoints (`ends_injective`), and its endpoints are distinct
  (`not_isDiag`);
* there are at most `2n` vertices (`card_vert_le`), every **star** (the slots at a vertex, `star`)
  has at most `n` slots (`card_star_le`), and there are at most `n²` slots (`card_slot_le`).

An input `x : ι → Bool` defines the graph `T.graph x` on `W` whose edges are the endpoints of the
slots set to one; `T.top` is the graph of the all-ones input, the full host graph. The **copies
of `H` in the host** are the slot sets of the copies of `H` in `T.top`
(`slotCopies`, from the frozen `copies` of `Subgraph.Basic`); the type `T.Copy H` collects them.
Each has exactly `m = |E(H)|` slots (`card_of_mem_slotCopies`), there are as many as copies of `H`
in `T.top` (`card_slotCopies`), and a copy spans at most `v = |V(H)|` vertices
(`card_verts_le`).

**The link to the frozen statements.** The copies of `H` in the graph of an input are exactly the
slot copies all of whose slots are set to one, carried to edge sets (`copies_graph`); hence
`(copies H (T.graph x)).card` counts the present slot copies (`card_copies_graph`) and
`answer H (T.graph x)` says whether one is present (`answer_graph`). The input laws of
`Subgraph.Laws` are defined through `slotCopies`; these identities turn statements about them
into statements about `copies` and `answer`.

**The square bipartite host** `square n` (the first instance, Decision S-D2): slots
`Fin n × Fin n`, vertices `Fin n ⊕ Fin n`, the slot `(a, b)` joining `inl a` to `inr b`
(`Lower`'s `crossEdge`), so `2n` vertices, stars of `n` slots and `n²` slots. Its graphs are the
bipartite graphs of the four-cycle library (`square_graph`: `(square n).graph x = bipGraph x`),
its full graph is `K_{n,n}` (`square_top`), and for a properly 2-coloured `H` without isolated
vertices on `v` vertices and `n ≥ 2v` it has between `n^v/(2^v v!)` and `2^v n^v` copies of `H`
(`card_slotCopies_square_bounds`, from S0's `copies_square_bounds`), in particular at least one
(`nonempty_copy_square`).

The other facts that the plan's section 3 attaches to a host are not fields. The number `M` of
copies depends on the pattern and is bounded per instance (`card_slotCopies_square_bounds` for
the square host). The overlap counts of planting are derived from the fields where they are
used: the planting bound of `Subgraph.Laws` uses `card_verts_le` and, at the parameters,
`card_vert_le`. The prefix-extension counts of S2 and the forest families of the later
milestones are left to those milestones.
-/

open QuantumQueryComplexity
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph

open Finset

/-- **A host with size parameter `n`**: slots `ι` with two distinct endpoints in the vertex type
`W`, a slot being determined by its endpoints; at most `2n` vertices, stars of at most `n` slots
and at most `n²` slots. -/
structure Host (ι W : Type) [Fintype ι] [Fintype W] [DecidableEq W] (n : ℕ) where
  /-- The endpoints of each slot. -/
  ends : ι → Sym2 W
  /-- A slot is determined by its endpoints. -/
  ends_injective : Function.Injective ends
  /-- The endpoints of a slot are distinct. -/
  not_isDiag : ∀ i, ¬ (ends i).IsDiag
  /-- At most `2n` vertices. -/
  card_vert_le : Fintype.card W ≤ 2 * n
  /-- Every star has at most `n` slots. -/
  card_star_le : ∀ w, (univ.filter fun i => w ∈ ends i).card ≤ n
  /-- At most `n²` slots. -/
  card_slot_le : Fintype.card ι ≤ n ^ 2

namespace Host

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  (T : Host ι W n)

/-- The **star** of a vertex `w`: the slots with an endpoint at `w`. -/
def star (w : W) : Finset ι := univ.filter fun i => w ∈ T.ends i

theorem mem_star {w : W} {i : ι} : i ∈ T.star w ↔ w ∈ T.ends i := by
  simp [star]

theorem card_star (w : W) : (T.star w).card ≤ n := T.card_star_le w

/-- **The graph of an input** `x`: the edges at the slots set to one. -/
def graph (x : ι → Bool) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet {e | ∃ i, x i = true ∧ T.ends i = e}

theorem graph_adj {x : ι → Bool} {a b : W} :
    (T.graph x).Adj a b ↔ ∃ i, x i = true ∧ T.ends i = s(a, b) := by
  rw [graph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨fun h => h.1, fun ⟨i, hi, he⟩ => ⟨⟨i, hi, he⟩, fun hab => T.not_isDiag i ?_⟩⟩
  rw [he]
  exact Sym2.mk_isDiag_iff.mpr hab

/-- **The full host graph**: the graph of the all-ones input. -/
def top : SimpleGraph W := T.graph fun _ => true

theorem top_adj {a b : W} : T.top.Adj a b ↔ ∃ i, T.ends i = s(a, b) := by
  rw [top, graph_adj]
  simp

theorem graph_le_top (x : ι → Bool) : T.graph x ≤ T.top := fun a b h => by
  obtain ⟨i, -, he⟩ := T.graph_adj.1 h
  exact T.top_adj.2 ⟨i, he⟩

/-- The **slots** of a set of host edges. -/
def pull (S : Finset (Sym2 W)) : Finset ι := univ.filter fun i => T.ends i ∈ S

theorem mem_pull {S : Finset (Sym2 W)} {i : ι} : i ∈ T.pull S ↔ T.ends i ∈ S := by
  simp [pull]

/-- The **vertices** of a set of slots: their endpoints. -/
def verts (C : Finset ι) : Finset W := univ.filter fun w => ∃ i ∈ C, w ∈ T.ends i

theorem mem_verts {C : Finset ι} {w : W} : w ∈ T.verts C ↔ ∃ i ∈ C, w ∈ T.ends i := by
  simp [verts]

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The copies of `H` in the host**, as slot sets: the slots of the copies of `H` in the full
host graph. -/
noncomputable def slotCopies : Finset (Finset ι) := (copies H T.top).image T.pull

/-- The type of the copies of `H` in the host. -/
abbrev Copy : Type := {C : Finset ι // C ∈ T.slotCopies H}

variable {T H}

/-- Every edge of a copy of `H` in the full host graph is the edge of a slot. -/
theorem exists_ends_of_mem {C : Finset (Sym2 W)} (hC : C ∈ copies H T.top) {e : Sym2 W}
    (he : e ∈ C) : ∃ i, T.ends i = e := by
  obtain ⟨f, hf, rfl⟩ := mem_copies.1 hC
  obtain ⟨e', he', rfl⟩ := mem_copyOf.1 he
  induction e' using Sym2.ind with
  | h u w => exact T.top_adj.1 (mem_labelings.1 hf u w he')

/-- A copy of `H` in the full host graph is the edge set of its slots. -/
theorem image_ends_pull {C : Finset (Sym2 W)} (hC : C ∈ copies H T.top) :
    (T.pull C).image T.ends = C := by
  ext e
  simp only [mem_image, mem_pull]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro he
    obtain ⟨i, rfl⟩ := exists_ends_of_mem hC he
    exact ⟨i, he, rfl⟩

theorem card_pull {C : Finset (Sym2 W)} (hC : C ∈ copies H T.top) : (T.pull C).card = C.card := by
  conv_rhs => rw [← image_ends_pull hC]
  rw [card_image_of_injective _ T.ends_injective]

/-- A labelling's copy has `m = |E(H)|` edges. -/
theorem card_copyOf {U : Type} [DecidableEq U] (f : V ↪ U) :
    (copyOf H f).card = H.edgeFinset.card := by
  rw [copyOf_eq, card_image_of_injective _ (Sym2.map.injective f.injective)]

theorem mem_slotCopies {C : Finset ι} :
    C ∈ T.slotCopies H ↔ ∃ f ∈ labelings H T.top, T.pull (copyOf H f) = C := by
  rw [slotCopies, mem_image]
  constructor
  · rintro ⟨C', hC', rfl⟩
    obtain ⟨f, hf, rfl⟩ := mem_copies.1 hC'
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨copyOf H f, mem_copies.2 ⟨f, hf, rfl⟩, rfl⟩

/-- **A copy has `m` slots.** -/
theorem card_of_mem_slotCopies {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    C.card = H.edgeFinset.card := by
  obtain ⟨C', hC', rfl⟩ := mem_image.1 hC
  obtain ⟨f, -, rfl⟩ := mem_copies.1 hC'
  rw [card_pull hC', card_copyOf]

/-- **As many copies as copies of `H` in the full host graph.** -/
theorem card_slotCopies : (T.slotCopies H).card = (copies H T.top).card := by
  refine card_image_of_injOn fun C hC C' hC' h => ?_
  rw [← image_ends_pull (Finset.mem_coe.1 hC), ← image_ends_pull (Finset.mem_coe.1 hC')]
  exact congrArg (Finset.image T.ends) h

/-- **A copy spans at most `v` vertices.** -/
theorem card_verts_le {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    (T.verts C).card ≤ Fintype.card V := by
  obtain ⟨f, -, rfl⟩ := mem_slotCopies.1 hC
  calc (T.verts (T.pull (copyOf H f))).card ≤ (univ.image f).card := by
        refine card_le_card fun w hw => ?_
        obtain ⟨i, hi, hwi⟩ := T.mem_verts.1 hw
        obtain ⟨e', -, he'⟩ := mem_copyOf.1 (T.mem_pull.1 hi)
        rw [← he'] at hwi
        obtain ⟨u, -, rfl⟩ := Sym2.mem_map.1 hwi
        exact mem_image_of_mem f (mem_univ u)
    _ ≤ (univ : Finset V).card := card_image_le
    _ = Fintype.card V := card_univ

/-- A labelling into the graph of an input is a labelling into the full host graph whose slots
are all set to one. -/
theorem mem_labelings_graph {x : ι → Bool} {f : V ↪ W} :
    f ∈ labelings H (T.graph x) ↔
      f ∈ labelings H T.top ∧ ∀ i ∈ T.pull (copyOf H f), x i = true := by
  simp only [mem_labelings]
  constructor
  · intro hf
    refine ⟨fun u w huw => T.graph_le_top x (hf u w huw), fun i hi => ?_⟩
    obtain ⟨e', he', hmap⟩ := mem_copyOf.1 (T.mem_pull.1 hi)
    induction e' using Sym2.ind with
    | h u w =>
      obtain ⟨j, hj, hje⟩ := T.graph_adj.1 (hf u w he')
      rw [Sym2.map_mk] at hmap
      rw [hmap] at hje
      rwa [← T.ends_injective hje]
  · rintro ⟨hf, hx⟩ u w huw
    obtain ⟨i, hi⟩ := T.top_adj.1 (hf u w huw)
    exact T.graph_adj.2 ⟨i, hx i (T.mem_pull.2 (hi ▸ copyOf_mem_edge huw)), hi⟩

/-- **The copies of `H` in the graph of an input** are the present slot copies, as edge sets. -/
theorem copies_graph (x : ι → Bool) :
    copies H (T.graph x) =
      ((T.slotCopies H).filter fun S => ∀ i ∈ S, x i = true).image (Finset.image T.ends) := by
  ext C
  rw [mem_copies, mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hf, hx⟩ := mem_labelings_graph.1 hf
    refine ⟨T.pull (copyOf H f), mem_filter.2 ⟨mem_slotCopies.2 ⟨f, hf, rfl⟩, hx⟩, ?_⟩
    exact image_ends_pull (mem_copies.2 ⟨f, hf, rfl⟩)
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨hS, hx⟩ := mem_filter.1 hS
    obtain ⟨f, hf, rfl⟩ := mem_slotCopies.1 hS
    exact ⟨f, mem_labelings_graph.2 ⟨hf, hx⟩, (image_ends_pull (mem_copies.2 ⟨f, hf, rfl⟩)).symm⟩

/-- **The number of copies of `H` in the graph of an input** is the number of present slot
copies. -/
theorem card_copies_graph (x : ι → Bool) :
    (copies H (T.graph x)).card =
      ((T.slotCopies H).filter fun S => ∀ i ∈ S, x i = true).card := by
  rw [copies_graph, card_image_of_injective _ (Finset.image_injective T.ends_injective)]

/-- **The answer on the graph of an input**: some slot copy is present. -/
theorem answer_graph (x : ι → Bool) :
    answer H (T.graph x) = true ↔ ∃ S ∈ T.slotCopies H, ∀ i ∈ S, x i = true := by
  rw [answer_eq_true_iff_nonempty, copies_graph, image_nonempty, filter_nonempty_iff]

end Host

/-! ## The square bipartite host -/

namespace Host

section Square

private theorem crossEdge_eq_iff {n : ℕ} {i : Fin n × Fin n} {a b : Fin n ⊕ Fin n} :
    crossEdge i = s(a, b) ↔ (a = .inl i.1 ∧ b = .inr i.2) ∨ (a = .inr i.2 ∧ b = .inl i.1) := by
  rw [crossEdge, Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩

/-- A star of the square host: the slots of one row or of one column. -/
private theorem card_star_square_le (n : ℕ) (w : Fin n ⊕ Fin n) :
    (univ.filter fun i : Fin n × Fin n => w ∈ crossEdge i).card ≤ n := by
  rcases w with a | b
  · calc _ ≤ (univ : Finset (Fin n)).card := by
          refine card_le_card_of_injOn (fun i => i.2) (fun _ _ => mem_coe.2 (mem_univ _))
            fun i hi j hj h => ?_
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, crossEdge,
            Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hi hj
          exact Prod.ext (hi.symm.trans hj) h
      _ = n := by simp
  · calc _ ≤ (univ : Finset (Fin n)).card := by
          refine card_le_card_of_injOn (fun i => i.1) (fun _ _ => mem_coe.2 (mem_univ _))
            fun i hi j hj h => ?_
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, crossEdge,
            Sym2.mem_iff, Sum.inr.injEq, reduceCtorEq, false_or] at hi hj
          exact Prod.ext h (hi.symm.trans hj)
      _ = n := by simp

/-- **The square bipartite host** `K_{n,n}`: slots `Fin n × Fin n`, vertices `Fin n ⊕ Fin n`,
the slot `(a, b)` joining `inl a` to `inr b`. -/
def square (n : ℕ) : Host (Fin n × Fin n) (Fin n ⊕ Fin n) n where
  ends := crossEdge
  ends_injective := crossEdge_injective
  not_isDiag i := by
    rw [crossEdge, Sym2.mk_isDiag_iff]
    exact Sum.inl_ne_inr
  card_vert_le := by simp [two_mul]
  card_star_le := card_star_square_le n
  card_slot_le := by simp [sq]

theorem square_ends (n : ℕ) (i : Fin n × Fin n) : (square n).ends i = crossEdge i := rfl

/-- **The graphs of the square host are the bipartite graphs** of the four-cycle library. -/
theorem square_graph {n : ℕ} (x : Fin n × Fin n → Bool) : (square n).graph x = bipGraph x := by
  ext a b
  rw [graph_adj]
  simp only [square_ends, crossEdge_eq_iff]
  rcases a with a | a <;> rcases b with b | b
  · simp
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false,
      bipGraph_adj_inl_inr]
    exact ⟨fun ⟨i, hi, h1, h2⟩ => by subst h1 h2; exact hi, fun h => ⟨(a, b), h, rfl, rfl⟩⟩
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, false_or,
      bipGraph_adj_inr_inl]
    exact ⟨fun ⟨i, hi, h1, h2⟩ => by subst h1 h2; exact hi, fun h => ⟨(b, a), h, rfl, rfl⟩⟩
  · simp

/-- The full square host graph is `K_{n,n}`. -/
theorem square_top (n : ℕ) : (square n).top = completeBipartiteGraph (Fin n) (Fin n) := by
  rw [top, square_graph, bipGraph_true]

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

theorem card_slotCopies_square (n : ℕ) :
    ((square n).slotCopies H).card = (copies H (completeBipartiteGraph (Fin n) (Fin n))).card := by
  rw [card_slotCopies, square_top]

/-- **The number of copies in the square host**: for a properly 2-coloured `H` without isolated
vertices on `v` vertices and `n ≥ 2v`, `n^v ≤ 2^v v! M` and `M ≤ 2^v n^v`. -/
theorem card_slotCopies_square_bounds (c : H.Coloring Bool) (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ}
    (hn : 2 * Fintype.card V ≤ n) :
    n ^ Fintype.card V ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial *
        ((square n).slotCopies H).card ∧
      ((square n).slotCopies H).card ≤ 2 ^ Fintype.card V * n ^ Fintype.card V := by
  rw [card_slotCopies_square]
  exact copies_square_bounds c hH hn

/-- In the same range the square host has a copy of `H`. -/
theorem nonempty_copy_square (c : H.Coloring Bool) (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ}
    (hn : 2 * Fintype.card V ≤ n) : Nonempty ((square n).Copy H) := by
  have h := (card_slotCopies_square_bounds c hH hn).1
  have hpos : 0 < n ^ Fintype.card V := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have : Fintype.card V = 0 := by omega
      simp [this]
    · exact pow_pos hn0 _
  obtain ⟨C, hC⟩ := card_pos.1 (Nat.pos_of_mul_pos_left (hpos.trans_le h))
  exact ⟨⟨C, hC⟩⟩

end Square

end Host

end QuantumQueryProblems.FourCycle.Subgraph
