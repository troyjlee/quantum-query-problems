import QuantumQueryProblems.FourCycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Rectangles: four-cycles, counts and overlaps

The finite combinatorics behind the four-cycle lower bound (milestone 1 of the formalization
plan). Throughout, `a = |α|` and `b = |β|` are the sizes of the two sides; the hard instance of
the paper is square, `α = β = Fin n`.

* **Rectangles are four-cycles.** A four-cycle of the bipartite graph `bipGraph x` is exactly a
  rectangle present in `x`: the map `C ↦ C.edges.image crossEdge` is a bijection from the present
  rectangles onto `fourCycles (bipGraph x)` (`fourCycles_bipGraph`,
  `card_fourCycles_bipGraph`, `hasFourCycle_bipGraph_iff`). On `K_{2,2}` there is exactly one
  four-cycle (`card_fourCycles_K22`).
* **Shape.** A rectangle has four edges (`Rect.card_edges`), and its edges determine its rows and
  columns (`Rect.edges_injective`). There are `M = C(a,2) C(b,2)` rectangles (`card_rect`);
  `C(n,2)²` in the square case (`card_rect_fin`).
* **Overlaps** with a fixed rectangle `C`. Exactly `4(a-2)(b-2)` rectangles share one edge with
  `C` (`card_share_one`) and `2(a-2) + 2(b-2)` share two (`card_share_two`); in the square case
  `4(n-2)²` and `4(n-2)` (`card_share_one_fin`, `card_share_two_fin`). A rectangle sharing three
  edges with `C` is `C` (`Rect.eq_of_three_le_card_inter`), and two opposite edges determine the
  rectangle (`Rect.eq_of_opposite`).
* **Incidences** of a fixed query `e = (u, v)`. There are `(a-1)(b-1)` rectangles through `e`
  (`card_mem_edges`), `(n-1)²` in the square case (`card_mem_edges_fin`). The four
  multiplicities of the paper's table (Lemma "Rectangle multiplicities") are, in the square case,
  `n-1`, `1`, `(n-1)(n-2)` and `n-2`:
  - an edge adjacent to `e` lies in `a-1` (sharing `u`) or `b-1` (sharing `v`) rectangles through
    `e` (`card_mem_edges_adj_row`, `card_mem_edges_adj_col`);
  - an edge opposite to `e` lies in exactly one (`card_mem_edges_opp`);
  - among the rectangles `𝓑_u` containing `u` and avoiding `v` (`oneEndRow u v`), an edge
    `(u, v')` in row `u` with `v' ≠ v` lies in `(a-1)(b-2)` of them (`card_oneEndRow_mem_row`),
    and an edge `(u', v')` with `u' ≠ u`, `v' ≠ v` in `b-2` (`card_oneEndRow_mem_other`).

  The family `𝓑_v` (`oneEndCol u v`: the rectangles containing `v` and avoiding `u`) is the row
  family of the transposed instance, carried back by transposition:
  `oneEndCol u v = (oneEndRow v u).image Rect.swap` (`oneEndCol_eq_map_swap`). The square-case
  forms of the table are `card_mem_edges_adj_row_fin`, `card_mem_edges_adj_col_fin`,
  `card_oneEndRow_mem_row_fin` and `card_oneEndRow_mem_other_fin`.
-/

namespace QuantumQueryProblems.FourCycle

open Finset

variable {α β : Type}

/-! ## Four-cycles are rectangles -/

section Cycles

variable {V : Type} (G : SimpleGraph V)

theorem mem_fourCycles [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {S : Finset (Sym2 V)} :
    S ∈ fourCycles G ↔ ∃ a b c d, IsFourCycle G a b c d ∧ cycleEdges a b c d = S := by
  simp [fourCycles]

private lemma isFourCycle_rotate {a b c d : V} (h : IsFourCycle G a b c d) :
    IsFourCycle G b c d a := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩ := h
  exact ⟨hbc, hbd, hab.symm, hcd, hac.symm, had.symm, h2, h3, h4, h1⟩

private lemma cycleEdges_rotate [DecidableEq V] (a b c d : V) :
    cycleEdges b c d a = cycleEdges a b c d := by
  ext z
  simp only [cycleEdges, mem_insert, mem_singleton]
  tauto

end Cycles

section Bipartite

variable [DecidableEq α] [DecidableEq β]

/-- The edges of the cycle `inl a₁, inr b₁, inl a₂, inr b₂` are the cross edges of
`{a₁, a₂} × {b₁, b₂}`. -/
private lemma image_crossEdge_product (a₁ a₂ : α) (b₁ b₂ : β) :
    (({a₁, a₂} : Finset α) ×ˢ ({b₁, b₂} : Finset β)).image crossEdge =
      cycleEdges (.inl a₁) (.inr b₁) (.inl a₂) (.inr b₂) := by
  ext z
  simp only [mem_image, mem_product, mem_insert, mem_singleton, cycleEdges, crossEdge,
    Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩ <;> simp [Sym2.eq_swap]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a₁, b₁, by simp⟩
    · exact ⟨a₂, b₁, by simp [Sym2.eq_swap]⟩
    · exact ⟨a₂, b₂, by simp⟩
    · exact ⟨a₁, b₂, by simp [Sym2.eq_swap]⟩

/-- A rectangle has the form `{a₁, a₂} × {b₁, b₂}` with `a₁ ≠ a₂` and `b₁ ≠ b₂`. -/
theorem Rect.exists_eq (C : Rect α β) :
    ∃ a₁ a₂ b₁ b₂, a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ C.rows = {a₁, a₂} ∧ C.cols = {b₁, b₂} := by
  obtain ⟨a₁, a₂, ha, hr⟩ := card_eq_two.mp C.1.2
  obtain ⟨b₁, b₂, hb, hc⟩ := card_eq_two.mp C.2.2
  exact ⟨a₁, a₂, b₁, b₂, ha, hb, hr, hc⟩

/-- The rectangle with rows `{a₁, a₂}` and columns `{b₁, b₂}`. -/
def Rect.mk' {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) : Rect α β :=
  (⟨{a₁, a₂}, card_pair ha⟩, ⟨{b₁, b₂}, card_pair hb⟩)

private lemma present_iff_of_eq {C : Rect α β} {a₁ a₂ : α} {b₁ b₂ : β}
    (hr : C.rows = {a₁, a₂}) (hc : C.cols = {b₁, b₂}) (x : α × β → Bool) :
    C.Present x ↔
      x (a₁, b₁) = true ∧ x (a₂, b₁) = true ∧ x (a₂, b₂) = true ∧ x (a₁, b₂) = true := by
  simp only [Rect.Present, Rect.edges, hr, hc, mem_product, mem_insert, mem_singleton,
    Prod.forall]
  constructor
  · intro h
    exact ⟨h _ _ ⟨Or.inl rfl, Or.inl rfl⟩, h _ _ ⟨Or.inr rfl, Or.inl rfl⟩,
      h _ _ ⟨Or.inr rfl, Or.inr rfl⟩, h _ _ ⟨Or.inl rfl, Or.inr rfl⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩ a b ⟨rfl | rfl, rfl | rfl⟩ <;> assumption

/-- A four-cycle starting on the left side is a present rectangle. -/
private lemma rect_of_isFourCycle_inl (x : α × β → Bool) {a₁ : α} {b c d : α ⊕ β}
    (h : IsFourCycle (bipGraph x) (.inl a₁) b c d) :
    ∃ C : Rect α β, C.Present x ∧ C.edges.image crossEdge = cycleEdges (.inl a₁) b c d := by
  obtain ⟨-, hac, -, -, hbd, -, h1, h2, h3, h4⟩ := h
  rcases b with b | b₁
  · exact absurd h1 (bipGraph_not_adj_inl_inl x _ _)
  rcases c with a₂ | c
  swap
  · exact absurd h2 (bipGraph_not_adj_inr_inr x _ _)
  rcases d with d | b₂
  · exact absurd h3 (bipGraph_not_adj_inl_inl x _ _)
  have ha : a₁ ≠ a₂ := fun h => hac (by rw [h])
  have hb : b₁ ≠ b₂ := fun h => hbd (by rw [h])
  refine ⟨Rect.mk' ha hb, (present_iff_of_eq rfl rfl x).mpr ⟨h1, h2, h3, h4⟩, ?_⟩
  exact image_crossEdge_product a₁ a₂ b₁ b₂

/-- **The four-cycles of `bipGraph x` are the present rectangles**, each as the set of its four
cross edges. -/
theorem fourCycles_bipGraph [Fintype α] [Fintype β] (x : α × β → Bool) :
    fourCycles (bipGraph x) =
      (univ.filter fun C : Rect α β => C.Present x).image fun C => C.edges.image crossEdge := by
  ext S
  rw [mem_fourCycles, mem_image]
  constructor
  · rintro ⟨a, b, c, d, h, rfl⟩
    rcases a with a₁ | b₁
    · obtain ⟨C, hC, he⟩ := rect_of_isFourCycle_inl x h
      exact ⟨C, by simpa using hC, he⟩
    · have h' := isFourCycle_rotate _ h
      rcases b with a₁ | b
      · obtain ⟨C, hC, he⟩ := rect_of_isFourCycle_inl x h'
        exact ⟨C, by simpa using hC, by rw [he, cycleEdges_rotate]⟩
      · exact absurd h.2.2.2.2.2.2.1 (bipGraph_not_adj_inr_inr x _ _)
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨a₁, a₂, b₁, b₂, ha, hb, hr, hc⟩ := C.exists_eq
    obtain ⟨h1, h2, h3, h4⟩ := (present_iff_of_eq hr hc x).mp (by simpa using hC)
    refine ⟨.inl a₁, .inr b₁, .inl a₂, .inr b₂, ?_, ?_⟩
    · refine ⟨by simp, by simpa using ha, by simp, by simp, by simpa using hb, by simp,
        h1, h2, h3, h4⟩
    · rw [Rect.edges, hr, hc, image_crossEdge_product]

theorem Rect.rows_nonempty (C : Rect α β) : C.rows.Nonempty :=
  card_pos.mp (by simp [Rect.rows, C.1.2])

theorem Rect.cols_nonempty (C : Rect α β) : C.cols.Nonempty :=
  card_pos.mp (by simp [Rect.cols, C.2.2])

/-- A rectangle is determined by its edges. -/
theorem Rect.edges_injective : Function.Injective (Rect.edges : Rect α β → Finset (α × β)) := by
  intro C C' h
  have hr : C.rows = C'.rows := by
    simpa only [Rect.edges, product_image_fst C.cols_nonempty,
      product_image_fst C'.cols_nonempty] using congrArg (image Prod.fst) h
  have hc : C.cols = C'.cols := by
    simpa only [Rect.edges, product_image_snd C.rows_nonempty,
      product_image_snd C'.rows_nonempty] using congrArg (image Prod.snd) h
  exact Prod.ext (Subtype.ext hr) (Subtype.ext hc)

/-- **Each four-cycle of `bipGraph x` comes from exactly one present rectangle**, so the two
counts agree. -/
theorem card_fourCycles_bipGraph [Fintype α] [Fintype β] (x : α × β → Bool) :
    #(fourCycles (bipGraph x)) = #(univ.filter fun C : Rect α β => C.Present x) := by
  rw [fourCycles_bipGraph]
  refine card_image_of_injective _ fun C C' h => Rect.edges_injective ?_
  exact image_injective crossEdge_injective h

/-- `bipGraph x` contains a four-cycle exactly when some rectangle is present in `x`. -/
theorem hasFourCycle_bipGraph_iff [Fintype α] [Fintype β] (x : α × β → Bool) :
    HasFourCycle (bipGraph x) ↔ ∃ C : Rect α β, C.Present x := by
  rw [hasFourCycle_iff_nonempty, fourCycles_bipGraph]
  simp [Finset.Nonempty]

/-- On the smallest host, `K_{2,2}`, there is exactly one four-cycle. -/
theorem card_fourCycles_K22 : #(fourCycles (bipGraph fun _ : Fin 2 × Fin 2 => true)) = 1 := by
  rw [card_fourCycles_bipGraph]
  simp [Rect.Present, Fintype.card_finset_len]

end Bipartite

/-! ## Counting pairs -/

namespace Pair

variable [DecidableEq α]

theorem card_univ [Fintype α] : Fintype.card (Pair α) = (Fintype.card α).choose 2 :=
  Fintype.card_finset_len 2

/-- A pair containing `u` is `{u, w}` for some `w ≠ u`. -/
theorem exists_eq_insert (R : Pair α) {u : α} (hu : u ∈ R.1) : ∃ w, w ≠ u ∧ R.1 = {u, w} := by
  obtain ⟨x, y, hxy, h⟩ := card_eq_two.mp R.2
  rw [h, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨y, hxy.symm, h⟩
  · exact ⟨x, hxy, by rw [h, pair_comm]⟩

/-- A pair containing two distinct elements is the pair of them. -/
theorem eq_of_mem_of_mem (R : Pair α) {u w : α} (huw : u ≠ w) (hu : u ∈ R.1) (hw : w ∈ R.1) :
    R.1 = {u, w} := by
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [R.2, card_pair huw])
  intro z hz
  rw [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

/-- `a - 1` pairs contain a given element. -/
theorem card_mem [Fintype α] (u : α) :
    #(univ.filter fun R : Pair α => u ∈ R.1) = Fintype.card α - 1 := by
  have h : #(univ.erase u) = Fintype.card α - 1 := by
    rw [card_erase_of_mem (mem_univ u), Finset.card_univ]
  rw [← h]
  refine (card_bij (fun w hw => (⟨{u, w}, card_pair (ne_of_mem_erase hw).symm⟩ : Pair α))
    ?_ ?_ ?_).symm
  · intro w _
    simp
  · intro w hw w' _ h
    have h2 : ({u, w} : Finset α) = {u, w'} := congrArg Subtype.val h
    have hmem : w ∈ ({u, w'} : Finset α) := by
      rw [← h2]
      simp
    rcases mem_insert.mp hmem with h' | h'
    · exact absurd h' (ne_of_mem_erase hw)
    · exact mem_singleton.mp h'
  · intro R hR
    obtain ⟨w, hw, h⟩ := Pair.exists_eq_insert R (by simpa using hR)
    exact ⟨w, by simpa using hw, Subtype.ext h.symm⟩

/-- Exactly one pair contains two given distinct elements. -/
theorem card_mem_mem [Fintype α] {u w : α} (huw : u ≠ w) :
    #(univ.filter fun R : Pair α => u ∈ R.1 ∧ w ∈ R.1) = 1 := by
  rw [card_eq_one]
  refine ⟨⟨{u, w}, card_pair huw⟩, ?_⟩
  ext R
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hu, hw⟩
    exact Subtype.ext (R.eq_of_mem_of_mem huw hu hw)
  · rintro rfl
    simp

/-- `a - 2` pairs contain `u` and avoid `w ≠ u`. -/
theorem card_mem_notMem [Fintype α] {u w : α} (huw : u ≠ w) :
    #(univ.filter fun R : Pair α => u ∈ R.1 ∧ w ∉ R.1) = Fintype.card α - 2 := by
  have h := card_filter_add_card_filter_not (s := univ.filter fun R : Pair α => u ∈ R.1)
    (fun R => w ∈ R.1)
  rw [filter_filter, filter_filter, card_mem_mem huw, card_mem] at h
  omega

/-- `C(a-1, 2)` pairs avoid a given element. -/
theorem card_notMem [Fintype α] (v : α) :
    #(univ.filter fun R : Pair α => v ∉ R.1) = (Fintype.card α - 1).choose 2 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Pair α))) (fun R => v ∈ R.1)
  rw [card_mem, Finset.card_univ, Pair.card_univ] at h
  have ha : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos ha).symm⟩
  rw [hk, Nat.choose_succ_succ', Nat.choose_one_right] at h
  rw [hk, add_tsub_cancel_right]
  have h2 : k.choose (1 + 1) = k.choose 2 := rfl
  omega

/-- The number of elements of a pair `{x, y}` lying in `S`. -/
private lemma card_inter_pair (S : Finset α) {x y : α} (hxy : x ≠ y) :
    #(S ∩ {x, y}) = (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
  rw [inter_comm, ← filter_mem_eq_inter, card_filter, sum_pair hxy]

/-- `2(a - 2)` pairs share exactly one element with a given pair. -/
theorem card_inter_eq_one [Fintype α] (R : Pair α) :
    #(univ.filter fun R' : Pair α => #(R'.1 ∩ R.1) = 1) = 2 * (Fintype.card α - 2) := by
  obtain ⟨x, y, hxy, hR⟩ := card_eq_two.mp R.2
  have key : ∀ R' : Pair α, #(R'.1 ∩ R.1) = 1 ↔
      (x ∈ R'.1 ∧ y ∉ R'.1) ∨ (y ∈ R'.1 ∧ x ∉ R'.1) := by
    intro R'
    rw [hR, card_inter_pair _ hxy]
    split_ifs <;> simp_all
  simp_rw [key]
  rw [filter_or, card_union_of_disjoint, card_mem_notMem hxy, card_mem_notMem hxy.symm]
  · ring
  · rw [disjoint_filter]
    rintro R' - ⟨hx, -⟩ ⟨-, hx'⟩
    exact hx' hx

/-- A pair sharing two elements with the pair `R` is `R`. -/
theorem eq_of_card_inter {R R' : Pair α} (h : #(R'.1 ∩ R.1) = 2) : R' = R := by
  have h1 : R'.1 ∩ R.1 = R'.1 :=
    eq_of_subset_of_card_le inter_subset_left (by rw [h, R'.2])
  have h2 : R'.1 ∩ R.1 = R.1 :=
    eq_of_subset_of_card_le inter_subset_right (by rw [h, R.2])
  exact Subtype.ext (h1.symm.trans h2)

/-- Only the pair itself shares two elements with a pair. -/
theorem card_inter_eq_two [Fintype α] (R : Pair α) :
    #(univ.filter fun R' : Pair α => #(R'.1 ∩ R.1) = 2) = 1 := by
  rw [card_eq_one]
  refine ⟨R, ?_⟩
  ext R'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨eq_of_card_inter, fun h => ?_⟩
  rw [h, inter_self]
  exact R.2

/-- A pair shares at most two elements with another pair. -/
theorem card_inter_le_two (R R' : Pair α) : #(R'.1 ∩ R.1) ≤ 2 :=
  (card_le_card inter_subset_right).trans R.2.le

end Pair

/-! ## The shape of a rectangle -/

namespace Rect

variable [DecidableEq α] [DecidableEq β]

/-- **A rectangle has four edges.** -/
theorem card_edges (C : Rect α β) : #C.edges = 4 := by
  simp [edges, rows, cols, card_product, C.1.2, C.2.2]

theorem edges_inter (C C' : Rect α β) :
    C'.edges ∩ C.edges = (C'.rows ∩ C.rows) ×ˢ (C'.cols ∩ C.cols) :=
  product_inter_product

theorem card_edges_inter (C C' : Rect α β) :
    #(C'.edges ∩ C.edges) = #(C'.rows ∩ C.rows) * #(C'.cols ∩ C.cols) := by
  rw [edges_inter, card_product]

/-- **A rectangle sharing three edges with `C` is `C`.** -/
theorem eq_of_three_le_card_inter {C C' : Rect α β} (h : 3 ≤ #(C'.edges ∩ C.edges)) :
    C' = C := by
  rw [card_edges_inter] at h
  have hr : #(C'.rows ∩ C.rows) ≤ 2 := Pair.card_inter_le_two C.1 C'.1
  have hc : #(C'.cols ∩ C.cols) ≤ 2 := Pair.card_inter_le_two C.2 C'.2
  have hr2 : #(C'.rows ∩ C.rows) = 2 := by
    by_contra hne
    have := Nat.mul_le_mul (show #(C'.rows ∩ C.rows) ≤ 1 by omega) hc
    omega
  have hc2 : #(C'.cols ∩ C.cols) = 2 := by
    by_contra hne
    have := Nat.mul_le_mul hr (show #(C'.cols ∩ C.cols) ≤ 1 by omega)
    omega
  exact Prod.ext (Pair.eq_of_card_inter hr2) (Pair.eq_of_card_inter hc2)

/-- **Two opposite edges determine the rectangle.** If two rectangles both contain `(u, v)` and
`(u', v')` with `u ≠ u'` and `v ≠ v'`, they are equal. -/
theorem eq_of_opposite {C C' : Rect α β} {u u' : α} {v v' : β} (hu : u ≠ u') (hv : v ≠ v')
    (h₁ : (u, v) ∈ C.edges) (h₂ : (u', v') ∈ C.edges) (h₁' : (u, v) ∈ C'.edges)
    (h₂' : (u', v') ∈ C'.edges) : C = C' := by
  simp only [mem_edges] at h₁ h₂ h₁' h₂'
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (Pair.eq_of_mem_of_mem C.1 hu h₁.1 h₂.1).trans
      (Pair.eq_of_mem_of_mem C'.1 hu h₁'.1 h₂'.1).symm
  · exact (Pair.eq_of_mem_of_mem C.2 hv h₁.2 h₂.2).trans
      (Pair.eq_of_mem_of_mem C'.2 hv h₁'.2 h₂'.2).symm

/-- The **transposed** rectangle, with rows and columns exchanged. -/
def swap (C : Rect α β) : Rect β α := Prod.swap C

@[simp] theorem swap_swap (C : Rect α β) : C.swap.swap = C := rfl

@[simp] theorem rows_swap (C : Rect α β) : C.swap.rows = C.cols := rfl

@[simp] theorem cols_swap (C : Rect α β) : C.swap.cols = C.rows := rfl

theorem swap_injective : Function.Injective (swap : Rect α β → Rect β α) :=
  Prod.swap_injective

theorem mem_edges_swap {C : Rect α β} {e : α × β} : e.swap ∈ C.swap.edges ↔ e ∈ C.edges := by
  simp [mem_edges, and_comm]

theorem edges_swap (C : Rect α β) : C.swap.edges = C.edges.image Prod.swap := by
  ext e
  rw [mem_image]
  constructor
  · intro h
    exact ⟨e.swap, by simpa [← mem_edges_swap (C := C)] using h, e.swap_swap⟩
  · rintro ⟨e', he', rfl⟩
    exact mem_edges_swap.mpr he'

theorem present_swap {C : Rect α β} {x : α × β → Bool} :
    C.swap.Present (x ∘ Prod.swap) ↔ C.Present x := by
  constructor
  · intro h e he
    simpa using h e.swap (mem_edges_swap.mpr he)
  · intro h e he
    simpa using h e.swap (by simpa [← mem_edges_swap (C := C)] using he)

end Rect

/-! ## Counting rectangles -/

section Counting

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Conditions on the rows and on the columns of a rectangle count independently. -/
theorem card_filter_rect (p : Pair α → Prop) (q : Pair β → Prop) [DecidablePred p]
    [DecidablePred q] :
    #(univ.filter fun C : Rect α β => p C.1 ∧ q C.2) =
      #(univ.filter p) * #(univ.filter q) := by
  rw [← univ_product_univ, filter_product, card_product]

/-- **The number of rectangles**, `M = C(a, 2) C(b, 2)`. -/
theorem card_rect :
    Fintype.card (Rect α β) = (Fintype.card α).choose 2 * (Fintype.card β).choose 2 := by
  rw [Fintype.card_prod, Pair.card_univ, Pair.card_univ]

/-- `M = C(n, 2)²` in the square case. -/
theorem card_rect_fin (n : ℕ) : Fintype.card (Rect (Fin n) (Fin n)) = n.choose 2 ^ 2 := by
  rw [card_rect, Fintype.card_fin, sq]

/-! ### Overlaps with a fixed rectangle -/

/-- **`4(a-2)(b-2)` rectangles share exactly one edge with `C`.** -/
theorem card_share_one (C : Rect α β) :
    #(univ.filter fun C' : Rect α β => #(C'.edges ∩ C.edges) = 1) =
      4 * (Fintype.card α - 2) * (Fintype.card β - 2) := by
  simp_rw [Rect.card_edges_inter, mul_eq_one]
  rw [card_filter_rect (fun R : Pair α => #(R.1 ∩ C.rows) = 1)
      (fun K : Pair β => #(K.1 ∩ C.cols) = 1),
    Pair.card_inter_eq_one C.1, Pair.card_inter_eq_one C.2]
  ring

/-- **`2(a-2) + 2(b-2)` rectangles share exactly two edges with `C`**: the two shared edges lie in
one row (`2(a-2)` choices) or in one column (`2(b-2)`). -/
theorem card_share_two (C : Rect α β) :
    #(univ.filter fun C' : Rect α β => #(C'.edges ∩ C.edges) = 2) =
      2 * (Fintype.card α - 2) + 2 * (Fintype.card β - 2) := by
  have key : ∀ C' : Rect α β, #(C'.edges ∩ C.edges) = 2 ↔
      (#(C'.1.1 ∩ C.rows) = 1 ∧ #(C'.2.1 ∩ C.cols) = 2) ∨
        (#(C'.1.1 ∩ C.rows) = 2 ∧ #(C'.2.1 ∩ C.cols) = 1) := by
    intro C'
    rw [Rect.card_edges_inter]
    have hr : #(C'.rows ∩ C.rows) ≤ 2 := Pair.card_inter_le_two C.1 C'.1
    have hc : #(C'.cols ∩ C.cols) ≤ 2 := Pair.card_inter_le_two C.2 C'.2
    change #(C'.rows ∩ C.rows) * #(C'.cols ∩ C.cols) = 2 ↔
      (#(C'.rows ∩ C.rows) = 1 ∧ #(C'.cols ∩ C.cols) = 2) ∨
        (#(C'.rows ∩ C.rows) = 2 ∧ #(C'.cols ∩ C.cols) = 1)
    interval_cases #(C'.rows ∩ C.rows) <;> interval_cases #(C'.cols ∩ C.cols) <;> simp
  simp_rw [key]
  rw [filter_or, card_union_of_disjoint,
    card_filter_rect (fun R : Pair α => #(R.1 ∩ C.rows) = 1)
      (fun K : Pair β => #(K.1 ∩ C.cols) = 2),
    card_filter_rect (fun R : Pair α => #(R.1 ∩ C.rows) = 2)
      (fun K : Pair β => #(K.1 ∩ C.cols) = 1),
    Pair.card_inter_eq_one C.1, Pair.card_inter_eq_one C.2, Pair.card_inter_eq_two C.1,
    Pair.card_inter_eq_two C.2]
  · ring
  · rw [disjoint_filter]
    rintro C' - ⟨h1, -⟩ ⟨h2, -⟩
    omega

/-- `4(n-2)²` rectangles share exactly one edge with `C`, in the square case. -/
theorem card_share_one_fin {n : ℕ} (C : Rect (Fin n) (Fin n)) :
    #(univ.filter fun C' : Rect (Fin n) (Fin n) => #(C'.edges ∩ C.edges) = 1) =
      4 * (n - 2) ^ 2 := by
  rw [card_share_one, Fintype.card_fin]
  ring

/-- `4(n-2)` rectangles share exactly two edges with `C`, in the square case. -/
theorem card_share_two_fin {n : ℕ} (C : Rect (Fin n) (Fin n)) :
    #(univ.filter fun C' : Rect (Fin n) (Fin n) => #(C'.edges ∩ C.edges) = 2) =
      4 * (n - 2) := by
  rw [card_share_two, Fintype.card_fin]
  ring

/-! ### Incidences of a fixed query -/

/-- **`(a-1)(b-1)` rectangles contain the edge `e`.** -/
theorem card_mem_edges (e : α × β) :
    #(univ.filter fun C : Rect α β => e ∈ C.edges) =
      (Fintype.card α - 1) * (Fintype.card β - 1) := by
  simp_rw [Rect.mem_edges]
  rw [card_filter_rect (fun R : Pair α => e.1 ∈ R.1) (fun K : Pair β => e.2 ∈ K.1),
    Pair.card_mem, Pair.card_mem]

/-- `(n-1)²` rectangles contain the edge `e`, in the square case. -/
theorem card_mem_edges_fin {n : ℕ} (e : Fin n × Fin n) :
    #(univ.filter fun C : Rect (Fin n) (Fin n) => e ∈ C.edges) = (n - 1) ^ 2 := by
  rw [card_mem_edges, Fintype.card_fin, sq]

/-- An edge `(u, v')` sharing the endpoint `u` with `e = (u, v)` lies in `a - 1` rectangles
through `e`. -/
theorem card_mem_edges_adj_row (u : α) {v v' : β} (hv : v ≠ v') :
    #(univ.filter fun C : Rect α β => (u, v) ∈ C.edges ∧ (u, v') ∈ C.edges) =
      Fintype.card α - 1 := by
  have key : ∀ C : Rect α β, ((u, v) ∈ C.edges ∧ (u, v') ∈ C.edges) ↔
      (u ∈ C.1.1 ∧ (v ∈ C.2.1 ∧ v' ∈ C.2.1)) := by
    intro C
    simp only [Rect.mem_edges, Rect.rows, Rect.cols]
    tauto
  simp_rw [key]
  rw [card_filter_rect (fun R : Pair α => u ∈ R.1) (fun K : Pair β => v ∈ K.1 ∧ v' ∈ K.1),
    Pair.card_mem, Pair.card_mem_mem hv, mul_one]

/-- An edge `(u', v)` sharing the endpoint `v` with `e = (u, v)` lies in `b - 1` rectangles
through `e`. -/
theorem card_mem_edges_adj_col {u u' : α} (v : β) (hu : u ≠ u') :
    #(univ.filter fun C : Rect α β => (u, v) ∈ C.edges ∧ (u', v) ∈ C.edges) =
      Fintype.card β - 1 := by
  have key : ∀ C : Rect α β, ((u, v) ∈ C.edges ∧ (u', v) ∈ C.edges) ↔
      ((u ∈ C.1.1 ∧ u' ∈ C.1.1) ∧ v ∈ C.2.1) := by
    intro C
    simp only [Rect.mem_edges, Rect.rows, Rect.cols]
    tauto
  simp_rw [key]
  rw [card_filter_rect (fun R : Pair α => u ∈ R.1 ∧ u' ∈ R.1) (fun K : Pair β => v ∈ K.1),
    Pair.card_mem, Pair.card_mem_mem hu, one_mul]

/-- **An edge opposite to `e` lies in exactly one rectangle through `e`.** -/
theorem card_mem_edges_opp {u u' : α} {v v' : β} (hu : u ≠ u') (hv : v ≠ v') :
    #(univ.filter fun C : Rect α β => (u, v) ∈ C.edges ∧ (u', v') ∈ C.edges) = 1 := by
  have key : ∀ C : Rect α β, ((u, v) ∈ C.edges ∧ (u', v') ∈ C.edges) ↔
      ((u ∈ C.1.1 ∧ u' ∈ C.1.1) ∧ (v ∈ C.2.1 ∧ v' ∈ C.2.1)) := by
    intro C
    simp only [Rect.mem_edges, Rect.rows, Rect.cols]
    tauto
  simp_rw [key]
  rw [card_filter_rect (fun R : Pair α => u ∈ R.1 ∧ u' ∈ R.1)
      (fun K : Pair β => v ∈ K.1 ∧ v' ∈ K.1), Pair.card_mem_mem hu, Pair.card_mem_mem hv]

/-- **The family `𝓑_u`** for the query `e = (u, v)`: the rectangles containing the vertex `u`
and avoiding the vertex `v`. -/
def oneEndRow (u : α) (v : β) : Finset (Rect α β) :=
  univ.filter fun C => u ∈ C.rows ∧ v ∉ C.cols

/-- **The family `𝓑_v`** for the query `e = (u, v)`: the rectangles containing the vertex `v`
and avoiding the vertex `u`. -/
def oneEndCol (u : α) (v : β) : Finset (Rect α β) :=
  univ.filter fun C => v ∈ C.cols ∧ u ∉ C.rows

/-- `𝓑_v` is the transpose of the family `𝓑_u` with the roles of the two sides exchanged. -/
theorem oneEndCol_eq_map_swap (u : α) (v : β) :
    oneEndCol u v = (oneEndRow v u).image Rect.swap := by
  ext C
  simp only [oneEndCol, oneEndRow, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    exact ⟨C.swap, by simpa using h, C.swap_swap⟩
  · rintro ⟨C', h, rfl⟩
    simpa using h

/-- A rectangle containing both endpoints of `e` contains `e`; so the rectangles touching `e`
split into those through `e`, `𝓑_u` and `𝓑_v`. -/
theorem mem_edges_of_mem_of_mem {C : Rect α β} {u : α} {v : β} (hu : u ∈ C.rows)
    (hv : v ∈ C.cols) : (u, v) ∈ C.edges :=
  Rect.mem_edges.mpr ⟨hu, hv⟩

/-- `|𝓑_u| = (a-1) C(b-1, 2)`. -/
theorem card_oneEndRow (u : α) (v : β) :
    #(oneEndRow u v) = (Fintype.card α - 1) * (Fintype.card β - 1).choose 2 := by
  rw [oneEndRow, card_filter_rect (fun R : Pair α => u ∈ R.1) (fun K : Pair β => v ∉ K.1),
    Pair.card_mem, Pair.card_notMem]

/-- `|𝓑_v| = (b-1) C(a-1, 2)`. -/
theorem card_oneEndCol (u : α) (v : β) :
    #(oneEndCol u v) = (Fintype.card β - 1) * (Fintype.card α - 1).choose 2 := by
  rw [oneEndCol_eq_map_swap, card_image_of_injective _ Rect.swap_injective, card_oneEndRow]

/-- An edge `(u, v')` in row `u`, `v' ≠ v`, lies in `(a-1)(b-2)` rectangles of `𝓑_u`. -/
theorem card_oneEndRow_mem_row (u : α) {v v' : β} (hv : v' ≠ v) :
    #((oneEndRow u v).filter fun C => (u, v') ∈ C.edges) =
      (Fintype.card α - 1) * (Fintype.card β - 2) := by
  have key : ∀ C : Rect α β, ((u ∈ C.rows ∧ v ∉ C.cols) ∧ (u, v') ∈ C.edges) ↔
      (u ∈ C.1.1 ∧ (v' ∈ C.2.1 ∧ v ∉ C.2.1)) := by
    intro C
    simp only [Rect.mem_edges, Rect.rows, Rect.cols]
    tauto
  rw [oneEndRow, filter_filter]
  simp_rw [key]
  rw [card_filter_rect (fun R : Pair α => u ∈ R.1) (fun K : Pair β => v' ∈ K.1 ∧ v ∉ K.1),
    Pair.card_mem, Pair.card_mem_notMem hv]

/-- An edge `(u', v')` with `u' ≠ u` and `v' ≠ v` lies in `b - 2` rectangles of `𝓑_u`. -/
theorem card_oneEndRow_mem_other {u u' : α} {v v' : β} (hu : u' ≠ u) (hv : v' ≠ v) :
    #((oneEndRow u v).filter fun C => (u', v') ∈ C.edges) = Fintype.card β - 2 := by
  have key : ∀ C : Rect α β, ((u ∈ C.rows ∧ v ∉ C.cols) ∧ (u', v') ∈ C.edges) ↔
      ((u ∈ C.1.1 ∧ u' ∈ C.1.1) ∧ (v' ∈ C.2.1 ∧ v ∉ C.2.1)) := by
    intro C
    simp only [Rect.mem_edges, Rect.rows, Rect.cols]
    tauto
  rw [oneEndRow, filter_filter]
  simp_rw [key]
  rw [card_filter_rect (fun R : Pair α => u ∈ R.1 ∧ u' ∈ R.1)
      (fun K : Pair β => v' ∈ K.1 ∧ v ∉ K.1), Pair.card_mem_mem hu.symm,
    Pair.card_mem_notMem hv, one_mul]

/-- An edge `(u', v)` in column `v`, `u' ≠ u`, lies in `(b-1)(a-2)` rectangles of `𝓑_v`. -/
theorem card_oneEndCol_mem_col {u u' : α} (v : β) (hu : u' ≠ u) :
    #((oneEndCol u v).filter fun C => (u', v) ∈ C.edges) =
      (Fintype.card β - 1) * (Fintype.card α - 2) := by
  have key : ∀ C : Rect α β, ((v ∈ C.cols ∧ u ∉ C.rows) ∧ (u', v) ∈ C.edges) ↔
      ((u' ∈ C.1.1 ∧ u ∉ C.1.1) ∧ v ∈ C.2.1) := by
    intro C
    simp only [Rect.mem_edges, Rect.rows, Rect.cols]
    tauto
  rw [oneEndCol, filter_filter]
  simp_rw [key]
  rw [card_filter_rect (fun R : Pair α => u' ∈ R.1 ∧ u ∉ R.1) (fun K : Pair β => v ∈ K.1),
    Pair.card_mem, Pair.card_mem_notMem hu, mul_comm]

/-- An edge `(u', v')` with `u' ≠ u` and `v' ≠ v` lies in `a - 2` rectangles of `𝓑_v`. -/
theorem card_oneEndCol_mem_other {u u' : α} {v v' : β} (hu : u' ≠ u) (hv : v' ≠ v) :
    #((oneEndCol u v).filter fun C => (u', v') ∈ C.edges) = Fintype.card α - 2 := by
  have key : ∀ C : Rect α β, ((v ∈ C.cols ∧ u ∉ C.rows) ∧ (u', v') ∈ C.edges) ↔
      ((u' ∈ C.1.1 ∧ u ∉ C.1.1) ∧ (v ∈ C.2.1 ∧ v' ∈ C.2.1)) := by
    intro C
    simp only [Rect.mem_edges, Rect.rows, Rect.cols]
    tauto
  rw [oneEndCol, filter_filter]
  simp_rw [key]
  rw [card_filter_rect (fun R : Pair α => u' ∈ R.1 ∧ u ∉ R.1)
      (fun K : Pair β => v ∈ K.1 ∧ v' ∈ K.1), Pair.card_mem_notMem hu,
    Pair.card_mem_mem hv.symm, mul_one]

end Counting

/-! ### The multiplicity table in the square case

The "copies per edge" column of the paper's table: `n-1`, `1`, `(n-1)(n-2)`, `n-2`. The entry
`1` (an edge opposite to `e`) is `card_mem_edges_opp` itself. -/

section Square

variable {n : ℕ}

/-- `𝒜`, an edge adjacent to `e` at the shared endpoint `u`: `n - 1` copies. -/
theorem card_mem_edges_adj_row_fin (u : Fin n) {v v' : Fin n} (hv : v ≠ v') :
    #(univ.filter fun C : Rect (Fin n) (Fin n) => (u, v) ∈ C.edges ∧ (u, v') ∈ C.edges) =
      n - 1 := by
  rw [card_mem_edges_adj_row u hv, Fintype.card_fin]

/-- `𝒜`, an edge adjacent to `e` at the shared endpoint `v`: `n - 1` copies. -/
theorem card_mem_edges_adj_col_fin {u u' : Fin n} (v : Fin n) (hu : u ≠ u') :
    #(univ.filter fun C : Rect (Fin n) (Fin n) => (u, v) ∈ C.edges ∧ (u', v) ∈ C.edges) =
      n - 1 := by
  rw [card_mem_edges_adj_col v hu, Fintype.card_fin]

/-- `𝓑_u`, an edge in row `u`: `(n - 1)(n - 2)` copies. -/
theorem card_oneEndRow_mem_row_fin (u : Fin n) {v v' : Fin n} (hv : v' ≠ v) :
    #((oneEndRow u v).filter fun C => (u, v') ∈ C.edges) = (n - 1) * (n - 2) := by
  rw [card_oneEndRow_mem_row u hv, Fintype.card_fin]

/-- `𝓑_u`, an edge in the other row: `n - 2` copies. -/
theorem card_oneEndRow_mem_other_fin {u u' v v' : Fin n} (hu : u' ≠ u) (hv : v' ≠ v) :
    #((oneEndRow u v).filter fun C => (u', v') ∈ C.edges) = n - 2 := by
  rw [card_oneEndRow_mem_other hu hv, Fintype.card_fin]

end Square

end QuantumQueryProblems.FourCycle
