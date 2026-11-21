import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

set_option linter.style.header false

/-!
# Four-cycles, bipartite inputs and rectangles

A **four-cycle** of a simple graph is four distinct vertices `a, b, c, d` with the cyclic edges
`ab`, `bc`, `cd`, `da` present (`IsFourCycle`). Chords are allowed. `fourCycles G` collects the
four-cycles of `G`, each once, as its set of four edges.

The hard inputs of the lower bound are bipartite graphs with a public bipartition `α ⊕ β`, given
by their cross-edge bits `x : α × β → Bool` (`bipGraph x`). A four-cycle of such a graph is an
all-ones `2 × 2` submatrix of `x`, a **rectangle**: two rows and two columns (`Rect α β`), whose
four edges are the Cartesian product of the rows and the columns (`Rect.edges`). The rectangle
`C` is **present** in `x` when all four of its edges are (`Rect.Present`). The correspondence
between present rectangles and four-cycles, and the counting facts about rectangles, are in
`QuantumQueryProblems.FourCycle.Lower.Rectangles`.

## Main definitions

* `IsFourCycle`, `HasFourCycle`, `cycleEdges`, `fourCycles`; `hasFourCycle_iff_commonNeighbors`;
* `Lower.adjRead`, `Lower.fourCycleAnswer`: the adjacency read and the answer of both bounds;
* `bipGraph`, `crossEdge`;
* `Pair`, `Rect`, `Rect.rows`, `Rect.cols`, `Rect.edges`, `Rect.Present`.
-/

namespace QuantumQueryProblems.FourCycle

/-! ## Four-cycles in a simple graph -/

section Graph

variable {V : Type} (G : SimpleGraph V)

/-- `a, b, c, d` is a **four-cycle** of `G`: four distinct vertices with the four cyclic edges
`ab`, `bc`, `cd` and `da` present. The chords `ac` and `bd` may or may not be edges. -/
def IsFourCycle (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

instance [DecidableEq V] [DecidableRel G.Adj] (a b c d : V) :
    Decidable (IsFourCycle G a b c d) := by
  unfold IsFourCycle; infer_instance

/-- `G` **contains a four-cycle**. -/
def HasFourCycle : Prop := ∃ a b c d, IsFourCycle G a b c d

/-- The edge set `{ab, bc, cd, da}` of the cycle `a, b, c, d`. -/
def cycleEdges [DecidableEq V] (a b c d : V) : Finset (Sym2 V) :=
  {s(a, b), s(b, c), s(c, d), s(d, a)}

/-- **The four-cycles of `G`**, each counted once, as its set of four edges. The eight ways of
traversing a cycle (four starting points, two directions) give the same edge set. -/
def fourCycles [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  ((Finset.univ : Finset (V × V × V × V)).filter
      fun t => IsFourCycle G t.1 t.2.1 t.2.2.1 t.2.2.2).image
    fun t => cycleEdges t.1 t.2.1 t.2.2.1 t.2.2.2

/-- `G` contains a four-cycle exactly when `fourCycles G` is nonempty. -/
theorem hasFourCycle_iff_nonempty [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    HasFourCycle G ↔ (fourCycles G).Nonempty := by
  simp [HasFourCycle, fourCycles, Finset.Nonempty]

/-- **Four-cycles by common neighbors**: `G` has a four-cycle iff two distinct vertices `v, u` have
two distinct common neighbors `a, b` (the cycle `v, a, u, b`, with `v` and `u` opposite). -/
theorem hasFourCycle_iff_commonNeighbors :
    HasFourCycle G ↔ ∃ v u, v ≠ u ∧
      ∃ a b, a ≠ b ∧ a ∈ G.commonNeighbors v u ∧ b ∈ G.commonNeighbors v u := by
  constructor
  · rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, h1, h2, h3, h4⟩
    refine ⟨a, c, hac, b, d, hbd, ?_, ?_⟩ <;> rw [SimpleGraph.mem_commonNeighbors]
    · exact ⟨h1, h2.symm⟩
    · exact ⟨h4.symm, h3⟩
  · rintro ⟨v, u, hvu, a, b, hab, ha, hb⟩
    rw [SimpleGraph.mem_commonNeighbors] at ha hb
    exact ⟨v, a, u, b, G.ne_of_adj ha.1, hvu, G.ne_of_adj hb.1, (G.ne_of_adj ha.2).symm, hab,
      G.ne_of_adj hb.2, ha.1, ha.2.symm, hb.2, hb.1.symm⟩

/-- In a graph without four-cycles, two distinct vertices have at most one common neighbor. -/
theorem commonNeighbors_subsingleton (hG : ¬ HasFourCycle G) {v u : V} (hvu : v ≠ u) :
    (G.commonNeighbors v u).Subsingleton := fun a ha b hb => by
  by_contra hab
  exact hG ((hasFourCycle_iff_commonNeighbors G).mpr ⟨v, u, hvu, a, b, hab, ha, hb⟩)

end Graph

/-! ## The adjacency read and the detection answer

Both the lower and the upper bound read an `N`-vertex graph in the unordered adjacency model and
decide `HasFourCycle`. The read and the answer were introduced with the lower-bound endpoints and
keep their names in the namespace `QuantumQueryProblems.FourCycle.Lower`. -/

namespace Lower

/-- **The unordered adjacency read** of an `N`-vertex graph: the bit at `s(u, v)` is `1` iff `uv`
is an edge. Diagonal pairs read `0`. -/
noncomputable def adjRead {N : ℕ} (G : SimpleGraph (Fin N)) : Sym2 (Fin N) → Bool := fun e => by
  classical exact decide (e ∈ G.edgeSet)

/-- **The detection answer**: `true` iff `G` contains a four-cycle. -/
noncomputable def fourCycleAnswer {V : Type} (G : SimpleGraph V) : Bool := by
  classical exact decide (HasFourCycle G)

theorem fourCycleAnswer_eq_true_iff {V : Type} (G : SimpleGraph V) :
    fourCycleAnswer G = true ↔ HasFourCycle G := by
  unfold fourCycleAnswer
  simp

end Lower

/-! ## Bipartite inputs -/

section Bipartite

variable {α β : Type}

/-- **The bipartite graph of `x`** on the vertex set `α ⊕ β`: `inl a` and `inr b` are adjacent
exactly when `x (a, b) = true`, and no two vertices on the same side are adjacent. -/
def bipGraph (x : α × β → Bool) : SimpleGraph (α ⊕ β) where
  Adj
    | .inl a, .inr b => x (a, b) = true
    | .inr b, .inl a => x (a, b) = true
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> simp at h⟩

@[simp] theorem bipGraph_adj_inl_inr (x : α × β → Bool) (a : α) (b : β) :
    (bipGraph x).Adj (.inl a) (.inr b) ↔ x (a, b) = true := Iff.rfl

@[simp] theorem bipGraph_adj_inr_inl (x : α × β → Bool) (a : α) (b : β) :
    (bipGraph x).Adj (.inr b) (.inl a) ↔ x (a, b) = true := Iff.rfl

@[simp] theorem bipGraph_not_adj_inl_inl (x : α × β → Bool) (a a' : α) :
    ¬ (bipGraph x).Adj (.inl a) (.inl a') := id

@[simp] theorem bipGraph_not_adj_inr_inr (x : α × β → Bool) (b b' : β) :
    ¬ (bipGraph x).Adj (.inr b) (.inr b') := id

instance (x : α × β → Bool) : DecidableRel (bipGraph x).Adj
  | .inl a, .inr b => inferInstanceAs (Decidable (x (a, b) = true))
  | .inr b, .inl a => inferInstanceAs (Decidable (x (a, b) = true))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- The edge of the complete bipartite graph on `α ⊕ β` with endpoints `inl e.1` and `inr e.2`. -/
def crossEdge (e : α × β) : Sym2 (α ⊕ β) := s(.inl e.1, .inr e.2)

theorem crossEdge_injective : Function.Injective (crossEdge : α × β → Sym2 (α ⊕ β)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simpa [crossEdge] using h

end Bipartite

/-! ## Rectangles -/

/-- An unordered pair of distinct elements of `α`, as a two-element finset. -/
abbrev Pair (α : Type) : Type := {s : Finset α // s.card = 2}

/-- **A rectangle**: a pair of rows and a pair of columns. -/
abbrev Rect (α β : Type) : Type := Pair α × Pair β

namespace Rect

variable {α β : Type}

/-- The two rows of a rectangle. -/
abbrev rows (C : Rect α β) : Finset α := C.1.1

/-- The two columns of a rectangle. -/
abbrev cols (C : Rect α β) : Finset β := C.2.1

/-- **The four edges** of a rectangle: its rows times its columns. -/
def edges (C : Rect α β) : Finset (α × β) := C.rows ×ˢ C.cols

theorem mem_edges {C : Rect α β} {e : α × β} : e ∈ C.edges ↔ e.1 ∈ C.rows ∧ e.2 ∈ C.cols :=
  Finset.mem_product

/-- The rectangle `C` is **present** in `x`: all four of its edges are. -/
def Present (C : Rect α β) (x : α × β → Bool) : Prop := ∀ e ∈ C.edges, x e = true

instance (C : Rect α β) : DecidablePred C.Present := fun _ => by
  unfold Present; infer_instance

end Rect

end QuantumQueryProblems.FourCycle
