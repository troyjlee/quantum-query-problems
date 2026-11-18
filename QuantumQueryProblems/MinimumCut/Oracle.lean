import QuantumQueryProblems.MinimumCut.Basic
import Mathlib.Data.Finset.Sort

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Minimum cut: the adjacency matrix and adjacency array readings

[AL, Sections 2.3 and 6.1]. The input graph has the vertex set `Fin n`, as in the paper, which
labels the vertices `1, …, n`. A whole edge weight is read in one query, through a fixed map
`code : ℚ → C` to a finite alphabet `C` (the paper's binary fixed-point encoding is one choice);
query bounds hold for every alphabet and every code. The readings below are the inputs of the
library's native value oracle (`QuantumQueryComplexity.QAlg`).

**Adjacency matrix** (`matrixRead`): a query is an unordered pair of distinct vertices
(`Pair n`), and the answer is the code of its weight (`code 0` when there is no edge).

**Adjacency array** (`arrayRead`): a query is either `Sum.inl v`, asking the degree of `v`, or
`Sum.inr (v, i)`, asking for the `i`-th neighbour of `v`. The answer to `Sum.inr (v, i)` is the
neighbour `u` together with the code of `w(v, u)`, or the sentinel `none` when `i ≥ deg v`. The
order of each list is given by a **neighbour table** `nb : NbrTable n`; it is valid for `G`
(`IsNbrTable`) if, for every `v`, the slots `i < deg v` list the neighbours of `v` without
repetition and the remaining slots are empty. In the adjacency array model the order is
arbitrary but fixed, so an algorithm must be correct for every valid table.

**Ordered adjacency array** [AL, Section 6.1]: the table lists every neighbourhood in increasing
order of labels (`IsSortedTable`). There is exactly one such table, `sortedTable G`
(`isSortedTable_sortedTable`, `IsSortedTable.eq_sortedTable`), and `orderedRead` is its array.

## Main definitions

* `Pair n`, `matrixRead code G`.
* `ArrayQuery n`, `ArrayAnswer n C`, `NbrTable n`, `arrayRead code G nb`.
* `IsNbrTable G nb`, `IsSortedTable G nb`, `sortedTable G`, `orderedRead code G`.
-/

namespace QuantumQueryProblems.MinimumCut

open Finset

variable {n : ℕ} {C : Type}

/-! ## The adjacency matrix -/

/-- **Adjacency-matrix queries**: unordered pairs of distinct vertices of `Fin n`. -/
abbrev Pair (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- **The adjacency matrix reading** [AL, Section 2.3]: the pair `{u, v}` answers the code of
`w(u, v)`. -/
def matrixRead (code : ℚ → C) (G : WGraph (Fin n)) : Pair n → C :=
  fun e => code (G.wPair e.1)

/-! ## Adjacency arrays -/

/-- **Adjacency-array queries**: `Sum.inl v` asks the degree of `v`; `Sum.inr (v, i)` asks for the
`i`-th neighbour of `v`. -/
abbrev ArrayQuery (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

/-- **Adjacency-array answers**: a degree, or a neighbour with the code of the edge weight
(`none` for an empty slot). -/
abbrev ArrayAnswer (n : ℕ) (C : Type) := Fin (n + 1) ⊕ Option (Fin n × C)

/-- **A neighbour table**: `nb v i` is the `i`-th entry of the list of `v`, if any. -/
abbrev NbrTable (n : ℕ) := Fin n → Fin n → Option (Fin n)

theorem WGraph.deg_lt_succ (G : WGraph (Fin n)) (v : Fin n) : G.deg v < n + 1 := by
  have h := card_le_univ (G.nbrs v)
  rw [Fintype.card_fin] at h
  exact Nat.lt_succ_of_le h

/-- The degree of `v` as a degree-query answer. -/
def degAnswer (G : WGraph (Fin n)) (v : Fin n) : Fin (n + 1) := ⟨G.deg v, G.deg_lt_succ v⟩

/-- **The adjacency array reading** [AL, Section 2.3] of `G` with neighbour table `nb`: degrees,
and for `(v, i)` the `i`-th entry `u` of the list of `v` with the code of `w(v, u)`. -/
def arrayRead (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n) :
    ArrayQuery n → ArrayAnswer n C
  | .inl v => .inl (degAnswer G v)
  | .inr (v, i) => .inr ((nb v i).map fun u => (u, code (G.w v u)))

/-- **A valid neighbour table for `G`**: for every vertex `v`, the slots `i < deg v` hold the
neighbours of `v`, each exactly once, and the other slots are empty. -/
structure IsNbrTable (G : WGraph (Fin n)) (nb : NbrTable n) : Prop where
  /-- Exactly the first `deg v` slots are filled. -/
  isSome_iff : ∀ v i, (nb v i).isSome ↔ (i : ℕ) < G.deg v
  /-- Every entry is a neighbour. -/
  mem_nbrs : ∀ v i u, nb v i = some u → u ∈ G.nbrs v
  /-- No neighbour is listed twice. -/
  injective : ∀ v i j u, nb v i = some u → nb v j = some u → i = j
  /-- Every neighbour is listed. -/
  surjective : ∀ v u, u ∈ G.nbrs v → ∃ i, nb v i = some u

/-- **A sorted neighbour table** [AL, Section 6.1]: valid, with every list in increasing order of
labels. -/
def IsSortedTable (G : WGraph (Fin n)) (nb : NbrTable n) : Prop :=
  IsNbrTable G nb ∧ ∀ v i j u u', i < j → nb v i = some u → nb v j = some u' → u < u'

/-- **The sorted neighbour table**: the `i`-th entry of the list of `v` is its `i`-th smallest
neighbour. -/
def sortedTable (G : WGraph (Fin n)) : NbrTable n := fun v i =>
  if h : (i : ℕ) < (G.nbrs v).card then some ((G.nbrs v).orderEmbOfFin rfl ⟨i, h⟩) else none

/-- **The ordered adjacency array reading** [AL, Section 6.1]. -/
def orderedRead (code : ℚ → C) (G : WGraph (Fin n)) : ArrayQuery n → ArrayAnswer n C :=
  arrayRead code G (sortedTable G)

/-- The sorted table is sorted and valid. -/
theorem isSortedTable_sortedTable (G : WGraph (Fin n)) : IsSortedTable G (sortedTable G) := by
  sorry

/-- A sorted table is the sorted table: the ordered adjacency array of `G` is unique. -/
theorem IsSortedTable.eq_sortedTable {G : WGraph (Fin n)} {nb : NbrTable n}
    (h : IsSortedTable G nb) : nb = sortedTable G := by
  sorry

end QuantumQueryProblems.MinimumCut
