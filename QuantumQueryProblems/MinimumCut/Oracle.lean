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
library's native value oracle (`QuantumQueryComplexity.QAlg`); the last section gives the paper's
array oracle, which adds its answer into the answer register (the library's additive oracle).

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
* `ArraySlot n d`, `slotRead enc G nb d`, `orderedSlotRead enc G d`: the paper's adjacency-array
  oracle on the valid slots, with answers in a finite abelian group, for the library's additive
  oracle.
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
  refine ⟨⟨fun v i => ?_, fun v i u hu => ?_, fun v i j u hi hj => ?_, fun v u hu => ?_⟩,
    fun v i j u u' hij hi hj => ?_⟩
  · unfold sortedTable
    split_ifs with h
    · simpa [WGraph.deg] using h
    · simpa [WGraph.deg] using h
  · unfold sortedTable at hu
    split_ifs at hu with h
    cases hu
    exact Finset.orderEmbOfFin_mem _ _ _
  · unfold sortedTable at hi hj
    split_ifs at hi hj with h1 h2
    cases hi
    have h := (Option.some.inj hj).symm
    have := ((G.nbrs v).orderEmbOfFin rfl).injective h
    exact Fin.ext (Fin.mk.inj_iff.mp this)
  · have hu' : u ∈ Set.range ((G.nbrs v).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hu
    obtain ⟨k, hk⟩ := hu'
    have hkn : (k : ℕ) < n := by
      have h := card_le_univ (G.nbrs v)
      rw [Fintype.card_fin] at h
      exact lt_of_lt_of_le k.2 h
    refine ⟨⟨k, hkn⟩, ?_⟩
    unfold sortedTable
    rw [dite_eq_left k.2]
    exact congrArg some hk
  · unfold sortedTable at hi hj
    split_ifs at hi hj with h1 h2
    cases hi
    cases hj
    exact ((G.nbrs v).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hij)

/-- A sorted table is the sorted table: the ordered adjacency array of `G` is unique. -/
theorem IsSortedTable.eq_sortedTable {G : WGraph (Fin n)} {nb : NbrTable n}
    (h : IsSortedTable G nb) : nb = sortedTable G := by
  obtain ⟨hT, hsort⟩ := h
  funext v i
  by_cases hi : (i : ℕ) < (G.nbrs v).card
  · have hdn : (G.nbrs v).card ≤ n := by
      have h := card_le_univ (G.nbrs v)
      rwa [Fintype.card_fin] at h
    have hsome : ∀ j : Fin (G.nbrs v).card,
        (nb v ⟨j, lt_of_lt_of_le j.2 hdn⟩).isSome := fun j => (hT.isSome_iff v _).2 j.2
    let f : Fin (G.nbrs v).card → Fin n := fun j =>
      (nb v ⟨j, lt_of_lt_of_le j.2 hdn⟩).get (hsome j)
    have hf : ∀ j : Fin (G.nbrs v).card, nb v ⟨j, lt_of_lt_of_le j.2 hdn⟩ = some (f j) :=
      fun j => by simp [f]
    have hfs : ∀ j, f j ∈ G.nbrs v := fun j => hT.mem_nbrs v _ _ (hf j)
    have hmono : StrictMono f := fun j k hjk => hsort v _ _ _ _ hjk (hf j) (hf k)
    have hfe := Finset.orderEmbOfFin_unique rfl hfs hmono
    have := hf ⟨i, hi⟩
    unfold sortedTable
    rw [dite_eq_left hi, ← congrFun hfe ⟨i, hi⟩]
    exact this
  · have h1 : nb v i = none := by
      rw [← Option.not_isSome_iff_eq_none, hT.isSome_iff]
      exact hi
    unfold sortedTable
    rw [dite_eq_right hi]
    exact h1

/-! ## The paper's array oracle: valid slots, answers in a group

[AL, Section 2.3] model the adjacency array quantumly on the valid slots `(v, i)`, `i ∈ [deg v]`,
only (the degrees are known in the lower bound), and add the answer into the answer register:
`|(v, i)⟩|x⟩|b⟩ ↦ |(v, i)⟩|x + τ(f_v(i)) mod n⟩|b ⊕ w(v, f_v(i))⟩` for a bijection
`τ : V → {0, …, n − 1}` and `M`-bit weights. This is the library's additive oracle
(`QuantumQueryComplexity.addOracleMat`) on the reading `slotRead enc G nb d` below, over the group
`H = ZMod n × (Fin M → ZMod 2)` with `enc u w = (τ u, bin w)`. The reading is defined for every
finite abelian group `H` and every encoding `enc` of a neighbour and its weight. The paper's
matrix oracle `|{u, v}⟩|b⟩ ↦ |{u, v}⟩|b ⊕ w(u, v)⟩` needs no new reading: it is the additive
oracle on `matrixRead bin` over `H = Fin M → ZMod 2`. -/

/-- **Adjacency-array slots for the public degrees `d`**: the pairs `(v, i)` with `i < d v`. -/
abbrev ArraySlot (n : ℕ) (d : Fin n → ℕ) := {p : Fin n × Fin n // (p.2 : ℕ) < d p.1}

/-- **The paper's adjacency-array reading** [AL, Section 2.3]: the slot `(v, i)` answers
`enc u (w(v, u))` for the `i`-th entry `u` of the list of `v` in the table `nb`, and `0` at an
empty entry (there is none when `d` are the degrees and `nb` is valid). -/
def slotRead {H : Type} [Zero H] (enc : Fin n → ℚ → H) (G : WGraph (Fin n)) (nb : NbrTable n)
    (d : Fin n → ℕ) : ArraySlot n d → H :=
  fun s => (nb s.1.1 s.1.2).elim 0 fun u => enc u (G.w s.1.1 u)

/-- **The paper's ordered adjacency-array reading**: `slotRead` through the sorted table. -/
def orderedSlotRead {H : Type} [Zero H] (enc : Fin n → ℚ → H) (G : WGraph (Fin n))
    (d : Fin n → ℕ) : ArraySlot n d → H :=
  slotRead enc G (sortedTable G) d

end QuantumQueryProblems.MinimumCut
