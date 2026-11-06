import Mathlib.Order.Partition.Finpartition

set_option linter.style.header false

/-!
# Partitions and highlighted partitions

[Bel26, Definitions 4.1, 6.1 and 6.3]. The types of the Equal Element Problem are partitions of
the input indices `[n]` into blocks of equal elements. A partition is a Mathlib `Finpartition`
of `Finset.univ : Finset (Fin n)` (`Part n`).

A **highlighted partition** is a partition with one of its blocks singled out. We do not bundle
the highlighting: a collection of highlighted partitions is a finite index type `M` with maps
`part : M → Part n` and `hl : M → Finset (Fin n)`, where `hl μ` is the highlighted block of
`part μ`. The knowledge system of a highlighted collection (`hlKnow`, in `EqualElement.lean`)
consists of the supersets of the highlighted block.

## Main definitions

* `Part n`: a partition of `Fin n`.
* `Part.singletons P`: the indices that form a singleton block of `P`.
* `blockPart B`: the partition with one block `B` and singletons elsewhere.
* `IsSplitOff Q B i P`: `P` is obtained from `Q` by splitting `i` off its block `B`
  [Bel26, Definition 6.3].
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset

/-- **A partition** of the input indices `[n]` [Bel26, Definition 4.1]. -/
abbrev Part (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

variable {n : ℕ}

/-- The indices that form a singleton block of `P`. -/
def Part.singletons (P : Part n) : Finset (Fin n) :=
  univ.filter fun i => ({i} : Finset (Fin n)) ∈ P.parts

/-- **One block and singletons**: the partition of `[n]` with the block `B` and every index
outside `B` a singleton. -/
def blockPart (B : Finset (Fin n)) (hB : B.Nonempty) : Part n :=
  (⊥ : Finpartition (univ \ B)).extend (b := B) (Finset.nonempty_iff_ne_empty.mp hB)
    sdiff_disjoint (sdiff_union_of_subset (subset_univ B))

/-- **Splitting off** [Bel26, Definition 6.3]: `P` is obtained from `Q` by removing its block `B`
(of size at least `2`, containing `i`) and adding the two blocks `B \ {i}` and `{i}`. As
highlighted partitions, `B` is highlighted in `Q` and `B \ {i}` in `P`. -/
def IsSplitOff (Q : Part n) (B : Finset (Fin n)) (i : Fin n) (P : Part n) : Prop :=
  B ∈ Q.parts ∧ i ∈ B ∧ 2 ≤ B.card ∧
    P.parts = insert (B.erase i) (insert {i} (Q.parts.erase B))

end QuantumQueryProblems.KDistinctness.Lower
