import QuantumQueryProblems.MinimumCut.Basic
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Minimum cut: atoms and contractions

Simon Apers and Troy Lee, *Quantum complexity of minimum cut* [AL], Sections 2.1 and 2.2.

The **atoms** of a family `T` of shores are the classes of the relation "`u` and `v` lie in the
same sets of `T`" [AL, Definition 8]: `atoms T`, Mathlib's `Finpartition.atomise`. A shore `S`
**respects** a partition `P` when every block lies on one side of `S` (`Respects`); the cut of
such a shore survives the contraction of the blocks. The contraction `Contract(G, P)`
[AL, Definition 6] is the weighted graph on the blocks with `w'({Sᵢ, Sⱼ}) = w(E(Sᵢ, Sⱼ))`. It is
kept here as two objects:

* the edges of `G` whose endpoints lie in different blocks (`crossingEdges`), the support that an
  algorithm learning the contraction must find; there can be more of them than edges of
  `Contract(G, P)`, which merges all edges between two blocks into one;
* the total weight `w(E(Contract(G, P)))` (`crossingWeight`), which is their total weight.

Lemma 2 [AL] bounds the crossing weight of the atoms of the near-minimum **non-star** shores,
the shores `X` with `|X|, |X̄| ≥ 2` (`IsNonStar`) and `w(Δ(X)) ≤ λ(G) + ηd`, where
`d = min_u w(Δ({u}))` is the least star weight (`minStar`): the family `nearCuts G η`.

## Main definitions

* `IsNonStar`, `minStar`, `nearCuts`.
* `atoms`, `Respects`, `crossingEdges`, `crossingWeight`.
-/

namespace QuantumQueryProblems.MinimumCut

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A non-star shore** [AL, Lemma 2]: both sides have at least two vertices. -/
def IsNonStar (S : Finset V) : Prop := 2 ≤ S.card ∧ 2 ≤ Sᶜ.card

instance : DecidablePred (IsNonStar (V := V)) := fun S => by unfold IsNonStar; infer_instance

/-- **The least star weight** `d = min_u w(Δ({u}))` [AL, Lemma 2]; `0` when `V` is empty. -/
def minStar (G : WGraph V) : ℚ :=
  if h : (univ : Finset V).Nonempty then univ.inf' h fun v => cutWeight G {v} else 0

/-- **The near-minimum non-star shores** [AL, Lemma 2]:
`T = {X : |X|, |X̄| ≥ 2 and w(Δ(X)) ≤ λ(G) + ηd}`. -/
noncomputable def nearCuts (G : WGraph V) (η : ℝ) : Finset (Finset V) :=
  univ.filter fun S => IsNonStar S ∧ (cutWeight G S : ℝ) ≤ minCut G + η * minStar G

/-- **The atoms** of a family of sets [AL, Definition 8]: the partition of `V` into the classes of
"`u` and `v` belong to the same members of `T`". -/
def atoms (T : Finset (Finset V)) : Finpartition (univ : Finset V) :=
  Finpartition.atomise univ T

/-- **`S` respects `P`**: every block of `P` lies inside `S` or inside `Sᶜ`, so the cut `Δ(S)`
survives the contraction of the blocks. -/
def Respects (P : Finpartition (univ : Finset V)) (S : Finset V) : Prop :=
  ∀ p ∈ P.parts, p ⊆ S ∨ p ⊆ Sᶜ

/-- **The crossing edges** of a partition `P`: the edges of `G` whose endpoints lie in different
blocks. `Contract(G, P)` [AL, Definition 6] joins two blocks when at least one of them runs
between them, with weight their total. -/
def crossingEdges (G : WGraph V) (P : Finpartition (univ : Finset V)) : Finset (Sym2 V) :=
  G.edges.filter fun e => ¬ ∃ p ∈ P.parts, ∀ x ∈ e, x ∈ p

/-- **The weight of the contraction** `w(E(Contract(G, P)))`: the total weight of the crossing
edges. -/
def crossingWeight (G : WGraph V) (P : Finpartition (univ : Finset V)) : ℚ :=
  ∑ e ∈ crossingEdges G P, G.wPair e

/-- When every edge weighs at least `1`, the contraction has at most `w(E(Contract(G, P)))`
crossing edges. -/
theorem card_crossingEdges_le_crossingWeight (G : WGraph V) (P : Finpartition (univ : Finset V))
    (h1 : ∀ u v, 0 < G.w u v → 1 ≤ G.w u v) :
    ((crossingEdges G P).card : ℚ) ≤ crossingWeight G P := by
  rw [crossingWeight, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hpos : 0 < G.wPair e := by
    have he' := (Finset.mem_filter.1 he).1
    simpa [WGraph.edges] using he'
  induction e using Sym2.ind with
  | _ u v => simpa using h1 u v (by simpa using hpos)

end QuantumQueryProblems.MinimumCut
