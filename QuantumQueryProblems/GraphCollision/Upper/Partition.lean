import Mathlib.Basic.Real.Basic
import QuantumQueryProblems.GraphCollision.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Partitioning a bipartite graph into pieces of comparable degrees

[CGKLPZ26, Appendix C: Lemmas C.1–C.2 and Algorithm 13]. Everything here is query-free: it uses
only the known graph.

A **piece** is an exact edge list `E`, with graph `edgeGraph E`. On a side `A`, its vertices of
positive degree (`pieceSide`) have degrees between `d_A/γ` and `d_A`, and `d_A` is attained
(`IsPiece`); the same holds on `B`.

* `exists_partition` (Lemma C.2): the edges of a known bipartite graph with disjoint sides
  `A`, `B` on `n` vertices split into at most `partCount n = 4 (⌊log₂ n⌋ + 1)³` nonempty, pairwise
  disjoint edge lists whose union is the edge set, each a piece with
  `γ = partGamma n = 8 (⌊log₂ n⌋ + 1)²`. Marked volume is then additive over the pieces
  (`markedVol_eq_sum_of_partition`).
* `piece_bounds` (Lemma C.1): a piece `F` with `m` edges, whose sides `pieceSide F A` and
  `pieceSide F B` have sizes `a` and `b`, satisfies `m ≤ a d_A ≤ γ m` (so its degrees on
  `pieceSide F A` lie between `m/(γa)` and `γm/a`), and if its marked volume is at most `ℓ` then
  `|M ∩ pieceSide F A| ≤ a · min(1, γℓ/m)`; the same on `B`. (The bound is about `pieceSide F A`,
  not `A`: marked vertices of `A` isolated in `F` are not counted.) The count bounds are about the
  side labels fixed when the piece is created and the marks, so they stay valid after edge
  deletions, although the degree bounds need not.

Construction (Algorithm 13, adapted from [CDR19, Lemma 11]). While edges remain: group each side
by degree classes `[2^c, 2^{c+1})` in the current graph (`L = ⌊log₂ n⌋ + 1` classes per side);
take a pair of classes with the most edges between them (at least `m/L²`); repeatedly remove from
this edge set a vertex on side `A` of degree below `2^{c_A + 1}/γ` or on side `B` below
`2^{c_B + 1}/γ`; record what is left (at least `m/L² − 4m/γ = m/(2L²)` edges, since a selected side
has at most `m/2^c` vertices) with its maximum degree on each side; delete exactly those edges.
Edges trimmed from a candidate stay in the graph for later pieces. The edge count drops by a factor
`1 − 1/(2L²)` per piece, so there are at most `2L² ln(n²/4) + 1 ≤ 4L³` pieces.

**Constants.** The paper takes `γ = 32 (log n)²` and `O((log n)³)` pieces. Here
`γ = 8 (⌊log₂ n⌋ + 1)²`, which is at most `32 (log₂ n)²` for `n ≥ 2`, and the number of pieces is
at most `4 (⌊log₂ n⌋ + 1)³`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The graph of an edge list** `E`. -/
def edgeGraph (E : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

instance (E : Finset (Sym2 V)) : DecidableRel (edgeGraph E).Adj :=
  fun u v => decidable_of_iff (s(u, v) ∈ E ∧ u ≠ v) (by simp [edgeGraph])

/-- **The degree ratio** `γ = 8 (⌊log₂ n⌋ + 1)²` of the partition. -/
def partGamma (n : ℕ) : ℕ := 8 * (Nat.log 2 n + 1) ^ 2

/-- **The bound on the number of pieces**, `4 (⌊log₂ n⌋ + 1)³`. -/
def partCount (n : ℕ) : ℕ := 4 * (Nat.log 2 n + 1) ^ 3

/-- **The side `A` of a graph `F`**: the vertices of `A` with positive degree in `F`. -/
def pieceSide (F : SimpleGraph V) [DecidableRel F.Adj] (A : Finset V) : Finset V :=
  A.filter fun v => F.degree v ≠ 0

/-- **A piece** with sides `A`, `B`, degree ratio `γ` and degree bounds `d_A`, `d_B`: every vertex
of positive degree on `A` has degree between `d_A/γ` and `d_A`, some vertex of `A` has degree
exactly `d_A`, and the same on `B`. -/
def IsPiece (F : SimpleGraph V) [DecidableRel F.Adj] (A B : Finset V) (γ dA dB : ℕ) : Prop :=
  (∀ v ∈ A, F.degree v ≠ 0 → dA ≤ γ * F.degree v ∧ F.degree v ≤ dA) ∧
  (∀ v ∈ B, F.degree v ≠ 0 → dB ≤ γ * F.degree v ∧ F.degree v ≤ dB) ∧
  (∃ v ∈ A, F.degree v = dA) ∧ ∃ v ∈ B, F.degree v = dB

/-- **The exact partition** [CGKLPZ26, Lemma C.2 and Algorithm 13]: the edge set of a known
bipartite graph with disjoint sides `A`, `B` on `n` vertices is the disjoint union of at most
`partCount n` nonempty edge lists, each a piece with degree ratio `partGamma n`. -/
theorem exists_partition (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) :
    ∃ (j : ℕ) (E : Fin j → Finset (Sym2 V)) (dA dB : Fin j → ℕ),
      j ≤ partCount (Fintype.card V) ∧
      (∀ k, (E k).Nonempty) ∧
      Pairwise (fun k l => Disjoint (E k) (E l)) ∧
      univ.biUnion E = G.edgeFinset ∧
      ∀ k, IsPiece (edgeGraph (E k)) A B (partGamma (Fintype.card V)) (dA k) (dB k) := by
  sorry

/-- **Marked counts in a piece** [CGKLPZ26, Lemma C.1]: a piece with `m` edges (an edge list with
no loops) between disjoint sides `A`, `B`, with side sizes `a = |pieceSide F A|` and
`b = |pieceSide F B|`, satisfies `m ≤ a d_A ≤ γ m` and `m ≤ b d_B ≤ γ m`; if its marked volume is
at most `ℓ`, then `|M ∩ pieceSide F A| ≤ a · min(1, γℓ/m)` and
`|M ∩ pieceSide F B| ≤ b · min(1, γℓ/m)`, where `F = edgeGraph E`. -/
theorem piece_bounds {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) {A B : Finset V}
    (hAB : Disjoint A B) (hbip : ∀ u v, (edgeGraph E).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {γ dA dB : ℕ}
    (hP : IsPiece (edgeGraph E) A B γ dA dB) (x : V → Bool) {ℓ : ℝ}
    (hℓ : (markedVol (edgeGraph E) univ x : ℝ) ≤ ℓ) :
    ((E.card : ℝ) ≤ (pieceSide (edgeGraph E) A).card * dA ∧
      (dA : ℝ) * (pieceSide (edgeGraph E) A).card ≤ γ * E.card) ∧
    ((E.card : ℝ) ≤ (pieceSide (edgeGraph E) B).card * dB ∧
      (dB : ℝ) * (pieceSide (edgeGraph E) B).card ≤ γ * E.card) ∧
    (((pieceSide (edgeGraph E) A ∩ marked x).card : ℝ) ≤
      (pieceSide (edgeGraph E) A).card * min 1 (γ * ℓ / E.card)) ∧
    ((pieceSide (edgeGraph E) B ∩ marked x).card : ℝ) ≤
      (pieceSide (edgeGraph E) B).card * min 1 (γ * ℓ / E.card) := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
