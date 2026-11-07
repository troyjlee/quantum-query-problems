import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Graph collision: the problem and marked volume

Cornelissen, Gilani, Kintali, Le Gall, Patro and Zhou, *Breaking the quantum barriers for Graph
Collision*, arXiv:2611.05356v1 [CGKLPZ26], Section 2.

The graph `G` on a finite vertex type `V` is known; the input `x : V → Bool` marks vertices, and
only the marks are queried. The input is **positive** if some edge has both endpoints marked
(`HasCollision G x`), and **negative** otherwise; the graph collision function is
`graphCollision G x = decide (HasCollision G x)`. On a negative input the marked set
`M = marked x` is independent (`not_hasCollision_iff`).

**Marked volume** (Definition 2.1): `vol(G, S, x) = ∑_{v ∈ S ∩ M} deg_G v` (`markedVol`). It counts
the incidences between edges and marked vertices of `S`: an edge contributes once for each of its
endpoints in `S ∩ M`. Lemma 2.2 counts it from the other side, `∑_u |N_G(u) ∩ S ∩ M|`
(`markedVol_eq_sum_card`), and shows it is additive over a partition of the edges, with the same
vertex labels (`markedVol_eq_sum_of_partition`).

Edge deletion keeps the vertex labels and the marks: a collision of a subgraph is a collision of
the graph (`HasCollision.mono`), and a collision of `H₁ ⊔ H₂` is a collision of one of them
(`hasCollision_sup`).

## Main definitions

* `HasCollision G x`, `graphCollision G`: the problem.
* `marked x`: the marked vertices.
* `commonNeighbors G u v`: the common neighbours, with `commonNeighbors G u u = N(u)`.
* `markedVol G S x`: marked volume.
-/

namespace QuantumQueryProblems.GraphCollision

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A collision** [CGKLPZ26, Section 2]: an edge of `G` with both endpoints marked. -/
def HasCollision (G : SimpleGraph V) (x : V → Bool) : Prop :=
  ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (HasCollision G) :=
  fun x => by unfold HasCollision; infer_instance

/-- **The graph collision function** of the known graph `G`: `true` on positive inputs. -/
def graphCollision (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : Bool :=
  decide (HasCollision G x)

/-- **The marked vertices** `M = {v | x v = true}`. -/
def marked (x : V → Bool) : Finset V := univ.filter fun v => x v = true

/-- **The common neighbours** of `u` and `v`. For `u = v` these are the neighbours of `u`. -/
def commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- **Marked volume** [CGKLPZ26, Definition 2.1]: `vol(G, S, x) = ∑_{v ∈ S ∩ M} deg_G v`. -/
def markedVol (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V → Bool) : ℕ :=
  ∑ v ∈ S ∩ marked x, G.degree v

variable {G H H₁ H₂ : SimpleGraph V} [DecidableRel G.Adj]

/-- `graphCollision` decides `HasCollision`. -/
theorem graphCollision_eq_true_iff (x : V → Bool) :
    graphCollision G x = true ↔ HasCollision G x := by
  sorry

/-- **Negative inputs** [CGKLPZ26, Section 2]: there is no collision iff the marked set is
independent. -/
theorem not_hasCollision_iff (x : V → Bool) :
    ¬ HasCollision G x ↔ G.IsIndepSet (marked x : Set V) := by
  sorry

/-- A collision of a subgraph is a collision of the graph: edge deletion keeps the labels and the
marks. -/
theorem HasCollision.mono (h : H ≤ G) {x : V → Bool} (hx : HasCollision H x) :
    HasCollision G x := by
  sorry

/-- A collision of `H₁ ⊔ H₂` is a collision of `H₁` or of `H₂`. -/
theorem hasCollision_sup (x : V → Bool) :
    HasCollision (H₁ ⊔ H₂) x ↔ HasCollision H₁ x ∨ HasCollision H₂ x := by
  sorry

/-- The common neighbours of a vertex with itself are its neighbours, so their number is its
degree (not zero). -/
theorem card_commonNeighbors_self (u : V) : (commonNeighbors G u u).card = G.degree u := by
  sorry

/-- **Lemma 2.2, first part** [CGKLPZ26]: `vol(G, S, x) = ∑_u |N_G(u) ∩ S ∩ M|`. -/
theorem markedVol_eq_sum_card (S : Finset V) (x : V → Bool) :
    markedVol G S x = ∑ u, (G.neighborFinset u ∩ S ∩ marked x).card := by
  sorry

/-- **Lemma 2.2, second part** [CGKLPZ26]: if the edge sets of the graphs `H i` partition the edge
set of `G` (pairwise disjoint, with union `G`), then `vol(G, S, x) = ∑_i vol(H i, S, x)`, with the
same vertex labels. -/
theorem markedVol_eq_sum_of_partition {ι : Type} [Fintype ι] (Hs : ι → SimpleGraph V)
    [∀ i, DecidableRel (Hs i).Adj] (hdisj : Pairwise fun i j => Disjoint (Hs i) (Hs j))
    (hsup : ⨆ i, Hs i = G) (S : Finset V) (x : V → Bool) :
    markedVol G S x = ∑ i, markedVol (Hs i) S x := by
  sorry

/-! ## Sanity checks on tiny graphs -/

/-- The empty graph has no collision. -/
theorem not_hasCollision_bot (x : V → Bool) : ¬ HasCollision (⊥ : SimpleGraph V) x := by
  sorry

/-- One edge with both endpoints marked is a collision. -/
theorem hasCollision_top_two : HasCollision (⊤ : SimpleGraph (Fin 2)) (fun _ => true) := by
  sorry

/-- On a path `0 — 1 — 2`, marking the two ends only is not a collision. -/
theorem not_hasCollision_path_ends :
    ¬ HasCollision (SimpleGraph.pathGraph 3) (fun i => decide (i ≠ 1)) := by
  sorry

end QuantumQueryProblems.GraphCollision
