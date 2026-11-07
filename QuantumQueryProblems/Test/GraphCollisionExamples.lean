import QuantumQueryProblems.GraphCollision
import Mathlib.Data.ZMod.Basic

/-!
# Graph collision: definition checks on tiny graphs

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionExamples.lean

Small cases that the definitions of [CGKLPZ26, Section 2] must get right, as the formalization
plan asks: no edge, one edge, a path, a triangle, isolated vertices, the double cover of an edge,
and the common neighbours of a vertex with itself (its degree, not zero). Then the incidence
graph over the two-element field and the parameter conditions at the threshold `q = 2^20`.
-/

open QuantumQueryProblems.GraphCollision QuantumQueryProblems.GraphCollision.Lower

/-! ## No edge, one edge -/

/-- No edge: never a collision, even with every vertex marked. -/
example : ¬ HasCollision (⊥ : SimpleGraph (Fin 3)) (fun _ => true) :=
  not_hasCollision_bot _

/-- One edge with both ends marked: positive. -/
example : graphCollision (⊤ : SimpleGraph (Fin 2)) (fun _ => true) = true :=
  (graphCollision_eq_true_iff _).2 hasCollision_top_two

/-- One edge with one end marked: negative, and the marked set is independent. -/
example : (⊤ : SimpleGraph (Fin 2)).IsIndepSet (marked (fun i : Fin 2 => decide (i = 0))) := by
  refine (not_hasCollision_iff _).1 ?_
  rintro ⟨u, v, huv, hu, hv⟩
  simp only [decide_eq_true_eq] at hu hv
  exact huv.ne (hu.trans hv.symm)

/-! ## A path and a triangle -/

/-- Mathlib's path graph comes without decidable adjacency; this is it, by `pathGraph_adj`. -/
instance (n : ℕ) : DecidableRel (SimpleGraph.pathGraph n).Adj := fun _ _ =>
  decidable_of_iff _ SimpleGraph.pathGraph_adj.symm

/-- The path `0 — 1 — 2` with both ends marked: negative. -/
example : graphCollision (SimpleGraph.pathGraph 3) (fun i => decide (i ≠ 1)) = false := by
  have := not_hasCollision_path_ends
  rw [← Bool.not_eq_true, graphCollision_eq_true_iff]
  exact this

/-- The middle vertex of the path has two common neighbours with itself: its degree. -/
example : (commonNeighbors (SimpleGraph.pathGraph 3) 1 1).card = 2 := by
  rw [card_commonNeighbors_self]
  decide

/-- A triangle with two marked vertices: positive. -/
example : HasCollision (⊤ : SimpleGraph (Fin 3)) (fun i => decide (i ≠ 2)) :=
  ⟨0, 1, by decide, rfl, rfl⟩

/-- A triangle with one marked vertex: negative. -/
example : ¬ HasCollision (⊤ : SimpleGraph (Fin 3)) (fun i => decide (i = 2)) := by
  rintro ⟨u, v, huv, hu, hv⟩
  simp only [decide_eq_true_eq] at hu hv
  exact huv.ne (hu.trans hv.symm)

/-! ## Isolated vertices -/

/-- The graph on `Fin 4` with the single edge `0 — 1`; vertices `2` and `3` are isolated. -/
abbrev oneEdge : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1)}

instance : DecidableRel oneEdge.Adj := fun u v => by
  unfold oneEdge; infer_instance

/-- Marking the two isolated vertices is negative; marking the edge is positive. -/
example : graphCollision oneEdge (fun i => decide (2 ≤ i)) = false ∧
    graphCollision oneEdge (fun i => decide (i ≤ 1)) = true := by
  decide

/-- Isolated marked vertices add nothing to the marked volume. -/
example : markedVol oneEdge Finset.univ (fun i => decide (1 ≤ i)) = 1 := by
  decide

/-! ## The double cover of an edge -/

/-- The double cover of one edge has `4` vertices, each of degree `1`, and a collision exactly
when both ends are marked. -/
example : Fintype.card (Fin 2 × Bool) = 4 ∧
    (∀ p : Fin 2 × Bool, (doubleCover (⊤ : SimpleGraph (Fin 2))).degree p = 1) ∧
    HasCollision (doubleCover (⊤ : SimpleGraph (Fin 2))) (fun p => (fun _ => true) p.1) := by
  refine ⟨by rw [card_doubleCover_vertices]; rfl, fun p => ?_, ?_⟩
  · rw [degree_doubleCover, SimpleGraph.complete_graph_degree]
    rfl
  · exact (hasCollision_doubleCover_iff _).2 hasCollision_top_two

/-! ## The incidence graph over the two-element field -/

/-- Over `𝔽₂`: the point `(0, 1)` lies on the line `b = a + 1`, the point `(1, 1)` does not;
`G_2` has `8` vertices, degree `2` and `8` edges. -/
example : (incGraph (ZMod 2)).Adj (Sum.inl (0, 1)) (Sum.inr (1, 1)) ∧
    ¬ (incGraph (ZMod 2)).Adj (Sum.inl (1, 1)) (Sum.inr (1, 1)) ∧
    Fintype.card (IncVertex (ZMod 2)) = 8 ∧
    (incGraph (ZMod 2)).degree (Sum.inl (0, 0)) = 2 ∧
    (incGraph (ZMod 2)).edgeFinset.card = 8 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [card_incVertex, ZMod.card]; rfl
  · rw [degree_incGraph, ZMod.card]
  · rw [card_edgeFinset_incGraph, ZMod.card]; rfl

/-! ## The parameters at the threshold -/

/-- The conditions (6.1) hold at `q = 2^20`. -/
example : ParamCond (2 ^ 20) := paramCond_of_le le_rfl
