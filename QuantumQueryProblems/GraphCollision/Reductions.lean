import QuantumQueryProblems.GraphCollision.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The bipartite double cover

[CGKLPZ26, Lemma 2.3]: graph collision on a known graph `G` with `n` vertices reduces to graph
collision on a known bipartite graph with `2n` labels. Each vertex `v` is replaced by `(v, false)`
and `(v, true)`, both marked by `x v`, and each edge `uv` by the edges between `(u, b)` and
`(v, ¬b)` (`doubleCover G`). A marked edge exists in the cover exactly when it exists in `G`
(`hasCollision_doubleCover_iff`); degrees are preserved (`degree_doubleCover`), and every edge
joins the two copies (`doubleCover_adj_snd_ne`).

This file proves the combinatorial content. The query-cost part of Lemma 2.3 (one original query
per query to the copied input) needs a value-oracle simulation of index relabelling, and belongs
to the upper-bound track.
-/

namespace QuantumQueryProblems.GraphCollision

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The bipartite double cover** [CGKLPZ26, Lemma 2.3]: `(u, b)` and `(v, c)` are adjacent iff
`b ≠ c` and `u`, `v` are adjacent in `G`. -/
def doubleCover (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p p' := p.2 ≠ p'.2 ∧ G.Adj p.1 p'.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (doubleCover G).Adj :=
  fun _ _ => by unfold doubleCover; infer_instance

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every edge of the double cover joins the two copies: the cover is bipartite. -/
theorem doubleCover_adj_snd_ne {p p' : V × Bool} (h : (doubleCover G).Adj p p') : p.2 ≠ p'.2 :=
  h.1

/-- **Lemma 2.3** [CGKLPZ26]: the copied input has a collision in the double cover iff the input
has a collision in `G`. -/
theorem hasCollision_doubleCover_iff (x : V → Bool) :
    HasCollision (doubleCover G) (fun p => x p.1) ↔ HasCollision G x := by
  constructor
  · rintro ⟨p, q, h, hp, hq⟩
    exact ⟨p.1, q.1, h.2, hp, hq⟩
  · rintro ⟨u, v, h, hu, hv⟩
    exact ⟨(u, false), (v, true), ⟨Bool.false_ne_true, h⟩, hu, hv⟩

/-- The double cover preserves degrees: `deg (v, b) = deg v`. -/
theorem degree_doubleCover (p : V × Bool) : (doubleCover G).degree p = G.degree p.1 := by
  have h : (doubleCover G).neighborFinset p =
      (G.neighborFinset p.1).image fun w => (w, !p.2) := by
    obtain ⟨u, b⟩ := p
    ext ⟨w, c⟩
    simp only [SimpleGraph.mem_neighborFinset, mem_image, Prod.mk.injEq]
    cases b <;> cases c <;> simp [doubleCover]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h,
    Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The double cover has `2n` vertices. -/
theorem card_doubleCover_vertices : Fintype.card (V × Bool) = 2 * Fintype.card V := by
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm]

end QuantumQueryProblems.GraphCollision
