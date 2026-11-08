import QuantumQueryProblems.GraphCollision.Basic
import QuantumQueryComplexity.Quantum.JointState.Restrict
import QuantumQueryComplexity.Quantum.LowerBound.Rect
import Mathlib.Combinatorics.SimpleGraph.Maps

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Isolated-vertex padding and relabelling

[CGKLPZ26, proof of Theorem 6.1, last paragraph]: to get a hard graph on every number of vertices,
the paper adds isolated vertices to `G_q` and fixes their input bits to zero.

**Padding a graph.** An embedding `e : V ↪ W` carries a graph `G` on `V` to `G.map e` on `W`, in
which `e u` and `e v` are adjacent iff `u` and `v` are. The vertices outside the range of `e` are
isolated (`degree_map_of_forall_ne`), and the others keep their degrees (`degree_map_apply`). A
collision of `G.map e` uses only the marks on the range of `e` (`hasCollision_map_iff`).

**The padded input** `padInput e x` is the library's `padRead (partialInv e) x`: the marks of `x`
moved along `e`, and `false` on the added vertices (`padInput_apply`, `padInput_of_forall_ne`). It
has a collision in `G.map e` iff `x` has one in `G` (`graphCollision_map_padInput`).

**Padding a rectangular adversary matrix.** Read the rows and columns of a matrix through
`padInput e`. At a vertex `e v` the disagreement mask is the original mask at `v`
(`rectDOn_padInput_apply`). At an added vertex both inputs read `false`, so the mask is zero
(`rectDOn_padInput_of_forall_ne`). The adversary bound for `G` therefore transfers to `G.map e`
with the same constant, in the library's native (value) oracle model. The paper argues instead
by simulation, fixing the added bits to zero, and the library has that simulation only for the
XOR oracle; it is recorded here as `xorQQueryOn_le_map`.

**Relabelling to `Fin n`** (`finEmb`): `Fintype.equivFin` followed by `Fin.castLEEmb`, when
`|V| ≤ n`.
-/

namespace QuantumQueryProblems.GraphCollision

open Finset QuantumQueryComplexity

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ## The padded input -/

/-- **The padded input** [CGKLPZ26, proof of Theorem 6.1]: `x v` at the vertex `e v`, and `false`
at the vertices outside the range of `e`. -/
noncomputable def padInput (e : V ↪ W) (x : V → Bool) : W → Bool :=
  padRead (Function.partialInv e) x

/-- The padded input reads `x v` at `e v`. -/
theorem padInput_apply (e : V ↪ W) (x : V → Bool) (v : V) : padInput e x (e v) = x v := by
  unfold padInput padRead
  rw [Function.partialInv_left e.injective v]

/-- The padded input reads `false` outside the range of `e`. -/
theorem padInput_of_forall_ne (e : V ↪ W) (x : V → Bool) {w : W} (hw : ∀ v, e v ≠ w) :
    padInput e x w = false := by
  have h : Function.partialInv e w = none := by
    unfold Function.partialInv
    split_ifs with hex
    · obtain ⟨a, ha⟩ := hex
      exact absurd ha (hw a)
    · rfl
  unfold padInput padRead
  rw [h]

/-! ## The padded graph -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertex `e v` of the padded graph has the degree of `v`. -/
theorem degree_map_apply (e : V ↪ W) (v : V) : (G.map e).degree (e v) = G.degree v := by
  have h : (G.map e).neighborFinset (e v) = (G.neighborFinset v).map e := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj, Finset.mem_map]
    constructor
    · rintro ⟨u, u', hadj, hu, rfl⟩
      obtain rfl := e.injective hu
      exact ⟨u', hadj, rfl⟩
    · rintro ⟨u', hadj, rfl⟩
      exact ⟨v, u', hadj, rfl, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    h, Finset.card_map]

/-- **The added vertices are isolated.** -/
theorem degree_map_of_forall_ne (e : V ↪ W) {w : W} (hw : ∀ v, e v ≠ w) :
    (G.map e).degree w = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun w' h => ?_
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj] at h
  obtain ⟨u, u', -, hu, -⟩ := h
  exact hw u hu

/-- A collision of the padded graph uses only the marks on the range of `e`. -/
theorem hasCollision_map_iff (e : V ↪ W) (z : W → Bool) :
    HasCollision (G.map e) z ↔ HasCollision G (z ∘ e) := by
  simp only [HasCollision, SimpleGraph.map_adj, Function.comp_apply]
  constructor
  · rintro ⟨_, _, ⟨u, v, hadj, rfl, rfl⟩, hu, hv⟩
    exact ⟨u, v, hadj, hu, hv⟩
  · rintro ⟨u, v, hadj, hu, hv⟩
    exact ⟨e u, e v, ⟨u, v, hadj, rfl, rfl⟩, hu, hv⟩

/-- **Padding preserves the answer** [CGKLPZ26, proof of Theorem 6.1]: the padded input has a
collision in the padded graph iff the input has one in `G`. -/
theorem graphCollision_map_padInput (e : V ↪ W) (x : V → Bool) :
    graphCollision (G.map e) (padInput e x) = graphCollision G x := by
  have h : padInput e x ∘ e = x := funext (padInput_apply e x)
  unfold graphCollision
  rw [decide_eq_decide, hasCollision_map_iff, h]

/-! ## Padding a rectangular adversary matrix -/

section Rect

variable {Y X : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- **The padded mask at `e v` is the original mask at `v`.** -/
theorem rectDOn_padInput_apply (readY : Y → V → Bool) (readX : X → V → Bool) (e : V ↪ W)
    (v : V) :
    rectDOn (fun y => padInput e (readY y)) (fun x => padInput e (readX x)) (e v) =
      rectDOn readY readX v := by
  ext y x
  simp only [rectDOn, Matrix.of_apply, padInput_apply]

/-- **The padded mask at an added vertex is zero**: both inputs read `false` there. -/
theorem rectDOn_padInput_of_forall_ne (readY : Y → V → Bool) (readX : X → V → Bool)
    (e : V ↪ W) {w : W} (hw : ∀ v, e v ≠ w) :
    rectDOn (fun y => padInput e (readY y)) (fun x => padInput e (readX x)) w = 0 := by
  ext y x
  simp only [rectDOn, Matrix.of_apply, padInput_of_forall_ne e _ hw, ite_true, Matrix.zero_apply]

end Rect

/-- **The paper's padding argument, XOR oracle** [CGKLPZ26, proof of Theorem 6.1]: fixing the
added bits to zero (the library's `xorQQueryOn_le_of_padRead`) shows that graph collision on the
padded graph is at least as hard as on `G`. -/
theorem xorQQueryOn_le_map (e : V ↪ W) :
    xorQQueryOn id (graphCollision G) (1 / 3) ≤
      xorQQueryOn id (graphCollision (G.map e)) (1 / 3) := by
  refine xorQQueryOn_le_of_padRead (Function.partialInv e) ?_ fun y => ?_
  · exact xorQueryCounts_nonempty (fun x y h => congrArg _ h) (by norm_num)
  · exact ⟨padInput e y, rfl, graphCollision_map_padInput G e y⟩

/-! ## Relabelling to `Fin n` -/

/-- **Relabelling to `Fin n`**: an embedding of a vertex type with at most `n` elements. -/
noncomputable def finEmb {n : ℕ} (h : Fintype.card V ≤ n) : V ↪ Fin n :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb h)

end QuantumQueryProblems.GraphCollision
