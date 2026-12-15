import QuantumQueryProblems.GraphCollision.Lower.Tree.Physical

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The weights for the physical tree matrix

The physical product space retains bits under inactive nodes. To represent the
default state on a subtree deleted by planting, no terminal marker is allowed
below its root. In the count of flags we omit the ancestors of terminal markers.
Consequently a column query acting on a marker can change its ancestor flags
without moving this count.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

/-- The terminal path passes through the given child. -/
def Through (t : Path X) (g : Node X) : Prop := child t g.1 (t g.1) = g

/-- The paths have the same first i entries. -/
def Shared (i : Fin (k + 1)) (t u : Path X) : Prop := ∀ j : Fin k, j.val < i.val → t j = u j

/-- A node is strictly below a given prefix. -/
def Below (i : Fin (k + 1)) (t : Path X) (g : Node X) : Prop :=
  ∃ u, Through u g ∧ i.val ≤ g.1.val ∧ Shared i t u

namespace Design

variable (D : Design A X Y)

/-- This path lies in one of the deleted sibling subtrees. -/
def Deleted (e : D.edges) (u : Path X) : Prop :=
  ∃ i, pathPrefix u i = pathPrefix e.1.2.1 i ∧
    u i ∈ D.pick i e.1.1 ∧ u i ≠ e.1.2.1 i

/-- A deleted subtree retains no terminal marker. -/
def Clean (e : D.edges) (j : D.Row e) : Prop :=
  ∀ y, D.Deleted e y.1 → j.1.2 (.inr y) = false

theorem clean_empty (e : D.edges) : D.Clean e (D.emptyPos e) := fun _ _ => rfl

theorem deleted_of_hit {e : D.edges} {y : Path X × Y}
    (hy : D.Hit e.1.1 y) (hne : y.1 ≠ e.1.2.1) : D.Deleted e y.1 := by
  let S := univ.filter fun i => y.1 i ≠ e.1.2.1 i
  have hne' : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := S.min' hne'
  have hi : y.1 i ≠ e.1.2.1 i := (mem_filter.mp (S.min'_mem hne')).2
  refine ⟨i,?_,hy.1 i,hi⟩
  funext j
  exact by_contra fun h => j.2.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem Clean.zero_neighbor {D : Design A X Y} {e : D.edges} {j : D.Row e}
    (hc : D.Clean e j) {y : Path X × Y} (hy : D.Hit e.1.1 y) :
    j.1.2 (.inr y) = false := by
  by_cases he : y.1 = e.1.2.1
  · exact j.2.2.2 _ false (.inl ⟨he,hy.2,rfl⟩)
  exact hc y (D.deleted_of_hit hy he)

/-- The three contributions to the count on a prefix of the planted path. -/
def count (e : D.edges) (j : D.Row e) (i : Fin (k + 1)) : ℕ := by
  classical
  let t := e.1.2.1
  let S := univ.filter fun a => ∃ u, j.1.1 a = some u ∧ Shared i t u
  let T := univ.filter fun y : Path X × Y => j.1.2 (.inr y) = true ∧ Shared i t y.1
  let U := univ.filter fun g : Node X => j.1.2 (.inl g) = true ∧ Below i t g ∧
    ∀ y : Path X × Y, Through y.1 g → j.1.2 (.inr y) = false
  exact S.card + T.card + U.card

@[simp] theorem count_empty (e : D.edges) (i : Fin (k + 1)) :
    D.count e (D.emptyPos e) i = 0 := by simp [count, emptyPos]

/-- All prefix cutoffs on the output block, together with the deleted-subtree condition. -/
def weights (h : Fin (k + 1) → ℝ) : D.Weight := by
  classical
  exact fun e j => if D.Clean e j then ∏ i, phi (D.count e j i / h i) else 0

theorem weights_empty (h : Fin (k + 1) → ℝ) (e : D.edges) : D.weights h e (D.emptyPos e) = 1 := by
  simp [weights, clean_empty, phi_eq_one]

theorem weights_nonneg (h : Fin (k + 1) → ℝ) (e : D.edges) (j : D.Row e) :
    0 ≤ D.weights h e j := by
  simp only [weights]
  split
  · exact prod_nonneg fun _ _ => phi_nonneg _
  exact le_rfl

theorem weights_le_one (h : Fin (k + 1) → ℝ) (e : D.edges) (j : D.Row e) :
    D.weights h e j ≤ 1 := by
  simp only [weights]
  split
  · exact prod_le_one₀ (fun _ _ => phi_nonneg _) (fun _ _ => phi_le_one _)
  exact zero_le_one

theorem clean_of_weight {h : Fin (k + 1) → ℝ} {e : D.edges} {j : D.Row e}
    (hw : D.weights h e j ≠ 0) : D.Clean e j := by
  by_contra hn
  exact hw (by simp [weights, hn])

theorem count_lt_of_weight {h : Fin (k + 1) → ℝ} {e : D.edges} {j : D.Row e}
    (hw : D.weights h e j ≠ 0) (i : Fin (k + 1)) (hi : 0 < h i) :
    (D.count e j i : ℝ) < 2 * h i := by
  by_contra! hn
  apply hw
  simp only [weights, ite_eq_left (D.clean_of_weight hw)]
  exact prod_eq_zero (mem_univ i) (phi_eq_zero ((le_div_iff₀ hi).mpr hn))

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
