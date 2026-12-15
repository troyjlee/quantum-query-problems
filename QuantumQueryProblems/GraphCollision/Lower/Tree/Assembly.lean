import QuantumQueryProblems.GraphCollision.Lower.Tree.Parts
import QuantumQueryProblems.GraphCollision.Lower.Tree.Endpoints

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Assembly of the five categories of query errors

The two planted endpoints are treated by product-state orthogonality. The
remaining estimates are separated into the two cancellation terms, the
excited contribution at a deleted point, and the direct and commutator
terms for surviving vertices.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

lemma query_add {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] (P : Marks V I) (Q : Marks V J)
    (B C : Matrix I J ℝ) (v : V) {b c : ℝ}
    (hb : ‖queryDiff P Q B v‖ ≤ b) (hc : ‖queryDiff P Q C v‖ ≤ c) :
    ‖queryDiff P Q (B + C) v‖ ≤ b + c := by
  have he : queryDiff P Q (B + C) v = queryDiff P Q B v + queryDiff P Q C v := by
    simp only [queryDiff, Matrix.mul_add, Matrix.add_mul]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hb hc)

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ}

structure Cancellation (p r s : ℝ) (w : D.Weight) : Prop where
  label : ∀ y, ‖D.cancelLabel p r s w y‖ ≤ 1
  point : ∀ u, ∃ b : ℝ, (D.labels u).card * b ^ 2 ≤ 1 ∧
    ∀ y ∈ D.labels u, ‖D.cancelPoint p r s w u y‖ ≤ b

def DeletedExcited (p r s : ℝ) (w : D.Weight) : Prop :=
  ∀ u, ‖stack (onlyOn (D.deletedPoint u) (D.blockOne p r s w)) *
    D.negMarks.P (.inl u)‖ ≤ 1

theorem denominator_of_local (reg : D.Regular z d) (hz : 1 ≤ z)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : Fin (k + 1) → ℝ) (exc : D.DeletedExcited p r s (D.weights h))
    (cancel : D.Cancellation p r s (D.weights h))
    (surv : ∀ v, D.AwayEstimates p r s h z v) :
    D.Denominator p r s (D.weights h) := by
  have ha (v : A ⊕ (Path X × Y)) := (surv v).bound reg hz hp hp' hr hr' hs hs'
  rintro (u | y)
  · rw [D.point_split hp hp' r s (D.weights h) u]
    obtain ⟨b, hb, hc⟩ := cancel.point u
    have hx : ‖queryDiff D.posMarks D.negMarks
        (stack (onlyOn (D.deletedPoint u) (D.blockOne p r s (D.weights h)))) (.inl u)‖ ≤ 1 := by
      rw [D.deleted_diff, norm_neg]
      exact exc u
    exact (query_add _ _ _ _ _ (query_add _ _ _ _ _ (query_add _ _ _ _ _
      (D.plantedPoint_le hp hp' hr hr' hs hs' h u) hx)
      (D.deleted_rest _ _ _ _ _ hb hc)) (ha _)).trans (by norm_num)
  · rw [D.label_split hp hp' r s (D.weights h) y]
    have hx : ‖queryDiff D.posMarks D.negMarks
        (stack (onlyOn (fun e : D.edges => e.1.2 = y)
          (D.blockRest p r s (D.weights h)))) (.inr y)‖ ≤ 1 := by
      rw [D.diff_fixed _ _ _ (fun e he x => by rw [← he]; exact (D.planted e _).2)]
      exact cancel.label y
    exact (query_add _ _ _ _ _ (query_add _ _ _ _ _
      (D.plantedLabel_le hp hp' hr hr' hs hs' h y) hx) (ha _)).trans (by norm_num)

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
