import QuantumQueryProblems.GraphCollision.Lower.Tree.MarkerQuery
import QuantumQueryProblems.GraphCollision.Lower.Tree.Prefix

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The correction term in assignment coordinates

A query commutes with the clean projection. The product of all subsequent
cutoffs can therefore be applied as the full diagonal weight, before
passing to physical output coordinates.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges}

def response (p r s : ℝ) (v : A ⊕ (Path X × Y)) (e : D.edges) :=
  D.queryMatrix p r s v e * (D.correction p r s e)ᵀ -
    (D.correction p r s e)ᵀ * D.negMarks.P v

theorem direct_form (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (ha : D.away v e) :
    D.correctionDiff p r s h v e = D.positiveMat p r s e * diagonal (D.weights h e) *
      D.response p r s v e := by
  let U := D.positiveMat p r s e
  let C := (D.correction p r s e)ᵀ
  let Q := D.queryMatrix p r s v e
  let B := D.cleanBasis p r s h e
  let P := D.readOp v e
  have hc : P * B = B * Q := by
    have he := congrArg (fun M => M * U) (D.clean_invariant hp hp' hr hr' hs hs' h v ha)
    change P * (B * Uᵀ) * U = B * Uᵀ * P * U at he
    have hu : Uᵀ * U = 1 := D.positiveMat_iso hp hp' hr hr' hs hs' e
    simp only [Matrix.mul_assoc,hu,Matrix.mul_one] at he
    exact he
  let F := blockDiff (D.readOp v) (D.negMarks.P v)
    (onlyOn (D.away v) (D.blockC p r s (D.partialWeight h ∅)))
  have hF : F e = B * D.response p r s v e := by
    unfold F
    rw [blockDiff, onlyOn, ite_eq_left ha]
    change P * (B * C) - B * C * D.negMarks.P v = B * (Q * C - C * D.negMarks.P v)
    rw [← Matrix.mul_assoc P, hc, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc B C]
  have he (l : List (Fin (k + 1))) (hl : l.Nodup) :
      applyCuts (D.levelOp p r s h) F l e =
      U * diagonal (D.partialWeight h l.toFinset e) * D.response p r s v e := by
    induction l with
    | nil => rw [applyCuts_nil, hF]; rfl
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      have hi' : i ∉ l.toFinset := by simpa using hi
      rw [applyCuts_cons, ih hl, List.toFinset_cons, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        D.level_mul_basis hp hp' hr hr' hs hs', Matrix.mul_assoc (D.positiveMat _ _ _ _),
        cut, diagonal_mul_diagonal]
      have hw : (fun j => phi (D.count e j i / h i) * D.partialWeight h l.toFinset e j) =
          D.partialWeight h (insert i l.toFinset) e := by
        funext j
        by_cases ht : D.Clean e j <;> simp [partialWeight,ht,prod_insert hi']
      rw [hw]
  change applyCuts (D.levelOp p r s h) F univ.toList e = _
  rw [he _ (nodup_toList _),toList_toFinset]
  rfl

theorem direct_zero (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (ha : ¬D.away v e) : D.correctionDiff p r s h v e = 0 := by
  simp [correctionDiff,applyCuts,blockDiff,onlyOn,ha]

theorem direct_norm (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (ha : D.away v e) : ‖D.correctionDiff p r s h v e‖ ≤ ‖D.response p r s v e‖ := by
  rw [D.direct_form hp hp' hr hr' hs hs' h v ha]
  refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
      (norm_le_one_of_transpose_mul (D.positiveMat_iso hp hp' hr hr' hs hs' e)))))
  exact norm_diag_le fun j => by rw [abs_of_nonneg (D.weights_nonneg h e j)]
                                 exact D.weights_le_one h e j

theorem direct_basis (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y)) (e : D.edges) :
    D.correctionDiff p r s h v e * D.negativeMat p r s * (D.negativeMat p r s)ᵀ =
      D.correctionDiff p r s h v e := by
  by_cases ha : D.away v e
  · let U := D.negativeMat p r s
    let C := (D.correction p r s e)ᵀ
    let P := D.negMarks.P v
    have hc : C * U * Uᵀ = C := D.correction_basis hp hp' hr hr' hs hs' e
    have he : P * (U * Uᵀ) = U * Uᵀ * P := by
      refine commute_of_range _ _ U (D.negMarks.symm v) (by simp [transpose_mul]) ⟨Uᵀ,rfl⟩ ?_
      rw [Matrix.mul_assoc, ← D.negative_invariant hp hp' hr hr' hs hs' v]
      rw [← Matrix.mul_assoc Uᵀ, D.negativeMat_iso hp hp' hr hr' hs hs', Matrix.one_mul]
    rw [Matrix.mul_assoc] at hc
    rw [D.direct_form hp hp' hr hr' hs hs' h v ha, Matrix.mul_assoc, Matrix.mul_assoc,
      response, Matrix.sub_mul, Matrix.mul_assoc _ (D.correction p r s e)ᵀ,
      hc, Matrix.mul_assoc C P, he, ← Matrix.mul_assoc C, hc]
  simp [D.direct_zero p r s h v ha]

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
