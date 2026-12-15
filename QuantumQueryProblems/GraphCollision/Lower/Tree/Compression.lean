import QuantumQueryProblems.GraphCollision.Lower.Tree.LabelChange
import QuantumQueryProblems.GraphCollision.Lower.Tree.PointMovement
import QuantumQueryProblems.GraphCollision.Lower.Tree.Clean
import QuantumQueryProblems.GraphCollision.Lower.Tree.Matching

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Query matrices on the surviving indices

The compressed query is symmetric and represents the entire physical action
on the positive basis. A label projection has small entries when either
terminal flag is absent.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges} {j l : D.Row e} {x : Path X × Y}

def queryMatrix (p r s : ℝ) (v : A ⊕ (Path X × Y)) (e : D.edges) :=
  (D.positiveMat p r s e)ᵀ * (D.readOp v e * D.positiveMat p r s e)

lemma query_symm (p r s : ℝ) (v : A ⊕ (Path X × Y)) (e : D.edges) :
    (D.queryMatrix p r s v e)ᵀ = D.queryMatrix p r s v e := by
  simp [queryMatrix, transpose_mul, readOp, bitDiag, Matrix.mul_assoc]

lemma label_zero (ha : D.away (.inr x) e) (hx : D.Hit e.1.1 x) :
    D.readOp (.inr x) e = 0 := by
  have hn : e.1.2 ≠ x := ha
  ext
  simp [readOp,bitDiag,posRead,hx,Ne.symm hn]

theorem query_invariant (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (v : A ⊕ (Path X × Y)) (ha : D.away v e) :
    D.positiveMat p r s e * D.queryMatrix p r s v e =
      D.readOp v e * D.positiveMat p r s e := by
  rcases v with a | y
  · exact D.point_invariant hp hp' hr hr' hs hs' a e ha
  by_cases hy : D.Hit e.1.1 y
  · simp [queryMatrix, D.label_zero ha hy]
  let U := D.positiveMat p r s e
  let P := D.readOp (.inr y) e
  let M := LinearMap.ker (Matrix.mulVecLin (U * Uᵀ - 1))
  have he (j : D.Row e) : (fun x => U x j) ∈ M := by
    change (U * Uᵀ - 1) *ᵥ (fun x => U x j) = 0
    have hu : Uᵀ * U = 1 := D.positiveMat_iso hp hp' hr hr' hs hs' e
    funext x
    change ((U * Uᵀ - (1 : Matrix (StringIdx A X Y) (StringIdx A X Y) ℝ)) * U) x j = 0
    rw [Matrix.sub_mul,Matrix.mul_assoc,hu,Matrix.mul_one,Matrix.one_mul,sub_self,Matrix.zero_apply]
  change U * (Uᵀ * (P * U)) = P * U
  rw [← Matrix.mul_assoc,← sub_eq_zero]
  rw [show U * Uᵀ * (P * U) - P * U = (U * Uᵀ - 1) * (P * U) by
    rw [Matrix.sub_mul,Matrix.one_mul]]
  ext w j
  have hm : (fun x => (P * U) x j) ∈ M :=
    D.query_label_mem p hr hr' hs hs' j y hy fun _ i _ _ => he i
  change (U * Uᵀ - 1) *ᵥ (fun x => (P * U) x j) = 0 at hm
  exact congrFun hm w

lemma query_along (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : D.away (.inr x) e)
    (hn : D.queryMatrix p r s (.inr x) e j l ≠ 0) : D.Along x j l := by
  by_cases hx : D.Hit e.1.1 x
  · exact (hn (by simp [queryMatrix, D.label_zero ha hx])).elim
  let U := D.positiveMat p r s e
  let N := Submodule.comap (Matrix.mulVecLin Uᵀ)
    (LinearMap.ker (LinearMap.proj j : (D.Row e → ℝ) →ₗ[ℝ] ℝ))
  by_contra h
  apply hn
  refine D.query_label_mem (M := N) p hr hr' hs hs' l x hx ?_
  intro _ i hi hh
  have he := congrFun (congrFun (D.positiveMat_iso hp hp' hr hr' hs hs' e) j) i
  exact he.trans (one_apply_ne (show j ≠ i by rintro rfl; exact h ⟨hi, hh⟩))

lemma label_coin (x : Path X × Y) :
    coin (.inr (.inr x)) * D.negMarks.P (.inr x) = D.negMarks.P (.inr x) := by
  simp only [coin, negMarks, physical, bitDiag, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun w => ?_)
  by_cases hx : D.negRead (raw w) (.inr x) = true
  · have hu : w (.inr (.inr x)) = true := (mem_filter.mp ((D.neg_label _ _).mp hx).2).2
    simp [hx,hu]
  simp [hx]

lemma label_discount (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : D.away (.inr x) e)
    (hj : j.1.2 (.inr x) = false) (l : D.Row e) :
    |D.queryMatrix p r s (.inr x) e j l| ≤ √s := by
  let U := D.positiveMat p r s e
  let P := D.negMarks.P (.inr x)
  let c : A ⊕ Register X Y := .inr (.inr x)
  have he : D.queryMatrix p r s (.inr x) e = Uᵀ * coin c * (P * U) := by
    rw [queryMatrix, D.away_read _ _ _ _ ha, Matrix.mul_assoc, ← Matrix.mul_assoc (coin c),
      D.label_coin x]
  rw [he]
  by_cases hf : ∃ b, (D.positive e).forced j.1.1 (.inr x) b
  · obtain ⟨b,hb⟩ := hf
    have hb' : b = false := by
      rcases hb with h | ⟨a,t,_,h⟩ <;> exact h.2.2
    have hz (w : StringIdx A X Y) : (Uᵀ * coin c) j w = 0 := by
      rw [coin,mul_diagonal,transpose_apply]
      split
      next hw =>
        have hx : U w j = 0 := by
          by_contra hn
          rw [show U = D.positiveMat p r s e by rfl, positiveMat, Rule.column_word] at hn
          exact Ne.symm Bool.false_ne_true (hw.symm.trans
            (((D.positive e).hidden_support j hn _ _ hb).trans hb'))
        simp [hx]
      simp
    rw [mul_apply]
    simp [hz,Real.sqrt_nonneg]
  let w (i : D.Row e) : ℝ := if i = j then 1 else 0
  have hd : ‖diagonal w * Uᵀ * coin c‖ ≤ √s := by
    refine coin_discount ((D.positive e).factor p (bias r s)) c w
      (by intro i; unfold w; split <;> simp) (D.positiveMat_iso hp hp' hr hr' hs hs' e) hs hs' ?_
    intro i hi
    have hij : i = j := by_contra fun h => hi (by simp [w,h])
    subst i
    funext b
    exact ((D.positive e).hidden_free _ hf b).trans (by simp [hj,bias])
  have hu : ‖U‖ ≤ 1 := norm_le_one_of_transpose_mul (D.positiveMat_iso hp hp' hr hr' hs hs' e)
  have hn := (entry_norm_bound (diagonal w * Uᵀ * coin c * (P * U)) j l).trans
    ((l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans
        (D.norm_negMarks _)))).trans hd))
  rw [Matrix.mul_assoc (diagonal w), Matrix.mul_assoc (diagonal w), diagonal_mul,
    show w j = 1 by simp [w], one_mul] at hn
  exact hn

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
