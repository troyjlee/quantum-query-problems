import QuantumQueryProblems.GraphCollision.Lower.Tree.RowCauchy

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Energy of a single planted block in the common label coordinates
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

theorem emit_sum (e : D.edges) (f : D.LabelIdx e.1.2 → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ i : D.Row e, ∑ S ∈ (D.released e i).powerset, f (D.emit e i S)) ≤ ∑ j, f j := by
  let H (i : D.Row e) := (D.released e i).powerset.image (D.emit e i)
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (D.Row e))) H := by
    intro i _ l _ hil
    rw [Function.onFun, disjoint_left]
    intro j hij hlj
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hij
    obtain ⟨T,hT,he⟩ := mem_image.mp hlj
    exact hil (D.emit_unique e i l S T (mem_powerset.mp hS) (mem_powerset.mp hT) he.symm).1
  have hu : ∑ j ∈ univ.biUnion H, f j ≤ ∑ j, f j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf j
  rw [sum_biUnion hd] at hu
  refine le_trans (le_of_eq ?_) hu
  refine sum_congr rfl fun i _ => ?_
  symm
  exact sum_image fun _ hS _ hT he =>
    (D.emit_unique e i i _ _ (mem_powerset.mp hS) (mem_powerset.mp hT) he).2

theorem residual_mulVec (p : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (e : D.edges) (x : StringIdx A X Y → ℝ) (i : D.Row e) :
    ((D.residual p r s e)ᵀ *ᵥ x) i = ∑ S ∈ (D.released e i).powerset,
      D.coefficient e i p r s S * ((D.labelMat p r s e.1.2)ᵀ *ᵥ x) (D.emit e i S) := by
  simp only [mulVec,dotProduct,transpose_apply,D.residual_apply p hr hr' hs hs',
    sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem residual_energy (reg : D.Regular z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (bal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s)
    {h : Fin (k + 1) → ℝ} (hh : ∀ l, 0 < h l) (e : D.edges) (x : StringIdx A X Y → ℝ) :
    ∑ u, ((D.blockRest p r s (D.weights h) e * (1 - D.negMarks.P (.inr e.1.2))) *ᵥ x) u ^ 2 ≤
      2 * p * ((k : ℝ) * z * r + d * s + 2) ^ 2 * ∑ j : D.LabelIdx e.1.2,
        D.levelCost j r s ((k : ℝ) * z * r + d * s) h e.1.1 *
          ((D.labelMat p r s e.1.2)ᵀ *ᵥ x) j ^ 2 := by
  let v := (D.labelMat p r s e.1.2)ᵀ *ᵥ x
  let μ := (k : ℝ) * z * r + d * s
  let f (j : D.LabelIdx e.1.2) := D.levelCost j r s μ h e.1.1 * v j ^ 2
  have hf (j : D.LabelIdx e.1.2) : 0 ≤ f j :=
    mul_nonneg (D.levelCost_nonneg j hr hs μ hh _) (sq_nonneg _)
  rw [D.blockRest_label,Matrix.mul_assoc,← mulVec_mulVec]
  refine (mul_vec_sq _ _).trans ((mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_le_one_of_transpose_mul
      (D.positiveMat_iso hp hp' hr hr' hs hs' e)))).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.emit_sum e f hf) (by positivity))
  rw [mul_sum,← mulVec_mulVec]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal,mul_pow]
  by_cases hw : D.weights h e i = 0
  · rw [hw,sq,zero_mul,zero_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
  refine (mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (D.weights_nonneg h e i) (D.weights_le_one h e i))).trans ?_
  rw [D.residual_mulVec p hr hr' hs hs']
  exact D.residual_row reg hp hr hr' hs hs' bal hw hh v

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
