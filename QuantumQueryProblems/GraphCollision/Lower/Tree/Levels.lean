import QuantumQueryProblems.GraphCollision.Lower.Tree.Commutator
import QuantumQueryProblems.GraphCollision.Lower.Tree.PlantOne

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Level-by-level action on the planted matrix

Each level cutoff acts on the physical block as the corresponding diagonal
matrix conjugated by the positive basis isometry. This makes the commutator
identity independent of how the point and label operators are expanded.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ}

def blockRest (p r s : ℝ) (w : D.Weight) (e : D.edges) :=
  D.positiveMat p r s e * diagonal (w e) *
    ((D.plantZero p r s e)ᵀ + (D.correction p r s e)ᵀ)

lemma block_decomp (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : ℝ) (w : D.Weight) (e : D.edges) :
    D.block p r s w e = D.blockOne p r s w e + D.blockRest p r s w e := by
  unfold block blockOne blockRest
  rw [D.plant_eq hp hp', transpose_add, add_comm (D.plantZero p r s e)ᵀ,
    add_assoc, Matrix.mul_add]

/-- The part of the clean weight contributed by a subset of levels. -/
def partialWeight (h : Fin (k + 1) → ℝ) (S : Finset (Fin (k + 1))) : D.Weight := by
  classical
  exact fun e j => if D.Clean e j then ∏ i ∈ S, phi (D.count e j i / h i) else 0

def levelOp (p r s : ℝ) (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (e : D.edges) :=
  D.positiveMat p r s e * cut (fun j => D.count e j i) (h i) * (D.positiveMat p r s e)ᵀ

theorem levelOp_norm (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (e : D.edges) :
    ‖D.levelOp p r s h i e‖ ≤ 1 := by
  have hu := norm_le_one_of_transpose_mul (D.positiveMat_iso hp hp' hr hr' hs hs' e)
  unfold levelOp
  refine (l2_opNorm_mul _ _).trans ?_
  rw [transpose_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans
    ((l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_cut_le _ _)).trans hu))

/-- Phase supports may be imposed before or after applying the level operators. -/
lemma applyCuts_onlyOn {E I J L : Type} [Fintype I] [DecidableEq I]
    (F : L → E → Matrix I I ℝ) (A : E → Matrix I J ℝ)
    (l : List L) (X : E → Prop) :
    applyCuts F (onlyOn X A) l = onlyOn X (applyCuts F A l) := by
  funext e
  by_cases hx : X e <;> simp [applyCuts, onlyOn, hx]

lemma levelOp_step (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : Fin (k + 1) → ℝ) (S : Finset (Fin (k + 1))) {i : Fin (k + 1)} (hi : i ∉ S)
    (e : D.edges) :
    D.levelOp p r s h i e * D.block p r s (D.partialWeight h S) e =
      D.block p r s (D.partialWeight h (insert i S)) e := by
  have he : cut (fun j => D.count e j i) (h i) * diagonal (D.partialWeight h S e) =
      diagonal (D.partialWeight h (insert i S) e) := by
    rw [cut, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun j => ?_)
    by_cases hc : D.Clean e j <;> simp [partialWeight, hc, prod_insert hi]
  let U := D.positiveMat p r s e
  let B := cut (fun j => D.count e j i) (h i)
  let W := diagonal (D.partialWeight h S e)
  let T := (D.plant p r s e)ᵀ + (D.correction p r s e)ᵀ
  have hu : Uᵀ * U = 1 := D.positiveMat_iso hp hp' hr hr' hs hs' e
  change (U * B * Uᵀ) * (U * W * T) =
    U * diagonal (D.partialWeight h (insert i S) e) * T
  rw [← he]
  change (U * B * Uᵀ) * (U * W * T) = U * (B * W) * T
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (U * B) Uᵀ U, hu, Matrix.mul_one]

def stages (k : ℕ) : List (Fin (k + 1)) := univ.toList

lemma apply_levels (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : Fin (k + 1) → ℝ) (X : D.edges → Prop) :
    applyCuts (D.levelOp p r s h) (onlyOn X (D.block p r s (D.partialWeight h ∅)))
      (stages k) = onlyOn X (D.block p r s (D.weights h)) := by
  have he (l : List (Fin (k + 1))) (hl : l.Nodup) :
      applyCuts (D.levelOp p r s h) (D.block p r s (D.partialWeight h ∅)) l =
        D.block p r s (D.partialWeight h l.toFinset) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      funext e
      rw [applyCuts_cons, ih hl, List.toFinset_cons]
      exact D.levelOp_step hp hp' hr hr' hs hs' _ _ (by simpa using hi) _
  rw [applyCuts_onlyOn, stages, he _ (nodup_toList _), toList_toFinset]
  rfl

/-- The positive query in the physical coordinates of one edge. -/
def readOp (v : A ⊕ (Path X × Y)) (e : D.edges) :=
  bitDiag (fun x => D.posRead e (raw x)) v

theorem split_diff (v : A ⊕ (Path X × Y))
    (M : D.edges → Matrix (StringIdx A X Y) (StringIdx A X Y) ℝ) :
    queryDiff D.posMarks D.negMarks (stack M) v =
      stack (blockDiff (D.readOp v) (D.negMarks.P v) M) := by
  rw [queryDiff, stack_mul]
  ext ⟨e, x⟩ y
  simp [blockDiff, posMarks, physical, readOp, bitDiag, diagonal_mul, stack]

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
