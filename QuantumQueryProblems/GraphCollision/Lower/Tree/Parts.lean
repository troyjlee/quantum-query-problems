import QuantumQueryProblems.GraphCollision.Lower.Tree.Away

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Separation of the planted and deleted endpoints

At a deleted point u the positive bit is zero. Thus the remaining map is
a product with the negative mark projection. For the cancellation part, it
suffices to bound one stack per label adjacent to u. The squares of these
bounds add because the ranges are disjoint.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {E I J L : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [DecidableEq L]

lemma stack_partition (A : E → Matrix I J ℝ) (f : E → L) (T : Finset L)
    (h : ∀ e, A e ≠ 0 → f e ∈ T)
    (b : ℝ) (hT : T.card * b ^ 2 ≤ 1)
    (hc : ∀ y ∈ T, ‖stack (onlyOn (fun e => f e = y) A)‖ ≤ b) :
    ‖stack A‖ ≤ 1 := by
  refine op_bound _ zero_le_one fun x => ?_
  have he (e : E) :
      (∑ i, (A e *ᵥ x) i ^ 2) =
        ∑ y ∈ T, ∑ i, (onlyOn (fun e => f e = y) A e *ᵥ x) i ^ 2 := by
    by_cases hz : A e = 0
    · simp [onlyOn, hz]
    rw [sum_eq_single_of_mem _ (h e hz)]
    · simp [onlyOn]
    · intro y _ hy
      simp [onlyOn, Ne.symm hy]
  rw [stack_sq, sum_congr rfl (fun e _ => he e), sum_comm, one_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hT (sum_nonneg fun _ _ => sq_nonneg _))
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  rw [← stack_sq]
  exact (mul_vec_sq _ x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hc y hy) 2) (sum_nonneg fun _ _ => sq_nonneg _))

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ}

def deletedPoint (u : A) (e : D.edges) := e.1.1 ≠ u ∧ D.Hit u e.1.2

lemma deleted_diff (u : A)
    (B : D.edges → Matrix (StringIdx A X Y) (StringIdx A X Y) ℝ) :
    queryDiff D.posMarks D.negMarks (stack (onlyOn (D.deletedPoint u) B)) (.inl u) =
      -(stack (onlyOn (D.deletedPoint u) B) * D.negMarks.P (.inl u)) := by
  have hpos : D.posMarks.P (.inl u) * stack (onlyOn (D.deletedPoint u) B) = 0 := by
    ext ⟨e, x⟩ y
    by_cases he : D.deletedPoint u e
    · have hu : D.posRead e (raw x) (.inl u) = false := by
        simp [posRead, he.2, Ne.symm he.1]
      simp [posMarks, physical, bitDiag, diagonal_mul, hu]
    simp [posMarks, physical, bitDiag, diagonal_mul, stack, onlyOn, he]
  rw [queryDiff, hpos, zero_sub]

lemma point_split (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : ℝ) (w : D.Weight) (u : A) :
    D.gamma p r s w =
      stack (onlyOn (fun e : D.edges => e.1.1 = u) (D.block p r s w)) +
      stack (onlyOn (D.deletedPoint u) (D.blockOne p r s w)) +
      stack (onlyOn (D.deletedPoint u) (D.blockRest p r s w)) +
      stack (onlyOn (D.away (.inl u)) (D.block p r s w)) := by
  ext ⟨e, x⟩ y
  by_cases he : e.1.1 = u
  · have hh : D.Hit u e.1.2 := he ▸ D.edge_hit e
    simp [gamma, stack, onlyOn, away, deletedPoint, he, hh]
  by_cases hh : D.Hit u e.1.2
  · simp [gamma, stack, onlyOn, away, deletedPoint, he, hh, D.block_decomp hp hp']
  simp [gamma, stack, onlyOn, away, deletedPoint, he, hh]

lemma label_split (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : ℝ) (w : D.Weight) (y : Path X × Y) :
    D.gamma p r s w =
      stack (onlyOn (fun e : D.edges => e.1.2 = y) (D.blockOne p r s w)) +
      stack (onlyOn (fun e : D.edges => e.1.2 = y) (D.blockRest p r s w)) +
      stack (onlyOn (D.away (.inr y)) (D.block p r s w)) := by
  ext ⟨e, x⟩ t
  by_cases he : e.1.2 = y <;>
    simp [gamma, stack, onlyOn, away, he, D.block_decomp hp hp']

/-- One cancellation test per incident label, after the point projection. -/
def cancelPoint (p r s : ℝ) (w : D.Weight) (u : A) (y : Path X × Y) :=
  stack (onlyOn (fun e : D.edges => D.deletedPoint u e ∧ e.1.2 = y)
    (D.blockRest p r s w)) * D.negMarks.P (.inl u)

/-- The analogous test at the label itself. -/
def cancelLabel (p r s : ℝ) (w : D.Weight) (y : Path X × Y) :=
  stack (onlyOn (fun e : D.edges => e.1.2 = y) (D.blockRest p r s w)) *
    (1 - D.negMarks.P (.inr y))

theorem deleted_rest (p r s : ℝ) (w : D.Weight) (u : A) {b : ℝ}
    (hb : (D.labels u).card * b ^ 2 ≤ 1)
    (h : ∀ y ∈ D.labels u, ‖D.cancelPoint p r s w u y‖ ≤ b) :
    ‖queryDiff D.posMarks D.negMarks
      (stack (onlyOn (D.deletedPoint u) (D.blockRest p r s w))) (.inl u)‖ ≤ 1 := by
  rw [D.deleted_diff, norm_neg, stack_mul]
  refine stack_partition _ (fun e => e.1.2) (D.labels u) ?_ b hb ?_
  · intro e he
    by_contra hn
    have hne : ¬D.deletedPoint u e := fun he => hn ((D.mem_labels _ _).mpr he.2)
    exact he (by simp [onlyOn, hne])
  · intro y hy
    convert h y hy using 2
    rw [cancelPoint, stack_mul]
    apply congrArg stack
    funext e
    by_cases hd : D.deletedPoint u e <;> by_cases he : e.1.2 = y <;> simp [onlyOn, hd, he]

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
