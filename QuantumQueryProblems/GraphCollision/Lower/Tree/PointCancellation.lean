import QuantumQueryProblems.GraphCollision.Lower.Tree.Coin
import QuantumQueryProblems.GraphCollision.Lower.Tree.Assembly

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Reduction of both cancellation terms to a single fixed-label estimate

At a deleted neighbour u of y, marking u already implies that y is unmarked.
All terms used in cancellation keep u's own point coin in the default state,
including the one at the planted point itself. Thus the stack for u costs
at most √p times the corresponding label stack before summing over y.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges}

theorem blockRest_default (p r s : ℝ) (w : D.Weight) {u : A} (hu : D.Hit u e.1.2) :
    DefaultAt (D.blockRest p r s w e) (.inl u) p := by
  rw [blockRest, plantZero, transpose_smul]
  apply DefaultAt.mul_left
  apply DefaultAt.add
  · apply DefaultAt.smul
    unfold positiveMat Rule.basis
    apply DefaultAt.prod
    intro j
    simp [Rule.factor, D.absent_on j hu]
  unfold correction
  apply DefaultAt.prod
  intro j
  simp [corrFactor, D.absent_on j hu]

theorem cancelLabel_default (p r s : ℝ) (w : D.Weight) {u : A} {y : Path X × Y}
    (hu : D.Hit u y) : DefaultAt (D.cancelLabel p r s w y) (.inl u) p := by
  rintro ⟨e,t⟩ x
  have hsame : D.negRead (raw (toggle (.inl u) x)) (.inr y) = D.negRead (raw x) (.inr y) := by
    apply Bool.eq_iff_iff.mpr
    rw [D.neg_label, D.neg_label]
    simp [raw,toggle]
  by_cases he : e.1.2 = y
  · have hdef := D.blockRest_default p r s w (e := e) (he.symm ▸ hu) t x
    simp only [cancelLabel, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, negMarks,
      physical, bitDiag, mul_diagonal, hsame, stack, of_apply, onlyOn, ite_eq_left he]
    by_cases hv : D.negRead (raw x) (.inr y) = true <;> simp [hv,hdef]
  simp [cancelLabel, Matrix.mul_sub, negMarks, physical, bitDiag, stack, onlyOn, he]

theorem mark_implies_coin (u : A) :
    coin (.inl u) * D.negMarks.P (.inl u) = D.negMarks.P (.inl u) := by
  simp only [coin, negMarks, physical, bitDiag, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun x => ?_)
  by_cases hx : D.negRead (raw x) (.inl u) = true
  · have hu : x (.inl u) = true := by simpa [raw] using ((D.neg_point _ _).mp hx).1
    simp [hx,hu]
  simp [hx]

theorem cancelPoint_le (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : ℝ) (w : D.Weight)
    {u : A} {y : Path X × Y} (hu : D.Hit u y) :
    ‖D.cancelPoint p r s w u y‖ ≤ ‖D.cancelLabel p r s w y‖ * √p := by
  let P := D.negMarks.P (.inl u)
  have hproj : (1 - D.negMarks.P (.inr y)) * P = P := by
    rw [Matrix.sub_mul, Matrix.one_mul, D.negMarks_negative _ _ ((D.graph_adj _ _).mpr hu).symm,
      sub_zero]
  let Q := (diagonal fun t : D.edges × StringIdx A X Y =>
    if t.1.1.1 ≠ u then (1 : ℝ) else 0)
  have hQ : ‖Q‖ ≤ 1 := by
    rw [show Q = _ from rfl, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => ?_
    split <;> norm_num
  have he : D.cancelPoint p r s w u y = Q * (D.cancelLabel p r s w y * P) := by
    rw [cancelPoint, cancelLabel, Matrix.mul_assoc, hproj, ← Matrix.mul_assoc]
    refine congrArg (· * P) ?_
    ext ⟨e,t⟩ x
    by_cases hx : e.1.2 = y
    · by_cases ha : e.1.1 = u <;> simp [Q, stack, onlyOn, deletedPoint,hx,hu,ha]
    simp [Q, stack, onlyOn,hx]
  rw [he]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans
    ((D.cancelLabel_default p r s w hu).project hp hp' _ (D.mark_implies_coin u)
      (D.norm_negMarks _)))

/-- A single fixed-label estimate, with explicit slack for the degree of a point. -/
theorem cancellation_of_label (reg : D.Regular z d) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (r s : ℝ) (w : D.Weight) {b : ℝ} (hb : b ≤ 1)
    (hnum : ((z : ℝ) ^ k * d) * (b ^ 2 * p) ≤ 1)
    (h : ∀ y, ‖D.cancelLabel p r s w y‖ ≤ b) : D.Cancellation p r s w := by
  refine ⟨fun y => (h y).trans hb, ?_⟩
  intro u
  refine ⟨b * √p, ?_, ?_⟩
  · rw [reg.card_labels u, Nat.cast_mul, Nat.cast_pow, mul_pow, Real.sq_sqrt hp]
    exact hnum
  exact fun y hy => (D.cancelPoint_le hp hp' r s w ((D.mem_labels u y).mp hy)).trans
    (mul_le_mul_of_nonneg_right (h y) (Real.sqrt_nonneg _))

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
