import QuantumQueryProblems.GraphCollision.Lower.Tree.WeightedMovement
import QuantumQueryProblems.GraphCollision.Lower.Tree.SectorExpansion

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Norm and weighted cutoff bounds for one orientation
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {A H T : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
  [Fintype T] [DecidableEq T]

namespace Rule

variable (R : Rule A T H) [DecidableEq R.Index] {p : ℝ} {q : H → ℝ} {a : A} {t : T}

variable (a : A) (t : T) (p : ℝ) (q : H → ℝ) (hq : ∀ g, 0 ≤ q g) (hq' : ∀ g, q g ≤ 1)

theorem pointMap_absent {i : R.Index} {j : R.Sector a t}
    (hn : (R.pointMap a t q hq hq').mat i j ≠ 0) : i.1.1 a = none := by
  obtain ⟨S,_,rfl⟩ := (R.pointMap a t q hq hq').mem_of_ne_zero hn
  exact R.reduced_self _ _

theorem sectorOp_separated : Separated (R.sectorOp a t p q hq hq') := by
  intro i j l hj hl
  by_cases hi : i.1.1 a = none
  · have hne (m : R.Sector a t) : i ≠ m.1 := by
      rintro rfl
      simp [m.2] at hi
    simp only [sectorOp,Matrix.add_apply,Matrix.smul_apply,sectorId,of_apply,
      ite_eq_right (hne _),smul_eq_mul,mul_zero,zero_add] at hj hl
    exact (R.pointMap a t q hq hq').separated (right_ne_zero_of_mul hj) (right_ne_zero_of_mul hl)
  have eq (m : R.Sector a t) (hm : R.sectorOp a t p q hq hq' i m ≠ 0) : i = m.1 := by
    by_contra hn
    apply hi
    have hz : (R.pointMap a t q hq hq').mat i m ≠ 0 := by
      intro he
      exact hm (by simp [sectorOp,sectorId,hn,he])
    exact R.pointMap_absent _ _ _ _ _ hz
  exact Subtype.ext ((eq j hj).symm.trans (eq l hl))

theorem sectorOp_sq (i : R.Index) (j : R.Sector a t) :
    R.sectorOp a t p q hq hq' i j ^ 2 = (if i = j.1 then (1 - p) ^ 2 else 0) +
      (√p * √(1 - p)) ^ 2 * (R.pointMap a t q hq hq').mat i j ^ 2 := by
  by_cases he : i = j.1
  · subst i
    have hz : (R.pointMap a t q hq hq').mat j.1 j = 0 := by
      by_contra hn
      have hh := R.pointMap_absent _ _ _ _ _ hn
      simp [j.2] at hh
    simp [sectorOp,sectorId,hz]
  simp [sectorOp,sectorId,he,mul_pow]

variable {p}

theorem sectorOp_norm (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ‖R.sectorOp a t p q hq hq'‖ ≤ 1 := by
  refine (R.sectorOp_separated _ _ _ _ _ _).bound zero_le_one fun j => ?_
  let E := R.pointMap a t q hq hq'
  have he : ∑ i, E.mat i j ^ 2 = 1 := by
    have hh := E.isometry
    rw [E.separated.gram] at hh
    simpa using congrArg (fun M => M j j) hh
  simp only [R.sectorOp_sq,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true]
  change (1 - p) ^ 2 + (√p * √(1 - p)) ^ 2 * (∑ i, E.mat i j ^ 2) ≤ _
  rw [he,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt (sub_nonneg.mpr hp')]
  linarith

theorem sectorOp_moment (hp : 0 ≤ p) (hp' : p ≤ 1) (w : R.Index → ℝ) {b : ℝ}
    (hm : SecondMoment (R.pointMap a t q hq hq').mat w (fun j => w j.1) b) :
    SecondMoment (R.sectorOp a t p q hq hq') w (fun j => w j.1) (√p * b) := by
  intro j
  simp only [R.sectorOp_sq,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,zero_add,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt (sub_nonneg.mpr hp')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm j) hp)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm p]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp (by linarith)) (sq_nonneg _)

theorem sectorOp_commutator (hp : 0 ≤ p) (hp' : p ≤ 1) (w : R.Index → ℝ)
    (hw : ∀ i, 0 ≤ w i) {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h)
    (hm : SecondMoment (R.pointMap a t q hq hq').mat w (fun j => w j.1) b) :
    let U := R.sectorOp a t p q hq hq'
    ‖(U * Uᵀ * cut w h - cut w h * (U * Uᵀ)) * rise w h‖ ≤ 12 * (√p * b) / h :=
  (R.sectorOp_separated _ _ _ _ _ _).weighted_projection
    (R.sectorOp_norm _ _ _ _ _ hp hp') (R.sectorOp_moment _ _ _ _ _ hp hp' w hm)
    (by positivity) hh (fun j => hw j.1)

end Rule

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
