import QuantumQueryProblems.GraphCollision.Lower.Tree.Coin

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Coin comparison for surviving point queries

On an assigned point the oracle bit agrees with the physical coin. In the
unassigned sector a one still implies a one in that coin. A simultaneous
two-coordinate rotation bounds the error of replacing a point query by
the assigned-sector projector.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section


variable {H J : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

def boolProj (f : J → Bool) : Matrix J J ℝ := diagonal fun j => if f j then 1 else 0

structure CoinModel (u : H) (p : ℝ) (m : (H → Bool) → Bool) (tag : J → Bool)
    (F : Matrix (H → Bool) J ℝ) : Prop where
  factor (x : H → Bool) (j : J) : ∃ c : ℝ, F x j = rot p (tag j) (x u) * c ∧
    F (toggle u x) j = rot p (tag j) (!x u) * c
  assigned (x : H → Bool) (j : J) : tag j = true → x u = true → F x j ≠ 0 → m x = true

namespace CoinModel

variable {u : H} {p : ℝ} {m : (H → Bool) → Bool} {tag : J → Bool}
    {F G : Matrix (H → Bool) J ℝ}

theorem prod (f : J → H → Bool → ℝ) (hf : ∀ j, f j u = rot p (tag j))
    (ha : ∀ x j, tag j = true → x u = true → prodMat f x j ≠ 0 → m x = true) :
    CoinModel u p m tag (prodMat f) := by
  refine ⟨?_,ha⟩
  intro x j
  have he : ∏ v ∈ univ.erase u, f j v (toggle u x v) = ∏ v ∈ univ.erase u, f j v (x v) :=
    prod_congr rfl fun v hv => by rw [toggle,ite_eq_right (mem_erase.mp hv).1]
  refine ⟨∏ v ∈ univ.erase u, f j v (x v),?_,?_⟩
  · rw [prodMat,of_apply,← mul_prod_erase _ _ (mem_univ u),hf]
  rw [prodMat,of_apply,← mul_prod_erase _ _ (mem_univ u),hf,toggle_self,he]

theorem sub (hF : CoinModel u p m tag F) (hG : CoinModel u p m tag G) :
    CoinModel u p m tag (F - G) := by
  constructor
  · intro x j
    obtain ⟨c,hc,hc'⟩ := hF.factor x j
    obtain ⟨d,hd,hd'⟩ := hG.factor x j
    exact ⟨c-d,by rw [Matrix.sub_apply,hc,hd,mul_sub],by rw [Matrix.sub_apply,hc',hd',mul_sub]⟩
  intro x j ht hx hn
  by_cases hz : F x j = 0
  · exact hG.assigned x j ht hx fun h => hn (by rw [Matrix.sub_apply,hz,h,sub_zero])
  exact hF.assigned x j ht hx hz

private theorem response (hF : CoinModel u p m tag F)
    (hm : ∀ x, m x = true → x u = true) (hp : 0 ≤ p) (hp' : p ≤ 1) (x : H → Bool) (j : J) :
    (boolProj m * F - F * boolProj tag) x j =
      if x u = true ∧ m x ≠ true then 0 else
        (if x u then p else -p) * F x j + (√p * √(1 - p)) * F (toggle u x) j := by
  rw [Matrix.sub_apply,boolProj,boolProj,diagonal_mul,mul_diagonal]
  by_cases h : x u = true ∧ m x ≠ true
  · rw [ite_eq_left h,ite_eq_right h.2,zero_mul]
    split
    · next ht =>
        have hz : F x j = 0 := by_contra fun h' => h.2 (hF.assigned x j ht h.1 h')
        rw [hz,zero_mul,sub_zero]
    rw [mul_zero,sub_zero]
  have he : m x = x u := by cases hx : x u <;> grind
  obtain ⟨c,hc,hc'⟩ := hF.factor x j
  rw [ite_eq_right h,he,hc,hc']
  cases x u <;> cases tag j <;> simp only [rot,Bool.false_eq_true,ite_false,ite_true,
    Bool.not_false,Bool.not_true]
  all_goals
    first
    | linear_combination c * √p * Real.sq_sqrt (sub_nonneg.mpr hp')
    | linear_combination -c * √p * Real.sq_sqrt (sub_nonneg.mpr hp')
    | linear_combination c * √(1 - p) * Real.sq_sqrt hp
    | linear_combination -c * √(1 - p) * Real.sq_sqrt hp

theorem norm_error (hF : CoinModel u p m tag F)
    (hm : ∀ x, m x = true → x u = true) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ‖boolProj m * F - F * boolProj tag‖ ≤ √p * ‖F‖ := by
  refine op_bound _ (by positivity) fun v => ?_
  let Y (x : H → Bool) := ((boolProj m * F - F * boolProj tag) *ᵥ v) x
  let Z := F *ᵥ v
  let c := √p * √(1 - p)
  have hc : c ^ 2 = p * (1 - p) := by
    rw [show c = _ from rfl,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt (sub_nonneg.mpr hp')]
  have hs (x : H → Bool) :
      Y x ^ 2 ≤ ((if x u then p else -p) * Z x + c * Z (toggle u x)) ^ 2 := by
    by_cases h : x u = true ∧ m x ≠ true
    · have hz : Y x = 0 := by
        simp only [Y,mulVec,dotProduct,hF.response hm hp hp',ite_eq_left h,zero_mul,sum_const_zero]
      rw [hz,sq,zero_mul]
      exact sq_nonneg _
    apply le_of_eq
    unfold Y Z c
    simp only [mulVec,dotProduct,hF.response hm hp hp',ite_eq_right h,add_mul,mul_assoc,
      sum_add_distrib,← mul_sum]
  have hpair (x : H → Bool) :
      Y x ^ 2 + Y (toggle u x) ^ 2 ≤ p * (Z x ^ 2 + Z (toggle u x) ^ 2) := by
    refine (add_le_add (hs x) (hs (toggle u x))).trans_eq ?_
    rw [toggle_self,(toggle_involutive u) x]
    cases x u <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
    all_goals linear_combination (Z x ^ 2 + Z (toggle u x) ^ 2) * hc
  have hsum (W : (H → Bool) → ℝ) : ∑ x, W (toggle u x) ^ 2 = ∑ x, W x ^ 2 :=
    Equiv.sum_comp (toggle_involutive u).toPerm (fun x => W x ^ 2)
  have hh := sum_le_sum (s := univ) (fun x _ => hpair x)
  rw [sum_add_distrib,hsum,← mul_sum,sum_add_distrib,hsum] at hh
  rw [mul_pow,Real.sq_sqrt hp,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_vec_sq F v) hp)
  change (∑ x, Y x ^ 2) ≤ p * ∑ x, Z x ^ 2
  linarith

theorem norm_transfer (hF : CoinModel u p m tag F) (hG : CoinModel u p m tag G)
    (hm : ∀ x, m x = true → x u = true) (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : Gᵀ * G = 1) :
    ‖Fᵀ * boolProj m - Gᵀ * boolProj m * G * Fᵀ‖ ≤ 2 * √p * ‖F‖ := by
  have hn := norm_le_one_of_transpose_mul hg
  have h1 : ‖Gᵀ * boolProj m * G - boolProj tag‖ ≤ √p := by
    have he : Gᵀ * boolProj m * G - boolProj tag =
        Gᵀ * (boolProj m * G - G * boolProj tag) := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hg,Matrix.one_mul]
    rw [he]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [transpose_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans
      ((hG.norm_error hm hp hp').trans (mul_le_of_le_one_right (by positivity) hn))
  have he : Fᵀ * boolProj m - Gᵀ * boolProj m * G * Fᵀ =
      (boolProj m * F - F * boolProj tag)ᵀ - (Gᵀ * boolProj m * G - boolProj tag) * Fᵀ := by
    simp only [transpose_sub,transpose_mul,boolProj,diagonal_transpose,Matrix.sub_mul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [transpose_norm, two_mul,add_mul]
  refine add_le_add (hF.norm_error hm hp hp') ((l2_opNorm_mul _ _).trans ?_)
  rw [transpose_norm]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end CoinModel

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
