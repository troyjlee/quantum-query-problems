import QuantumQueryProblems.GraphCollision.Lower.Tree.Release

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact matrix expansion in the common label basis
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {H I J K : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- The elementary product expansion with two choices at each newly free site. -/
theorem tensor_product (L : Finset H) (f a b u v : H → ℝ) (g : Finset H → H → ℝ)
    (he : ∀ h ∈ L, f h = a h * u h + b h * v h)
    (hin : ∀ S ⊆ L, ∀ h ∈ L, g S h = if h ∈ S then v h else u h)
    (hout : ∀ S ⊆ L, ∀ h ∉ L, g S h = f h) :
    ∏ h, f h = ∑ S ∈ L.powerset, tensor a b L S * ∏ h, g S h := by
  rw [← prod_sdiff (subset_univ L), prod_congr rfl (fun h hh => (he h hh).trans (add_comm _ _)),
    Finset.prod_add, mul_sum]
  apply sum_congr rfl
  intro S hS
  have hs := mem_powerset.mp hS
  have ho : ∏ h ∈ univ \ L, g S h = ∏ h ∈ univ \ L, f h :=
    prod_congr rfl fun h hh => hout S hs h (mem_sdiff.mp hh).2
  have hv : ∏ h ∈ S, g S h = ∏ h ∈ S, v h :=
    prod_congr rfl fun h hh => (hin S hs h (hs hh)).trans (ite_eq_left hh)
  have hu : ∏ h ∈ L \ S, g S h = ∏ h ∈ L \ S, u h :=
    prod_congr rfl fun h hh => (hin S hs h (mem_sdiff.mp hh).1).trans
      (ite_eq_right (mem_sdiff.mp hh).2)
  rw [← prod_sdiff (subset_univ L) (f := g S), ho, ← prod_sdiff hs (f := g S),
    hv, hu, tensor, prod_mul_distrib, prod_mul_distrib]
  ring

theorem Expansion.left_mul (E : Expansion H I J) (M : Matrix K I ℝ) (x : K) (j : J) :
    (M * E.mat) x j = ∑ S ∈ (E.free j).powerset,
      tensor (E.first j) (E.second j) (E.free j) S * M x (E.push j S) := by
  simp only [mul_apply, Expansion.mat, of_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp [mul_comm]

theorem rot_zero {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (b : Bool) :
    (if b = false then (1 : ℝ) else 0) =
      √(1 - q) * rot q false b + (-√q) * rot q true b := by
  cases b <;> simp [rot] <;> nlinarith [Real.sq_sqrt hq, Real.sq_sqrt (sub_nonneg.mpr hq')]

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges}

theorem release_expansion (p : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    D.positiveMat p r s e =
      D.labelMat p r s e.1.2 * (D.releaseMap e r s hr hr' hs hs').mat := by
  ext x j
  let E := D.releaseMap e r s hr hr' hs hs'
  let F (h : Register X Y) := (D.positive e).hidden (bias r s) j h (x (.inr h))
  let G (S : Finset (Register X Y)) (h : Register X Y) :=
    (D.labelRule e.1.2).hidden (bias r s) (D.emit e j S) h (x (.inr h))
  let U (b : Bool) (h : Register X Y) := rot (bias r s h) b (x (.inr h))
  have hh : ∏ h, F h = ∑ S ∈ (E.free j).powerset,
      tensor (E.first j) (E.second j) (E.free j) S * ∏ h, G S h := by
    apply tensor_product _ _ _ _ (U false) (U true)
    · intro h hm
      have hf : (D.positive e).forced j.1.1 h false := .inl ((D.mem_released e j h).mp hm).1
      rw [show F h = _ from (D.positive e).hidden_forced (bias r s) hf (x (.inr h))]
      exact rot_zero (by cases h <;> first | exact hr | exact hs)
        (by cases h <;> first | exact hr' | exact hs') _
    · intro S hS h hm
      rw [show G S h = _ from (D.labelRule e.1.2).hidden_free (bias r s) (s := D.emit e j S)
        (D.released_free hm) (x (.inr h)), D.emit_marker hS, D.zero_released hm]
      split <;> rfl
    · intro S hS h hn
      exact D.hidden_same _ _ hS h hn _
  rw [Expansion.left_mul]
  let c := ∏ a, rot p (j.1.1 a).isSome (x (.inl a))
  conv_lhs => rw [positiveMat, Rule.basis, prodMat, of_apply, Fintype.prod_sum_type]
  change c * ∏ h, F h = _
  rw [hh, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_left_comm]
  simp only [labelMat, Rule.basis, prodMat, of_apply, Fintype.prod_sum_type]
  rfl

/-- Coordinates of the residual, expressed in the common assignment basis. -/
def coefficient (e : D.edges) (j : D.Row e) (p r s : ℝ) (S : Finset (Register X Y)) : ℝ :=
  √p * tensor (fun h => √(1 - bias r s h)) (fun h => -√(bias r s h))
    (D.released e j) S - if S = ∅ then √s else 0

theorem coefficient_empty (e : D.edges) (j : D.Row e) (p r s : ℝ) :
    D.coefficient e j p r s ∅ = √p * (∏ h ∈ D.released e j, √(1 - bias r s h)) - √s := by
  simp [coefficient,tensor]

theorem residual_apply (p : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (e : D.edges) (x : StringIdx A X Y) (j : D.Row e) :
    D.residual p r s e x j = ∑ S ∈ (D.released e j).powerset,
      D.coefficient e j p r s S * D.labelMat p r s e.1.2 x (D.emit e j S) := by
  rw [residual, D.release_expansion p hr hr' hs hs', Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Expansion.left_mul, mul_sum]
  simp only [coefficient, sub_mul, sum_sub_distrib, ite_mul, zero_mul, mul_assoc,
    sum_ite_eq', empty_mem_powerset, ite_true, D.emit_empty, anchors, of_apply]
  rfl

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
