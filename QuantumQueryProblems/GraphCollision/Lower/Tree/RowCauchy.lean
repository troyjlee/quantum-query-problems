import QuantumQueryProblems.GraphCollision.Lower.Tree.ForcedCost
import QuantumQueryProblems.GraphCollision.Lower.Tree.MarkedCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# A weighted Cauchy estimate for one residual row

For a set S of new markers charge an inverse share of 1 + |S|. This
absorbs every marker in the multiplicity estimate with a single second
moment and avoids any tail event.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section


private theorem row_cauchy {H : Type} [DecidableEq H] (L : Finset H) (a b : H → ℝ)
    (c Q v : Finset H → ℝ) {p μ : ℝ} (hp : 0 ≤ p) (hu : ∀ i, a i ^ 2 + b i ^ 2 = 1)
    (hm : ∑ i ∈ L, b i ^ 2 ≤ μ) (hq : ∀ S, 0 ≤ Q S)
    (hempty : c ∅ ^ 2 ≤ p * (μ + 2) ^ 2 * Q ∅)
    (hne : ∀ S ⊆ L, S ≠ ∅ → c S = √p * tensor a b L S)
    (hq' : ∀ S ⊆ L, S ≠ ∅ → 1 / (1 + (S.card : ℝ)) ≤ Q S) :
    (∑ S ∈ L.powerset, c S * v S) ^ 2 ≤
      2 * p * (μ + 2) ^ 2 * ∑ S ∈ L.powerset, Q S * v S ^ 2 := by
  let f (S : Finset H) := p * ((if S = ∅ then (μ + 2) ^ 2 else 0) +
    tensor a b L S ^ 2 * (1 + S.card) ^ 2)
  have hf (S : Finset H) : 0 ≤ f S := by unfold f; split <;> positivity
  have hb : 0 ≤ ∑ i ∈ L, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hf' : (∑ S ∈ L.powerset, f S) ≤ 2 * p * (μ + 2) ^ 2 := by
    unfold f
    rw [← mul_sum, sum_add_distrib, sum_ite_eq', ite_eq_left (empty_mem_powerset L)]
    have ht := tensor_second hu L 1
    have hh : (1 + ∑ i ∈ L, b i ^ 2) ^ 2 + ∑ i ∈ L, b i ^ 2 ≤ (μ + 2) ^ 2 := by
      nlinarith [sq_le_sq₀ hb (hb.trans hm) |>.mpr hm]
    nlinarith [mul_le_mul_of_nonneg_left (ht.trans hh) hp]
  have hsingle (S : Finset H) (hs : S ∈ L.powerset) : c S ^ 2 ≤ f S * Q S := by
    by_cases he : S = ∅
    · subst S
      unfold f
      rw [ite_eq_left rfl]
      exact hempty.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hp) (hq _))
    have hl : 1 ≤ (1 + (S.card : ℝ)) ^ 2 * Q S := by
      have hq1 := (div_le_iff₀ (by positivity)).mp (hq' S (mem_powerset.mp hs) he)
      rw [mul_comm]
      exact hq1.trans (mul_le_mul_of_nonneg_left
        (le_self_pow₀ (by simp) (by decide)) (hq _))
    rw [hne S (mem_powerset.mp hs) he, mul_pow, Real.sq_sqrt hp]
    unfold f
    rw [ite_eq_right he,zero_add,← mul_assoc,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hl
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul L.powerset (fun S _ => hf S)
    (fun S _ => mul_nonneg (hq S) (sq_nonneg (v S))) ?_).trans
      (mul_le_mul_of_nonneg_right hf' (sum_nonneg fun S _ =>
        mul_nonneg (hq S) (sq_nonneg _)))
  intro S hs
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hsingle S hs) (sq_nonneg _)

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

theorem residual_row (reg : D.Regular z d)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (bal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s)
    {i : D.Row e} {h : Fin (k + 1) → ℝ} (hw : D.weights h e i ≠ 0)
    (hh : ∀ l, 0 < h l) (v : D.LabelIdx e.1.2 → ℝ) :
    (∑ S ∈ (D.released e i).powerset, D.coefficient e i p r s S * v (D.emit e i S)) ^ 2 ≤
      2 * p * ((k : ℝ) * z * r + d * s + 2) ^ 2 * ∑ S ∈ (D.released e i).powerset,
        D.levelCost (D.emit e i S) r s ((k : ℝ) * z * r + d * s) h e.1.1 *
          v (D.emit e i S) ^ 2 := by
  apply row_cauchy _ (fun g => √(1 - bias r s g)) (fun g => -√(bias r s g))
    _ _ _ hp ((D.releaseMap e r s hr hr' hs hs').unit i)
  · simp only [neg_sq,Real.sq_sqrt (bias_nonneg hr hs _)]
    exact D.released_mean reg hr hs e i
  · exact fun S => D.levelCost_nonneg _ hr hs _ hh _
  · rw [D.emit_empty]
    exact D.vacuum_cost reg hp hr hr' hs hs' bal hw hh (by positivity)
  · intro S _ he
    rw [coefficient,ite_eq_right he,sub_zero]
  exact fun _ hS hn => D.marker_cost hr hs _ hw hh hS hn

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
