import QuantumQueryProblems.GraphCollision.Lower.Tree.Rivals

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# The cost of a collision of constraints in the vacant coordinate
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section


private theorem survival_deficit {H : Type} [DecidableEq H] {q : H → ℝ}
    (hq : ∀ h, 0 ≤ q h) (hq' : ∀ h, q h ≤ 1) (L : Finset H) :
    1 - ∏ h ∈ L, (1 - q h) ≤ ∑ h ∈ L, q h := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert h L hh ih =>
    rw [prod_insert hh,sum_insert hh]
    have h1 : ∏ i ∈ L, (1 - q i) ≤ 1 := prod_le_one₀
      (fun i _ => sub_nonneg.mpr (hq' i)) (fun i _ => sub_le_self _ (hq i))
    nlinarith [mul_le_of_le_one_right (hq h) h1]

private theorem vacuum_deficit {H : Type} [DecidableEq H] {q : H → ℝ} {p s : ℝ}
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hq : ∀ h, 0 ≤ q h) (hq' : ∀ h, q h ≤ 1)
    {L R : Finset H} (hsub : L ⊆ R) (hbal : p * ∏ h ∈ R, (1 - q h) = s) :
    (√p * (∏ h ∈ L, √(1 - q h)) - √s) ^ 2 ≤ p * ∑ h ∈ R \ L, q h := by
  let a := √p * ∏ h ∈ L, √(1 - q h)
  have ha : 0 ≤ a := by unfold a; positivity
  have hsq : a ^ 2 = p * ∏ h ∈ L, (1 - q h) := by
    rw [show a = _ from rfl, mul_pow, Real.sq_sqrt hp, ← prod_pow]
    exact congrArg (p * ·) (prod_congr rfl fun h _ => Real.sq_sqrt (sub_nonneg.mpr (hq' h)))
  have hcap (S : Finset H) : ∏ h ∈ S, (1 - q h) ≤ 1 := prod_le_one₀
    (fun h _ => sub_nonneg.mpr (hq' h)) (fun h _ => sub_le_self _ (hq h))
  have hbal' : a ^ 2 * (∏ h ∈ R \ L, (1 - q h)) = s := by
    rw [hsq, mul_assoc, mul_comm (∏ h ∈ L, _), prod_sdiff hsub]
    exact hbal
  have hle : √s ≤ a := by
    refine (Real.sqrt_le_iff).mpr ⟨ha,?_⟩
    rw [← hbal']
    exact mul_le_of_le_one_right (sq_nonneg _) (hcap _)
  calc
    _ ≤ a ^ 2 - s := by
      change (a - √s) ^ 2 ≤ _
      nlinarith [Real.sq_sqrt hs, mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg s)]
    _ = a ^ 2 * (1 - ∏ h ∈ R \ L, (1 - q h)) := by rw [mul_sub, mul_one, hbal']
    _ ≤ _ := mul_le_mul (hsq.le.trans (mul_le_of_le_one_right hp (hcap _)))
      (survival_deficit hq hq' _) (sub_nonneg.mpr (hcap _)) hp

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

/-- The squared empty coefficient is paid for by already forced sites alone. -/
theorem coefficient_empty_sq (reg : D.Regular z d)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (bal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s) (e : D.edges) (j : D.Row e) :
    D.coefficient e j p r s ∅ ^ 2 ≤
      p * ∑ g ∈ D.rivals e \ D.released e j, bias r s g := by
  rw [D.coefficient_empty]
  apply vacuum_deficit hp hs (bias_nonneg hr hs) (bias_le_one hr' hs') (D.released_subset e j)
  rw [D.prod_rivals reg, ← mul_assoc, bal]

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
