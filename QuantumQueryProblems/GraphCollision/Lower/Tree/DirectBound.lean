import QuantumQueryProblems.GraphCollision.Lower.Tree.DirectTerminal
import QuantumQueryProblems.GraphCollision.Lower.Tree.HeldLabel
import QuantumQueryProblems.GraphCollision.Lower.Tree.HeldPoint

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Correction bound for all surviving queries

Combine the per-edge estimates with the charges on untouched markers.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {h : Fin (k + 1) → ℝ}

theorem direct_bound (reg : D.Regular z d) (sp : D.Sparse z d) (hz : 1 ≤ z)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hsp : s ≤ p) (hh : ∀ i, 0 < h i) (hb : directFee z d p s h X Y ≤ 3 ^ 2)
    (v : A ⊕ (Path X × Y)) : ‖stack (D.correctionDiff p r s h v)‖ ≤ 3 := by
  classical
  let c := 64 * p * ((d : ℝ) * s + 1)
  have hds : 0 ≤ (d : ℝ) * s := by positivity
  have hc : 64 * p ≤ c := le_mul_of_one_le_right (by positivity) (by linarith)
  have h0 : 0 ≤ c := by unfold c; positivity
  refine D.direct_aggregate reg sp hz hp hp' hr hr' hs hs' hh v ?_ hb
  intro e ha
  have h1 : 0 ≤ if D.SideCase v e then c else 0 := by split <;> positivity
  have h2 : 0 ≤ if D.BottomCase v e then c * bottomRate d v else 0 := by
    split
    · cases v <;> simp only [bottomRate] <;> positivity
    exact le_rfl
  rcases v with u | x
  · have he := D.direct_point_le sp hp hp' hr hr' hs hs' u e ha
    rw [norm_sub_rev,Matrix.mul_assoc (D.positiveMat p r s e)ᵀ] at he
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((D.direct_norm hp hp' hr hr' hs hs' h _ ha).trans he) 2).trans ?_
    by_cases hu : D.sharedSibling u e
    · refine le_add_of_le_of_nonneg ?_ h2
      rw [ite_eq_left hu,ite_eq_left (D.side_point reg hz hu),mul_pow,Real.sq_sqrt hp]
      exact le_trans (by linarith) hc
    rw [ite_eq_right hu]
    by_cases ht : e.1.2.1 ∈ D.paths u
    · refine le_add_of_nonneg_of_le h1 ?_
      rw [ite_eq_left ht, ite_eq_left (D.bottom_point ht), bottomRate,
        mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt (by positivity)]
      calc
        _ = 64 * p * ((d : ℝ) * s) * (d / (Fintype.card Y : ℝ)) := by ring
        _ ≤ _ := by gcongr; linarith
    rw [ite_eq_right ht,zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg h1 h2
  have he := D.direct_label_le hp hp' hr hr' hs hs' h x e ha
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  split
  next hx =>
    rw [Real.sq_sqrt hs]
    have hsc : s ≤ c := by linarith
    by_cases hd : D.Deleted e x.1
    · refine le_add_of_le_of_nonneg ?_ h2
      rw [ite_eq_left (D.side_label hd)]
      exact hsc
    refine le_add_of_nonneg_of_le h1 ?_
    rw [ite_eq_left (D.bottom_label ha (hx.resolve_left hd) hd), bottomRate, mul_one]
    exact hsc
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact add_nonneg h1 h2

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
