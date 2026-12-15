import QuantumQueryProblems.GraphCollision.Lower.Tree.Energy
import QuantumQueryProblems.GraphCollision.Lower.Tree.Movement

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Matrices supported on a bounded number of partial matchings

Recording the bits on the queried path leaves at most one possibility
for the other index of a nonzero entry.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B]

theorem entry_norm_bound (M : Matrix I J ℝ) (i : I) (j : J) : |M i j| ≤ ‖M‖ := by
  have ha := (single_le_sum (s := univ) (f := fun t => (M *ᵥ Pi.single j (1 : ℝ)) t ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (mul_vec_sq M _)
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
  simpa [mulVec_single, Pi.single_apply, ite_pow] using ha

theorem colored_bound (M : Matrix I I ℝ) (tag : I → B) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, |M i j| ≤ b)
    (hl : ∀ i j l, M i j ≠ 0 → M i l ≠ 0 → tag j = tag l → j = l)
    (hr : ∀ i j l, M j i ≠ 0 → M l i ≠ 0 → tag j = tag l → j = l) :
    ‖M‖ ≤ (Fintype.card B : ℝ) ^ 2 * b := by
  let F (u : B × B) : Matrix I I ℝ := of fun i j =>
    if (tag i, tag j) = u then M i j else 0
  have he : M = ∑ u, F u := by ext; simp [F, Matrix.sum_apply]
  have hF (u : B × B) (i j : I) (hij : F u i j ≠ 0) :
      (tag i, tag j) = u ∧ M i j ≠ 0 := by
    simpa [F] using hij
  have hn (u : B × B) : ‖F u‖ ≤ b := by
    have hs : Separated (F u) := by
      intro i j l hj hl'
      obtain ⟨hj1,hj2⟩ := hF u i j hj
      obtain ⟨hl1,hl2⟩ := hF u i l hl'
      exact hl i j l hj2 hl2 (congrArg Prod.snd (hj1.trans hl1.symm))
    apply hs.bound hb
    intro j
    by_cases he' : ∃ i, F u i j ≠ 0
    · obtain ⟨i, hi⟩ := he'
      obtain ⟨hi1,hi2⟩ := hF u i j hi
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simpa [F, hi1] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      intro l _ hli
      have hz : F u l j = 0 := by
        by_contra hc
        obtain ⟨hl1,hl2⟩ := hF u l j hc
        exact hli (hr j l i hl2 hi2 (congrArg Prod.fst (hl1.trans hi1.symm)))
      simp [hz]
    push Not at he'
    simp [he', sq_nonneg]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun u _ => hn u)).trans_eq ?_)
  simp [sq]

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
