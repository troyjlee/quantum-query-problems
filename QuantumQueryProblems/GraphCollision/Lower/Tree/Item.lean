import QuantumQueryProblems.GraphCollision.Lower.Tree.CorrectionRange
import QuantumQueryProblems.GraphCollision.Lower.Tree.Weighted

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Counting the sources of the two marker terms

For B₁ charge the newly assigned point and for C the newly marked label.
This works for an arbitrary matrix on the left with a weighted norm bound,
including subproducts of the other level cutoffs.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges} {i : Fin (k + 1)} {t : Path X}

def assignments (i : Fin (k + 1)) (t : Path X) (u : A → Option (Path X)) : Finset A := by
  classical
  exact univ.filter fun a => ∃ v, u a = some v ∧ Shared i t v

def markers (i : Fin (k + 1)) (t : Path X) (u : Register X Y → Bool) : Finset (Path X × Y) := by
  classical
  exact univ.filter fun y => u (.inr y) = true ∧ Shared i t y.1

lemma same_prefix {u v : Path X} (h : Shared i t u) : Shared i t v ↔ Shared i u v :=
  ⟨fun l j hj => (h j hj).symm.trans (l j hj), fun l j hj => (h j hj).trans (l j hj)⟩

lemma assignments_add (hs : Shared i t e.1.2.1) (l : D.Row e) :
    (assignments i t (D.extend l).1.1).card =
      (assignments i e.1.2.1 l.1.1).card + 1 := by
  classical
  have hn : e.1.1 ∉ assignments i e.1.2.1 l.1.1 := by
    simp [assignments, D.absent_on l (D.edge_hit e)]
  rw [← card_insert_of_notMem hn]
  congr 1
  ext a
  by_cases ha : a = e.1.1
  · subst a
    simp [assignments, D.extend_at, hs]
  simp only [assignments, mem_filter, mem_insert, D.extend_off l ha, same_prefix hs, ha,
    false_or]

lemma markers_add (hs : Shared i t e.1.2.1) {l : D.Row e} {j : D.Col} (h : D.Added l j) :
    (markers i t j.1.2).card = (markers i e.1.2.1 l.1.2).card + 1 := by
  classical
  have hn : e.1.2 ∉ markers i e.1.2.1 l.1.2 := by
    have hz := l.2.2.2 (.inr e.1.2) false (.inl ⟨rfl, (D.edge_hit e).2, rfl⟩)
    simp [markers, hz]
  rw [← card_insert_of_notMem hn]
  congr 1
  ext y
  by_cases hy : y = e.1.2
  · subst y
    simp [markers, h.2, hs]
  simp only [markers, mem_filter, mem_insert, h.2, ite_false, same_prefix hs, hy, false_or]

lemma card_assigned (l : D.Row e) (i : Fin (k + 1)) :
    (assignments i e.1.2.1 l.1.1).card ≤ D.count e l i :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

lemma card_markers (l : D.Row e) (i : Fin (k + 1)) :
    (markers i e.1.2.1 l.1.2).card ≤ D.count e l i :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

abbrev LeftFamily := ∀ e : D.edges, Matrix (StringIdx A X Y) (D.Row e) ℝ

/-- A general left-hand operator on one group of edges sharing a prefix. -/
structure LeftBound (F : D.LeftFamily) (t : Path X) (i : Fin (k + 1)) (H b : ℝ) : Prop where
  zero : ∀ e, ¬Shared i t e.1.2.1 → F e = 0
  cost : ∀ e, ‖F e * diagonal (fun j => 1 + (D.count e j i : ℝ) / H)‖ ≤ b

variable {D} {F : D.LeftFamily} {H b : ℝ}

theorem LeftBound.norm (L : D.LeftBound F t i H b) (hh : 1 ≤ H) (e : D.edges) :
    ‖F e‖ ≤ b := by
  have he := diag_mono (F e) (w := fun j => 1 + (D.count e j i : ℝ) / H)
    (u := fun _ => 1) (fun _ => by positivity)
    (fun _ => by rw [abs_one]; exact le_add_of_nonneg_right (by positivity))
  simpa using he.trans (L.cost e)

theorem LeftBound.item (L : D.LeftBound F t i H b) (hh : 1 ≤ H)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (R : D.LeftFamily) (hR : ∀ e, ‖R e‖ ≤ 1)
    (span : ∀ e, (R e)ᵀ * D.negativeMat p r s * (D.negativeMat p r s)ᵀ = (R e)ᵀ)
    (n : D.Col → ℕ) (m : ∀ e : D.edges, D.Row e → ℕ) (T : D.Col → Finset D.edges)
    (hm : ∀ e j, m e j ≤ D.count e j i)
    (hrel : ∀ e, Shared i t e.1.2.1 → ∀ l j, ((R e)ᵀ * D.negativeMat p r s) l j ≠ 0 →
      e ∈ T j ∧ n j = m e l + 1)
    {c : ℝ} (hc : 0 ≤ c) (ht : ∀ j, ((T j).card : ℝ) ≤ c * n j) :
    ‖stack (fun e => F e * (R e)ᵀ)‖ ≤ √(c * H * b ^ 2) := by
  classical
  let S (e : D.edges) := univ.filter fun j => e ∈ T j
  have hU := D.negativeMat_iso hp hp' hr hr' hs hs'
  refine stack_items _ _ hU ?_ S ?_ n hh hc ?_ ?_
  · intro e
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (R e)ᵀ, span]
  · intro e x j hn
    by_cases he : Shared i t e.1.2.1
    · rw [Matrix.mul_assoc, mul_apply] at hn
      obtain ⟨l, _, hl⟩ := exists_ne_zero_of_sum_ne_zero hn
      exact mem_filter.mpr ⟨mem_univ _, (hrel e he l j (right_ne_zero_of_mul hl)).1⟩
    exact (hn (by rw [L.zero _ he, Matrix.zero_mul, Matrix.zero_mul]; rfl)).elim
  · intro e
    by_cases he : Shared i t e.1.2.1
    · let w (l : D.Row e) := 1 + (m e l : ℝ) / H
      have hw : ‖F e * diagonal w‖ ≤ b := by
        refine (diag_mono _ (fun _ => by positivity) (fun l => ?_)).trans (L.cost e)
        unfold w
        rw [abs_of_nonneg (by positivity)]
        gcongr
        exact hm e l
      have hdiag := move_diag ((R e)ᵀ * D.negativeMat p r s) w (fun j => weight H (n j))
        (fun l j hl => by rw [(hrel _ he l j hl).2]; simp [weight, w])
      rw [Matrix.mul_assoc (F e) (R e)ᵀ, Matrix.mul_assoc, hdiag, ← Matrix.mul_assoc]
      refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans hw)
      refine (l2_opNorm_mul _ _).trans ?_
      rw [transpose_norm]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hR e)).trans (norm_le_one_of_transpose_mul hU)
    rw [L.zero e he, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, norm_zero]
    exact (norm_nonneg _).trans (L.cost e)
  · intro j
    have he : (univ.filter fun e => j ∈ S e) = T j := by ext e; simp [S]
    rw [he]
    exact ht j

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
