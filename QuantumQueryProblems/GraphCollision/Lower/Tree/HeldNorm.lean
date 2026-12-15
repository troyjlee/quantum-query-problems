import QuantumQueryProblems.GraphCollision.Lower.Tree.Held

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Charging the cost of holding common terminal labels to their overlap
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section


private theorem held_survival {G : Type} [DecidableEq G] (S : Finset G) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ 1 - (∏ _g ∈ S, √(1 - s)) ∧ 1 - (∏ _g ∈ S, √(1 - s)) ≤ (S.card : ℝ) * s := by
  have hh := Real.sq_sqrt (sub_nonneg.mpr hs')
  have hnn := Real.sqrt_nonneg (1 - s)
  have hu : √(1 - s) ≤ 1 := by nlinarith
  have hl : 1 - s ≤ √(1 - s) := by nlinarith
  induction S using Finset.induction_on with
  | empty => simp
  | insert g S hg ih =>
    rw [prod_insert hg,card_insert_of_notMem hg,Nat.cast_add,Nat.cast_one]
    have hcap := ih.1
    constructor
    · nlinarith
    nlinarith [ih.2]

private theorem close_by_gram {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (U V : Matrix I J ℝ) (f : J → ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) (he : Uᵀ * V = diagonal f)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ j, 0 ≤ 1 - f j ∧ 2 * (1 - f j) ≤ b ^ 2) :
    ‖U - V‖ ≤ b := by
  have he' : Vᵀ * U = diagonal f := by
    simpa only [transpose_mul,transpose_transpose,diagonal_transpose] using
      congrArg Matrix.transpose he
  have hg : (U - V)ᵀ * (U - V) = diagonal (fun j => 2 * (1 - f j)) := by
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hu,hv,he,he']
    ext i j
    by_cases hi : i = j
    · subst i
      simp only [Matrix.sub_apply,diagonal_apply_eq,one_apply_eq]
      ring
    simp [hi]
  have hl := l2_opNorm_conjTranspose_mul_self (U - V)
  rw [conjTranspose_eq_transpose_of_trivial,hg,l2_opNorm_diagonal,← sq] at hl
  rw [← sq_le_sq₀ (norm_nonneg _) hb,← hl]
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun j => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hf j).1)]
  exact (hf j).2

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

theorem hold_bound (sp : D.Sparse z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {u : A} (ha : ¬ D.Hit u e.1.2) (hn : ¬ D.sharedSibling u e) :
    ‖D.correction p r s e - D.partialCorrection (D.Touched u) p r s e‖ ≤
      if e.1.2.1 ∈ D.paths u then 2 * √(s * ((d : ℝ) ^ 2 / Fintype.card Y)) else 0 := by
  refine close_by_gram _ _ _ (D.correction_iso hp hp' hr hr' hs hs' e)
    (D.partial_iso _ hp hp' hr hr' hs hs' e) (D.partial_gram _ hp hp' hr hr' hs hs' e)
    (by split <;> positivity) ?_
  intro i
  let L := D.held (D.Touched u) e i
  have he (g : Register X Y) (hg : g ∈ L) :
      e.1.2.1 ∈ D.paths u ∧ ∃ a ∈ D.last e.1.1 ∩ D.last u, g = .inr (e.1.2.1,a) := by
    obtain ⟨hg',ht⟩ := (D.mem_held _ _ _ _).mp hg
    exact D.touched_released hn hg' ht
  by_cases ht : e.1.2.1 ∈ D.paths u
  · have hsub : L ⊆ (D.last e.1.1 ∩ D.last u).image (fun g => Sum.inr (e.1.2.1,g)) := by
      intro g hg
      obtain ⟨a,ha,hg'⟩ := (he _ hg).2
      exact mem_image.mpr ⟨a,ha,hg'.symm⟩
    have hne : e.1.1 ≠ u := by rintro rfl; exact ha (D.edge_hit e)
    have hcap := (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans
      (sp.overlap _ _ hne)
    have hprod : (∏ g ∈ L, √(1 - bias r s g)) = ∏ _g ∈ L, √(1 - s) := by
      refine prod_congr rfl fun g hg => ?_
      obtain ⟨a,_,rfl⟩ := (he _ hg).2
      rfl
    rw [ite_eq_left ht,hprod,mul_pow,Real.sq_sqrt (by positivity)]
    obtain ⟨hpos,hle⟩ := held_survival L hs hs'
    refine ⟨hpos,(mul_le_mul_of_nonneg_left (hle.trans
      (mul_le_mul_of_nonneg_right hcap hs)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_⟩
    ring
  have h0 : D.held (D.Touched u) e i = ∅ :=
    eq_empty_of_forall_notMem fun g hg => ht (he g hg).1
  simp [h0,ht]

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
