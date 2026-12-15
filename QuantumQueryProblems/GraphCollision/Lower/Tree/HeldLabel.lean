import QuantumQueryProblems.GraphCollision.Lower.Tree.HeldLabelReset

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Direct error at another label

The correction intertwines queries except below deleted children and
at the other selected labels. In those two cases the positive projection
vanishes, and every contributing physical column has either a default
label factor or that label forced to zero.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

theorem erased_query (p r s : ℝ) (ha : D.away (.inr y) e)
    (hd : D.Deleted e y.1 ∨ D.Hit e.1.1 y) : D.queryMatrix p r s (.inr y) e = 0 := by
  rcases hd with hd | hh
  · have hz : D.readOp (.inr y) e * D.positiveMat p r s e = 0 := by
      rw [D.away_read _ _ _ _ ha]
      ext x j
      simp only [negMarks,physical,bitDiag,diagonal_mul,Matrix.zero_apply]
      by_cases hn : D.positiveMat p r s e x j = 0
      · rw [hn,mul_zero]
      have hm : D.negRead (raw x) (.inr y) ≠ true :=
        fun hx => D.active_not_deleted hn ((D.neg_label _ _).mp hx).1 hd
      rw [ite_eq_right hm,zero_mul]
    rw [queryMatrix,hz,Matrix.mul_zero]
  rw [queryMatrix,D.label_zero ha hh,Matrix.zero_mul,Matrix.mul_zero]

theorem force_label_zero (p r s : ℝ) (j : D.Row e) (y : Path X × Y)
    (hf : ∃ b, D.negative.forced j.1.1 (.inr y) b) (x : StringIdx A X Y) :
    ((D.correction p r s e)ᵀ * coin (.inr (.inr y) : A ⊕ Register X Y)) j x = 0 := by
  obtain ⟨b,hb⟩ := hf
  have he : b = false := by
    obtain ⟨_,_,_,ht⟩ := hb.resolve_left id
    exact ht.2.2
  subst b
  rw [coin,mul_diagonal,transpose_apply]
  split
  · next hx =>
      rw [mul_one,correction,prodMat,of_apply]
      refine prod_eq_zero (mem_univ (.inr (.inr y))) ?_
      rw [D.corr_forced p r s hb,hx]
      simp
  rw [mul_zero]

theorem correction_label_discount (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (ha : D.away (.inr y) e)
    (hd : D.Deleted e y.1 ∨ D.Hit e.1.1 y) :
    ‖diagonal (D.weights h e) * (D.correction p r s e)ᵀ * D.negMarks.P (.inr y)‖ ≤ √s := by
  classical
  let v : A ⊕ Register X Y := .inr (.inr y)
  let w (j : D.Row e) : ℝ := if D.weights h e j ≠ 0 ∧
      ¬ ∃ b, D.negative.forced j.1.1 (.inr y) b then 1 else 0
  let C := (D.correction p r s e)ᵀ
  let W := diagonal (D.weights h e)
  have hw : ‖W‖ ≤ 1 := norm_diag_le fun j => by
    rw [abs_of_nonneg (D.weights_nonneg h e j)]
    exact D.weights_le_one h e j
  have hd' : ‖diagonal w * C * coin v‖ ≤ √s := by
    refine coin_discount (D.corrFactor p r s e) v w (by intro i; unfold w; split <;> simp)
      (D.correction_iso hp hp' hr hr' hs hs' e) hs hs' ?_
    intro j hw'
    have hh : D.weights h e j ≠ 0 ∧ ¬ ∃ b, D.negative.forced j.1.1 (.inr y) b := by
      by_contra hn
      exact hw' (ite_eq_right hn)
    have hc := D.clean_of_weight hh.1
    have hj : j.1.2 (.inr y) = false :=
      hd.elim (hc y) (fun hx => hc.zero_neighbor hx)
    have hn : (Sum.inr y : Register X Y) ≠ .inr e.1.2 :=
      fun he => ha (Sum.inr.inj he.symm)
    funext b
    rw [show v = .inr (.inr y) from rfl,D.corr_terminal,
      D.negative.hidden_free _ (s := D.corrected j) hh.2]
    simp [corrected,Function.update_of_ne hn,hj,bias]
  have he : W * C * coin v = W * (diagonal w * C * coin v) := by
    rw [Matrix.mul_assoc W,Matrix.mul_assoc (diagonal w)]
    ext i x
    rw [show W = diagonal (D.weights h e) from rfl,diagonal_mul,diagonal_mul,diagonal_mul]
    by_cases hw' : D.weights h e i = 0
    · simp [hw']
    by_cases hf : ∃ b, D.negative.forced i.1.1 (.inr y) b
    · have hz : (C * coin v) i x = 0 := D.force_label_zero p r s i y hf x
      simp [hz]
    have hi : w i = 1 := ite_eq_left ⟨hw',hf⟩
    rw [hi,one_mul]
  have hcoin : coin v * D.negMarks.P (.inr y) = D.negMarks.P (.inr y) := D.label_coin y
  change ‖W * C * D.negMarks.P (.inr y)‖ ≤ _
  conv_lhs => rw [← hcoin,← Matrix.mul_assoc,he]
  exact (l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (D.norm_negMarks _)).trans
      ((l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hw).trans hd')))

open Classical in
theorem direct_label_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ)
    (x : Path X × Y) (e : D.edges) (ha : D.away (.inr x) e) :
    ‖D.correctionDiff p r s h (.inr x) e‖ ≤
      if D.Deleted e x.1 ∨ D.Hit e.1.1 x then √s else 0 := by
  rw [D.direct_form hp hp' hr hr' hs hs' h _ ha]
  split
  · next hd =>
      rw [response,D.erased_query p r s ha hd,Matrix.zero_mul,zero_sub,Matrix.mul_neg,
        norm_neg,Matrix.mul_assoc,← Matrix.mul_assoc (diagonal _)]
      exact (l2_opNorm_mul _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _)
          (norm_le_one_of_transpose_mul (D.positiveMat_iso hp hp' hr hr' hs hs' e))).trans
          (D.correction_label_discount hp hp' hr hr' hs hs' h ha hd))
  next hn =>
    obtain ⟨hd,hh⟩ := not_or.mp hn
    rw [D.label_response_zero hp hp' hr hr' hs hs' ha hd hh,Matrix.mul_zero,norm_zero]

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
