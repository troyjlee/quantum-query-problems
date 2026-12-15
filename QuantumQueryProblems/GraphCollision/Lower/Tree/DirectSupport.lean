import QuantumQueryProblems.GraphCollision.Lower.Tree.Direct

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A small list of possible targets of the correction

For each input column only its untouched markers can contribute. Under
a prefix containing the target, there are fewer than 2H + 1 such markers.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges} {v : A ⊕ (Path X × Y)}

lemma response_marker (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : D.away v e) {i : D.Row e} {j : D.Col}
    (hn : (D.response p r s v e * D.negativeMat p r s) i j ≠ 0)
    (y : Path X × Y) (hy : D.Untouched v y) :
    j.1.2 (.inr y) = if y = e.1.2 then true else i.1.2 (.inr y) := by
  rw [response, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc _ (D.negMarks.P v),
    ← D.negative_invariant hp hp' hr hr' hs hs' v, ← Matrix.mul_assoc (D.correction p r s e)ᵀ,
    Matrix.sub_apply] at hn
  by_cases h : (D.queryMatrix p r s v e * ((D.correction p r s e)ᵀ * D.negativeMat p r s))
      i j = 0
  · rw [h, zero_sub, neg_ne_zero, mul_apply] at hn
    obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hn
    have h1 := D.correction_read hp hp' hr hr' hs hs' (left_ne_zero_of_mul hl)
    have h2 := D.negative_unchanged hp hp' hr hr' hs hs' v (right_ne_zero_of_mul hl)
    exact (h2 y hy).symm.trans (h1.2 y)
  rw [mul_apply] at h
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := D.positive_unchanged hp hp' hr hr' hs hs' v ha (left_ne_zero_of_mul hl)
  have h2 := D.correction_read hp hp' hr hr' hs hs' (right_ne_zero_of_mul hl)
  rw [h2.2, h1 y hy]

open Classical in
def possible (v : A ⊕ (Path X × Y)) (j : D.Col) (i : Fin (k + 1)) (t : Path X)
    (H : ℝ) : Finset (Path X × Y) :=
  let S := (markers i t j.1.2).filter (D.Untouched v)
  if (S.card : ℝ) ≤ 2 * H + 1 then S else ∅

lemma possible_le (v : A ⊕ (Path X × Y)) (j : D.Col) (i : Fin (k + 1)) (t : Path X)
    {H : ℝ} (hH : 0 < H) : ((D.possible v j i t H).card : ℝ) ≤ 2 * H + 1 := by
  unfold possible
  dsimp only
  split
  · assumption
  rw [card_empty, Nat.cast_zero]; positivity

theorem direct_target (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ)
    {w : StringIdx A X Y} {j : D.Col}
    (hn : (D.correctionDiff p r s h v e * D.negativeMat p r s) w j ≠ 0)
    (i : Fin (k + 1)) (hi : 0 < h i) (t : Path X) (ht : Shared i t e.1.2.1) :
    e.1.2 ∈ D.possible v j i t (h i) := by
  classical
  have ha : D.away v e := by
    by_contra ha
    exact hn (by rw [D.direct_zero p r s h v ha, Matrix.zero_mul]; rfl)
  have hy : D.Untouched v e.1.2 := by cases v <;> exact ha
  rw [D.direct_form hp hp' hr hr' hs hs' h v ha, Matrix.mul_assoc, mul_apply] at hn
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hrm := D.response_marker hp hp' hr hr' hs hs' ha (right_ne_zero_of_mul hl)
  have hw := left_ne_zero_of_mul hl
  rw [mul_diagonal] at hw
  have hc := D.count_lt_of_weight (right_ne_zero_of_mul hw) i hi
  let S := (markers i t j.1.2).filter (D.Untouched v)
  have hsub : S ⊆ insert e.1.2 (markers i e.1.2.1 l.1.2) := by
    intro y hmem
    obtain ⟨hm,hu⟩ := mem_filter.mp hmem
    by_cases he : y = e.1.2
    · exact mem_insert.mpr (.inl he)
    have hh := hrm y hu
    rw [ite_eq_right he] at hh
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hh.symm.trans (mem_filter.mp hm).2.1,
      (same_prefix ht).mp (mem_filter.mp hm).2.2⟩)
  have hcard : (S.card : ℝ) ≤ 2 * h i + 1 := by
    have hle := ((card_le_card hsub).trans (card_insert_le _ _)).trans
      (Nat.add_le_add_right (D.card_markers l i) 1)
    exact (show (S.card : ℝ) ≤ (D.count e l i : ℝ) + 1 by exact_mod_cast hle).trans
      (by linarith)
  rw [possible,ite_eq_left hcard]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hrm _ hy).trans (ite_eq_left rfl),ht⟩,hy⟩

open Classical in
def reading (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y)) (j : D.Col) :=
  univ.filter fun e => ∃ w, (D.correctionDiff p r s h v e * D.negativeMat p r s) w j ≠ 0

theorem direct_sum (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (hb : ∀ j, ∑ e ∈ D.reading p r s h v j, ‖D.correctionDiff p r s h v e‖ ^ 2 ≤ 3 ^ 2) :
    ‖stack (D.correctionDiff p r s h v)‖ ≤ 3 := by
  classical
  have hu := D.negativeMat_iso hp hp' hr hr' hs hs'
  refine (stack_change _ _ hu (D.direct_basis hp hp' hr hr' hs hs' h v)).trans
    (stack_energy _ (fun e => univ.filter fun j => e ∈ D.reading p r s h v j)
      (fun e w j hn => mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,w,hn⟩⟩)
      (fun e => ‖D.correctionDiff p r s h v e‖ ^ 2) (fun e => ?_) (by norm_num) (fun j => ?_))
  · exact pow_le_pow_left₀ (norm_nonneg _) ((l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_transpose_mul hu))) _
  have he : (univ.filter fun e => j ∈
      univ.filter (fun l => e ∈ D.reading p r s h v l)) = D.reading p r s h v j := by
    ext; simp
  rw [he]
  exact hb j

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
