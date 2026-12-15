import QuantumQueryProblems.GraphCollision.Lower.Tree.Intertwine
import QuantumQueryProblems.GraphCollision.Lower.Tree.RemovalBound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Reading a marker with the correction

The correction preserves all point assignments. In the negative product
basis it adds one terminal marker, leaving every other terminal index
unchanged. Only the internal flag indices have to be expanded.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges}

theorem target_free (i : D.Row e) : ¬ ∃ b, D.negative.forced i.1.1 (.inr e.1.2) b := by
  rintro ⟨b, hf⟩
  obtain ⟨a, t, ha, ht⟩ := hf.resolve_left id
  exact (i.2.1 a t ha).2 ⟨by rw [ht.1]; exact (D.mem_paths a t).mp (i.2.1 a t ha).1, ht.2.1⟩

def corrected (i : D.Row e) : D.Col := by
  refine ⟨(i.1.1, Function.update i.1.2 (.inr e.1.2) true), ?_, ?_, ?_⟩
  · exact fun a t ha => (i.2.1 a t ha).1
  · exact fun h b hb hc => i.2.2.1 h b (.inr (hb.resolve_left id)) (.inr (hc.resolve_left id))
  · intro h b hb
    have hn : h ≠ .inr e.1.2 := by rintro rfl; exact D.target_free i ⟨_, hb⟩
    exact (Function.update_of_ne hn _ _).trans (i.2.2.2 _ _ (.inr (hb.resolve_left id)))

theorem corr_terminal (p r s : ℝ) (i : D.Row e) (y : Path X × Y) :
    D.corrFactor p r s e i (.inr (.inr y)) =
      D.negative.hidden (bias r s) (D.corrected i) (.inr y) := by
  classical
  funext b
  by_cases hf : ∃ d, D.negative.forced i.1.1 (.inr y) d
  · obtain ⟨d, hd⟩ := hf
    rw [D.corr_forced p r s hd, D.negative.hidden_forced _ (s := D.corrected i) hd]
  rw [D.negative.hidden_free _ (s := D.corrected i) hf]
  by_cases he : y = e.1.2
  · subst y
    rw [D.corr_marker]
    simp [corrected, bias]
  have hn : (Sum.inr y : Register X Y) ≠ .inr e.1.2 := fun h => he (Sum.inr.inj h)
  have hh : (D.corrected i).1.2 (.inr y) = i.1.2 (.inr y) :=
    Function.update_of_ne hn _ _
  rw [hh]
  by_cases hrq : D.req e.1.1 e.1.2.1 (.inr y) false
  · have hz := i.2.2.2 (.inr y) false (.inl hrq)
    have ht : ¬D.negative.forced i.1.1 (.inr y) false := fun h => hf ⟨_,h⟩
    simp only [corrFactor, Sum.elim_inr, ite_eq_right hn, ite_eq_left (And.intro hrq ht), hz]
  apply D.corr_free
  rintro ⟨d, h⟩
  rcases h with h | h
  · exact hrq ⟨h.1, h.2.1, rfl⟩
  · exact hf ⟨d, .inr h⟩

def Added (i : D.Row e) (j : D.Col) : Prop :=
  j.1.1 = i.1.1 ∧ ∀ y : Path X × Y,
    j.1.2 (.inr y) = if y = e.1.2 then true else i.1.2 (.inr y)

theorem correction_mem (p : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i : D.Row e) (M : Submodule ℝ (StringIdx A X Y → ℝ))
    (h : ∀ j : D.Col, D.Added i j → (fun x => D.negativeMat p r s x j) ∈ M) :
    (fun x => D.correction p r s e x i) ∈ M := by
  let U := univ.image (Sum.inl : Node X → Register X Y)
  let f := fun g => D.corrFactor p r s e i (.inr g)
  have he : (fun x => D.correction p r s e x i) = Rule.word p (D.corrected i).1.1 f := by
    funext x
    rw [correction, prodMat, of_apply, Fintype.prod_sum_type]
    rfl
  rw [he]
  refine D.negative.expand (q := bias r s) ?_ ?_ U (D.corrected i) ?_ ?_ ?_
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption
  · intro g b hb
    funext d
    exact (D.corr_forced p r s (i := i) hb d).trans (D.negative.hidden_forced _ hb d).symm
  · rintro (g | y) hg
    · exact (hg (mem_image_of_mem _ (mem_univ _))).elim
    exact D.corr_terminal _ _ _ _ _
  · intro j hj hh
    refine h j ⟨hj, fun y => ?_⟩
    rw [hh _ (by simp [U])]
    by_cases hy : y = e.1.2 <;> simp [corrected, hy]

theorem correction_basis (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    (D.correction p r s e)ᵀ * D.negativeMat p r s * (D.negativeMat p r s)ᵀ =
      (D.correction p r s e)ᵀ := by
  let U := D.negativeMat p r s
  have he : U * Uᵀ * U = U := by
    rw [Matrix.mul_assoc, D.negativeMat_iso hp hp' hr hr' hs hs', Matrix.mul_one]
  apply Matrix.transpose_injective
  simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
  let M := LinearMap.ker (Matrix.mulVecLin (U * Uᵀ) - LinearMap.id)
  ext x i
  have hmem := D.correction_mem p hr hr' hs hs' i M (by
    intro j _
    change (U * Uᵀ) *ᵥ (fun y => U y j) - (fun y => U y j) = 0
    rw [sub_eq_zero]
    funext y
    exact congrFun (congrFun he y) j)
  change (U * Uᵀ) *ᵥ (fun y => D.correction p r s e y i) -
    (fun y => D.correction p r s e y i) = 0 at hmem
  exact congrFun (sub_eq_zero.mp hmem) x

theorem correction_read (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) {i : D.Row e} {j : D.Col}
    (hn : ((D.correction p r s e)ᵀ * D.negativeMat p r s) i j ≠ 0) :
    D.Added i j := by
  let U := D.negativeMat p r s
  let N := Submodule.comap (Matrix.mulVecLin Uᵀ)
    (LinearMap.ker (LinearMap.proj j : (D.Col → ℝ) →ₗ[ℝ] ℝ))
  by_contra h
  have hx := D.correction_mem p hr hr' hs hs' i N (by
    intro l hl
    have he := congrFun (congrFun (D.negativeMat_iso hp hp' hr hr' hs hs') j) l
    exact he.trans (one_apply_ne (show j ≠ l by rintro rfl; exact h hl)))
  apply hn
  change (Uᵀ * D.correction p r s e) j i = 0 at hx
  change ((D.correction p r s e)ᵀ * U)ᵀ j i = 0
  rw [transpose_mul, transpose_transpose]
  exact hx

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
