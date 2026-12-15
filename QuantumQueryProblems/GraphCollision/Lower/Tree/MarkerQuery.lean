import QuantumQueryProblems.GraphCollision.Lower.Tree.Negative
import QuantumQueryProblems.GraphCollision.Lower.Tree.CorrectionRange

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Markers unaffected by the queried vertex

On both sides, terminal indices outside the queried neighborhood are
unchanged, even in the presence of forced terminal bits.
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

def Untouched (v : A ⊕ (Path X × Y)) (y : Path X × Y) : Prop :=
  match v with
  | .inl a => ¬D.Hit a y
  | .inr x => y ≠ x

def SameMarkers (v : A ⊕ (Path X × Y)) (f g : Register X Y → Bool) : Prop :=
  ∀ y, D.Untouched v y → f (.inr y) = g (.inr y)

lemma point_same {a : A} {t : Path X} (ht : t ∈ D.paths a) {f g : Register X Y → Bool}
    (he : ∀ h, (¬∃ b, D.req a t h b) → f h = g h) : D.SameMarkers (.inl a) f g := by
  intro y hy
  apply he
  rintro ⟨_, hb⟩
  exact hy ⟨by rw [hb.1]; exact (D.mem_paths a t).mp ht, hb.2.1⟩

lemma label_same {x : Path X × Y} {f g : Register X Y → Bool}
    (he : ∀ h, (¬∃ b, visibleReq x h b) → f h = g h) : D.SameMarkers (.inr x) f g := by
  intro y hy
  exact he _ (by rintro ⟨_, hb⟩; exact hy hb.1)

theorem negative_mem (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (v : A ⊕ (Path X × Y)) (j : D.Col)
    (M : Submodule ℝ (StringIdx A X Y → ℝ))
    (h : ∀ l : D.Col, D.SameMarkers v l.1.2 j.1.2 → (fun x => D.negativeMat p r s x l) ∈ M) :
    (fun x => (D.negMarks.P v * D.negativeMat p r s) x j) ∈ M := by
  rcases v with a | x
  · exact D.negative_point_mem hp hp' hr hr' hs hs' j a fun _ ht l _ hh =>
      h l (D.point_same ht hh)
  exact D.negative_label_mem p hr hr' hs hs' j x fun l _ hh => h l (D.label_same hh)

def negativeQuery (p r s : ℝ) (v : A ⊕ (Path X × Y)) :=
  (D.negativeMat p r s)ᵀ * (D.negMarks.P v * D.negativeMat p r s)

theorem negative_invariant (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (v : A ⊕ (Path X × Y)) :
    D.negativeMat p r s * D.negativeQuery p r s v =
      D.negMarks.P v * D.negativeMat p r s := by
  let U := D.negativeMat p r s
  let M := LinearMap.ker (Matrix.mulVecLin (U * Uᵀ) - LinearMap.id)
  have he : U * Uᵀ * U = U := by
    rw [Matrix.mul_assoc,D.negativeMat_iso hp hp' hr hr' hs hs',Matrix.mul_one]
  rw [negativeQuery, ← Matrix.mul_assoc]
  ext x j
  have hx := D.negative_mem hp hp' hr hr' hs hs' v j M (by
    intro l _
    change (U * Uᵀ) *ᵥ (fun w => U w l) - (fun w => U w l) = 0
    exact sub_eq_zero.mpr (funext fun w => congrFun (congrFun he w) l))
  change (U * Uᵀ) *ᵥ (fun w => (D.negMarks.P v * U) w j) -
    (fun w => (D.negMarks.P v * U) w j) = 0 at hx
  exact congrFun (sub_eq_zero.mp hx) x

theorem negative_unchanged (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (v : A ⊕ (Path X × Y)) {i j : D.Col}
    (hn : D.negativeQuery p r s v i j ≠ 0) : D.SameMarkers v i.1.2 j.1.2 := by
  let N := Submodule.comap (Matrix.mulVecLin (D.negativeMat p r s)ᵀ)
    (LinearMap.ker (LinearMap.proj i : (D.Col → ℝ) →ₗ[ℝ] ℝ))
  by_contra h
  apply hn
  refine D.negative_mem hp hp' hr hr' hs hs' v j N ?_
  intro l hl
  have he := congrFun (congrFun (D.negativeMat_iso hp hp' hr hr' hs hs') i) l
  exact he.trans (one_apply_ne (show i ≠ l by rintro rfl; exact h hl))

theorem positive_unchanged (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (v : A ⊕ (Path X × Y)) (ha : D.away v e)
    {i j : D.Row e} (hn : D.queryMatrix p r s v e i j ≠ 0) :
    D.SameMarkers v i.1.2 j.1.2 := by
  rcases v with a | x
  · let N := Submodule.comap (Matrix.mulVecLin (D.positiveMat p r s e)ᵀ)
      (LinearMap.ker (LinearMap.proj i : (D.Row e → ℝ) →ₗ[ℝ] ℝ))
    by_contra h
    apply hn
    refine D.query_point_mem (M := N) hp hp' hr hr' hs hs' j a ha ?_
    intro t ht _ l _ hl
    have he := congrFun (congrFun (D.positiveMat_iso hp hp' hr hr' hs hs' e) i) l
    exact he.trans (one_apply_ne (show i ≠ l by rintro rfl; exact h (D.point_same ht hl)))
  exact D.label_same (D.query_along hp hp' hr hr' hs hs' ha hn).2

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
