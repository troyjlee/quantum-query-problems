import QuantumQueryProblems.GraphCollision.Lower.Tree.Hidden
import QuantumQueryProblems.GraphCollision.Lower.Tree.Energy

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A product representation of the conditioned assignment bases

The physical coordinates are bit strings. A point register has either its
default column or its excited column. An excited point carries an orientation
and imposes fixed bits elsewhere. Two different orientations of a given point
impose contradictory values in at least one register. Thus the product columns
remain orthonormal, even though the free registers depend on the assignment.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The matrix taking register indices to physical bits at bias p. -/
def rot (p : ℝ) (j bit : Bool) : ℝ :=
  if bit then (if j then √(1 - p) else √p)
  else (if j then -√p else √(1 - p))

theorem rot_inner {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (j l : Bool) :
    ∑ b, rot p j b * rot p l b = if j = l then 1 else 0 := by
  cases j <;> cases l <;> simp [rot, ← sq, Real.sq_sqrt hp,
    Real.sq_sqrt (sub_nonneg.mpr hp')] <;> nlinarith [Real.sq_sqrt hp]

variable {H I J : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- A registerwise product of local amplitudes. -/
def prodMat (f : I → H → Bool → ℝ) : Matrix (H → Bool) I ℝ :=
  of fun w i => ∏ h, f i h (w h)

theorem prodMat_inner (f : I → H → Bool → ℝ) (g : J → H → Bool → ℝ) (i : I) (j : J) :
    ((prodMat f)ᵀ * prodMat g) i j =
      ∏ h, ∑ b, f i h b * g j h b := by
  simp only [mul_apply, transpose_apply, prodMat, of_apply, Fintype.prod_sum,
    prod_mul_distrib]

theorem prodMat_iso (f : I → H → Bool → ℝ)
    (hu : ∀ i h, ∑ b, f i h b * f i h b = 1)
    (ho : ∀ i j, i ≠ j → ∃ h, ∑ b, f i h b * f j h b = 0) :
    (prodMat f)ᵀ * prodMat f = 1 := by
  ext i j
  rw [prodMat_inner]
  by_cases he : i = j
  · subst j
    simp only [hu, prod_const_one, one_apply_eq]
  obtain ⟨h,hh⟩ := ho i j he
  rw [one_apply_ne he]
  exact prod_eq_zero (mem_univ h) hh

/-- Forced bits of the admissible point orientations. A positive block can also
specify fixed values, including fixed values at its planted path. -/
structure Rule (A T H : Type) where
  allow : A → T → Prop
  fixed : H → Bool → Prop
  demand : A → T → H → Bool → Prop
  clash : ∀ a t u, allow a t → allow a u → t ≠ u →
    ∃ h b, demand a t h b ∧ demand a u h (!b)

namespace Rule

variable {A T : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  (R : Rule A T H)

/-- On a given assignment these bits are forced. -/
def forced (s : A → Option T) (h : H) (b : Bool) : Prop :=
  R.fixed h b ∨ ∃ a t, s a = some t ∧ R.demand a t h b

/-- A basis index consists of an admissible assignment and free bit indices.
All forced registers have default index. -/
def Valid (st : (A → Option T) × (H → Bool)) : Prop :=
  (∀ a t, st.1 a = some t → R.allow a t) ∧
  (∀ h b, R.forced st.1 h b → ¬ R.forced st.1 h (!b)) ∧
  (∀ h b, R.forced st.1 h b → st.2 h = false)

abbrev Index := {st // R.Valid st}

open Classical in
instance instIndexFintype : Fintype R.Index := Subtype.fintype _

/-- The physical hidden-bit factor. Forced bits have the prescribed actual value. -/
def hidden (q : H → ℝ) (s : R.Index) (h : H) (b : Bool) : ℝ := by
  classical
  exact if ∃ d, R.forced s.1.1 h d then
    (if R.forced s.1.1 h b then 1 else 0) else rot (q h) (s.1.2 h) b

theorem hidden_forced (q : H → ℝ) {s : R.Index} {h : H} {b : Bool}
    (hf : R.forced s.1.1 h b) (d : Bool) :
    R.hidden q s h d = if d = b then 1 else 0 := by
  classical
  rw [hidden, ite_eq_left (by exact ⟨b, hf⟩)]
  have hn := s.2.2.1 h b hf
  cases b <;> cases d <;> simp_all

theorem hidden_free (q : H → ℝ) {s : R.Index} {h : H} (hf : ¬ ∃ b, R.forced s.1.1 h b)
    (d : Bool) : R.hidden q s h d = rot (q h) (s.1.2 h) d := by simp [hidden, hf]

/-- The product coefficients, including the point registers. -/
def factor (p : ℝ) (q : H → ℝ) (s : R.Index) : A ⊕ H → Bool → ℝ :=
  Sum.elim (fun a => rot p (s.1.1 a).isSome) (R.hidden q s)

/-- The map from basis columns to physical strings. -/
def basis (p : ℝ) (q : H → ℝ) := prodMat (R.factor p q)

theorem factor_norm {p : ℝ} {q : H → ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ h, 0 ≤ q h) (hq' : ∀ h, q h ≤ 1) (s : R.Index) (v : A ⊕ H) :
    ∑ b, R.factor p q s v b * R.factor p q s v b = 1 := by
  cases v with
  | inl a => simpa only [factor, Sum.elim_inl, ite_true] using
      rot_inner hp hp' (s.1.1 a).isSome (s.1.1 a).isSome
  | inr h =>
    by_cases he : ∃ b, R.forced s.1.1 h b
    · obtain ⟨b,hb⟩ := he
      simp [factor, R.hidden_forced q hb]
    simp only [factor, Sum.elim_inr, R.hidden_free q he, rot_inner (hq h) (hq' h), ite_true]

theorem factor_orthogonal {p : ℝ} {q : H → ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ h, 0 ≤ q h) (hq' : ∀ h, q h ≤ 1)
    (s t : R.Index) (hne : s ≠ t) :
    ∃ v, ∑ b, R.factor p q s v b * R.factor p q t v b = 0 := by
  by_cases he : s.1.1 = t.1.1
  · have hne' : s.1.2 ≠ t.1.2 := fun h => hne (Subtype.ext (Prod.ext he h))
    obtain ⟨h,hh⟩ := Function.ne_iff.mp hne'
    have hf : ¬ ∃ b, R.forced s.1.1 h b := by
      rintro ⟨b,hb⟩
      exact hh ((s.2.2.2 h b hb).trans (t.2.2.2 h b (he ▸ hb)).symm)
    have hg : ¬ ∃ b, R.forced t.1.1 h b := he ▸ hf
    exact ⟨.inr h, by
      simp only [factor, Sum.elim_inr, R.hidden_free q hf, R.hidden_free q hg,
        rot_inner (hq h) (hq' h), ite_eq_right hh]⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp he
  by_cases hso : (s.1.1 a).isSome = (t.1.1 a).isSome
  · obtain ⟨u,v,hu,hv,huv⟩ : ∃ u v, s.1.1 a = some u ∧ t.1.1 a = some v ∧ u ≠ v := by
      cases h1 : s.1.1 a <;> cases h2 : t.1.1 a <;> simp_all
    obtain ⟨h,b,hs,ht⟩ := R.clash a u v (s.2.1 a u hu) (t.2.1 a v hv) huv
    have hs' : R.forced s.1.1 h b := .inr ⟨a,u,hu,hs⟩
    have ht' : R.forced t.1.1 h (!b) := .inr ⟨a,v,hv,ht⟩
    exact ⟨.inr h, by cases b <;>
      simp [factor, R.hidden_forced q hs', R.hidden_forced q ht']⟩
  exact ⟨.inl a, by simp only [factor, Sum.elim_inl, rot_inner hp hp', ite_eq_right hso]⟩

theorem basis_iso {p : ℝ} {q : H → ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ h, 0 ≤ q h) (hq' : ∀ h, q h ≤ 1) :
    (R.basis p q)ᵀ * R.basis p q = 1 :=
  prodMat_iso _ (R.factor_norm hp hp' hq hq') (R.factor_orthogonal hp hp' hq hq')

end Rule

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
