import QuantumQueryProblems.GraphCollision.Lower.Tree.SharedSibling

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Holding selected rival registers at zero during correction

Both choices of insertion preserve forced sites and all free hidden
indices. Hence their mixed Gram matrix is diagonal, with diagonal entries
given by products of local survival amplitudes.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

variable (H : Register X Y → Prop)

open Classical in
def held (e : D.edges) (i : D.Row e) := (D.released e i).filter H

theorem mem_held (e : D.edges) (i : D.Row e) (g : Register X Y) :
    g ∈ D.held H e i ↔ g ∈ D.released e i ∧ H g := by simp [held]

def partialFactor (p r s : ℝ) (e : D.edges) (i : D.Row e) : A ⊕ Register X Y → Bool → ℝ :=
  Sum.elim (fun a => rot p (i.1.1 a).isSome) fun g =>
    if g ∈ D.held H e i then (fun b => if b = false then 1 else 0)
    else D.corrFactor p r s e i (.inr g)

def partialCorrection (p r s : ℝ) (e : D.edges) := prodMat (D.partialFactor H p r s e)

theorem partial_none (p r s : ℝ) (e : D.edges) :
    D.partialCorrection (fun _ => False) p r s e = D.correction p r s e := by
  apply congrArg prodMat
  funext i g
  rcases g with a | g
  · rfl
  simp [partialFactor,held]

theorem partial_forced (p r s : ℝ) {i : D.Row e} {g : Register X Y} {b : Bool}
    (hb : D.negative.forced i.1.1 g b) (d : Bool) :
    D.partialFactor H p r s e i (.inr g) d = if d = b then 1 else 0 := by
  have hn : g ∉ D.held H e i := by
    intro hh
    have hg := ((D.mem_held _ _ _ _).mp hh).1
    exact D.released_free hg ⟨b,.inr (hb.resolve_left id)⟩
  rw [partialFactor,Sum.elim_inr,ite_eq_right hn,D.corr_forced p r s hb]

theorem partial_free (p r s : ℝ) {i : D.Row e} {g : Register X Y}
    (hf : ¬ ∃ b, (D.positive e).forced i.1.1 g b) (d : Bool) :
    D.partialFactor H p r s e i (.inr g) d = rot (bias r s g) (i.1.2 g) d := by
  have hn : g ∉ D.held H e i := by
    intro hh
    have hg := ((D.mem_held _ _ _ _).mp hh).1
    exact hf ⟨false,.inl ((D.mem_released _ _ _).mp hg).1⟩
  rw [partialFactor,Sum.elim_inr,ite_eq_right hn,D.corr_free p r s hf]

theorem partial_offdiag (H' : Register X Y → Prop)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {i j : D.Row e} (hne : i ≠ j) :
    ((D.partialCorrection H p r s e)ᵀ * D.partialCorrection H' p r s e) i j = 0 := by
  rw [partialCorrection,partialCorrection,prodMat_inner]
  by_cases he : i.1.1 = j.1.1
  · have hne' : i.1.2 ≠ j.1.2 := fun h => hne (Subtype.ext (Prod.ext he h))
    obtain ⟨g,hg⟩ := Function.ne_iff.mp hne'
    have hf : ¬ ∃ b, (D.positive e).forced i.1.1 g b := by
      rintro ⟨b,hb⟩
      exact hg ((i.2.2.2 g b hb).trans (j.2.2.2 g b (he ▸ hb)).symm)
    have hf' : ¬ ∃ b, (D.positive e).forced j.1.1 g b := he ▸ hf
    have hl : 0 ≤ bias r s g := by cases g <;> first | exact hr | exact hs
    have hu : bias r s g ≤ 1 := by cases g <;> first | exact hr' | exact hs'
    refine prod_eq_zero (mem_univ (.inr g)) ?_
    simp only [D.partial_free H p r s hf, D.partial_free H' p r s hf',
      rot_inner hl hu, ite_eq_right hg]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp he
  by_cases hso : (i.1.1 a).isSome = (j.1.1 a).isSome
  · obtain ⟨u,v,hu,hv,huv⟩ : ∃ u v, i.1.1 a = some u ∧ j.1.1 a = some v ∧ u ≠ v := by
      cases h1 : i.1.1 a <;> cases h2 : j.1.1 a <;> simp_all
    obtain ⟨g,b,hi,hj⟩ := D.clash (i.2.1 a u hu).1 (j.2.1 a v hv).1 huv
    have hi' : D.negative.forced i.1.1 g b := .inr ⟨a,u,hu,hi⟩
    have hj' : D.negative.forced j.1.1 g (!b) := .inr ⟨a,v,hv,hj⟩
    refine prod_eq_zero (mem_univ (.inr g)) ?_
    cases b <;> simp [D.partial_forced H p r s hi', D.partial_forced H' p r s hj']
  refine prod_eq_zero (mem_univ (.inl a)) ?_
  simp only [partialFactor, Sum.elim_inl, rot_inner hp hp', ite_eq_right hso]

theorem partial_iso (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    (D.partialCorrection H p r s e)ᵀ * D.partialCorrection H p r s e = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [partialCorrection,prodMat_inner,one_apply_eq]
    refine prod_eq_one fun g _ => ?_
    rcases g with a | g
    · exact D.corr_unit hp hp' hr hr' hs hs' i (.inl a)
    by_cases hh : g ∈ D.held H e i
    · simp [partialFactor,hh]
    simp only [partialFactor,Sum.elim_inr,ite_eq_right hh]
    exact D.corr_unit hp hp' hr hr' hs hs' i (.inr g)
  rw [D.partial_offdiag _ _ hp hp' hr hr' hs hs' he,one_apply_ne he]

theorem partial_gram (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    (D.correction p r s e)ᵀ * D.partialCorrection H p r s e =
      diagonal fun j => ∏ g ∈ D.held H e j, √(1 - bias r s g) := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [correction,partialCorrection,prodMat_inner,diagonal_apply_eq,Fintype.prod_sum_type]
    have h1 (a : A) : ∑ b, D.corrFactor p r s e i (.inl a) b *
        D.partialFactor H p r s e i (.inl a) b = 1 :=
      D.corr_unit hp hp' hr hr' hs hs' i (.inl a)
    simp only [h1,prod_const_one,one_mul]
    rw [← prod_ite_mem_eq (D.held H e i)]
    refine prod_congr rfl fun g _ => ?_
    by_cases hh : g ∈ D.held H e i
    · obtain ⟨hg,hn,hf⟩ := (D.mem_released _ _ _).mp ((D.mem_held _ _ _ _).mp hh).1
      have hc (b : Bool) : D.corrFactor p r s e i (.inr g) b = rot (bias r s g) false b := by
        simp only [corrFactor,Sum.elim_inr,ite_eq_right hn,ite_eq_left (And.intro hg hf)]
      simp [partialFactor,hh,hc,rot]
    simp only [partialFactor,Sum.elim_inr,ite_eq_right hh]
    exact D.corr_unit hp hp' hr hr' hs hs' i (.inr g)
  rw [← D.partial_none p r s e,D.partial_offdiag _ _ hp hp' hr hr' hs hs' he,
    diagonal_apply_ne _ he]

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
