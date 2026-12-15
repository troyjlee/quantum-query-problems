import QuantumQueryProblems.GraphCollision.Lower.Tree.Weights

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The correction at a fixed planted point

Distinct point assignments separate in a point factor, or at contradictory hidden
conditions. With the assignment fixed, the planted marker is orthogonal to the
default bit at the same label for every other block at that point. This uses
the deleted-subtree restriction in the positive weight.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e f : D.edges}

theorem corr_unit (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (i : D.Row e) (v : A ⊕ Register X Y) :
    ∑ b, D.corrFactor p r s e i v b * D.corrFactor p r s e i v b = 1 := by
  cases v with
  | inl a => simp only [corrFactor, Sum.elim_inl, rot_inner hp hp', ite_true]
  | inr h =>
    have hl : ∀ h : Register X Y, 0 ≤ bias r s h :=
      by rintro (_ | _) <;> first | exact hr | exact hs
    have hu : ∀ h : Register X Y, bias r s h ≤ 1 :=
      by rintro (_ | _) <;> first | exact hr' | exact hs'
    simp only [corrFactor, Sum.elim_inr]
    split
    · simp only [rot_inner hs hs', ite_true]
    split
    · simp only [rot_inner (hl h) (hu h), ite_true]
    exact (D.positive e).factor_norm hp hp' hl hu i (.inr h)

theorem corr_forced (p r s : ℝ) {i : D.Row e} {h : Register X Y} {b : Bool}
    (hb : D.negative.forced i.1.1 h b) (d : Bool) :
    D.corrFactor p r s e i (.inr h) d = if d = b then 1 else 0 := by
  classical
  have hh : (D.positive e).forced i.1.1 h b := .inr (hb.resolve_left id)
  have hne : h ≠ Sum.inr e.1.2 := by
    rintro rfl
    obtain ⟨a,t,ha,ht⟩ := hb.resolve_left id
    exact (i.2.1 a t ha).2 ⟨(by rw [ht.1]; exact (D.mem_paths a t).mp (i.2.1 a t ha).1),ht.2.1⟩
  have hno : ¬ (D.req e.1.1 e.1.2.1 h false ∧ ¬ D.negative.forced i.1.1 h false) := by
    rintro ⟨hf,hn⟩
    cases b with
    | false => exact hn hb
    | true => exact i.2.2.1 _ true hh (.inl hf)
  simp only [corrFactor, Sum.elim_inr, ite_eq_right hne, ite_eq_right hno,
    (D.positive e).hidden_forced _ hh]

theorem corr_free (p r s : ℝ) {i : D.Row e} {h : Register X Y}
    (hf : ¬ ∃ b, (D.positive e).forced i.1.1 h b) (d : Bool) :
    D.corrFactor p r s e i (.inr h) d = rot (bias r s h) (i.1.2 h) d := by
  classical
  have hne : h ≠ Sum.inr e.1.2 := by
    rintro rfl
    exact hf ⟨false,.inl ⟨rfl,(D.edge_hit e).2,rfl⟩⟩
  have hno : ¬ D.req e.1.1 e.1.2.1 h false := fun h => hf ⟨false,.inl h⟩
  simp only [corrFactor, Sum.elim_inr, ite_eq_right hne, hno, false_and, ite_false,
    (D.positive e).hidden_free _ hf]

theorem corr_orientations (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : ℝ) (i : D.Row e) (j : D.Row f)
    (hne : i.1.1 ≠ j.1.1) :
    ∃ v, ∑ b, D.corrFactor p r s e i v b * D.corrFactor p r s f j v b = 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  by_cases hso : (i.1.1 a).isSome = (j.1.1 a).isSome
  · obtain ⟨u,v,hu,hv,huv⟩ : ∃ u v, i.1.1 a = some u ∧ j.1.1 a = some v ∧ u ≠ v := by
      cases h1 : i.1.1 a <;> cases h2 : j.1.1 a <;> simp_all
    obtain ⟨h,b,hi,hj⟩ := D.clash (i.2.1 a u hu).1 (j.2.1 a v hv).1 huv
    have hi' : D.negative.forced i.1.1 h b := .inr ⟨a,u,hu,hi⟩
    have hj' : D.negative.forced j.1.1 h (!b) := .inr ⟨a,v,hv,hj⟩
    exact ⟨.inr h, by cases b <;> simp [D.corr_forced p r s hi', D.corr_forced p r s hj']⟩
  exact ⟨.inl a, by simp only [corrFactor, Sum.elim_inl, rot_inner hp hp', ite_eq_right hso]⟩

theorem correction_iso (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    (D.correction p r s e)ᵀ * D.correction p r s e = 1 := by
  refine prodMat_iso _ (D.corr_unit hp hp' hr hr' hs hs') ?_
  intro i j hne
  by_cases he : i.1.1 = j.1.1
  · have hne' : i.1.2 ≠ j.1.2 := fun h => hne (Subtype.ext (Prod.ext he h))
    obtain ⟨h,hh⟩ := Function.ne_iff.mp hne'
    have hf : ¬ ∃ b, (D.positive e).forced i.1.1 h b := by
      rintro ⟨b,hb⟩
      exact hh ((i.2.2.2 h b hb).trans (j.2.2.2 h b (he ▸ hb)).symm)
    have hg : ¬ ∃ b, (D.positive e).forced j.1.1 h b := he ▸ hf
    have hl : 0 ≤ bias r s h := by cases h <;> first | exact hr | exact hs
    have hu : bias r s h ≤ 1 := by cases h <;> first | exact hr' | exact hs'
    exact ⟨.inr h, by
      simp only [D.corr_free p r s hf, D.corr_free p r s hg, rot_inner hl hu, ite_eq_right hh]⟩
  exact D.corr_orientations hp hp' r s i j he

theorem corr_marker (p r s : ℝ) (i : D.Row e) (b : Bool) :
    D.corrFactor p r s e i (.inr (.inr e.1.2)) b = rot s true b := by
  simp [corrFactor]

theorem corr_other (p r s : ℝ) (i : D.Row e) (j : D.Row f) (ha : e.1.1 = f.1.1)
    (hy : e.1.2 ≠ f.1.2) (hij : i.1.1 = j.1.1) (hc : D.Clean f j) (b : Bool) :
    D.corrFactor p r s f j (.inr (.inr e.1.2)) b = rot s false b := by
  classical
  have hno : ¬ D.negative.forced j.1.1 (.inr e.1.2) false := by
    intro hf
    obtain ⟨a,t,hs,ht⟩ := hf.resolve_left id
    rw [← hij] at hs
    exact (i.2.1 a t hs).2 ⟨(by rw [ht.1]; exact (D.mem_paths a t).mp (i.2.1 a t hs).1),ht.2.1⟩
  have hzero := hc.zero_neighbor (show D.Hit f.1.1 e.1.2 from ha ▸ D.edge_hit e)
  by_cases hfix : D.req f.1.1 f.1.2.1 (.inr e.1.2) false
  · simp [corrFactor, hy, hfix, hno, bias]
  have hfree : ¬ ∃ b, (D.positive f).forced j.1.1 (.inr e.1.2) b := by
    rintro ⟨d,h | ⟨a,t,h1,h2⟩⟩
    · exact hfix (h.2.2 ▸ h)
    exact hno (.inr ⟨a,t,h1,h2.2.2 ▸ h2⟩)
  rw [D.corr_free p r s hfree, hzero]
  rfl

/-- The cross-block orthogonality used at the planted point. -/
theorem corr_cross (hp : 0 ≤ p) (hp' : p ≤ 1) (r : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : e.1.1 = f.1.1) (hef : e ≠ f) (i : D.Row e) (j : D.Row f) (hc : D.Clean f j) :
    ((D.correction p r s e)ᵀ * D.correction p r s f) i j = 0 := by
  rw [correction, correction, prodMat_inner]
  by_cases hij : i.1.1 = j.1.1
  · have hy : e.1.2 ≠ f.1.2 := fun h => hef (Subtype.ext (Prod.ext ha h))
    refine prod_eq_zero (mem_univ (Sum.inr (Sum.inr e.1.2))) ?_
    simp only [D.corr_marker, D.corr_other p r s i j ha hy hij hc, rot_inner hs hs']
    simp
  obtain ⟨v,hv⟩ := D.corr_orientations hp hp' r s i j hij
  exact prod_eq_zero (mem_univ v) hv

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
