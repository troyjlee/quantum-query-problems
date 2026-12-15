import QuantumQueryProblems.GraphCollision.Lower.Tree.PointCancellation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The common basis at one planted label

Keep the requirement that the path to y is active and y is unmarked, and
delete the points hitting y. Releasing the other restrictions gives a common
product basis for all choices of the planted point at this label. Projecting
the correction at y gives exactly one column of this basis, times −√s.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

def Pinned (y : Path X × Y) : Register X Y → Bool → Prop
  | .inl ⟨i,P,g⟩, b => P = pathPrefix y.1 i ∧ g = y.1 i ∧ b = true
  | .inr w, b => w = y ∧ b = false

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

def labelRule (y : Path X × Y) : Rule A (Path X) (Register X Y) where
  allow a t := t ∈ D.paths a ∧ ¬ D.Hit a y
  fixed := Pinned y
  demand := D.req
  clash _ _ _ ht hu := D.clash ht.1 hu.1

abbrev LabelIdx (y : Path X × Y) := (D.labelRule y).Index

private abbrev labelDecEq {A T H : Type} [Fintype A] [DecidableEq A] [Fintype H]
    [DecidableEq H] [Fintype T] [DecidableEq T] (R : Rule A T H) :
    DecidableEq R.Index := inferInstance

scoped instance labelIndexDecEq (y : Path X × Y) : DecidableEq (D.LabelIdx y) :=
  labelDecEq (D.labelRule y)

def labelMat (p r s : ℝ) (y : Path X × Y) : Matrix (StringIdx A X Y) (D.LabelIdx y) ℝ :=
  (D.labelRule y).basis p (bias r s)

theorem labelMat_iso (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (y : Path X × Y) :
    (D.labelMat p r s y)ᵀ * D.labelMat p r s y = 1 :=
  (D.labelRule y).basis_iso hp hp' (q := bias r s)
    (by rintro (_ | _) <;> first | exact hr | exact hs)
    (by rintro (_ | _) <;> first | exact hr' | exact hs')

theorem pinned_req (e : D.edges) (h : Register X Y) (b : Bool) (hp : Pinned e.1.2 h b) :
    D.req e.1.1 e.1.2.1 h b := by
  rcases h with ⟨i,P,g⟩ | w
  · obtain ⟨hP,hg,hb⟩ := hp
    exact ⟨hP,hg.symm ▸ (D.edge_hit e).1 i,by simp [hg,hb]⟩
  obtain ⟨hw,hb⟩ := hp
  subst w
  exact ⟨rfl,(D.edge_hit e).2,hb⟩

theorem pin_monotone (e : D.edges) (s : A → Option (Path X)) (h : Register X Y) (b : Bool)
    (hf : (D.labelRule e.1.2).forced s h b) : (D.positive e).forced s h b :=
  hf.imp_left (D.pinned_req e h b)

/-- Preserve all free indices. Each newly released register has index zero. -/
def anchor (e : D.edges) (j : D.Row e) : D.LabelIdx e.1.2 :=
  ⟨j.1, j.2.1, fun h b hb hn => j.2.2.1 h b
    (D.pin_monotone e _ _ _ hb) (D.pin_monotone e _ _ _ hn),
    fun h b hb => j.2.2.2 h b (D.pin_monotone e _ _ _ hb)⟩

theorem anchor_corr (p r s : ℝ) (j : D.Row e) {h : Register X Y} (hne : h ≠ .inr e.1.2)
    (b : Bool) :
    D.corrFactor p r s e j (.inr h) b =
      (D.labelRule e.1.2).hidden (bias r s) (D.anchor e j) h b := by
  classical
  by_cases hf : ∃ d, (D.labelRule e.1.2).forced j.1.1 h d
  · obtain ⟨d,hd⟩ := hf
    rw [(D.labelRule e.1.2).hidden_forced (bias r s) (s := D.anchor e j) hd]
    rcases hd with hp | hs
    · have ht : d = true := by
        rcases h with ⟨i,P,g⟩ | w
        · exact hp.2.2
        exact (hne (congrArg Sum.inr hp.1)).elim
      subst d
      have ha : (D.positive e).forced j.1.1 h true := .inl (D.pinned_req e _ _ hp)
      have hn : ¬ D.req e.1.1 e.1.2.1 h false := D.req_exclusive (D.pinned_req e _ _ hp)
      simp only [corrFactor, Sum.elim_inr, ite_eq_right hne, hn, false_and, ite_false,
        (D.positive e).hidden_forced _ ha]
    exact D.corr_forced p r s (i := j) (.inr hs) _
  rw [(D.labelRule e.1.2).hidden_free (bias r s) (s := D.anchor e j) hf]
  by_cases hg : ∃ d, (D.positive e).forced j.1.1 h d
  · obtain ⟨d,hd⟩ := hg
    have hh : D.req e.1.1 e.1.2.1 h d := hd.resolve_right fun hs => hf ⟨d,.inr hs⟩
    have hd0 : d = false := by
      rcases h with ⟨i,P,g⟩ | w
      · by_cases he : g = e.1.2.1 i
        · exact (hf ⟨true,.inl ⟨hh.1,he,rfl⟩⟩).elim
        exact hh.2.2.trans (by simp [he])
      exact hh.2.2
    subst d
    have hn : ¬ D.negative.forced j.1.1 h false :=
      fun x => hf ⟨false,.inr (x.resolve_left id)⟩
    have hz : (D.anchor e j).1.2 h = false := j.2.2.2 h false hd
    simp only [corrFactor, Sum.elim_inr, ite_eq_right hne, hh, hn, not_false_eq_true,
      and_self, ite_true, hz]
  exact D.corr_free p r s hg _

def anchors (p r s : ℝ) (e : D.edges) : Matrix (StringIdx A X Y) (D.Row e) ℝ :=
  of fun x j => D.labelMat p r s e.1.2 x (D.anchor e j)

theorem anchor_false (p r s : ℝ) (j : D.Row e) (b : Bool) :
    (D.labelRule e.1.2).factor p (bias r s) (D.anchor e j) (.inr (.inr e.1.2)) b =
      if b = false then 1 else 0 := by
  exact (D.labelRule e.1.2).hidden_forced _ (s := D.anchor e j)
    (h := .inr e.1.2) (b := false) (.inl ⟨rfl,rfl⟩) b

theorem corr_unmarked (p r s : ℝ) (j : D.Row e) (x : StringIdx A X Y) :
    D.correction p r s e x j * (1 - (if D.negRead (raw x) (.inr e.1.2) then 1 else 0)) =
      -√s * D.anchors p r s e x j := by
  let v : A ⊕ Register X Y := .inr (.inr e.1.2)
  let F := D.corrFactor p r s e j
  let G := (D.labelRule e.1.2).factor p (bias r s) (D.anchor e j)
  have hsame : ∏ h ∈ univ.erase v, F h (x h) = ∏ h ∈ univ.erase v, G h (x h) := by
    refine prod_congr rfl fun h hh => ?_
    cases h with
    | inl a => rfl
    | inr h =>
      exact D.anchor_corr p r s j (fun he => (mem_erase.mp hh).1 (congrArg Sum.inr he)) _
  have hbit : D.negRead (raw x) (.inr e.1.2) = true ↔
      Active (raw x).2.1 e.1.2.1 ∧ x v = true := by
    rw [D.neg_label]
    simp [Visible, raw, v]
  change (∏ h, F h (x h)) * _ = -√s * ∏ h, G h (x h)
  by_cases ha : Active (raw x).2.1 e.1.2.1
  · rw [← mul_prod_erase _ _ (mem_univ v), ← mul_prod_erase _ (fun h => G h (x h)) (mem_univ v),
      hsame, show F v (x v) = rot s true (x v) from D.corr_marker _ _ _ j _,
      show G v (x v) = _ from D.anchor_false p r s j (x v)]
    cases hx : x v <;> simp [hbit, ha, hx, rot]
  have hg : ∃ i, x (.inr (.inl (child e.1.2.1 i (e.1.2.1 i)))) = false := by
    simpa [Active, raw] using ha
  obtain ⟨i,hi⟩ := hg
  let g := child e.1.2.1 i (e.1.2.1 i)
  have ht : (D.labelRule e.1.2).forced (D.anchor e j).1.1 (.inl g) true := .inl ⟨rfl,rfl,rfl⟩
  have hz : G (.inr (.inl g)) (x (.inr (.inl g))) = 0 := by
    change (D.labelRule e.1.2).hidden _ _ _ _ = _
    rw [(D.labelRule e.1.2).hidden_forced _ ht, hi]
    simp
  have hf : F (.inr (.inl g)) (x (.inr (.inl g))) = 0 :=
    (D.anchor_corr p r s j (h := .inl g) (by simp) _).trans hz
  rw [prod_eq_zero (f := fun h => F h (x h)) (mem_univ _) hf,
    prod_eq_zero (f := fun h => G h (x h)) (mem_univ _) hz, zero_mul, mul_zero]


theorem positive_unmarked (p r s : ℝ) (j : D.Row e) (x : StringIdx A X Y) :
    D.positiveMat p r s e x j * (1 - (if D.negRead (raw x) (.inr e.1.2) then 1 else 0)) =
      D.positiveMat p r s e x j := by
  by_cases h : D.negRead (raw x) (.inr e.1.2) = true
  · have hbit : x (.inr (.inr e.1.2)) = true := by
      simpa [raw] using ((D.neg_label _ _).mp h).2
    have hf : (D.positive e).forced j.1.1 (.inr e.1.2) false := .inl ⟨rfl,(D.edge_hit e).2,rfl⟩
    have hz : D.positiveMat p r s e x j = 0 := by
      rw [positiveMat, Rule.basis, prodMat, of_apply]
      refine prod_eq_zero (mem_univ (.inr (.inr e.1.2))) ?_
      simp [Rule.factor, (D.positive e).hidden_forced _ hf, hbit]
    simp [hz]
  simp [h]

def residual (p r s : ℝ) (e : D.edges) :=
  √p • D.positiveMat p r s e - √s • D.anchors p r s e

theorem blockRest_label (p r s : ℝ) (w : D.Weight) (e : D.edges) :
    D.blockRest p r s w e * (1 - D.negMarks.P (.inr e.1.2)) =
      D.positiveMat p r s e * diagonal (w e) * (D.residual p r s e)ᵀ := by
  rw [blockRest, Matrix.mul_assoc]
  apply congrArg (_ * ·)
  ext j x
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply,
    negMarks, physical, bitDiag, mul_diagonal, Matrix.add_apply, transpose_apply,
    plantZero, residual, Matrix.smul_apply, smul_eq_mul]
  have hp := D.positive_unmarked p r s j x
  have hc := D.corr_unmarked p r s j x
  linear_combination √p * hp + hc

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
