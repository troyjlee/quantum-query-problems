import QuantumQueryProblems.GraphCollision.Lower.Tree.Endpoints

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The input support of the point-removal term

Exciting a at the planted terminal path extends the current assignment by
exactly one entry. Its forced hidden coordinates are precisely the conditions
of the planted block. The resulting physical column is a single column of
the common negative product basis.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {e : D.edges} {p r s : ℝ}

abbrev Col := D.negative.Index

private abbrev negDecEq {A T H : Type} [Fintype A] [DecidableEq A] [Fintype H]
    [DecidableEq H] [Fintype T] [DecidableEq T] (R : Rule A T H) :
    DecidableEq R.Index := inferInstance

scoped instance colDecEq : DecidableEq D.Col := negDecEq D.negative

def negativeMat (p r s : ℝ) : Matrix (StringIdx A X Y) D.Col ℝ :=
  D.negative.basis p (bias r s)

theorem negativeMat_iso (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (D.negativeMat p r s)ᵀ * D.negativeMat p r s = 1 := by
  exact D.negative.basis_iso hp hp' (q := bias r s)
    (by rintro (_ | _) <;> first | exact hr | exact hs)
    (by rintro (_ | _) <;> first | exact hr' | exact hs')

def more (i : D.Row e) (a : A) : Option (Path X) :=
  if a = e.1.1 then some e.1.2.1 else i.1.1 a

theorem forced_more (i : D.Row e) (h : Register X Y) (b : Bool) :
    D.negative.forced (D.more i) h b ↔ (D.positive e).forced i.1.1 h b := by
  constructor
  · intro hx
    obtain ⟨a,t,ha,hr⟩ := hx.resolve_left id
    by_cases he : a = e.1.1
    · subst a
      have ht : e.1.2.1 = t := by simpa [more] using ha
      subst t
      exact .inl hr
    exact .inr ⟨a,t,by simpa [more,he] using ha,hr⟩
  rintro (hf | ⟨a,t,ha,hr⟩)
  · exact .inr ⟨e.1.1,e.1.2.1,by simp [more],hf⟩
  have he : a ≠ e.1.1 := by
    rintro rfl
    rw [D.absent_on i (D.edge_hit e)] at ha
    contradiction
  exact .inr ⟨a,t,by simpa [more,he] using ha,hr⟩

def extend (i : D.Row e) : D.Col := by
  refine ⟨(D.more i, i.1.2), ?_, ?_, ?_⟩
  · intro a t ha
    change D.more i a = some t at ha
    by_cases he : a = e.1.1
    · subst a
      have ht : e.1.2.1 = t := by simpa [more] using ha
      subst t
      exact (D.mem_paths _ _).mpr (D.edge_hit e).1
    exact (i.2.1 a t (by simpa [more,he] using ha)).1
  · intro h b hb hnb
    exact i.2.2.1 h b ((D.forced_more i h b).mp hb) ((D.forced_more i h _).mp hnb)
  · intro h b hb
    exact i.2.2.2 h b ((D.forced_more i h b).mp hb)

theorem extend_at (i : D.Row e) : (D.extend i).1.1 e.1.1 = some e.1.2.1 := by
  simp [extend, more]

theorem extend_off (i : D.Row e) {a : A} (h : a ≠ e.1.1) :
    (D.extend i).1.1 a = i.1.1 a := by simp [extend, more, h]

theorem extend_factor (p r s : ℝ) (i : D.Row e) (v : A ⊕ Register X Y) (b : Bool) :
    D.negative.factor p (bias r s) (D.extend i) v b = D.oneFactor p r s e i v b := by
  classical
  cases v with
  | inl a =>
    by_cases he : a = e.1.1
    · subst a
      simp [Rule.factor, D.extend_at, oneFactor]
    simp [Rule.factor, D.extend_off i he, oneFactor, he]
  | inr h =>
    simp only [Rule.factor, Sum.elim_inr, oneFactor, reduceCtorEq, ite_false, Rule.hidden]
    change (if ∃ d, D.negative.forced (D.more i) h d then
        if D.negative.forced (D.more i) h b then (1 : ℝ) else 0
      else rot (bias r s h) (i.1.2 h) b) = _
    simp_rw [D.forced_more i h]

theorem excited_extend (p r s : ℝ) (i : D.Row e) (x : StringIdx A X Y) :
    D.excited p r s e x i = D.negativeMat p r s x (D.extend i) := by
  simp only [excited, negativeMat, Rule.basis, prodMat, of_apply, D.extend_factor]

theorem excited_pair (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (i : D.Row e) (j : D.Col) :
    ((D.excited p r s e)ᵀ * D.negativeMat p r s) i j =
      (1 : Matrix D.Col D.Col ℝ) (D.extend i) j := by
  have h := congrFun (congrFun (D.negativeMat_iso hp hp' hr hr' hs hs') (D.extend i)) j
  simpa only [mul_apply, transpose_apply, D.excited_extend] using h

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
