import QuantumQueryProblems.GraphCollision.Lower.Tree.Pin
import QuantumQueryProblems.GraphCollision.Lower.Tree.Away

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Action of the physical mark projections

A label query pins one path. A point query is a sum over mutually exclusive
orientations. A nonzero matrix element can change point assignments only
at the queried point, and hidden indices only on the specified path and
its demands.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges} {M : Submodule ℝ (StringIdx A X Y → ℝ)}

theorem fits_point (x : StringIdx A X Y) (a : A) {t : Path X} (ht : t ∈ D.paths a) :
    Rule.Fits (D.req a t) x ↔ D.Eligible a (raw x).2 t := by
  constructor
  · intro hf
    refine ⟨ht, ?_, ?_, ?_⟩
    · intro i
      exact mem_filter.mpr ⟨mem_univ _, hf (.inl (child t i (t i))) true
        ⟨rfl, (D.mem_paths a t).mp ht i, by simp [child]⟩⟩
    · intro i g hg hh
      have he := hf (.inl (child t i g)) (decide (g = t i)) ⟨rfl, hg, rfl⟩
      exact of_decide_eq_true (he.symm.trans (mem_filter.mp hh).2)
    · intro y hy hh
      have he := hf (.inr (t, y)) false ⟨rfl, hy, rfl⟩
      exact Bool.false_ne_true (he.symm.trans (mem_filter.mp hh).2)
  · rintro ⟨_, hact, hch, hterm⟩ (⟨i, pre, g⟩ | ⟨u, y⟩) b h
    · obtain ⟨rfl, hg, rfl⟩ := h
      by_cases hg' : g = t i
      · subst g
        exact (mem_filter.mp (hact i)).2.trans (by simp)
      rw [decide_eq_false hg']
      exact Bool.eq_false_iff.mpr fun he => hg' (hch i _ hg (mem_filter.mpr ⟨mem_univ _,he⟩))
    · obtain ⟨rfl, hy, rfl⟩ := h
      exact Bool.eq_false_iff.mpr fun he => hterm _ hy (mem_filter.mpr ⟨mem_univ _, he⟩)

def visibleReq (y : Path X × Y) : Register X Y → Bool → Prop
  | .inl g, b => (∃ i, g = child y.1 i (y.1 i)) ∧ b = true
  | .inr z, b => z = y ∧ b = true

theorem fits_label (x : StringIdx A X Y) (y : Path X × Y) :
    Rule.Fits (visibleReq y) x ↔ Visible (raw x).2 y := by
  constructor
  · intro hf
    exact ⟨fun i => mem_filter.mpr ⟨mem_univ _,hf _ _ ⟨⟨i, rfl⟩, rfl⟩⟩,
      mem_filter.mpr ⟨mem_univ _, hf (.inr y) true ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨ha, hb⟩ (g | z) b h
    · obtain ⟨⟨i, rfl⟩, rfl⟩ := h
      exact (mem_filter.mp (ha i)).2
    · obtain ⟨rfl, rfl⟩ := h
      exact (mem_filter.mp hb).2

lemma fixed_fits {x : StringIdx A X Y} {j : D.Row e} (hx : D.positiveMat p r s e x j ≠ 0) :
    Rule.Fits (D.req e.1.1 e.1.2.1) x := by
  rw [positiveMat, Rule.column_word] at hx
  exact fun g b hg => (D.positive e).hidden_support j hx g b (.inl hg)

lemma active_not_deleted {x : StringIdx A X Y} {t : Path X} {j : D.Row e}
    (hx : D.positiveMat p r s e x j ≠ 0) (ht : Active (raw x).2.1 t) :
    ¬D.Deleted e t := by
  rintro ⟨i, hi, hg, hn⟩
  have hf := D.fixed_fits hx (.inl (child t i (t i))) false
    ⟨hi, hg, (decide_eq_false hn).symm⟩
  exact Bool.false_ne_true (hf.symm.trans (mem_filter.mp (ht i)).2)

theorem query_point_mem (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (j : D.Row e) (a : A) (ha : ¬D.Hit a e.1.2)
    (inside : ∀ t ∈ D.paths a, ¬D.Deleted e t → ∀ i : D.Row e,
      (∀ u, u ≠ a → i.1.1 u = j.1.1 u) →
      (∀ h, (¬∃ b, D.req a t h b) → i.1.2 h = j.1.2 h) →
      (fun x => D.positiveMat p r s e x i) ∈ M) :
    (fun x => (D.readOp (.inl a) e * D.positiveMat p r s e) x j) ∈ M := by
  classical
  let v (t : Path X) (x : StringIdx A X Y) :=
    if x (.inl a) then Rule.pinned (D.req a t) p j.1.1
      ((D.positive e).hidden (bias r s) j) x else 0
  have he : (fun x => (D.readOp (.inl a) e * D.positiveMat p r s e) x j) =
      ∑ t ∈ D.paths a, v t := by
    funext x
    have hb0 : a ∈ (raw x).1 ↔ x (.inl a) = true := by simp [raw]
    simp only [readOp, bitDiag, diagonal_mul, posRead, Sum.elim_inl, ite_eq_right ha,
      D.neg_point, hb0, Finset.sum_apply]
    by_cases hb : x (.inl a) = true
    · by_cases ht : ∃ t, D.Eligible a (raw x).2 t
      · obtain ⟨t, ht⟩ := ht
        rw [sum_eq_single_of_mem _ ht.1]
        · have ht' := (D.fits_point x _ ht.1).mpr ht
          simp only [v, hb, Rule.pinned, ite_eq_left ht', ite_true, positiveMat, Rule.column_word]
          rw [ite_eq_left (show True ∧ ∃ t, D.Eligible a (raw x).2 t from
            ⟨trivial, t, ht⟩), one_mul]
        · intro u hu hn
          have hf := mt (D.fits_point x _ hu).mp (fun h => hn (ht.unique h))
          simp [v, Rule.pinned, hf]
      have he : ¬(x (.inl a) = true ∧ ∃ t, D.Eligible a (raw x).2 t) := fun e => ht e.2
      rw [ite_eq_right he, zero_mul]
      exact (sum_eq_zero fun t ht' => by
        have hf := mt (D.fits_point x _ ht').mp (fun h => ht ⟨t, h⟩)
        simp [v, Rule.pinned, hf]).symm
    simp [v, hb]
  rw [he]
  refine M.sum_mem fun t ht => ?_
  by_cases hd : D.Deleted e t
  · have hz : v t = 0 := by
      funext x
      by_cases hf : Rule.Fits (D.req a t) x
      · have hz : D.positiveMat p r s e x j = 0 := by
          by_contra hx
          exact D.active_not_deleted hx (((D.fits_point x a ht).mp hf).2.1) hd
        rw [positiveMat, Rule.column_word] at hz
        simp [v, Rule.pinned, hz]
      simp [v, Rule.pinned, hf]
    rw [hz]
    exact M.zero_mem
  refine (D.positive e).branch_mem hp hp' (q := bias r s)
    ?_ ?_ j a t ⟨ht, ha⟩ (inside t ht hd)
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption

theorem query_label_mem (p : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (j : D.Row e) (y : Path X × Y) (hy : ¬D.Hit e.1.1 y)
    (inside : ¬D.Deleted e y.1 → ∀ i : D.Row e, i.1.1 = j.1.1 →
      (∀ h, (¬∃ b, visibleReq y h b) → i.1.2 h = j.1.2 h) →
      (fun x => D.positiveMat p r s e x i) ∈ M) :
    (fun x => (D.readOp (.inr y) e * D.positiveMat p r s e) x j) ∈ M := by
  classical
  have he : (fun x => (D.readOp (.inr y) e * D.positiveMat p r s e) x j) =
      Rule.pinned (visibleReq y) p j.1.1 ((D.positive e).hidden (bias r s) j) := by
    funext x
    simp only [Rule.pinned, fits_label, readOp, bitDiag, diagonal_mul, posRead, Sum.elim_inr,
      ite_eq_right hy, D.neg_label, positiveMat, Rule.column_word, ite_mul, zero_mul, one_mul]
  rw [he]
  by_cases hd : D.Deleted e y.1
  · have hz : Rule.pinned (visibleReq y) p j.1.1 ((D.positive e).hidden (bias r s) j) = 0 := by
      funext x
      by_cases hf : Rule.Fits (visibleReq y) x
      · have hz : D.positiveMat p r s e x j = 0 := by
          by_contra hx
          exact D.active_not_deleted hx (((fits_label x y).mp hf).1) hd
        rw [positiveMat, Rule.column_word] at hz
        simp [Rule.pinned, hz]
      simp [Rule.pinned, hf]
    rw [hz]
    exact M.zero_mem
  refine (D.positive e).pinned_mem (q := bias r s) ?_ ?_ j _
    j.2.1 (fun _ _ => Or.inl) (fun _ _ => Or.inl) (inside hd)
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
