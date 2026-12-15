import QuantumQueryProblems.GraphCollision.Lower.Tree.Compression

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Physical queries in the negative basis

The negative oracle acts inside the span of the admissible indices. Point
queries touch only their own demands and a label touches only its path.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {M : Submodule ℝ (StringIdx A X Y → ℝ)}

theorem negative_point_mem (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (j : D.Col) (a : A)
    (inside : ∀ t ∈ D.paths a, ∀ i : D.Col,
      (∀ u, u ≠ a → i.1.1 u = j.1.1 u) →
      (∀ h, (¬∃ b, D.req a t h b) → i.1.2 h = j.1.2 h) →
      (fun x => D.negativeMat p r s x i) ∈ M) :
    (fun x => (D.negMarks.P (.inl a) * D.negativeMat p r s) x j) ∈ M := by
  classical
  let v (t : Path X) (x : StringIdx A X Y) :=
    if x (.inl a) then Rule.pinned (D.req a t) p j.1.1
      (D.negative.hidden (bias r s) j) x else 0
  have he : (fun x => (D.negMarks.P (.inl a) * D.negativeMat p r s) x j) =
      ∑ t ∈ D.paths a, v t := by
    funext x
    have hb0 : a ∈ (raw x).1 ↔ x (.inl a) = true := by simp [raw]
    simp only [negMarks, physical, bitDiag, diagonal_mul,
      D.neg_point, hb0, Finset.sum_apply]
    by_cases hb : x (.inl a) = true
    · by_cases ht : ∃ t, D.Eligible a (raw x).2 t
      · obtain ⟨t, ht⟩ := ht
        rw [sum_eq_single_of_mem _ ht.1]
        · have ht' := (D.fits_point x _ ht.1).mpr ht
          simp only [v, hb, Rule.pinned, ite_eq_left ht', ite_true, negativeMat, Rule.column_word]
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
  refine D.negative.branch_mem hp hp' (q := bias r s)
    ?_ ?_ j a t ht (inside t ht)
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption

theorem negative_label_mem (p : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (j : D.Col) (y : Path X × Y)
    (inside : ∀ i : D.Col, i.1.1 = j.1.1 →
      (∀ h, (¬∃ b, visibleReq y h b) → i.1.2 h = j.1.2 h) →
      (fun x => D.negativeMat p r s x i) ∈ M) :
    (fun x => (D.negMarks.P (.inr y) * D.negativeMat p r s) x j) ∈ M := by
  classical
  have he : (fun x => (D.negMarks.P (.inr y) * D.negativeMat p r s) x j) =
      Rule.pinned (visibleReq y) p j.1.1 (D.negative.hidden (bias r s) j) := by
    funext x
    simp only [Rule.pinned, fits_label, negMarks, physical, bitDiag, diagonal_mul, D.neg_label,
      negativeMat, Rule.column_word, ite_mul, zero_mul, one_mul]
  rw [he]
  refine D.negative.pinned_mem (q := bias r s) ?_ ?_ j _
    j.2.1 (fun _ _ => Or.inl) (fun _ _ => Or.inl) inside
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption


end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
