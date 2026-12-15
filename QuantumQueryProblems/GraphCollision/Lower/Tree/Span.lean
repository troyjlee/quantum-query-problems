import QuantumQueryProblems.GraphCollision.Lower.Tree.ProductBasis

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Local changes of the hidden-register product basis

An arbitrary new hidden vector on the changed registers can be expanded
using basis words that agree everywhere else. The assertion is formulated
for a submodule so it applies to each eigenspace of a prefix cutoff.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {A H T : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    [Fintype T] [DecidableEq T]

theorem rot_complete {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Bool → ℝ) (b : Bool) :
    f b = (∑ c, f c * rot p false c) * rot p false b +
      (∑ c, f c * rot p true c) * rot p true b := by
  cases b <;> simp only [Fintype.sum_bool, rot, Bool.false_eq_true, ite_false, ite_true]
  all_goals
    linear_combination -f _ * (Real.sq_sqrt hp) - f _ * (Real.sq_sqrt (sub_nonneg.mpr hp'))

namespace Rule

variable (R : Rule A T H) [DecidableEq R.Index]

/-- A product state with arbitrary hidden factors, but a fixed point assignment. -/
def word (p : ℝ) (s : A → Option T) (f : H → Bool → ℝ) (x : A ⊕ H → Bool) :=
  (∏ a, rot p (s a).isSome (x (.inl a))) * ∏ h, f h (x (.inr h))

lemma column_word (p : ℝ) (q : H → ℝ) (j : R.Index) (x : A ⊕ H → Bool) :
    R.basis p q x j = word p j.1.1 (R.hidden q j) x := by
  simp [basis, prodMat, factor, Fintype.prod_sum_type, word]

variable {R} {p : ℝ} {q : H → ℝ} {s : A → Option T}
    {f : H → Bool → ℝ} {M : Submodule ℝ ((A ⊕ H → Bool) → ℝ)}

private theorem word_free (h : H) (hq : 0 ≤ q h) (hq' : q h ≤ 1)
    (hf : ∀ b, word p s (Function.update f h (rot (q h) b)) ∈ M) :
    word p s f ∈ M := by
  let c (b : Bool) := ∑ d, f h d * rot (q h) b d
  have he : word p s f = c false • word p s (Function.update f h (rot (q h) false)) +
      c true • word p s (Function.update f h (rot (q h) true)) := by
    funext x
    have hprod (b : Bool) :
        ∏ i, Function.update f h (rot (q h) b) i (x (.inr i)) =
        rot (q h) b (x (.inr h)) * ∏ i ∈ univ.erase h, f i (x (.inr i)) := by
      rw [← mul_prod_erase _ _ (mem_univ h), Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    simp only [word, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hprod]
    rw [← mul_prod_erase _ (fun i => f i (x (.inr i))) (mem_univ h),
      rot_complete hq hq' (f h) (x (.inr h))]
    unfold c
    ring
  rw [he]
  exact M.add_mem (M.smul_mem _ (hf false)) (M.smul_mem _ (hf true))

variable (R)

def changeBit (j : R.Index) (h : H) (hf : ¬∃ b, R.forced j.1.1 h b) (b : Bool) : R.Index :=
  ⟨(j.1.1, Function.update j.1.2 h b), j.2.1, j.2.2.1, by
    intro u d hd
    have hu : u ≠ h := by rintro rfl; exact hf ⟨d, hd⟩
    exact (Function.update_of_ne hu _ _).trans (j.2.2.2 u d hd)⟩

lemma changeBit_hidden (q : H → ℝ) (j : R.Index) (h : H) (hf : ¬∃ b, R.forced j.1.1 h b)
    (b : Bool) (i : H) (hi : i ≠ h) :
    R.hidden q (R.changeBit j h hf b) i = R.hidden q j i := by
  funext d
  simp [hidden, changeBit, hi]
  rfl

/-- The set S may include forced registers, which have no free index. -/
theorem expand (hq : ∀ h, 0 ≤ q h) (hq' : ∀ h, q h ≤ 1)
    (S : Finset H) (j : R.Index)
    (fixed : ∀ h b, R.forced j.1.1 h b → f h = R.hidden q j h)
    (same : ∀ h ∉ S, f h = R.hidden q j h)
    (inside : ∀ i : R.Index, i.1.1 = j.1.1 → (∀ h ∉ S, i.1.2 h = j.1.2 h) →
      (fun x => R.basis p q x i) ∈ M) :
    word p j.1.1 f ∈ M := by
  induction S using Finset.induction_on generalizing j f with
  | empty =>
    rw [show f = R.hidden q j from funext fun h => same h (notMem_empty _)]
    simpa only [R.column_word] using inside j rfl (fun _ _ => rfl)
  | @insert h S hn ih =>
    by_cases hf : ∃ b, R.forced j.1.1 h b
    · obtain ⟨b, hb⟩ := hf
      refine ih j fixed ?_ fun i hi hh => inside i hi
        (fun a ha => hh a (fun ha' => ha (mem_insert_of_mem ha')))
      intro a ha
      by_cases he : a = h
      · subst a
        exact fixed h b hb
      exact same a (by simp [he, ha])
    refine word_free h (hq h) (hq' h) fun b => ?_
    refine ih (R.changeBit j h hf b) (f := Function.update f h (rot (q h) b)) ?_ ?_ ?_
    · intro a d hd
      have he : a ≠ h := by rintro rfl; exact hf ⟨d, hd⟩
      rw [Function.update_of_ne he, R.changeBit_hidden _ _ _ _ _ _ he]
      exact fixed a d hd
    · intro a ha
      by_cases he : a = h
      · subst a
        rw [Function.update_self]
        funext d
        rw [R.hidden_free _ (s := R.changeBit j h hf b) hf]
        simp [changeBit]
      rw [Function.update_of_ne he, R.changeBit_hidden _ _ _ _ _ _ he]
      exact same _ (by simp [he, ha])
    · intro i hi hh
      refine inside i hi fun a ha => ?_
      obtain ⟨he, hs⟩ := not_or.mp (mt mem_insert.mpr ha)
      exact (hh a hs).trans (Function.update_of_ne he _ _)

end Rule

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
