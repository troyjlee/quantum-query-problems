import QuantumQueryComplexity.Quantum.Program

set_option linter.style.header false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Sequential finite query programs with stagewise invariants

This module composes complete programs (not just a single oracle call) and
tracks cost on every outcome and invariant failures in the actual finite law.
It does not assume the existence of a min-cut sampler or oracle.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper
open QuantumQueryComplexity
open scoped BigOperators

variable {ι σ A B : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- Substitute a continuation at each return leaf. -/
noncomputable def seqProg (k : A → Prog ι σ B) : Prog ι σ A → Prog ι σ B
  | .ret x => k x
  | @Prog.call _ _ _ _ _ _ _ O fo eo q P hP c =>
      @Prog.call _ _ _ _ _ _ _ O fo eo q P hP (fun o => seqProg k (c o))

theorem seqProg_budget_le (p : Prog ι σ A) (k : A → Prog ι σ B) {C : ℕ}
    (hk : ∀ x, (k x).budget ≤ C) :
    (seqProg k p).budget ≤ p.budget + C := by
  induction p with
  | ret x => simpa [seqProg, Prog.budget] using hk x
  | call O q P hP c ih =>
    simp only [seqProg, Prog.budget_call, Nat.add_assoc]
    apply Nat.add_le_add_left
    refine Finset.sup_le fun o ho => (ih o).trans ?_
    exact Nat.add_le_add_right (Finset.le_sup (f := fun a => (c a).budget) ho) C

theorem seqProg_law [Fintype A] [DecidableEq A] [DecidableEq B]
    (p : Prog ι σ A) (k : A → Prog ι σ B) (x : ι → σ) (b : B) :
    (seqProg k p).law x b = ∑ a, p.law x a * (k a).law x b := by
  induction p with
  | ret a => simp [seqProg, Prog.law, ite_mul]
  | call O q P hP c ih =>
    simp only [seqProg, Prog.law_call, ih, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- Probability that a finite program returns a state outside the invariant. -/
noncomputable def failureMass [Fintype A] [DecidableEq A]
    (x : ι → σ) (p : Prog ι σ A) (good : A → Prop) : ℝ := by
  classical
  exact ∑ a, if good a then 0 else p.law x a

theorem failureMass_nonneg [Fintype A] [DecidableEq A]
    (x : ι → σ) (p : Prog ι σ A) (good : A → Prop) :
    0 ≤ failureMass x p good := by
  classical
  apply Finset.sum_nonneg
  intro a _
  split
  · exact le_rfl
  · exact Prog.law_nonneg x p a

theorem failureMass_le_one [Fintype A] [DecidableEq A]
    (x : ι → σ) (p : Prog ι σ A) (good : A → Prop) :
    failureMass x p good ≤ 1 := by
  classical
  unfold failureMass
  rw [← p.sum_law x]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · exact Prog.law_nonneg x p a
  · exact le_rfl

theorem failureMass_seq [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x : ι → σ) (p : Prog ι σ A) (k : A → Prog ι σ B) (good : B → Prop) :
    failureMass x (seqProg k p) good = ∑ a, p.law x a * failureMass x (k a) good := by
  classical
  simp only [failureMass, seqProg_law, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : good b
  · simp [h]
  · simp [h]

/-- Only continuations on successful partial histories need a success proof. -/
theorem failureMass_seq_le [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x : ι → σ) (p : Prog ι σ A) (k : A → Prog ι σ B) {G : A → Prop} {H : B → Prop}
    {ε : ℝ} (hε : 0 ≤ ε) (hk : ∀ a, G a → failureMass x (k a) H ≤ ε) :
    failureMass x (seqProg k p) H ≤ failureMass x p G + ε := by
  classical
  rw [failureMass_seq, failureMass]
  have h (a : A) : p.law x a * failureMass x (k a) H ≤
      (if G a then 0 else p.law x a) + p.law x a * ε := by
    by_cases ha : G a
    · simpa [ha] using mul_le_mul_of_nonneg_left (hk a ha) (Prog.law_nonneg x p a)
    · have h0 := mul_le_mul_of_nonneg_left (failureMass_le_one x (k a) H)
          (Prog.law_nonneg x p a)
      rw [mul_one] at h0
      simp only [ha, ite_false]
      exact h0.trans (le_add_of_nonneg_right (mul_nonneg (Prog.law_nonneg x p a) hε))
  calc
    _ ≤ ∑ a, ((if G a then 0 else p.law x a) + p.law x a * ε) :=
      Finset.sum_le_sum fun a _ => h a
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_law x, one_mul]

/-- Null-probability outcomes need no continuation warranty. -/
theorem failureMass_seq_le_support [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x : ι → σ) (p : Prog ι σ A) (k : A → Prog ι σ B) {G : A → Prop} {H : B → Prop}
    {ε : ℝ} (hε : 0 ≤ ε) (hk : ∀ a, G a → 0 < p.law x a → failureMass x (k a) H ≤ ε) :
    failureMass x (seqProg k p) H ≤ failureMass x p G + ε := by
  classical
  rw [failureMass_seq, failureMass]
  have h (a : A) : p.law x a * failureMass x (k a) H ≤
      (if G a then 0 else p.law x a) + p.law x a * ε := by
    by_cases ha : G a
    · by_cases hpos : 0 < p.law x a
      · simpa [ha] using mul_le_mul_of_nonneg_left (hk a ha hpos) (Prog.law_nonneg x p a)
      · have hz := le_antisymm (le_of_not_gt hpos) (Prog.law_nonneg x p a)
        simp [ha, hz]
    · have h0 := mul_le_mul_of_nonneg_left (failureMass_le_one x (k a) H)
          (Prog.law_nonneg x p a)
      rw [mul_one] at h0
      simp only [ha, ite_false]
      exact h0.trans (le_add_of_nonneg_right (mul_nonneg (Prog.law_nonneg x p a) hε))
  calc
    _ ≤ ∑ a, ((if G a then 0 else p.law x a) + p.law x a * ε) :=
      Finset.sum_le_sum fun a _ => h a
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_law x, one_mul]

theorem failureMass_ret [Fintype A] [DecidableEq A]
    (x : ι → σ) (a : A) (good : A → Prop) (hg : good a) :
    failureMass x (.ret a) good = 0 := by
  classical
  unfold failureMass
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b = a
  · simp [hb, hg]
  · simp [Prog.law, hb]

/-- Run stages j through j+k-1 with the current state as each stage's input. -/
noncomputable def runStages (stage : ℕ → A → Prog ι σ A) :
    ℕ → ℕ → A → Prog ι σ A
  | _, 0, a => .ret a
  | j, k + 1, a => seqProg (runStages stage (j + 1) k) (stage j a)

theorem runStages_budget_le (stage : ℕ → A → Prog ι σ A) (cost : ℕ → ℕ)
    (hc : ∀ j a, (stage j a).budget ≤ cost j) (j k : ℕ) (a : A) :
    (runStages stage j k a).budget ≤ ∑ t ∈ Finset.range k, cost (j + t) := by
  induction k generalizing j a with
  | zero => simp [runStages, Prog.budget]
  | succ k ih =>
    simp only [runStages, Finset.sum_range_succ']
    have h := seqProg_budget_le (stage j a) (runStages stage (j + 1) k)
      (fun a => ih (j + 1) a)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      h.trans (Nat.add_le_add_right (hc j a) _)

theorem runStages_failure_le [Fintype A] [DecidableEq A]
    (stage : ℕ → A → Prog ι σ A) (good : ℕ → A → Prop) (ε : ℕ → ℝ)
    (x : ι → σ) (hε : ∀ j, 0 ≤ ε j)
    (hs : ∀ j a, good j a → failureMass x (stage j a) (good (j + 1)) ≤ ε j)
    (j k : ℕ) (a : A) (ha : good j a) :
    failureMass x (runStages stage j k a) (good (j + k)) ≤
      ∑ t ∈ Finset.range k, ε (j + t) := by
  induction k generalizing j a with
  | zero => simpa [runStages] using (failureMass_ret x a (good j) ha).le
  | succ k ih =>
    simp only [runStages, Finset.sum_range_succ']
    have hsum : 0 ≤ ∑ t ∈ Finset.range k, ε (j + 1 + t) :=
      Finset.sum_nonneg fun _ _ => hε _
    have h := failureMass_seq_le x (stage j a) (runStages stage (j + 1) k)
      (G := good (j + 1)) (H := good (j + (k + 1))) hsum
      (fun b hb => by
        have ht := ih (j + 1) b hb
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht)
    have hh : failureMass x (stage j a) (good (j + 1)) +
        (∑ t ∈ Finset.range k, ε (j + 1 + t)) ≤
      ε j + (∑ t ∈ Finset.range k, ε (j + 1 + t)) :=
      add_le_add (hs j a ha) le_rfl
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, add_comm] using h.trans hh

end QuantumQueryProblems.MinimumSTCut.Upper
