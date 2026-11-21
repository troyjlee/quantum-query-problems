import QuantumQueryProblems.MinimumSTCut.Upper.SweepProgram

set_option linter.style.header false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# A credit certificate for positive-probability program paths

A support-sensitive credit ledger justifies a fixed public cutoff without
changing the program's law on a promised input. The ledger is separate from
the success invariant: it must cover failure outcomes with positive probability
as well, but never forces a bound on physically impossible measurement outcomes.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper
open QuantumQueryComplexity

variable {ι σ A B : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- Each realized call spends its query count; each return satisfies a postcondition on
its output and remaining credit. -/
def FitsCredit (x : ι → σ) (post : A → ℕ → Prop) : Prog ι σ A → ℕ → Prop
  | .ret a, c => post a c
  | @Prog.call _ _ _ _ _ _ _ _ _ _ q P _ k, c =>
    q ≤ c ∧ ∀ a, 0 < P x a → FitsCredit x post (k a) (c - q)

theorem fitsCredit_mono_post (x : ι → σ) (p : Prog ι σ A) (c : ℕ)
    {P Q : A → ℕ → Prop} (h : FitsCredit x P p c)
    (hPQ : ∀ a c, P a c → Q a c) : FitsCredit x Q p c := by
  induction p generalizing c with
  | ret a => exact hPQ a c h
  | call O q law hL k ih =>
    exact ⟨h.1, fun a ha => ih a (c - q) (h.2 a ha)⟩

theorem fitsCredit_seq (x : ι → σ) (p : Prog ι σ A) (k : A → Prog ι σ B)
    (c : ℕ) {Q : B → ℕ → Prop}
    (h : FitsCredit x (fun a c => FitsCredit x Q (k a) c) p c) :
    FitsCredit x Q (seqProg k p) c := by
  induction p generalizing c with
  | ret _ => exact h
  | call O q law hL a ih =>
    exact ⟨h.1, fun o ho => ih o (c - q) (h.2 o ho)⟩

/-- A branch-local ledger bounds the cost on all possible inputs and outcomes for which
that ledger is established, even if the syntactic worst-case cost is larger. -/
theorem cutoff_law_eq_of_fitsCredit [DecidableEq A] (x : ι → σ) (p : Prog ι σ A)
    (timeout : A) (c : ℕ) (g : A → ℕ → Prop)
    (h : FitsCredit x g p c) (out : A) :
    (p.cutoff timeout c).law x out = p.law x out := by
  induction p generalizing c with
  | ret _ => rfl
  | call O q law hL k ih =>
    have hq : q ≤ c := h.1
    simp only [Prog.cutoff, hq, ite_true, Prog.law_call]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : 0 < law x a
    · rw [ih a (c - q) (h.2 a ha)]
    · have hz : law x a = 0 := le_antisymm (le_of_not_gt ha) (hL.nonneg x a)
      simp [hz]

theorem runStages_fitsCredit (stage : ℕ → A → Prog ι σ A)
    (x : ι → σ) (credit : ℕ → A → ℕ → Prop)
    (hs : ∀ j a c, credit j a c → FitsCredit x (credit (j + 1)) (stage j a) c)
    (j k : ℕ) (a : A) (c : ℕ) (h : credit j a c) :
    FitsCredit x (credit (j + k)) (runStages stage j k a) c := by
  induction k generalizing j a c with
  | zero => simpa [runStages, FitsCredit] using h
  | succ k ih =>
    unfold runStages
    apply fitsCredit_seq
    refine fitsCredit_mono_post x (stage j a) c (hs j a c h) ?_
    intro b d hb
    have hi := ih (j + 1) b d hb
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

/-- A full sweep that has a bounded support-wise running cost and stagewise correctness
can be cut off at a single public budget without worsening its success probability. -/
theorem cutoff_runStages_failure_le [Fintype A] [DecidableEq A]
    (stage : ℕ → A → Prog ι σ A) (good : ℕ → A → Prop)
    (credit : ℕ → A → ℕ → Prop) (ε : ℕ → ℝ) (x : ι → σ) (timeout : A)
    (hε : ∀ j, 0 ≤ ε j)
    (hs : ∀ j a, good j a → failureMass x (stage j a) (good (j + 1)) ≤ ε j)
    (hc : ∀ j a c, credit j a c → FitsCredit x (credit (j + 1)) (stage j a) c)
    (j k : ℕ) (a : A) (c : ℕ) (hag : good j a) (hac : credit j a c) :
    ((runStages stage j k a).cutoff timeout c).budget ≤ c ∧
      failureMass x ((runStages stage j k a).cutoff timeout c) (good (j + k)) ≤
        ∑ t ∈ Finset.range k, ε (j + t) := by
  refine ⟨Prog.budget_cutoff_le _ _ _, ?_⟩
  have hf := runStages_fitsCredit stage x credit hc j k a c hac
  have hlo : ∀ o, ((runStages stage j k a).cutoff timeout c).law x o =
      (runStages stage j k a).law x o :=
    cutoff_law_eq_of_fitsCredit x _ timeout c _ hf
  have heq : failureMass x ((runStages stage j k a).cutoff timeout c) (good (j + k)) =
      failureMass x (runStages stage j k a) (good (j + k)) := by
    unfold failureMass
    simp_rw [hlo]
  rw [heq]
  exact runStages_failure_le stage good ε x hε hs j k a hag

end QuantumQueryProblems.MinimumSTCut.Upper
