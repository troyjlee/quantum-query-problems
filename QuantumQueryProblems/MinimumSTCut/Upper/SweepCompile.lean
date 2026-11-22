import QuantumQueryProblems.MinimumSTCut.Upper.SweepCredit
import QuantumQueryComplexity.Quantum.Relation

set_option linter.style.header false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Compile a bounded finite program to a relational query endpoint
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open QuantumQueryComplexity

variable {ι σ O X : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
variable [Fintype X]

/-- The probability of a successful output is the complement of program failure. -/
theorem sum_law_good_eq (x : ι → σ) (p : Prog ι σ O) (good : O → Prop)
    [DecidablePred good] :
    (∑ o, if good o then p.law x o else 0) = 1 - failureMass x p good := by
  classical
  have H : (∑ o, if good o then p.law x o else 0) + failureMass x p good = 1 := by
    unfold failureMass
    rw [← Finset.sum_add_distrib, ← p.sum_law x]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases ho : good o <;> simp [ho]
  linarith

/-- One uniformly chosen quantum algorithm realizes the program's relation on the
whole promise family at the public budget. -/
theorem exists_relational_alg_of_prog
    (p : Prog ι σ O) (C : ℕ) (hp : p.budget ≤ C)
    (read : X → ι → σ) (Good : X → O → Prop) [∀ x, DecidablePred (Good x)]
    (ε : ℝ) (herr : ∀ x, failureMass (read x) p (Good x) ≤ ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      SolvesWithErrorOn A C read Good ε := by
  obtain ⟨W, hW, hEq, A, hA⟩ := p.realizes
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
  refine ⟨CtrlWork ι W, inferInstance, inferInstance, padAlg A p.budget k, ?_⟩
  intro x
  have he (o : O) :
      (padAlg A p.budget k).prob (read x) C o = p.law (read x) o := by
    rw [hk, padAlg_prob]
    exact hA _ _
  unfold successProbOn
  rw [goodProb_eq_sum]
  change 1 - ε ≤ ∑ o, if Good x o then (padAlg A p.budget k).prob (read x) C o else 0
  simp only [he]
  rw [sum_law_good_eq]
  linarith [herr x]

end QuantumQueryProblems.MinimumSTCut.Upper
