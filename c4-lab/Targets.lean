import QuantumQueryProblems.FourCycle.PlainEndpoints

/-!
# Independent specifications for the proposed bound

A definition of a proposition is not a proof. The only theorem in this file is a
conditional reduction. Keep the specifications separate from the proof modules.
At the finish, independently restate the expanded goals in the endpoint audit.
-/
set_option autoImplicit false
namespace QuantumQueryProblems.FourCycle.Improved
open QuantumQueryComplexity QuantumQueryComplexity.Plain
open QuantumQueryProblems.FourCycle.Plain QuantumQueryProblems.FourCycle.Lower

/-- Goal on unrestricted graphs with the standard XOR oracle on distinct pairs. -/
def GeneralGoal : Prop :=
  ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      PlainComputesWithErrorOn A t offRead
        (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3) →
      c * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ (t : ℝ)

/-- Stronger goal on the same oracle restricted to the public bipartite promise. -/
def PromisedGoal : Prop :=
  ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      PlainComputesWithErrorOn A t
        (fun x : PromisedBip (N / 2) (N - N / 2) =>
          offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
        (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
        (1 / 3) →
      c * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ (t : ℝ)

/-- The promised bound would imply the unrestricted bound at the same constants. -/
theorem general_of_promised (hp : PromisedGoal) : GeneralGoal := by
  obtain ⟨c, n₀, hc, hn, h⟩ := hp
  refine ⟨c, n₀, hc, hn, ?_⟩
  intro N hN W instW decW A t ht
  apply h N hN W A t
  intro x
  exact ht (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)

end QuantumQueryProblems.FourCycle.Improved
