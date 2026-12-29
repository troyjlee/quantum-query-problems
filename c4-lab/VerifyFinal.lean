import QuantumQueryProblems.FourCycle.PlainEndpoints
import QuantumQueryProblems.FourCycle.Improved.Main
set_option autoImplicit false
namespace C4IndependentCheck
open QuantumQueryComplexity QuantumQueryComplexity.Plain
open QuantumQueryProblems.FourCycle.Plain QuantumQueryProblems.FourCycle.Lower

theorem check_promised_13_12 :
  ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      PlainComputesWithErrorOn A t
        (fun x : PromisedBip (N / 2) (N - N / 2) =>
          offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
        (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
        (1 / 3) →
      c * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ (t : ℝ) :=
  _root_.QuantumQueryProblems.FourCycle.Improved.promised_13_12

#print axioms check_promised_13_12
theorem check_detection_13_12 :
  ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      PlainComputesWithErrorOn A t offRead
        (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3) →
      c * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ (t : ℝ) :=
  _root_.QuantumQueryProblems.FourCycle.Improved.detection_13_12

#print axioms check_detection_13_12

end C4IndependentCheck
