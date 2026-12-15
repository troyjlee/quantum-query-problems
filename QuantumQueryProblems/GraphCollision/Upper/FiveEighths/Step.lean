import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Children
import QuantumQueryProblems.GraphCollision.Upper.Partition

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A single round of the marked-volume recursion
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V]

abbrev StepOutput (V : Type) := Option (SimpleGraph V × SimpleGraph V)

def StepInput (G : SimpleGraph V) (A B : Finset V) (U W : ℝ) (x : V → Bool) : Prop :=
  Thin G A B x ∧ (¬HasCollision G x → volume G A x ≤ U ∧ volume G B x ≤ W)

/-- In the first child the row cap drops. In the second child the column cap drops.
The factor c allows for the sum over a partition. -/
def StepGood (G : SimpleGraph V) (A B : Finset V) (P U W c : ℝ)
    (x : V → Bool) : StepOutput V → Prop
  | none => HasCollision G x
  | some (F,H) => F ≤ G ∧ H ≤ G ∧
    (¬HasCollision G x → volume F A x ≤ c * U / P ^ 10 ∧ volume F B x ≤ c * W ∧
      volume H A x ≤ c * U ∧ volume H B x ≤ c * W / P ^ 10) ∧
    (HasCollision G x → HasCollision F x ∨ HasCollision H x)

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
