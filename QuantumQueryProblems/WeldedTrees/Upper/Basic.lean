import QuantumQueryProblems.WeldedTrees.Paths

set_option linter.style.header false

/-!
# Welded trees upper bounds: shortest walks

The success notion of the pathfinding upper bound (`Upper/Main.lean`): a shortest walk from the
entrance to the exit. It is kept in its own module so that the layered-graph facts of milestone UB3
(`Upper/Layers.lean`, the distance `2n + 1`) and the endpoints can both import it.

## Main definitions

* `IsShortestWalk F z p e`: `p` is a walk from `z` to `e` no longer than any other.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryProblems.WeldedTrees

variable {n : ℕ}

/-- **A shortest walk** from `z` to `e` along `F`: a walk (`IsWalk`, label-only, the start omitted)
that is no longer than any walk from `z` to `e`. -/
def IsShortestWalk (F : Label n → Color → Label n) (z : Label n) (p : List (Label n))
    (e : Label n) : Prop :=
  IsWalk F z p e ∧ ∀ p' : List (Label n), IsWalk F z p' e → p.length ≤ p'.length

/-- A shortest walk is a walk. -/
theorem IsShortestWalk.isWalk {F : Label n → Color → Label n} {z e : Label n}
    {p : List (Label n)} (h : IsShortestWalk F z p e) : IsWalk F z p e :=
  h.1

end QuantumQueryProblems.WeldedTrees.Upper
