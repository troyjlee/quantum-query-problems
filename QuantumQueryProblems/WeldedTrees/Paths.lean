import QuantumQueryProblems.WeldedTrees.Distributions

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: entrance–exit walks

[WT26, Section 3.3, before Algorithm 3.9]. A candidate path is
`(z₀, α₁, z₁, …, α_m, z_m)` with `z₀ = 0`, the entrance label. Success is judged against the
hidden graph: each step must be an edge of the graph, and the last label must be the exit. These
input-dependent relations define success through the library's relational semantics
(`goodProb`); they are not readouts of the algorithm, and the output lists may be arbitrarily
long (no `Fintype` instance and no length bound is imposed on outputs).

Two output models:

* **Color-annotated** (the paper's): a list of steps `(αᵢ, zᵢ)`, valid if `F(zᵢ₋₁, αᵢ) = zᵢ` and
  `zᵢ ≠ zᵢ₋₁` (`IsColoredWalk`).
* **Labels only**: a list of labels `zᵢ`, valid if some color leads from `zᵢ₋₁` to `zᵢ ≠ zᵢ₋₁`
  (`IsWalk`). Forgetting the colors of a valid colored walk gives a valid walk, so a lower bound for
  label-only outputs implies the one for colored outputs.

Walks may repeat vertices: [WT26] takes the labels pairwise distinct "without loss of generality",
since loops are removed without queries; success for walks is the larger event, so the bounds for
walks are the stronger statements. A step `zᵢ ≠ zᵢ₋₁` excludes the fixed points of `F` (an invalid
vertex or a missing color), and labels are in `[0, M]`, so an address above `M` is never a step.

## Main definitions

* `IsColoredWalk F z p e`, `IsWalk F z p e`: walks from `z` to `e` along `F`.
-/

namespace QuantumQueryProblems.WeldedTrees

variable {n : ℕ}

/-- **A color-annotated walk** from `z` to `e` along the neighbor function `F`: each step `(α, z')`
has `F(z, α) = z' ≠ z`. -/
def IsColoredWalk (F : Label n → Color → Label n) : Label n → List (Color × Label n) → Label n →
    Prop
  | z, [], e => z = e
  | z, s :: p, e => F z s.1 = s.2 ∧ s.2 ≠ z ∧ IsColoredWalk F s.2 p e

instance decIsColoredWalk (F : Label n → Color → Label n) :
    ∀ z p e, Decidable (IsColoredWalk F z p e)
  | z, [], e => inferInstanceAs (Decidable (z = e))
  | z, s :: p, e =>
    have := decIsColoredWalk F s.2 p e
    inferInstanceAs (Decidable (F z s.1 = s.2 ∧ s.2 ≠ z ∧ IsColoredWalk F s.2 p e))

/-- **A walk** (labels only) from `z` to `e` along `F`: each step `z'` has `F(z, α) = z' ≠ z` for
some color `α`. -/
def IsWalk (F : Label n → Color → Label n) : Label n → List (Label n) → Label n → Prop
  | z, [], e => z = e
  | z, z' :: p, e => (∃ α, F z α = z') ∧ z' ≠ z ∧ IsWalk F z' p e

instance decIsWalk (F : Label n → Color → Label n) : ∀ z p e, Decidable (IsWalk F z p e)
  | z, [], e => inferInstanceAs (Decidable (z = e))
  | z, z' :: p, e =>
    have := decIsWalk F z' p e
    inferInstanceAs (Decidable ((∃ α, F z α = z') ∧ z' ≠ z ∧ IsWalk F z' p e))

end QuantumQueryProblems.WeldedTrees
