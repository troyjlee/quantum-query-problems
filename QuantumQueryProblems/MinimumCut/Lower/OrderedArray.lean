import QuantumQueryProblems.MinimumCut.Lower.HardGraph
import QuantumQueryProblems.MinimumCut.Lower.Transfer

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Each query to the hard graph reads at most one bit of `M`

[AL, end of the proof of Theorem 29, Figures 5 and 6]. For `τ ≥ 1`, every query to the ordered
adjacency array of `G_M` is answered by a function of at most one entry of `M`
(`isLocal_orderedRead`):

* degree queries do not depend on `M` (`deg_hardGraph_eq`);
* the lists of `L`, `R` and `K` do not depend on `M`;
* in the list of `xᵢ`, the neighbours in the group `{x_ℓ, y_ℓ, a_ℓ, b_ℓ}` (labels `4ℓ, …, 4ℓ+3`)
  are `x_ℓ` (for `ℓ ≠ i`) and one of `y_ℓ`, `a_ℓ`, chosen by `M(i, ℓ)`; as `y_ℓ` and `a_ℓ` have
  consecutive labels, every slot holds a fixed vertex or one of `y_ℓ`, `a_ℓ`, with its weight
  `τ` or `1`, according to the single bit `M(i, ℓ)`. The lists of `bᵢ` (bits `M(i, ℓ)`) are
  alike;
* in the list of `yⱼ`, the group `ℓ` contributes `x_ℓ, y_ℓ` if `M(ℓ, j) = 0` and `y_ℓ, b_ℓ` if
  `M(ℓ, j) = 1`; both slots depend only on `M(ℓ, j)` (the two-position rearrangement of
  Figure 6). The lists of `aⱼ` are alike.

The adjacency matrix of `G_M` is local as well (`isLocal_matrixRead`): the weight of each pair is
a constant or depends on one entry of `M`. This gives the matrix lower bound directly, without the
paper's binary search in the ordered arrays [AL, Section 6.1] and its `log n` loss.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

variable {b τ : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- **One query to `M` per ordered-array query** [AL, proof of Theorem 29]: for `τ ≥ 1`, every
query to the ordered adjacency array of `G_M` reads at most one entry of `M`. -/
theorem isLocal_orderedRead (hb : 0 < b) (hτ : 1 ≤ τ) (code : ℚ → C) :
    IsLocal fun M : Fin b × Fin b → Bool => orderedRead code (hardGraph b τ M) := by
  sorry

/-- **One query to `M` per adjacency-matrix query**: every pair's weight in `G_M` is a constant
or a function of one entry of `M`. -/
theorem isLocal_matrixRead (hb : 0 < b) (code : ℚ → C) :
    IsLocal fun M : Fin b × Fin b → Bool => matrixRead code (hardGraph b τ M) := by
  sorry

end QuantumQueryProblems.MinimumCut.Lower
