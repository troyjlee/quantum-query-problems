import QuantumQueryProblems.MinimumCut.Lower.CutClassification
import QuantumQueryProblems.MinimumCut.Lower.OrderedArray
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 29 and Corollary 31: the minimum-cut lower bounds

[AL, Theorem 29 and Corollary 31]. All bounds are for every finite workspace, every algorithm and
every query count `q` meeting the correctness hypothesis, with error at most `1/3`, in the
library's native value oracle; every weight is read in one query through an arbitrary code
`code : ℚ → C` to a finite alphabet.

**The reductions** (block size `b` with `4 ∣ b`, `1 ≤ τ < b`, `N = b²` entries of `M`). Every
query to `G_M`, in the ordered adjacency array or in the adjacency matrix, reads at most one entry
of `M` (`isLocal_orderedRead`, `isLocal_matrixRead`), so the adversary matrices of
`Counting.lean` apply to `G_M` with the same masked norms (`Transfer.lean`):

* **value** (`value_lower_of_isLocal`): on the promise `|M| = k ± 1`, `k = bτ/4`
  (`CountPromise`), `λ(G_M) = bτ/2` decides `|M| = k + 1` (`minCut_of_hw_succ`,
  `minCut_of_hw_pred`); with the counting matrix, `(1/36)·√((k+1)(N−k+1))/2 ≥ b√(bτ)/250`;
* **shore** (`shore_lower_of_isLocal`): on the same promise, a minimum-cut shore is `K` or its
  complement exactly when `|M| = k + 1` (`isMinShore_iff_of_hw_succ`,
  `isMinShore_iff_of_hw_pred`), which classical postprocessing tests;
* **edges** (`edges_lower_of_isLocal`): on the promise `|M| = k' = ⌊bτ/(4α)⌋ − 1`
  (`ApproxPromise`), with `α ≥ 1` and `bτ ≥ 16α`, the only `α`-approximate minimum cut is that of
  `L ∪ X ∪ Y` (`isApproxMinShore_iff_of_hw`), whose edges determine `M`
  (`edgeDecode_cutEdges_shoreLXY`); with the Johnson matrix, `k' ≥ bτ/(8α)` and
  `N − k' ≥ 3N/4`, `(7/1376)·√(k'(N−k')) ≥ b√(bτ/(α))/1000`.

**The paper's parameter** `n` with `1 ≤ τ < n`: the block size is `b = blockSize n`, the least
multiple of `4` that is at least `n`, so `n ≤ b < n + 4`; the graphs have `7b` vertices
(between `7n` and `7n + 21`) and at least `6n²` edges, with weights `1` and `τ`
(`theorem_29_family`).

**Endpoints.**

* Theorem 29 (ordered adjacency arrays): `n√(nτ)/250` queries for the value (`theorem_29_value`)
  and for a minimum-cut shore (`theorem_29_shore`), and `n√(nτ/α)/1000` queries for the edges of
  an `α`-approximate minimum cut, for `α ≥ 1` and `nτ ≥ 16α` (`theorem_29_edges`).
* Corollary 31, adjacency arrays (`corollary_31_array_*`): the same bounds for algorithms correct
  for every valid neighbour table, since the sorted table is one of them.
* The adjacency matrix: the same bounds directly (`matrix_*_lower`), a strengthening of the
  paper's matrix bounds, which lose a factor `log n` to binary search; the paper's form follows,
  with `L(n) = 1 + ln(n + 1)` (`corollary_31_matrix_*`).
* Query complexity of the value function in both models (`theorem_29_value_qQuery`,
  `matrix_value_qQuery`).

## Main definitions

* `blockSize n`, `CountPromise b τ`, `ApproxPromise b τ α`.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

open Finset QuantumQueryComplexity

/-- **The block size** for the paper's size parameter `n`: the least multiple of `4` that is at
least `n`. -/
def blockSize (n : ℕ) : ℕ := 4 * ((n + 3) / 4)

theorem blockSize_spec (n : ℕ) : n ≤ blockSize n ∧ blockSize n < n + 4 ∧ 4 ∣ blockSize n := by
  unfold blockSize
  refine ⟨by omega, by omega, dvd_mul_right _ _⟩

/-- **The promise of Theorem 29, parts 1 and 2**: `|M| = bτ/4 + 1` or `|M| = bτ/4 − 1`. -/
abbrev CountPromise (b τ : ℕ) :=
  {M : Fin b × Fin b → Bool // hw M = b * τ / 4 + 1 ∨ hw M = b * τ / 4 - 1}

/-- **The promise of Theorem 29, part 3**: `|M| = ⌊bτ/(4α)⌋ − 1`. -/
abbrev ApproxPromise (b τ : ℕ) (α : ℝ) :=
  {M : Fin b × Fin b → Bool // hw M = ⌊(b * τ : ℝ) / (4 * α)⌋₊ - 1}

variable {C : Type} [Fintype C] [DecidableEq C]
variable {W : Type} [Fintype W] [DecidableEq W]

/-! ## The reductions, for every local reading of `G_M` -/

section Reductions

variable {b τ : ℕ} {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {enc : (Fin b × Fin b → Bool) → ι → σ}

/-- **The value reduction** [AL, proof of Theorem 29]: for a reading `enc` of `G_M` that queries
one entry of `M` at a time, computing `λ(G_M)` on `|M| = bτ/4 ± 1` takes `b√(bτ)/250` queries. -/
theorem value_lower_of_isLocal (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b) (henc : IsLocal enc)
    (A : QAlg ι σ ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun M : CountPromise b τ => enc M.1)
      (fun M => minCut (hardGraph b τ M.1)) (1 / 3)) :
    (b : ℝ) * √(b * τ) / 250 ≤ q := by
  sorry

/-- **The shore reduction** [AL, proof of Theorem 29]: for a local reading `enc` of `G_M`,
returning a minimum-cut shore of `G_M` on `|M| = bτ/4 ± 1` takes `b√(bτ)/250` queries. -/
theorem shore_lower_of_isLocal (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b) (henc : IsLocal enc)
    (A : QAlg ι σ (Finset (Fin (7 * b))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun M : CountPromise b τ => enc M.1)
      (fun M S => IsMinShore (hardGraph b τ M.1) S) (1 / 3)) :
    (b : ℝ) * √(b * τ) / 250 ≤ q := by
  sorry

/-- **The edge reduction** [AL, proof of Theorem 29]: for `α ≥ 1`, `bτ ≥ 16α` and a local reading
`enc` of `G_M`, listing the edges of an `α`-approximate minimum cut of `G_M` on
`|M| = ⌊bτ/(4α)⌋ − 1` takes `b√(bτ/α)/1000` queries. -/
theorem edges_lower_of_isLocal (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b) {α : ℝ} (hα : 1 ≤ α)
    (hαb : 16 * α ≤ b * τ) (henc : IsLocal enc)
    (A : QAlg ι σ (Finset (Sym2 (Fin (7 * b)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun M : ApproxPromise b τ α => enc M.1)
      (fun M E => IsApproxCutEdges (hardGraph b τ M.1) α E) (1 / 3)) :
    (b : ℝ) * √(b * τ / α) / 1000 ≤ q := by
  sorry

end Reductions

/-! ## Theorem 29: ordered adjacency arrays -/

variable {n τ : ℕ}

/-- **The hard family of Theorem 29** [AL]: for `1 ≤ τ < n`, the graphs `G_M` with block size
`b = blockSize n` have `7b` vertices, between `7n` and `7n + 21`, at least `6n²` edges, and every
weight is `0`, `1` or `τ`. -/
theorem theorem_29_family (hτ : 1 ≤ τ) (hτn : τ < n) :
    7 * n ≤ 7 * blockSize n ∧ 7 * blockSize n < 7 * n + 28 ∧
      (∀ M, 6 * n ^ 2 ≤ (hardGraph (blockSize n) τ M).edges.card) ∧
      ∀ M u v, hardW (blockSize n) τ M u v = 0 ∨ hardW (blockSize n) τ M u v = 1 ∨
        hardW (blockSize n) τ M u v = τ := by
  sorry

/-- **Theorem 29, part 1** [AL]: for `1 ≤ τ < n`, computing the minimum cut value of the hard
graphs `G_M` (`|M| = bτ/4 ± 1`) with error at most `1/3` in the ordered adjacency array model
takes `n√(nτ)/250` queries. -/
theorem theorem_29_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  sorry

/-- **Theorem 29, part 2** [AL]: for `1 ≤ τ < n`, returning a minimum-cut shore (either
orientation) of the hard graphs with error at most `1/3` in the ordered adjacency array model
takes `n√(nτ)/250` queries. -/
theorem theorem_29_shore (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  sorry

/-- **Theorem 29, part 3** [AL]: for `1 ≤ τ < n`, `α ≥ 1` and `nτ ≥ 16α`, listing the edges of
an `α`-approximate minimum cut of the hard graphs (`|M| = ⌊bτ/(4α)⌋ − 1`) with error at most
`1/3` in the ordered adjacency array model takes `n√(nτ/α)/1000` queries. -/
theorem theorem_29_edges (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q := by
  sorry

/-- **Theorem 29, part 1, query complexity**: `Q_{1/3} ≥ n√(nτ)/250` for the minimum cut value of
the hard graphs in the ordered adjacency array model. -/
theorem theorem_29_value_qQuery (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C) :
    (n : ℝ) * √(n * τ) / 250 ≤
      boundedErrorQQueryOn
        (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) := by
  sorry

/-! ## Corollary 31: adjacency arrays -/

/-- **Corollary 31, part 1, adjacency arrays** [AL]: computing the minimum cut value of the hard
graphs for every valid neighbour table takes `n√(nτ)/250` queries. -/
theorem corollary_31_array_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ∀ nb : CountPromise (blockSize n) τ → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      ComputesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  sorry

/-- **Corollary 31, part 2, adjacency arrays** [AL]: returning a minimum-cut shore of the hard
graphs for every valid neighbour table takes `n√(nτ)/250` queries. -/
theorem corollary_31_array_shore (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : ∀ nb : CountPromise (blockSize n) τ → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      SolvesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  sorry

/-- **Corollary 31, part 3, adjacency arrays** [AL]: for `α ≥ 1` and `nτ ≥ 16α`, listing the
edges of an `α`-approximate minimum cut of the hard graphs for every valid neighbour table takes
`n√(nτ/α)/1000` queries. -/
theorem corollary_31_array_edges (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : ∀ nb : ApproxPromise (blockSize n) τ α → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      SolvesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q := by
  sorry

/-! ## The adjacency matrix -/

/-- **The value in the adjacency matrix model**: computing the minimum cut value of the hard
graphs takes `n√(nτ)/250` queries, without the paper's `log n` loss. -/
theorem matrix_value_lower (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  sorry

/-- **A shore in the adjacency matrix model**: returning a minimum-cut shore of the hard graphs
takes `n√(nτ)/250` queries. -/
theorem matrix_shore_lower (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  sorry

/-- **Approximate cut edges in the adjacency matrix model**: for `α ≥ 1` and `nτ ≥ 16α`, listing
the edges of an `α`-approximate minimum cut of the hard graphs takes `n√(nτ/α)/1000` queries. -/
theorem matrix_edges_lower (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q := by
  sorry

/-- **The value in the adjacency matrix model, query complexity**: `Q_{1/3} ≥ n√(nτ)/250` when
the code tells weight `0` from weight `τ`. -/
theorem matrix_value_qQuery (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (hcode : code 0 ≠ code τ) :
    (n : ℝ) * √(n * τ) / 250 ≤
      boundedErrorQQueryOn
        (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) := by
  sorry

/-- **Corollary 31, part 1, adjacency matrix, as stated** [AL]: `n√(nτ)/(250 L(n))` queries, with
`L(n) = 1 + ln(n + 1)`; implied by `matrix_value_lower`. -/
theorem corollary_31_matrix_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (250 * (1 + Real.log (n + 1))) ≤ q := by
  sorry

/-- **Corollary 31, part 2, adjacency matrix, as stated** [AL]: `n√(nτ)/(250 L(n))` queries;
implied by `matrix_shore_lower`. -/
theorem corollary_31_matrix_shore (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (250 * (1 + Real.log (n + 1))) ≤ q := by
  sorry

/-- **Corollary 31, part 3, adjacency matrix, as stated** [AL]: `n√(nτ/α)/(1000 L(n))` queries;
implied by `matrix_edges_lower`. -/
theorem corollary_31_matrix_edges (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / (1000 * (1 + Real.log (n + 1))) ≤ q := by
  sorry

end QuantumQueryProblems.MinimumCut.Lower
