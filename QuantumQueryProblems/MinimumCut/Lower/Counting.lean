import QuantumQueryComplexity.Quantum.LowerBound.Rect
import QuantumQueryComplexity.Quantum.Plurality

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact counting and support recovery

[AL, Theorem 27 and Lemma 28]. Inputs are Boolean strings `x : U → Bool` on a finite set `U` of
`N` coordinates, read by the library's native value oracle; `|x|` is the Hamming weight (`hw`)
and `ones x` the support. Both results are proved here with the general adversary bound, for
explicit adversary matrices, rather than through the cited results:

* **Theorem 27** [NW99, Corollary 1.2]: deciding `|x| = k + 1` versus `|x| = k − 1`, with
  `1 ≤ k` and `2k + 1 ≤ N`, takes `√(Nk)/102` queries at error `1/3` (`theorem_27`).
* **Lemma 28** (optimality of Grover search [BBHT98]): on inputs with `|x| = k`, outputting the
  support takes `√(Nk)/278` queries at error `1/3` (`lemma_28`), for `1 ≤ k ≤ N/2`.

The paper states Lemma 28 for every `k`; it fails at `k = N`, where the support is known without
queries, and the range `k ≤ N/2` suffices for [AL, Theorem 29].

**The counting matrix** (`countGamma`): rows are the `(k+1)`-subsets, columns the
`(k−1)`-subsets, with entry `1` when the column is contained in the row. Each row has
`binom(k+1, 2)` and each column `binom(N−k+1, 2)` nonzero entries, so the uniform vectors give
`‖Γ‖ ≥ √(binom(k+1,2) binom(N−k+1,2))` (`countGamma_norm_ge`). The entries kept by the mask of
a coordinate `u` have `u ∈ S \ T`; there are `k` of them in each row and `N − k` in each column,
so `‖Γ ∘ Δ_u‖ ≤ √(k(N−k))` (`countGamma_mask_le`). The ratio is `√((k+1)(N−k+1))/2`.

**The Johnson matrix** (`johnsonGamma`): on the `k`-subsets, entry `1` when the two subsets
differ by exchanging one element. It is `k(N−k)`-regular, so `‖Γ‖ ≥ k(N−k)`
(`johnsonGamma_norm_ge`), and the mask of `u` joins the subsets containing `u` to those not
containing it with degrees `N − k` and `k`, so `‖Γ ∘ Δ_u‖ ≤ √(k(N−k))`
(`johnsonGamma_mask_le`). The output is the subset itself, a function with `|O|` large; the
library's general-output bound (`Plurality.lean`, constant `7/1376`) applies.

These matrices are also used directly, through readings that query one bit at a time
(`Transfer.lean`), in the minimum-cut lower bounds.

## Main definitions

* `hw x`, `ones x`, `ind S`.
* `Sub U j`: the `j`-subsets of `U`; `subRead j`: their indicator strings.
* `countGamma U k`, `johnsonGamma U k`.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

open Finset QuantumQueryComplexity
open scoped Matrix Matrix.Norms.L2Operator

variable {U : Type} [Fintype U] [DecidableEq U]

/-- The support `{u | x u = true}` of a Boolean string. -/
def ones (x : U → Bool) : Finset U := univ.filter fun u => x u = true

/-- **The Hamming weight** `|x|`. -/
def hw (x : U → Bool) : ℕ := (ones x).card

/-- The indicator string of a set. -/
def ind (S : Finset U) : U → Bool := fun u => decide (u ∈ S)

/-- The `j`-subsets of `U`, i.e. the supports of the strings of weight `j`. -/
abbrev Sub (U : Type) [Fintype U] [DecidableEq U] (j : ℕ) := {S : Finset U // S.card = j}

/-- The indicator strings of the `j`-subsets. -/
def subRead (j : ℕ) : Sub U j → U → Bool := fun S => ind S.1

/-! ## Exact counting -/

/-- **The counting adversary matrix**: entry `1` at `(S, T)` when the `(k−1)`-subset `T` is
contained in the `(k+1)`-subset `S`. -/
def countGamma (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) :
    Matrix (Sub U (k + 1)) (Sub U (k - 1)) ℝ :=
  Matrix.of fun S T => if T.1 ⊆ S.1 then 1 else 0

/-- **The norm of the counting matrix**: `‖Γ‖ ≥ √(binom(k+1, 2) binom(N−k+1, 2))`, from its row
and column counts. -/
theorem countGamma_norm_ge {k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 ≤ Fintype.card U) :
    √(((k + 1).choose 2 : ℝ) * ((Fintype.card U - k + 1).choose 2 : ℝ)) ≤ ‖countGamma U k‖ := by
  sorry

/-- **The masked norms of the counting matrix**: `‖Γ ∘ Δ_u‖ ≤ √(k(N−k))` for every coordinate
`u`. -/
theorem countGamma_mask_le {k : ℕ} (hk : 1 ≤ k) (u : U) :
    ‖countGamma U k ⊙ rectDOn (subRead (k + 1)) (subRead (k - 1)) u‖
      ≤ √((k : ℝ) * (Fintype.card U - k)) := by
  sorry

/-- **Theorem 27** [AL; NW99, Corollary 1.2]: for `1 ≤ k` and `2k + 1 ≤ N`, every algorithm, on
every finite workspace, that decides `|x| = k + 1` versus `|x| = k − 1` with error at most `1/3`
in `q` queries has `√(Nk)/102 ≤ q`. -/
theorem theorem_27 {k : ℕ} (hk : 1 ≤ k) (hN : 2 * k + 1 ≤ Fintype.card U)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg U Bool Bool W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun x : {x : U → Bool // hw x = k + 1 ∨ hw x = k - 1} => x.1)
      (fun x => decide (hw x.1 = k + 1)) (1 / 3)) :
    √((Fintype.card U : ℝ) * k) / 102 ≤ q := by
  sorry

/-! ## Support recovery -/

/-- **The Johnson adversary matrix**: entry `1` at `(S, T)` when the `k`-subsets `S` and `T`
differ by exchanging one element (`|S \ T| = 1`). -/
def johnsonGamma (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) : Matrix (Sub U k) (Sub U k) ℝ :=
  Matrix.of fun S T => if (S.1 \ T.1).card = 1 then 1 else 0

/-- The Johnson matrix is an adversary matrix for outputting the support: it is symmetric and
vanishes on the diagonal. -/
theorem isAdvMatrixOn_johnsonGamma (k : ℕ) :
    IsAdvMatrixOn (fun S : Sub U k => S.1) (johnsonGamma U k) := by
  sorry

/-- **The norm of the Johnson matrix**: `‖Γ‖ ≥ k(N−k)`. -/
theorem johnsonGamma_norm_ge (k : ℕ) :
    (k : ℝ) * (Fintype.card U - k) ≤ ‖johnsonGamma U k‖ := by
  sorry

/-- **The masked norms of the Johnson matrix**: `‖Γ ∘ Δ_u‖ ≤ √(k(N−k))` for every coordinate `u`. -/
theorem johnsonGamma_mask_le (k : ℕ) (u : U) :
    ‖johnsonGamma U k ⊙ advDOn (subRead k) u‖ ≤ √((k : ℝ) * (Fintype.card U - k)) := by
  sorry

/-- **Lemma 28** [AL; BBHT98]: for `1 ≤ k ≤ N/2`, every algorithm, on every finite workspace,
that outputs the support of every input of weight `k` with error at most `1/3` in `q` queries
has `√(Nk)/278 ≤ q`. -/
theorem lemma_28 {k : ℕ} (hk : 1 ≤ k) (hkN : 2 * k ≤ Fintype.card U)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg U Bool (Finset U) W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun x : {x : U → Bool // hw x = k} => x.1)
      (fun x => ones x.1) (1 / 3)) :
    √((Fintype.card U : ℝ) * k) / 278 ≤ q := by
  sorry

end QuantumQueryProblems.MinimumCut.Lower
