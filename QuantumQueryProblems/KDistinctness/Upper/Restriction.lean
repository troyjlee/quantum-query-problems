import QuantumQueryProblems.KDistinctness.Upper.Main

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the total function (Theorem 8)

[Bel12, Theorem 8 and the opening of Section 5]: k-distinctness on `n` elements, with no promise,
has bounded-error quantum query complexity `O(n^β)`. The paper reduces to a unique `k`-tuple by
random restriction, after Ambainis, with an unproved (and false) constant `1/2`; any constant
suffices. The formal route (formalization plan, "The total function"):

* sample `T ⊆ [n]` keeping each index independently with probability `p_i = 2^{−i}`,
  `1 ≤ i ≤ ⌈log₂ n⌉`, and run the promise decision algorithm (`theorem_8_kBounded`) on `x|_T` at
  error `δ_i = 2^{−i}/(3J)`, skipping draws with `|T| > p_i n + √(32·8^k p_i n)`; accept if any run
  accepts; repeat the sweep `J = ⌈64·8^k ln 3⌉` times; reject outright if `n < k`;
* a negative `x` has only negative `KBounded k` restrictions: false positives sum to at most `1/3`;
* a positive `x`: at the scale where `μ(p) = ∑_v C(c_v, k) p^k ∈ (2^{−k−1}, 1/2]`, the restriction
  is a positive `KBounded k` input with probability at least `8^{−k}/8` (independence across the
  classes of equal values), and the size cap fails with probability at most `8^{−k}/32`
  (Chebyshev); `J` sweeps miss with probability at most `1/3`.

    totalBudget k n = ⌈C'_k n^β⌉,    C'_k = totalConst k = 2^60 · 128^k · C_k.

The index type is any finite type (the construction runs on `Fin |T|` through an enumeration).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

/-- **The constant of the total-function algorithm**, `C'_k = 2^60 · 128^k · C_k`. -/
noncomputable def totalConst (k : ℕ) : ℝ := 2 ^ 60 * 128 ^ k * dualConst k

/-- **The query budget of the total-function algorithm**, `⌈C'_k n^β⌉`. -/
noncomputable def totalBudget (k n : ℕ) : ℕ := ⌈totalConst k * (n : ℝ) ^ beta k⌉₊

/-- **Theorem 8** [Bel12]: for `k ≥ 2`, every finite index type with `n` elements and every finite
alphabet, one algorithm on a finite workspace decides k-distinctness with error at most `1/3` on
every input, with `⌈C'_k n^β⌉` value queries. -/
theorem theorem_8 {k : ℕ} (hk : 2 ≤ k) (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ Bool W),
      ComputesWithErrorOn A (totalBudget k (Fintype.card ι)) (id : (ι → σ) → ι → σ) (kdFun k)
        (1 / 3) := by
  sorry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **Theorem 8** [Bel12], query complexity: `Q_{1/3}(kdFun k) ≤ ⌈C'_k n^β⌉`. -/
theorem theorem_8_boundedErrorQQuery {k : ℕ} (hk : 2 ≤ k) :
    boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) ≤ totalBudget k (Fintype.card ι) := by
  sorry

/-- **Theorem 8** [Bel12], query complexity with the ceiling absorbed: for `n ≥ 1`,
`Q_{1/3}(kdFun k) ≤ 2 C'_k n^β`. -/
theorem theorem_8_real {k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ Fintype.card ι) :
    (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ)
      ≤ 2 * totalConst k * (Fintype.card ι : ℝ) ^ beta k := by
  sorry

end QuantumQueryProblems.KDistinctness.Upper
