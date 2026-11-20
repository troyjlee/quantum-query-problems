import QuantumQueryProblems.KDistinctness.Upper.Main
import QuantumQueryComplexity.Quantum.Relation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the search version

Finding `k` equal elements on the promise `KBounded k`, by a deterministic halving over `k + 1`
parts (formalization plan, "Search on the promise"): keep an index set `I` on which the restriction
is positive; split `I` into `k + 1` nearly equal parts; the certificate misses one of them, so
deleting some part keeps the restriction positive; test the `k + 1` deletions in order with the
promise decision algorithm of `theorem_8_kBounded` on the restriction (`Realizes.reindex`),
amplified to error `δ_t = 1/(3(k+1)(t+1)(t+2))` in round `t`; recurse on the first accepted one;
read the last `≤ k(k+1)` elements. Every branch returns an output (the empty set on failure). The
errors sum to at most `1/3`. While `|I| > k(k+1)`, every branch leaves at most `(1 − 1/(2(k+1)))|I|`
elements, so the cost is a geometric sum `O_k(n^β)`.

    searchBudget k n = ⌈C''_k n^β⌉,    C''_k = searchConst k = 2^40 (k + 1)^4 C_k.

The specialization `search_uniqueKEqual` has exactly the success notion of the lower bound
`Lower.theorem_6_16_std` (inputs over `Z_q` with exactly one `k`-subset of equal elements, output
valid when it is such a subset); it needs no `q ≥ n²`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

/-- **The constant of the search algorithm**, `C''_k = 2^40 (k + 1)^4 C_k`. -/
noncomputable def searchConst (k : ℕ) : ℝ := 2 ^ 40 * (k + 1 : ℝ) ^ 4 * dualConst k

/-- **The query budget of the search algorithm**, `⌈C''_k n^β⌉`. -/
noncomputable def searchBudget (k n : ℕ) : ℕ := ⌈searchConst k * (n : ℝ) ^ beta k⌉₊

/-- **Search on the promise**: for `k ≥ 2`, every `n` and every finite alphabet, one algorithm on a
finite workspace outputs `k` equal elements with probability at least `2/3` on every positive input
where every value occurs at most `k` times, with `⌈C''_k n^β⌉` value queries. -/
theorem search_kBounded {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) σ (Finset (Fin n)) W),
      ∀ x : Fin n → σ, KBounded k x → kdFun k x = true →
        2 / 3 ≤ successProbOn A (searchBudget k n) id (KEqualSet k) x := by
  sorry

/-- **Search for the unique `k`-subset over `Z_q`**: for `k ≥ 2`, every `n` and every `q ≥ 1`, one
algorithm finds the `k`-subset of equal elements with probability at least `2/3` on every input
with exactly one such subset, with `⌈C''_k n^β⌉` value queries. -/
theorem search_uniqueKEqual {k : ℕ} (hk : 2 ≤ k) (n q : ℕ) [NeZero q] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, Lower.IsUniqueKEqual k x →
        2 / 3 ≤ successProbOn A (searchBudget k n) id (Lower.IsKEqual k) x := by
  sorry

end QuantumQueryProblems.KDistinctness.Upper
