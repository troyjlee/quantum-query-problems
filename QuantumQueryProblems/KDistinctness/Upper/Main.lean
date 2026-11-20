import QuantumQueryProblems.KDistinctness.Upper.Feasibility
import QuantumQueryComplexity.Promise.HasDual
import QuantumQueryComplexity.Quantum.UniformHasDual

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the promise dual and the promise decision algorithm

[Bel12, Theorem 8, Section 6]. On the promise `KBounded k` (every value at most `k` times),
k-distinctness on `n` elements over any finite alphabet has a dual adversary solution of cost at
most `C_k n^β` (`hasDualOn_kBounded`), hence one algorithm with `⌊8192(1 + C_k n^β)⌋` value
queries and error at most `1/16` (`theorem_8_kBounded`), where

    β = β_k = (3·2^{k−2} − 1)/(2^k − 1),    C_k = dualConst k = (4k)^{4k²}.

**Constant.** The constant is explicit and generous: the stage costs of the formalization plan give
`O((2k)^{k² + 3k})` with the capped parameters `r_i = min(⌈n^{ρ_i}⌉, ⌊n/B⌋)`, `B = 4k ∑_i L_i`, and
the restriction of the cost-`2n` dual below `B`. `(4k)^{4k²}` is `2^{O(k² log k)}`, as the plan
requires (the stage-II branch count is already `2^{Θ(k²)}`), with a wide margin. The bound holds for
every `n`, including `n < B` and `n = 0`.

**Proof plan** (milestone KU3): the parameters and weights, the counting identities (C1)–(C4), the
stage costs and the exponent identities; `feasible` (KU2) through the arc-system dual (KU1); then
`exists_alg_of_hasDualOn` (moved to the library in KU1).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

/-- **The exponent** `β_k = (3·2^{k−2} − 1)/(2^k − 1)`, in the form of the lower bound
`Lower.theorem_6_16_std`. -/
noncomputable def beta (k : ℕ) : ℝ := (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)

/-- **The constant of the promise dual**, `C_k = (4k)^{4k²}`. -/
noncomputable def dualConst (k : ℕ) : ℝ := (4 * k : ℝ) ^ (4 * k ^ 2)

/-- **The query budget of the promise decision algorithm**, `⌊8192 (1 + C_k n^β)⌋`. -/
noncomputable def promiseBudget (k n : ℕ) : ℕ :=
  ⌊8192 * (1 + dualConst k * (n : ℝ) ^ beta k)⌋₊

/-- **The promise dual** [Bel12, Section 6]: for `k ≥ 2`, every `n` and every finite alphabet,
k-distinctness on the inputs where every value occurs at most `k` times has a dual adversary
solution of cost at most `C_k n^β`. -/
theorem hasDualOn_kBounded {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    HasDualOn (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ)
      (fun x => kdFun k x.1) (dualConst k * (n : ℝ) ^ beta k) := by
  sorry

/-- **Theorem 8 on the promise** [Bel12]: one algorithm on a finite workspace, chosen before the
input, decides k-distinctness with error at most `1/16` on every input where every value occurs at
most `k` times, with `⌊8192 (1 + C_k n^β)⌋` value queries. -/
theorem theorem_8_kBounded {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ]
    [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) σ Bool W),
      ComputesWithErrorOn A (promiseBudget k n)
        (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ) (fun x => kdFun k x.1)
        (1 / 16) := by
  sorry

/-- **Theorem 8 on the promise**, query complexity at error `1/3`:
`Q_{1/3} ≤ 8192 (1 + C_k n^β)`. -/
theorem qQueryOn_kBounded_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ]
    [DecidableEq σ] :
    (qQueryOn (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ)
        (fun x => kdFun k x.1) (1 / 3) : ℝ)
      ≤ 8192 * (1 + dualConst k * (n : ℝ) ^ beta k) := by
  sorry

end QuantumQueryProblems.KDistinctness.Upper
