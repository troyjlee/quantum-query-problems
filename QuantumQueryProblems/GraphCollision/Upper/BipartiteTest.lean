import QuantumQueryComplexity.Quantum.PromiseOr
import QuantumQueryProblems.GraphCollision.Upper.ListWalk

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The bipartite collision test

[CGKLPZ26, Lemma 2.8 and Algorithm 12]. Every edge of the known graph `G` joins the known sets
`A` and `B`, of sizes `a` and `b`. The test accepts every positive input and rejects every
negative input with at most `k` marked labels in `B`, each with error `ε`, using

    bipartiteBudget a b k ε = ⌈10¹² (√a + √b + (a² b k)^{1/6}) (1 + ln(a + b + 1)) (1 + ln(1/ε))⌉

queries (`exists_bipartiteTest`). The sets `A` and `B` need not be disjoint; labels outside
`A ∪ B` are isolated.

Construction (one base test of error at most `1/3`, then a majority vote):
* if `a = 0` or `b = 0` there is no edge: reject with no queries; otherwise `k' = min(k, b)`;
* estimate `r = |M ∩ B|` by `r̂` (`exists_count`, error `1/10`); reject if `r̂ = 0`, accept if
  `r̂ > 2k'`; on a negative input within the bound a good estimate has `r̂ ≤ 2r ≤ 2k'`;
* otherwise `s = min(r̂, max(1, ⌈(a r̂²/b)^{1/3}⌉))`, and the list walk (`exists_listWalk`) with
  `δ = 1/s`, `T = ⌈2√s⌉`, marked-mass bound `s/(3r̂)` (`listπ_marked_ge`),
  `K = ⌈log₉ ⌈3r̂/s⌉⌉`, and error `η` chosen so that `walkErr T K η = 1/30`;
* run the walk twice and accept if either run returns a configuration. On a positive input
  with a good estimate each run succeeds with probability at least `2/3 − 1/30`. On a negative
  input nothing is marked (`hasCollision_of_listMarked`), so each run returns a configuration
  with probability at most `1/30`;
* a majority of `12⌈log₂(1/ε)⌉` base tests reaches error `ε`.

The walk costs `O(s√(b/r̂) + √(r̂/s) (√s √(b/r̂) + √a))` up to the logarithmic precision factors;
the first and last terms balance at `(a² b r̂)^{1/6} ≤ (2a² b k)^{1/6}`, and the clamped choices
of `s` give `√b` and `√a`. A numerical evaluation of the exact budgets of the construction
(scratchpad `u2/budgets.py`) gives a base-test ratio of at most `1.2·10¹⁰` against
`(√a + √b + (a² b k)^{1/6})(1 + ln(a + b + 1))`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The budget of the bipartite test**:
`⌈10¹² (√a + √b + (a² b k)^{1/6}) (1 + ln(a + b + 1)) (1 + ln(1/ε))⌉`. -/
noncomputable def bipartiteBudget (a b k : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 12 * (Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6)) *
      (1 + Real.log (a + b + 1)) * (1 + Real.log (1 / ε))⌉₊

/-- **The bipartite collision test** [CGKLPZ26, Lemma 2.8]: if every edge of `G` joins `A` and
`B`, one algorithm with `bipartiteBudget |A| |B| k ε` queries accepts every positive input and
rejects every negative input with `|M ∩ B| ≤ k`, each with probability at least `1 − ε`. -/
theorem exists_bipartiteTest (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (bipartiteBudget A.card B.card k ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x ∧ (B ∩ marked x).card ≤ k)
        ε := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
