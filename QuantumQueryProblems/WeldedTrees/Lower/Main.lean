import QuantumQueryProblems.WeldedTrees.Paths

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: the pathfinding lower bound

[WT26, Theorem 4.1, Theorem 1.1]. An algorithm is a library `QAlg` on an arbitrary finite
workspace `W`, with input-independent initial state, unitaries and readout, run with `q` word-XOR
queries to the welded trees oracle (`wordState`, `oracleInput σ`). Its readout is a list: steps
`(α, z)` for color-annotated outputs, labels for label-only outputs, of any length. The hard
distribution `D_sing n ℓ` is fixed before the algorithm; the algorithm may depend on the public
parameters `n`, `ℓ` (and so on the construction of the distribution), not on `σ`. Success is the
relational event that the output is a walk from the entrance `0` to the exit in the hidden graph
(`IsColoredWalk`, `IsWalk`), averaged over `σ ∼ D_sing n ℓ` (`avgWordSuccessProb`).

With `N = 2^n`, `N_ℓ = 2^{n−ℓ}`, `ε_ℓ = 2^{−ℓ}`, even `n ≥ 16`, `2 ≤ ℓ ≤ n − 4` and `q ≥ 1`:

* `theorem_4_1` [WT26, Theorem 4.1]: one constant `C` such that the success probability of
  color-annotated outputs is at most `C (q/N_ℓ + q² ε_ℓ + n q³/N)`.
* `theorem_4_1_labels`: the same bound for label-only outputs (the stronger statement).
* `theorem_1_1` [WT26, Theorem 1.1]: with `ℓ = ⌊2n/3⌋`, the success probability is at most
  `C (q/2^{n/3} + n q³/2^n)` (label-only outputs).
* `query_lower_bound`: success at least `2/3` under `D_sing n ⌊2n/3⌋` needs
  `q ≥ c (2^n/(n + 1))^{1/3}`.
* `query_lower_bound_worstCase`: an algorithm that finds an entrance–exit walk with probability at
  least `2/3` on every valid labelled welded trees graph of height `n` (`IsWeldedTrees`, entrance
  `0`) makes at least `c (2^n/(n + 1))^{1/3}` queries.

The constants are existential, as in the paper; explicit numerical constants are to be added once
the imported estimates fix them (milestone WT8). The heights are even, as in the paper. The
oracle is the paper's word-XOR neighbor oracle, one query per full answer word; value-oracle and
adjacency-list corollaries are to be added through proved simulations.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

/-- **Theorem 4.1** [WT26]: for one absolute constant `C`, every algorithm on every finite
workspace making `q ≥ 1` queries outputs a color-annotated entrance–exit walk with average
probability at most `C (q/N_ℓ + q² ε_ℓ + n q³/N)` over `σ ∼ D_sing n ℓ`. -/
theorem theorem_4_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n ℓ : ℕ, Even n → 16 ≤ n → 2 ≤ ℓ → ℓ ≤ n - 4 →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n ℓ) A q oracleInput
            (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-- **Theorem 4.1 for label-only outputs**: the same bound when the algorithm outputs only the
labels of the walk. -/
theorem theorem_4_1_labels :
    ∃ C : ℝ, 0 < C ∧ ∀ n ℓ : ℕ, Even n → 16 ≤ n → 2 ≤ ℓ → ℓ ≤ n - 4 →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n ℓ) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-- **Theorem 1.1** [WT26]: with `ℓ = ⌊2n/3⌋`, the probability of outputting an entrance–exit walk
is at most `C (q/2^{n/3} + n q³/2^n)`. -/
theorem theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-- **Constant success needs `Ω((N/(n + 1))^{1/3})` queries** [WT26, Theorem 4.1]: success at
least `2/3` on average over `D_sing n ⌊2n/3⌋` forces `q ≥ c (2^n/(n + 1))^{1/3}`. -/
theorem query_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        2 / 3 ≤ avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  sorry

/-- **The worst case** [WT26, after Theorem 4.1]: an algorithm that outputs an entrance–exit walk
with probability at least `2/3` on every valid labelled welded trees graph of height `n` with
entrance `0` makes at least `c (2^n/(n + 1))^{1/3}` queries. -/
theorem query_lower_bound_worstCase :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
          2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  sorry

end QuantumQueryProblems.WeldedTrees
