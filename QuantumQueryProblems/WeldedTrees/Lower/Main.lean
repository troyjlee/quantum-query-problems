import QuantumQueryProblems.WeldedTrees.Lower.Assembly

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

The constants are existential, as in the paper. Each existential endpoint follows from a version
with an explicit constant (milestone WT8), assembled in `Lower/Assembly.lean` [WT26, Section 4.5]:

| Endpoint | Constant |
|---|---|
| `theorem_4_1_explicit` | `C = 10¹²` |
| `theorem_4_1_labels_explicit` | `C = 2 · 10¹⁵` |
| `theorem_1_1_explicit` | `C = 6 · 10¹⁵` |
| `query_lower_bound_explicit`, `query_lower_bound_worstCase_explicit` | `c = 1/(18 · 10¹⁵)` |

The explicit versions hold for every height `n ≥ 16`; the existential endpoints keep the paper's
restriction to even heights. The constants come from the imported estimates as follows.
* Theorem 4.1: under (49), `4 · 2 · 10¹⁰ (q² ε_ℓ + 6 n q³/N) + 2400 (2q + 1)/N_ℓ + 32 n (7q + 3)²/N`
  (`coloredSuccess_le_of_eq49`), at most `10¹²` times the bound for `q ≥ 1`; without (49) the bound
  is at least `1` (`one_le_bound_of_not_eq49`).
* Label-only outputs: short walks are recolored, and Theorem 4.1 applies at `7q + 3 ≤ 10q` queries
  (`10¹² · 1000 = 10¹⁵`); long outputs add `800 (2q + 1)/N + 32 n (7q + 3)²/N ≤ 2400 q/N_ℓ +
  3200 n q³/N` (`labelSuccess_long_le`); if `4 (4q + 5) > M` then `n q³/N ≥ 1`.
* Theorem 1.1: `ℓ = ⌊2n/3⌋` costs a factor `3` (`bound_4_1_le_bound_1_1`).
* The query bound: `c = 1/(3C)` for Theorem 1.1's `C` (`queries_ge_of_two_thirds_le`); the worst
  case through the average over `D_sing` (`twoThirds_le_avg_of_worstCase`).

The oracle is the paper's word-XOR neighbor oracle, one query per full answer word; value-oracle
and adjacency-list corollaries are to be added through proved simulations.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {n ℓ : ℕ}

/-! ### Explicit constants -/

/-- **Theorem 4.1 with `C = 10¹²`** [WT26]: every algorithm on every finite workspace making
`q ≥ 1` queries outputs a color-annotated entrance–exit walk with average probability at most
`10¹² (q/N_ℓ + q² ε_ℓ + n q³/N)` over `σ ∼ D_sing n ℓ`, for every `n ≥ 16` and `2 ≤ ℓ ≤ n − 4`. -/
theorem theorem_4_1_explicit (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput
        (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      10 ^ 12 * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-- **Theorem 4.1 for label-only outputs with `C = 2 · 10¹⁵`**. -/
theorem theorem_4_1_labels_explicit (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      2 * 10 ^ 15 * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-- **Theorem 1.1 with `C = 6 · 10¹⁵`** [WT26]: with `ℓ = ⌊2n/3⌋`, the probability of outputting an
entrance–exit walk is at most `6 · 10¹⁵ (q/2^{n/3} + n q³/2^n)`, for every `n ≥ 16`. -/
theorem theorem_1_1_explicit (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      6 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-- **Constant success needs `(2^n/(n + 1))^{1/3}/(18 · 10¹⁵)` queries**: success at least `2/3`
on average over `D_sing n ⌊2n/3⌋`, for every `n ≥ 16`. -/
theorem query_lower_bound_explicit (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : 2 / 3 ≤ avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
      (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ))) :
    1 / (18 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  sorry

/-- **The worst case with `c = 1/(18 · 10¹⁵)`**: an algorithm that outputs an entrance–exit walk
with probability at least `2/3` on every valid labelled welded trees graph of height `n ≥ 16` with
entrance `0` makes at least `(2^n/(n + 1))^{1/3}/(18 · 10¹⁵)` queries. -/
theorem query_lower_bound_worstCase_explicit (hn : 16 ≤ n) (W : Type) [Fintype W]
    [DecidableEq W] (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) :
    1 / (18 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  sorry

/-! ### The endpoints -/

/-- **Theorem 4.1** [WT26]: for one absolute constant `C`, every algorithm on every finite
workspace making `q ≥ 1` queries outputs a color-annotated entrance–exit walk with average
probability at most `C (q/N_ℓ + q² ε_ℓ + n q³/N)` over `σ ∼ D_sing n ℓ`. -/
theorem theorem_4_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n ℓ : ℕ, Even n → 16 ≤ n → 2 ≤ ℓ → ℓ ≤ n - 4 →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n ℓ) A q oracleInput
            (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  ⟨10 ^ 12, by norm_num, fun n ℓ _ hn hℓ2 hℓn W _ _ A q hq =>
    theorem_4_1_explicit hn hℓ2 hℓn W A hq⟩

/-- **Theorem 4.1 for label-only outputs**: the same bound when the algorithm outputs only the
labels of the walk. -/
theorem theorem_4_1_labels :
    ∃ C : ℝ, 0 < C ∧ ∀ n ℓ : ℕ, Even n → 16 ≤ n → 2 ≤ ℓ → ℓ ≤ n - 4 →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n ℓ) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  ⟨2 * 10 ^ 15, by norm_num, fun n ℓ _ hn hℓ2 hℓn W _ _ A q hq =>
    theorem_4_1_labels_explicit hn hℓ2 hℓn W A hq⟩

/-- **Theorem 1.1** [WT26]: with `ℓ = ⌊2n/3⌋`, the probability of outputting an entrance–exit walk
is at most `C (q/2^{n/3} + n q³/2^n)`. -/
theorem theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  ⟨6 * 10 ^ 15, by norm_num, fun n _ hn W _ _ A q hq => theorem_1_1_explicit hn W A hq⟩

/-- **Constant success needs `Ω((N/(n + 1))^{1/3})` queries** [WT26, Theorem 4.1]: success at
least `2/3` on average over `D_sing n ⌊2n/3⌋` forces `q ≥ c (2^n/(n + 1))^{1/3}`. -/
theorem query_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        2 / 3 ≤ avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  ⟨1 / (18 * 10 ^ 15), by norm_num, fun n _ hn W _ _ A q hq hA =>
    query_lower_bound_explicit hn W A hq hA⟩

/-- **The worst case** [WT26, after Theorem 4.1]: an algorithm that outputs an entrance–exit walk
with probability at least `2/3` on every valid labelled welded trees graph of height `n` with
entrance `0` makes at least `c (2^n/(n + 1))^{1/3}` queries. -/
theorem query_lower_bound_worstCase :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
          2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  ⟨1 / (18 * 10 ^ 15), by norm_num, fun n _ hn W _ _ A q hq hA =>
    query_lower_bound_worstCase_explicit hn W A hq hA⟩

end QuantumQueryProblems.WeldedTrees
