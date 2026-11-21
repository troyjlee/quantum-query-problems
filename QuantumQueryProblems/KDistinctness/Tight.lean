import QuantumQueryProblems.KDistinctness.Lower.KDistinctness
import QuantumQueryProblems.KDistinctness.Upper.Search

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness: the tight two-sided bound

The lower bound of [Bel26, Theorem 6.16] (`Lower.theorem_6_16_std`, `Lower.theorem_6_16_zq`) and
the search upper bound after [Bel12] (`Upper.search_uniqueKEqual`) concern the same task: inputs
`x : Fin n → Z_q` with exactly one `k`-subset of equal elements (`IsUniqueKEqual k x`), output a
subset of `[n]`, valid when it is a `k`-subset of equal elements (`IsKEqual k x`), success at least
`2/3` on every such input.

For each oracle, the **attainable budgets** are the query counts `t` for which some finite
workspace and some algorithm on it, chosen before the input, solve the task:
`valueSearchBudgets` (value oracle, `successProbOn`) and `phaseSearchBudgets` (phase oracle over
`Z_q`, `zqSuccessProbOn`). The query complexity of the task is the least attainable budget. The
library's `qQueryOn` minimizes over algorithms computing a function, not this search relation, so
it is not used here.

`theorem_6_16_tight`: for `k ≥ 2`, `n ≥ (8k)^{3k}` and `q ≥ n²`, with `D = k 2^{k+3}` and
`β = (3·2^{k−2} − 1)/(2^k − 1)`, both sets are nonempty and

    n^β/(2 D^{k+1}) ≤ min valueSearchBudgets ≤ ⌈C''_k n^β⌉,
    n^β/D^{k+1}     ≤ min phaseSearchBudgets ≤ 2 ⌈C''_k n^β⌉,

the phase upper bound through `QAlg.simStdToZq` (two phase queries per value query).
`theorem_6_16_tight_real` absorbs the ceiling: the least budgets are `Θ_k(n^β)` with explicit
constants on both sides.
-/

namespace QuantumQueryProblems.KDistinctness

open QuantumQueryComplexity Finset Lower

/-- **The attainable value-oracle budgets** for finding the unique `k`-subset of equal elements:
the `t` for which some algorithm on a finite workspace succeeds with probability at least `2/3` on
every input with exactly one `k`-subset of equal elements, after `t` value queries. -/
def valueSearchBudgets (n q k : ℕ) [NeZero q] : Set ℕ :=
  {t | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, IsUniqueKEqual k x → 2 / 3 ≤ successProbOn A t id (IsKEqual k) x}

/-- **The attainable phase-oracle budgets** for the same task, after `t` phase queries over
`Z_q`. -/
def phaseSearchBudgets (n q k : ℕ) [NeZero q] : Set ℕ :=
  {t | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, IsUniqueKEqual k x → 2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x}

/-- **Theorem 6.16 is tight** ([Bel26] with [Bel12]): for `k ≥ 2`, `n ≥ (8k)^{3k}` and `q ≥ n²`,
finding the unique `k`-subset of equal elements with success `2/3` needs at least
`n^β/(2D^{k+1})` and at most `⌈C''_k n^β⌉` value queries, and at least `n^β/D^{k+1}` and at most
`2⌈C''_k n^β⌉` phase queries, with `D = k 2^{k+3}`; both sets of attainable budgets are
nonempty. -/
theorem theorem_6_16_tight {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n)
    (hq : n ^ 2 ≤ q) :
    (valueSearchBudgets n q k).Nonempty ∧
      (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
        ≤ ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ) ∧
      sInf (valueSearchBudgets n q k) ≤ Upper.searchBudget k n ∧
    (phaseSearchBudgets n q k).Nonempty ∧
      (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
        ≤ ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ) ∧
      sInf (phaseSearchBudgets n q k) ≤ 2 * Upper.searchBudget k n := by
  -- The value upper witness: the search algorithm.
  have hV : Upper.searchBudget k n ∈ valueSearchBudgets n q k := Upper.search_uniqueKEqual hk n q
  -- The phase upper witness: the same algorithm, two phase queries per value query.
  have hP : 2 * Upper.searchBudget k n ∈ phaseSearchBudgets n q k := by
    obtain ⟨W, hW, hW', A, hA⟩ := hV
    exact ⟨_, inferInstance, inferInstance, A.simStdToZq (Upper.searchBudget k n), fun x hx => by
      rw [zqSuccessProbOn_simStdToZq]; exact hA x hx⟩
  have hVmem := Nat.sInf_mem ⟨_, hV⟩
  have hPmem := Nat.sInf_mem ⟨_, hP⟩
  refine ⟨⟨_, hV⟩, ?_, Nat.sInf_le hV, ⟨_, hP⟩, ?_, Nat.sInf_le hP⟩
  · obtain ⟨W, hW, hW', A, hA⟩ := hVmem
    exact theorem_6_16_std hk hn hq A _ hA
  · obtain ⟨W, hW, hW', A, hA⟩ := hPmem
    exact theorem_6_16_zq hk hn hq A _ hA

/-- **Theorem 6.16 is tight**, real form: under the same hypotheses the least value-oracle budget
lies between `n^β/(2D^{k+1})` and `2 C''_k n^β`, and the least phase-oracle budget between
`n^β/D^{k+1}` and `4 C''_k n^β`. -/
theorem theorem_6_16_tight_real {n q k : ℕ} [NeZero q] (hk : 2 ≤ k)
    (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
        ≤ ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ) ∧
      ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ)
        ≤ 2 * Upper.searchConst k * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) ∧
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
        ≤ ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ) ∧
      ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ)
        ≤ 4 * Upper.searchConst k * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) := by
  obtain ⟨-, hVlo, hVup, -, hPlo, hPup⟩ := theorem_6_16_tight hk hn hq
  -- `⌈C''_k n^β⌉ ≤ 2 C''_k n^β`, since `C''_k n^β ≥ 1`.
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ (8 * k) ^ (3 * k) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this.trans hn
  have hβ0 : 0 ≤ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) := (Upper.betaExp_pos hk).le
  have hnβ : 1 ≤ (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) := Real.one_le_rpow hn1 hβ0
  have hC : 1 ≤ Upper.searchConst k := by
    unfold Upper.searchConst Upper.dualConst
    have h1 : (1 : ℝ) ≤ (4 * k : ℝ) ^ (4 * k ^ 2) :=
      one_le_pow₀ (by nlinarith [show (2 : ℝ) ≤ k from by exact_mod_cast hk])
    have h2 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 4 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have h3 : (1 : ℝ) ≤ 2 ^ 40 := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h3 h2 (by norm_num) (by positivity)) h1 (by norm_num)
          (by positivity)
  set y := Upper.searchConst k * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) with hy
  have hy1 : 1 ≤ y := by nlinarith
  have hceil : (Upper.searchBudget k n : ℝ) ≤ 2 * y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    change ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y
    linarith
  refine ⟨hVlo, ?_, hPlo, ?_⟩
  · calc ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ) ≤ Upper.searchBudget k n := by
          exact_mod_cast hVup
      _ ≤ 2 * y := hceil
      _ = _ := by rw [hy]; ring
  · calc ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ) ≤ ((2 * Upper.searchBudget k n : ℕ) : ℝ) := by
          exact_mod_cast hPup
      _ = 2 * (Upper.searchBudget k n : ℝ) := by push_cast; ring
      _ ≤ 2 * (2 * y) := by linarith
      _ = _ := by rw [hy]; ring

end QuantumQueryProblems.KDistinctness
