import QuantumQueryProblems.Triangle.Lower.DetectCost

/-!
# The finder's cost

Level `j` of the finder runs `56` tests at size `⌊N/2^j⌋/2 = ⌊N/2^{j+1}⌋`, each amplified to
error `2^{-(j+9)}`, at a cost of `1344 · (j + 9) · D(⌊N/2^{j+1}⌋)` value queries. Regularity
(`detCost_regular` with `k = 2^{j+1}`) and monotonicity (`detCost_mono`, since
`2^{j+1}·⌊N/2^{j+1}⌋ ≤ N`) give

    D(⌊N/2^{j+1}⌋) ≤ 2359296 · D(N) / 2^{(j+1)/2} ≤ 2359296 · D(N) · ρ^{j+1},  ρ = 71/100,

as `ρ² ≥ 1/2`. With `∑_{j ≥ 0} (j + 9) ρ^{j+1} = 23572/841 < 28.1`, the total over all levels is
at most `1344 · 2359296 · 28.1 · D(N) < 10¹¹ · D(N)`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-- Exact partial sums of `∑ (j + 9) ρ^(j+1)` with `ρ = 71/100`, including the tail term. -/
private theorem levelSum_identity (J : ℕ) :
    ∑ j ∈ Finset.range J, ((j : ℝ) + 9) * (71 / 100) ^ (j + 1) +
      (71 / 100 : ℝ) ^ (J + 1) * (((J : ℝ) + 9) * 100 / 29 + 7100 / 841) = 23572 / 841 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    ring

/-- The partial sums of `∑ (j + 9) ρ^(j+1)` with `ρ = 71/100` are at most `23572/841`. -/
private theorem levelSum_le (J : ℕ) :
    ∑ j ∈ Finset.range J, ((j : ℝ) + 9) * (71 / 100) ^ (j + 1) ≤ 23572 / 841 := by
  have h := levelSum_identity J
  have : 0 ≤ (71 / 100 : ℝ) ^ (J + 1) * (((J : ℝ) + 9) * 100 / 29 + 7100 / 841) := by
    positivity
  linarith

/-- `1 ≤ ρ^(j+1) · √(2^(j+1))` with `ρ = 71/100`. -/
private theorem one_le_rho_pow_mul_sqrt (j : ℕ) :
    1 ≤ (71 / 100 : ℝ) ^ (j + 1) * Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
  have hsq : (100 / 71 : ℝ) ^ (j + 1) ≤ Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc (1 : ℝ) = (71 / 100 : ℝ) ^ (j + 1) * (100 / 71 : ℝ) ^ (j + 1) := by
        rw [← mul_pow]; norm_num
    _ ≤ _ := by gcongr

/-- Level `j` costs at most `2359296 · D(N) · ρ^(j+1)` per test, `ρ = 71/100`. -/
private theorem detCost_level_le (N j : ℕ) :
    (detCost (N / 2 ^ j / 2) : ℝ) ≤ 2359296 * detCost N * (71 / 100) ^ (j + 1) := by
  have hm : N / 2 ^ j / 2 = N / 2 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have hkm : 2 ^ (j + 1) * (N / 2 ^ j / 2) ≤ N := hm ▸ Nat.mul_div_le N _
  have hreg := detCost_regular (k := 2 ^ (j + 1)) (m := N / 2 ^ j / 2) (by positivity)
  have hmono : (detCost (2 ^ (j + 1) * (N / 2 ^ j / 2)) : ℝ) ≤ detCost N := by
    exact_mod_cast detCost_mono hkm
  push_cast at hreg
  have h1 := one_le_rho_pow_mul_sqrt j
  have hD : (0 : ℝ) ≤ detCost (N / 2 ^ j / 2) := Nat.cast_nonneg _
  have hρ : (0 : ℝ) ≤ (71 / 100) ^ (j + 1) := by positivity
  calc (detCost (N / 2 ^ j / 2) : ℝ)
      ≤ ((71 / 100 : ℝ) ^ (j + 1) * Real.sqrt ((2 : ℝ) ^ (j + 1))) *
          detCost (N / 2 ^ j / 2) := le_mul_of_one_le_left hD h1
    _ = (71 / 100 : ℝ) ^ (j + 1) *
          (Real.sqrt ((2 : ℝ) ^ (j + 1)) * detCost (N / 2 ^ j / 2)) := by ring
    _ ≤ (71 / 100 : ℝ) ^ (j + 1) * (2359296 * detCost N) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hρ
    _ = 2359296 * detCost N * (71 / 100) ^ (j + 1) := by ring

/-- **The cost of all levels**: `∑_{j < J} 1344 (j + 9) D(⌊N/2^j⌋/2) ≤ 10¹¹ · D(N)` for every
number of levels `J`. -/
theorem levelCost_le (N J : ℕ) :
    ((∑ j ∈ Finset.range J, 1344 * (j + 9) * detCost (N / 2 ^ j / 2) : ℕ) : ℝ) ≤
      100000000000 * detCost N := by
  have hDN : (0 : ℝ) ≤ detCost N := Nat.cast_nonneg _
  push_cast
  calc ∑ j ∈ Finset.range J, 1344 * ((j : ℝ) + 9) * (detCost (N / 2 ^ j / 2) : ℝ)
      ≤ ∑ j ∈ Finset.range J,
          1344 * ((j : ℝ) + 9) * (2359296 * detCost N * (71 / 100) ^ (j + 1)) := by
        gcongr with j
        exact detCost_level_le N j
    _ = 1344 * 2359296 * detCost N *
          ∑ j ∈ Finset.range J, ((j : ℝ) + 9) * (71 / 100) ^ (j + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 1344 * 2359296 * detCost N * (23572 / 841) := by
        gcongr
        exact levelSum_le J
    _ ≤ 100000000000 * detCost N := by nlinarith

end QuantumQueryProblems.Triangle.Lower
