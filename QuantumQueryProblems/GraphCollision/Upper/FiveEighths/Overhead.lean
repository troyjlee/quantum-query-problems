import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Checks

/-!
# Choosing all ambient parameters

One plus the binary logarithm of `n + 1` bounds the number of levels, including
the case `n = 0`. The amplification count is linear in the number of levels.
The common overhead is cubic in that number, enough for the entire partition.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


/-- Number of dyadic levels. -/
def levelN (n : ℕ) := Nat.log 2 (n + 1) + 1

/-- Number of amplification steps. -/
def amplificationN (n : ℕ) := 512 * levelN n

/-- Common bound for the logarithmic losses. -/
def overheadN (n : ℕ) : ℝ := 1024 * (levelN n : ℝ) ^ 3

/-- Error allocated to an elementary test. -/
def errorN (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ amplificationN n

theorem levelN_pos (n : ℕ) : 1 ≤ levelN n := Nat.succ_pos _

theorem levelN_lt (n : ℕ) : (n : ℝ) + 1 < 2 ^ levelN n := by
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)

private theorem log_two_upper : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem log_le_levelN (n : ℕ) : Real.log (n + 1) ≤ levelN n := by
  have h := Real.log_le_log (by positivity) (levelN_lt n).le
  rw [Real.log_pow] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) log_two_upper)

theorem levelN_le (n : ℕ) : (levelN n : ℝ) ≤ 2 * (1 + Real.log (n + 1)) := by
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hb : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ n + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have h := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at h
  unfold levelN
  push_cast
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 1)))]

theorem overheadN_le (n : ℕ) : overheadN n ≤ 8192 * (1 + Real.log (n + 1)) ^ 3 := by
  have h := levelN_le n
  calc
    _ ≤ 1024 * (2 * (1 + Real.log (n + 1))) ^ 3 := by unfold overheadN; gcongr
    _ = _ := by ring

private theorem overheadN_linear (n : ℕ) : 1024 * (levelN n : ℝ) ≤ overheadN n := by
  have h : (1 : ℝ) ≤ levelN n := by exact_mod_cast levelN_pos n
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide : 3 ≠ 0)) (by norm_num)

/-- A union bound allowing twenty powers of the overhead and a linear factor. -/
theorem errorN_small (n : ℕ) :
    overheadN n ^ 20 * (n + 1 : ℝ) * errorN n ≤ 1 / 3 := by
  have h : (levelN n : ℝ) ≤ 2 ^ levelN n :=
    by exact_mod_cast (Nat.lt_two_pow_self (n := levelN n)).le
  have hP : overheadN n ≤ 2 ^ (10 + levelN n * 3) := by
    rw [pow_add, pow_mul]
    unfold overheadN
    gcongr
    norm_num
  have hL := levelN_pos n
  have hexp : (10 + levelN n * 3) * 20 + levelN n + 2 ≤ amplificationN n := by
    unfold amplificationN
    omega
  unfold errorN
  rw [one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hp : 0 ≤ overheadN n := by unfold overheadN; positivity
  calc
    _ ≤ (2 ^ (10 + levelN n * 3) : ℝ) ^ 20 * 2 ^ levelN n * 2 ^ 2 := by
      have hn := (levelN_lt n).le
      gcongr
      norm_num
    _ = 2 ^ ((10 + levelN n * 3) * 20 + levelN n + 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) hexp


/-- The fixed choice of parameters satisfies every requirement of a step,
for any ambient graph size. -/
theorem overheadN_spec (n : ℕ) :
    Overhead n (overheadN n) (errorN n) 400 (levelN n) (amplificationN n) := by
  have h : (1 : ℝ) ≤ levelN n := by exact_mod_cast levelN_pos n
  have hn := overheadN_linear n
  have hlog := log_le_levelN n
  have hnum : (Nat.log 2 n : ℝ) + 1 ≤ levelN n := by
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (b := 2) (Nat.le_succ n)) 1
  constructor
  · linarith
  · linarith
  · unfold errorN; positivity
  · exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  · rw [errorN, one_div_pow, one_div_one_div, Real.log_pow]
    have hl := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (amplificationN n))
      log_two_upper
    refine (add_le_add_right hl 1).trans ?_
    unfold amplificationN
    push_cast
    linarith
  · linarith [levelN_lt n]
  · linarith
  · unfold amplificationN
    have := levelN_pos n
    omega
  · unfold amplificationN
    push_cast
    linarith
  · exact le_rfl
  · unfold partCount overheadN
    push_cast
    gcongr
    norm_num
  · unfold partGamma overheadN
    push_cast
    calc
      _ ≤ 4 * (8 * (levelN n : ℝ) ^ 2) := by gcongr
      _ = 32 * (levelN n : ℝ) ^ 2 := by ring
      _ ≤ _ := by
        have hpow := pow_le_pow_right₀ h (show 2 ≤ 3 by decide)
        gcongr
        norm_num
  · calc
      _ ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ < Real.exp (overheadN n) := by
        rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_pow]
        push_cast
        linarith
  · decide

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
