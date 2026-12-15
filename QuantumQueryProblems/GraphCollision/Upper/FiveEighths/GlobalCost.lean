import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Overhead
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Preprocess
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.OneRound

set_option linter.style.header false

/-!
# Accounting for the global recursion

The powers in the recursive budgets leave room for the partition, the
quadratic number of group tests, and all integer roundings. Error is
charged linearly in the number of rows. The exceptional subproblem has
at most `2a/P^400` rows, which pays for all its appearances.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

noncomputable section

def subBudget (P t : ℝ) : ℕ := ⌈P ^ 550 * t⌉₊

def subError (a : ℕ) (P ε : ℝ) : ℝ := ε + (2 * a / P ^ 400) * P ^ 12 * ε

def roundBudget (n : ℕ) (P t : ℝ) : ℕ :=
  elementaryBudget P t + partCount n * pieceRoundBudget P t 400 (subBudget P t)

def roundError (a : ℕ) (P ε : ℝ) : ℝ := P * (P ^ 4 * ε + subError a P ε + ε)

namespace Overhead

variable {n L l a : ℕ} {P t ε : ℝ} (o : Overhead n P ε 400 L l)

include o

private theorem allowance {c : ℝ} {j k r : ℕ} (hc : c ≤ 128 ^ k) (hj : k + j ≤ r) :
    c * P ^ j ≤ P ^ r := by
  have hp := o.pos
  calc
    _ ≤ P ^ k * P ^ j :=
      mul_le_mul_of_nonneg_right (hc.trans (pow_le_pow_left₀ (by norm_num) o.large k))
        (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ o.one hj

theorem elementary_le_sub (ht : 1 ≤ t) : elementaryBudget P t ≤ subBudget P t := by
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right
    (o.allowance (k := 16) (by norm_num) (by decide)) (by positivity)

theorem regular_le_sub (ht : 1 ≤ t) : regularBudget P t 400 ≤ subBudget P t := by
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right
    (o.allowance (k := 16) (by norm_num) (by decide)) (by positivity)

theorem subBudget_le (ht : 1 ≤ t) : (subBudget P t : ℝ) ≤ 2 * P ^ 550 * t := by
  have hp := o.pos
  have h : 1 ≤ P ^ 550 * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ o.one) ht
  unfold subBudget
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ P ^ 550 * t)).le.trans ?_
  linarith

theorem roundBudget_le (ht : 1 ≤ t) : (roundBudget n P t : ℝ) ≤ 8 * P ^ 551 * t := by
  have hp := o.pos
  have h1 := o.elementary_le_sub ht
  have h2 := o.regular_le_sub ht
  have h3 : pieceRoundBudget P t 400 (subBudget P t) ≤ 3 * subBudget P t := by
    unfold pieceRoundBudget
    omega
  have h4 : (elementaryBudget P t : ℝ) ≤ P * subBudget P t :=
    (Nat.cast_le.mpr h1).trans (le_mul_of_one_le_left (by positivity) o.one)
  have h5 : (pieceRoundBudget P t 400 (subBudget P t) : ℝ) ≤ 3 * subBudget P t :=
    by exact_mod_cast h3
  unfold roundBudget
  rw [Nat.cast_add, Nat.cast_mul]
  calc
    _ ≤ P * subBudget P t + P * (3 * subBudget P t) :=
      add_le_add h4 (mul_le_mul o.count h5 (by positivity) hp.le)
    _ = 4 * P * subBudget P t := by ring
    _ ≤ 4 * P * (2 * P ^ 550 * t) :=
      mul_le_mul_of_nonneg_left (o.subBudget_le ht) (by positivity)
    _ = 8 * P ^ 551 * t := by ring

private theorem calls_le : ((↑(2 * L + 1 : ℕ) : ℝ) ^ 2) ≤ (2 * P) ^ 2 := by
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [o.levels]) _

/-- All preprocessing and the complete family of adaptive rounds fit the
budget at the current node. -/
theorem global_budget (ht : 1 ≤ t) :
    preprocessBudget n L t ε + (2 * L + 1) ^ 2 * roundBudget n P t ≤ ⌈P ^ 600 * t⌉₊ := by
  have hp := o.pos
  have hl : (L : ℝ) ≤ P := by linarith [o.levels]
  have h1 : (preprocessBudget n L t ε : ℝ) ≤ P ^ 553 * t :=
    (preprocessBudget_le ht o.one hl o.error o.error_one o.log o.log_error).trans
      (mul_le_mul_of_nonneg_right
        (o.allowance (k := 7) (by norm_num) (by decide)) (by positivity))
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ ≤ P ^ 553 * t + (2 * P) ^ 2 * (8 * P ^ 551 * t) :=
      add_le_add h1 (mul_le_mul o.calls_le (o.roundBudget_le ht) (by positivity) (sq_nonneg _))
    _ = 33 * P ^ 553 * t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (o.allowance (k := 1) (by norm_num) (by decide)) (by positivity)

theorem subError_nonneg (a : ℕ) : 0 ≤ subError a P ε := by
  have he := o.error
  unfold subError
  positivity

theorem error_le_roundError (a : ℕ) : ε ≤ roundError a P ε := by
  have he := o.error
  unfold roundError
  exact (le_add_of_nonneg_left (add_nonneg (by positivity) (o.subError_nonneg a))).trans
    (le_mul_of_one_le_left (by have := o.subError_nonneg a; positivity) o.one)

theorem roundError_pos (a : ℕ) : 0 < roundError a P ε :=
  o.error.trans_le (o.error_le_roundError a)

theorem log_roundError (a : ℕ) : 1 + Real.log (1 / roundError a P ε) ≤ P := by
  have he := o.error
  have h := o.error_le_roundError a
  have h' := o.roundError_pos a
  refine le_trans ?_ o.log_error
  gcongr

theorem subError_le (ha : 1 ≤ a) : subError a P ε ≤ 3 * a * ε := by
  have hp := o.pos
  have he := o.error
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : 2 * a / P ^ 400 * P ^ 12 ≤ 2 * (a : ℝ) := by
    calc
      _ ≤ 2 * a / P ^ 400 * P ^ 400 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ o.one (by decide)) (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  unfold subError
  linarith only [mul_le_mul_of_nonneg_right h1 he.le, le_mul_of_one_le_left he.le ha']

theorem roundError_le (ha : 1 ≤ a) :
    roundError a P ε ≤ 5 * (a : ℝ) * P ^ 5 * ε := by
  have hp := o.pos
  have he := o.error
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : ε ≤ (a : ℝ) * ε := le_mul_of_one_le_left he.le ha'
  have h2 : (a : ℝ) * ε ≤ a * P ^ 4 * ε :=
    mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ o.one)) he.le
  have h3 : P ^ 4 * ε ≤ a * P ^ 4 * ε :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) ha') he.le
  unfold roundError
  calc
    _ ≤ P * (5 * a * P ^ 4 * ε) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      linarith only [o.subError_le ha, h1, h2, h3]
    _ = _ := by ring

/-- The sum of all error allowances is linear in the original row count. -/
theorem global_error (ha : 1 ≤ a) :
    (L + 1 : ℝ) * ε + (↑(2 * L + 1 : ℕ) : ℝ) ^ 2 * roundError a P ε ≤
      a * P ^ 12 * ε := by
  have hp := o.pos
  have he := o.error
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : (L + 1 : ℝ) * ε ≤ a * P ^ 7 * ε :=
    mul_le_mul_of_nonneg_right
      ((o.levels.trans (le_self_pow₀ o.one (by decide : 7 ≠ 0))).trans
        (le_mul_of_one_le_left (by positivity) ha')) he.le
  calc
    _ ≤ a * P ^ 7 * ε + (2 * P) ^ 2 * (5 * a * P ^ 5 * ε) :=
      add_le_add h1 (mul_le_mul o.calls_le (o.roundError_le ha) (o.roundError_pos a).le
        (sq_nonneg _))
    _ = a * (21 * P ^ 7) * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (o.allowance (k := 1) (by norm_num) (by decide))
        (by positivity)) he.le

end Overhead

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
