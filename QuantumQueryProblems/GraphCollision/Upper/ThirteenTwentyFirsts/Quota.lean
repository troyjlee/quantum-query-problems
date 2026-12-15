import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Local

set_option linter.style.header false

/-!
# Costs and errors with two exceptional sets

Error is charged to the product of the side sizes. Each of two exceptional
calls gets half the variable allowance for a group. The existing round
error estimate then applies with the product in place of the row count.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths

variable {n L l k : ℕ} {P t ε : ℝ}

def localError (a : ℕ) (P ε : ℝ) := ε + ((a : ℝ) / P ^ 400) * P ^ 12 * ε

def stepQuota (k : ℕ) (P t : ℝ) :=
  pieceQuota k P t + (pieceQuota k P t + pieceQuota k P t)

def groupQuota (n k : ℕ) (P t : ℝ) :=
  elementaryBudget P t + partCount n * stepQuota k P t

def totalQuota (k : ℕ) (P t : ℝ) := ⌈P ^ (k + 600) * t⌉₊

theorem localError_add (a : ℕ) (P ε : ℝ) :
    P * (P ^ 4 * ε + (localError a P ε + localError a P ε)) = roundError a P ε := by
  unfold roundError localError subError
  ring

theorem small_quota (k : ℕ) (hp : 1 ≤ P) (ht : 1 ≤ t) :
    subBudget P t ≤ pieceQuota k P t :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) (by positivity))

theorem pieceQuota_le (k : ℕ) (hp : 1 ≤ P) (ht : 1 ≤ t) :
    (pieceQuota k P t : ℝ) ≤ 2 * P ^ (k + 550) * t := by
  have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp (n := k + 550)) ht
  unfold pieceQuota
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ P ^ (k + 550) * t)).le.trans ?_
  linarith

theorem quota_scale (k : ℕ) (hp : 0 < P) (t : ℝ) :
    totalQuota k P (t / P ^ 50) = pieceQuota k P t := by
  unfold totalQuota pieceQuota
  rw [show k + 600 = k + 550 + 50 by omega,pow_add]
  exact congrArg Nat.ceil (show P ^ (k + 550) * P ^ 50 * (t / P ^ 50) = P ^ (k + 550) * t
    by field_simp)

theorem groupQuota_le (o : Overhead n P ε 400 L l) (ht : 1 ≤ t) (k : ℕ) :
    (groupQuota n k P t : ℝ) ≤ 8 * P ^ (k + 551) * t := by
  have hp := o.pos
  have h1 := (o.elementary_le_sub ht).trans (small_quota k o.one ht)
  have h2 : (elementaryBudget P t : ℝ) ≤ P * pieceQuota k P t :=
    (Nat.cast_le.mpr h1).trans (le_mul_of_one_le_left (by positivity) o.one)
  have h3 : (stepQuota k P t : ℝ) ≤ 3 * pieceQuota k P t := by
    unfold stepQuota
    push_cast
    linarith
  unfold groupQuota
  rw [Nat.cast_add,Nat.cast_mul]
  calc
    _ ≤ P * pieceQuota k P t + P * (3 * pieceQuota k P t) :=
      add_le_add h2 (mul_le_mul o.count h3 (by positivity) hp.le)
    _ = 4 * P * pieceQuota k P t := by ring
    _ ≤ 4 * P * (2 * P ^ (k + 550) * t) :=
      mul_le_mul_of_nonneg_left (pieceQuota_le k o.one ht) (by positivity)
    _ = 8 * P ^ (k + 551) * t := by ring

theorem totalQuota_le (o : Overhead n P ε 400 L l) (ht : 1 ≤ t) (k : ℕ) :
    (2 * L + 1) ^ 2 * groupQuota n k P t ≤ totalQuota k P t := by
  have hp := o.pos
  have h1 : ((↑(2 * L + 1 : ℕ) : ℝ) ^ 2) ≤ (2 * P) ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith [o.levels]) _
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow]
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ ≤ (2 * P) ^ 2 * (8 * P ^ (k + 551) * t) :=
      mul_le_mul h1 (groupQuota_le o ht k) (by positivity) (sq_nonneg _)
    _ = 32 * (P ^ (k + 553) * t) := by ring
    _ ≤ P ^ 47 * (P ^ (k + 553) * t) :=
      mul_le_mul_of_nonneg_right ((by linarith [o.large] : (32 : ℝ) ≤ P).trans
        (le_self_pow₀ o.one (by decide))) (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,show 47 + (k + 553) = k + 600 by omega]

/-- The fixed amplification count also pays for a quadratic label factor. -/
theorem errorN_product (n : ℕ) :
    (n : ℝ) ^ 2 * overheadN n ^ 12 * errorN n ≤ 1 / 3 := by
  have h : (levelN n : ℝ) ≤ 2 ^ levelN n :=
    by exact_mod_cast (Nat.lt_two_pow_self (n := levelN n)).le
  have hP : overheadN n ≤ 2 ^ (10 + levelN n * 3) := by
    rw [pow_add,pow_mul]
    unfold overheadN
    gcongr
    norm_num
  have hL := levelN_pos n
  have hexp : levelN n * 2 + (10 + levelN n * 3) * 12 + 2 ≤ amplificationN n := by
    unfold amplificationN
    omega
  unfold errorN
  rw [one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hp := (overheadN_spec n).pos
  have hn : (n : ℝ) ≤ 2 ^ levelN n := (overheadN_spec n).level.le
  calc
    _ ≤ (2 ^ levelN n : ℝ) ^ 2 * (2 ^ (10 + levelN n * 3)) ^ 12 * 2 ^ 2 := by
      gcongr
      norm_num
    _ = 2 ^ (levelN n * 2 + (10 + levelN n * 3) * 12 + 2) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) hexp

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
