import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Sqrt
import QuantumQueryProblems.MinimumSTCut.Upper.Candidates

set_option linter.style.header false

/-! Pick an exact rational relative error for each residual degree bucket. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

/-- Using the unrounded quotient instead of `ceil(K/h)-1` may spend one
extra unit in the denominator but gives simpler integer certificates. -/
def bucketAccuracyDenom (K h : ℕ) : ℕ := (K / h).sqrt + 1

def bucketAccuracy (K h : ℕ) : ℚ := sweepAccuracy / bucketAccuracyDenom K h

theorem bucketAccuracyDenom_pos (K h : ℕ) : 0 < bucketAccuracyDenom K h :=
  Nat.succ_pos _

theorem bucketAccuracy_pos (K h : ℕ) : 0 < bucketAccuracy K h := by
  have hq : (0 : ℚ) < (bucketAccuracyDenom K h : ℚ) := by
    exact_mod_cast bucketAccuracyDenom_pos K h
  exact div_pos (by norm_num [sweepAccuracy]) hq

theorem bucketAccuracy_le (K h : ℕ) : bucketAccuracy K h ≤ sweepAccuracy := by
  have hq : (1 : ℚ) ≤ (bucketAccuracyDenom K h : ℚ) := by
    exact_mod_cast bucketAccuracyDenom_pos K h
  exact div_le_self (by norm_num [sweepAccuracy]) hq

theorem cost_le_bucketAccuracyDenom_sq (K h : ℕ) (hh : 0 < h) :
    K ≤ h * bucketAccuracyDenom K h ^ 2 := by
  have hd : K / h < bucketAccuracyDenom K h ^ 2 := Nat.lt_succ_sqrt' _
  have hb := (Nat.div_lt_iff_lt_mul hh).mp hd
  rw [Nat.mul_comm] at hb
  exact hb.le

/-- Bounds the product of physical degree scale and squared inverse accuracy. -/
theorem bucketAccuracyDenom_sq_le (K h : ℕ) :
    h * bucketAccuracyDenom K h ^ 2 ≤ 2 * (K + h) := by
  let a := (K / h).sqrt
  have hsq : a ^ 2 ≤ K / h := Nat.sqrt_le' _
  have hsum : (a + 1) ^ 2 ≤ 2 * (a ^ 2 + 1) := by
    have hh : (2 : ℕ) * a ≤ a ^ 2 + 1 := by
      have := sq_nonneg ((a : ℤ) - 1)
      exact_mod_cast (show (2 : ℤ) * (a : ℤ) ≤ (a : ℤ) ^ 2 + 1 by linarith)
    calc
      _ = a ^ 2 + 2 * a + 1 := by ring
      _ ≤ _ := by omega
  calc
    _ ≤ h * (2 * (a ^ 2 + 1)) := Nat.mul_le_mul_left _ hsum
    _ ≤ h * (2 * (K / h + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsq _))
    _ = 2 * (K / h * h + h) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

theorem bucketAccuracy_sq (K h : ℕ) (hh : 0 < h) :
    (K : ℚ) * bucketAccuracy K h ^ 2 ≤ sweepAccuracy ^ 2 * min (h : ℚ) K := by
  have hq : (0 : ℚ) < (bucketAccuracyDenom K h : ℚ) := by
    exact_mod_cast bucketAccuracyDenom_pos K h
  have hcost : (K : ℚ) ≤ (h : ℚ) * (bucketAccuracyDenom K h : ℚ) ^ 2 := by
    exact_mod_cast cost_le_bucketAccuracyDenom_sq K h hh
  have h1 := bucketAccuracy_pos K h
  have h2 := bucketAccuracy_le K h
  rw [mul_min_of_nonneg _ _ (sq_nonneg sweepAccuracy)]
  refine le_min ?_ ?_
  · unfold bucketAccuracy
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hq)]
    have hm := mul_le_mul_of_nonneg_right hcost (sq_nonneg sweepAccuracy)
    convert hm using 1
    ring_nf
  · calc
      _ ≤ (K : ℚ) * sweepAccuracy ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le h2 2) (Nat.cast_nonneg _)
      _ = _ := by ring

end QuantumQueryProblems.MinimumSTCut.Upper
