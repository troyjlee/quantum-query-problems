import QuantumQueryProblems.MinimumSTCut.Upper.OwnerSlots
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-! Dyadic buckets for ordinary degree and positive degree/weight ratio. -/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

/-- Number of ordinary degree buckets; the ratio sweep has twice as many. -/
def bandCountBase (n : ℕ) : ℕ := Nat.clog 2 n

def bandDenom (n : ℕ) : ℕ := 2 ^ bandCountBase n

def ratioLower (n j : ℕ) : ℚ := (2 ^ j : ℕ) / (bandDenom n : ℚ)

def InRatioBand (n j d : ℕ) (w : ℚ) : Prop :=
  ratioLower n j * w ≤ d ∧ (d : ℚ) < 2 * ratioLower n j * w

instance (n j d : ℕ) (w : ℚ) : Decidable (InRatioBand n j d w) := by
  unfold InRatioBand
  infer_instance

def ratioIndex (n d : ℕ) (w : ℚ) : ℕ :=
  Nat.log 2 ⌊(bandDenom n : ℚ) * d / w⌋₊

def bucketIndex (d : ℕ) : ℕ := Nat.log 2 d

theorem ratioLower_pos (n j : ℕ) : 0 < ratioLower n j := by
  unfold ratioLower bandDenom
  positivity

theorem ratioLower_succ (n j : ℕ) : ratioLower n (j + 1) = 2 * ratioLower n j := by
  unfold ratioLower
  rw [pow_succ]
  push_cast
  ring

theorem ratioLower_mono (n : ℕ) : Monotone (ratioLower n) := by
  intro i j h
  unfold ratioLower
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h

theorem ratioLower_le_size {n j : ℕ} (hn : 1 < n) (hj : j < 2 * bandCountBase n) :
    ratioLower n j ≤ n := by
  have hk : 0 < bandCountBase n := by
    unfold bandCountBase
    have h := (Nat.lt_clog_iff_pow_lt (b := 2) (x := n) (y := 0) (by decide)).mpr
      (by simpa using hn)
    exact h
  have hj' : j ≤ (bandCountBase n - 1) + bandCountBase n := by omega
  have hl := ratioLower_mono n hj'
  have he : ratioLower n ((bandCountBase n - 1) + bandCountBase n) =
      ((2 : ℕ) ^ (bandCountBase n - 1) : ℕ) := by
    unfold ratioLower bandDenom
    rw [pow_add]
    push_cast
    field_simp
  have hh : (2 : ℕ) ^ (bandCountBase n - 1) < n :=
    Nat.pow_pred_clog_lt_self (by decide) hn
  rw [he] at hl
  exact hl.trans (by exact_mod_cast hh.le)

/-- The positive floor of the scaled ratio gives its unique half-open band. -/
theorem ratioIndex_spec {n d : ℕ} {w : ℚ} (hd : 1 ≤ d) (hdn : d < n)
    (hw : 1 ≤ w) (hwn : w ≤ n) :
    ratioIndex n d w < 2 * bandCountBase n ∧ InRatioBand n (ratioIndex n d w) d w := by
  let k := bandCountBase n
  let B := bandDenom n
  let x : ℚ := (B : ℚ) * d / w
  let q := ⌊x⌋₊
  have hB : n ≤ B := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) n
  have hBpos : 0 < (B : ℚ) := by dsimp [B, bandDenom]; positivity
  have hwpos : 0 < w := by linarith
  have hdd : (d : ℚ) < B := by exact_mod_cast (hdn.trans_le hB)
  have hbase : 1 ≤ x := by
    apply (le_div_iff₀ hwpos).mpr
    have hh : (1 : ℚ) ≤ d := by exact_mod_cast hd
    have hhB : (n : ℚ) ≤ B := by exact_mod_cast hB
    nlinarith [mul_le_mul_of_nonneg_left hh hBpos.le]
  have hu : x < (B : ℚ) * B := by
    apply (div_lt_iff₀ hwpos).mpr
    have hh := mul_lt_mul_of_pos_left hdd hBpos
    have hh' := mul_le_mul_of_nonneg_left hw (show 0 ≤ (B : ℚ) * B by positivity)
    nlinarith
  have hq : 1 ≤ q := (Nat.one_le_floor_iff x).mpr hbase
  have hf0 : q ≠ 0 := by omega
  have hpow : B * B = 2 ^ (2*k) := by
    dsimp [B, bandDenom, k]
    rw [← pow_add]
    congr 1
    omega
  have hqhi : q < 2 ^ (2*k) := by
    apply (Nat.floor_lt (zero_le_one.trans hbase)).mpr
    push_cast [← hpow]
    exact hu
  have hj : Nat.log 2 q < 2*k := (Nat.log_lt_iff_lt_pow (by decide) hf0).mpr hqhi
  have hleft : ((((2 : ℕ) ^ Nat.log 2 q : ℕ)) : ℚ) ≤ x :=
    (show ((((2 : ℕ) ^ Nat.log 2 q : ℕ)) : ℚ) ≤ q by exact_mod_cast Nat.pow_log_le_self 2 hf0).trans
      (Nat.floor_le (zero_le_one.trans hbase))
  have hright : x < ((((2 : ℕ) ^ (Nat.log 2 q + 1) : ℕ)) : ℚ) :=
    (Nat.floor_lt (zero_le_one.trans hbase)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) q)
  refine ⟨hj, ?_⟩
  unfold InRatioBand
  rw [← ratioLower_succ]
  unfold ratioLower
  change ((((2 : ℕ) ^ Nat.log 2 q : ℕ) : ℚ) / B) * w ≤ d ∧
    (d : ℚ) < ((((2 : ℕ) ^ (Nat.log 2 q + 1) : ℕ) : ℚ) / B) * w
  constructor
  · have hs := (le_div_iff₀ hwpos).mp hleft
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hBpos).mpr (by simpa [mul_comm] using hs)
  · have hs := (div_lt_iff₀ hwpos).mp hright
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hBpos).mpr (by simpa [mul_comm] using hs)

theorem ratioBand_disjoint {n j k d : ℕ} {w : ℚ} (hw : 0 ≤ w)
    (hjk : j < k) (hj : InRatioBand n j d w) : ¬ InRatioBand n k d w := by
  intro hk
  have h := mul_le_mul_of_nonneg_right (ratioLower_mono n (Nat.succ_le_of_lt hjk)) hw
  rw [ratioLower_succ] at h
  exact (not_le_of_gt hj.2) (h.trans hk.1)

theorem bucketIndex_spec {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    bucketIndex d < bandCountBase n ∧ 2 ^ bucketIndex d ≤ d ∧ d < 2 * 2 ^ bucketIndex d := by
  unfold bucketIndex bandCountBase
  have hd0 : d ≠ 0 := by omega
  refine ⟨(Nat.log_lt_iff_lt_pow (by decide) hd0).mpr
    (hdn.trans_le (Nat.le_pow_clog (by decide) n)), Nat.pow_log_le_self 2 hd0, ?_⟩
  simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) d

end QuantumQueryProblems.MinimumSTCut.Upper
