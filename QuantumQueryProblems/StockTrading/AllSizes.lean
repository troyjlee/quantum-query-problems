import QuantumQueryProblems.StockTrading.NativeTheorem
import Mathlib.Data.Nat.Log

/-! Choose the dyadic level for arbitrary input lengths and trade budgets. -/

namespace QuantumQueryProblems.StockTrading.Preopened

open QuantumQueryComplexity

noncomputable section

theorem pow_clog_le_double {n : ℕ} (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  cases hd : Nat.clog 2 n with
  | zero => simp; omega
  | succ d =>
    have h := Nat.pow_lt_of_lt_clog (show d < Nat.clog 2 n by omega)
    rw [pow_succ]
    omega

def topDepth (t : ℕ) : ℕ := Nat.clog 2 t
def blockHeight (n t : ℕ) : ℕ := Nat.clog 2 n - topDepth t

theorem total_height {n t : ℕ} (ht : t ≤ n) :
    blockHeight n t + topDepth t = Nat.clog 2 n :=
  Nat.sub_add_cancel (Nat.clog_mono_right 2 ht)

/-- A public ratio bound on the original input and budget bounds the
remaining logarithm. In particular it is constant for a linear budget. -/
theorem blockHeight_le_of_mul {n t r : ℕ} (hr : n ≤ t * 2 ^ r) :
    blockHeight n t ≤ r := by
  have ht : t ≤ 2 ^ topDepth t := Nat.le_pow_clog (by decide) t
  have hn := hr.trans (Nat.mul_le_mul_right (2 ^ r) ht)
  rw [← pow_add] at hn
  have h := Nat.clog_le_of_le_pow hn
  unfold blockHeight
  omega

theorem blockHeight_le_half {n t : ℕ} (hr : n ≤ 2 * t) :
    blockHeight n t ≤ 1 := by
  apply blockHeight_le_of_mul
  simpa [Nat.mul_comm] using hr

def stockResultAll {n : ℕ} {σ : Type} (decode : σ → Quote) (t : ℕ) (x : Fin n → σ) :
    Answer (blockHeight n t + topDepth t) :=
  if t = 0 then (some (idleCandidate _), idleCandidate _) else
    stockResult (k := blockHeight n t) (d := topDepth t) decode t x

theorem optimizerCost_balanced {k d t : ℕ} (ht : t ≤ 2 ^ d) (hm : 2 ^ d ≤ 2 * t) :
    optimizerCost k d t ≤ 26 * overhead k * Real.sqrt (((2:ℝ) ^ (k + d)) * t) := by
  have hm₁ : (t : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast ht
  have hm₂ : (2 : ℝ) ^ d ≤ 2 * (t : ℝ) := by exact_mod_cast hm
  let G := overhead k
  have hs0 : (1:ℝ) ≤ Real.sqrt ((k : ℕ) + 1 : ℝ) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by simpa using (show (0:ℝ) ≤ (↑k:ℝ) by positivity))
  have hG1 : 1 ≤ G := by
    change 1 ≤ 10000000 * Real.sqrt ((↑k : ℝ) + 1)
    linarith
  have hs1 : (1:ℝ) ≤ Real.sqrt 2 ^ k :=
    one_le_pow₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  have he' (j : ℕ) : Real.sqrt ((2:ℝ) ^ j) = Real.sqrt 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have he := he' k
  have hraw : placedRawCost k ≤ G * Real.sqrt 2 ^ k :=
    placedRawCost_le (le_refl k)
  have hup : updateCost k ≤ 12 * G * Real.sqrt 2 ^ k := by
    change 4 + 6 * G * Real.sqrt 2 ^ k ≤ _
    have hmul : 1 ≤ G * Real.sqrt 2 ^ k := by
      have hg0 : 0 ≤ G := by linarith
      simpa only [one_mul] using mul_le_mul hG1 hs1 (by norm_num) hg0
    nlinarith only [hmul]
  calc
    _ ≤ (2:ℝ) ^ d * (G * Real.sqrt 2 ^ k) + (t:ℝ) * (12 * G * Real.sqrt 2 ^ k) := by
      unfold optimizerCost
      gcongr
    _ = ((2:ℝ) ^ d + 12 * t) * G * Real.sqrt ((2:ℝ) ^ k) := by rw [he]; ring
    _ ≤ 26 * G * Real.sqrt (((2:ℝ) ^ d) * (2:ℝ) ^ k * t) :=
      total_budget (by positivity) (by positivity) (by linarith) hm₁ hm₂
    _ = _ := by rw [← pow_add, Nat.add_comm d k]

theorem qQuery_stockResultAll {n t : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (ht : t ≤ n) (decode : σ → Quote) :
    (qQueryOn id (stockResultAll (n := n) decode t) (1/3) : ℝ) ≤
      uniformExtractionConstant * (1 + 104 * overhead (blockHeight n t) *
        Real.sqrt ((n:ℝ) * t)) := by
  let k := blockHeight n t
  let d := topDepth t
  have hH : k + d = Nat.clog 2 n := total_height ht
  have hn : n ≤ 2 ^ (k + d) := by rw [hH]; exact Nat.le_pow_clog (by decide) n
  have hC : 0 ≤ uniformExtractionConstant := by unfold uniformExtractionConstant; positivity
  by_cases hzero : t = 0
  · have hf : HasDual (stockResultAll (n := n) decode t) 0 :=
      hasDual_const (by intro x y; simp [stockResultAll, hzero])
    let _ : Nonempty (Answer (k + d)) := ⟨none, idleCandidate _⟩
    have hq := qQueryOn_third_le_of_hasDualOn_uniform hf.hasDualOn (by norm_num)
    simpa [hzero] using hq
  · have hq := qQuery_stockResult hn decode t
    have ht₁ : t ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
    have ht₂ : 2 ^ d ≤ 2 * t := pow_clog_le_double (by omega)
    have hb := optimizerCost_balanced (k := k) ht₁ ht₂
    have hp : (2:ℝ) ^ (k + d) ≤ 2 * (n:ℝ) := by
      rw [hH]
      exact_mod_cast pow_clog_le_double (show 0 < n by omega)
    have hs : Real.sqrt ((2:ℝ) ^ (k + d) * t) ≤ 2 * Real.sqrt ((n:ℝ) * t) := by
      have h : (2:ℝ) ^ (k + d) * t ≤ 4 * ((n:ℝ) * t) := by
        have hm := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (t:ℝ))
        have hn₀ : 0 ≤ (n:ℝ) * t := by positivity
        nlinarith only [hm, hn₀]
      simpa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] using
        Real.sqrt_le_sqrt h
    have hh : optimizerCost k d t ≤ 52 * overhead (blockHeight n t) * Real.sqrt ((n:ℝ) * t) := by
      apply hb.trans
      rw [hH] at hs ⊢
      have hm := mul_le_mul_of_nonneg_left hs (by unfold overhead; positivity :
        0 ≤ 26 * overhead k)
      change 26 * overhead k * _ ≤ 52 * overhead k * _
      convert hm using 1 <;> ring
    have hq' : (qQueryOn id (stockResultAll (n := n) decode t) (1/3) : ℝ) ≤
        uniformExtractionConstant * (1 + 2 * optimizerCost k d t) := by
      have he : stockResultAll (n := n) decode t = stockResult (k := k) (d := d) decode t := by
        funext x
        exact ite_eq_right hzero
      rw [he]
      exact hq
    exact hq'.trans (mul_le_mul_of_nonneg_left (by linarith) hC)

end

end QuantumQueryProblems.StockTrading.Preopened
