import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VolumeLoop

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Fixed budgets for the dense schedule

There are at most L + 1 rounds and at most P degree buckets in each.
Filter supports grow by addition across rounds, and exceptional rows
are collected into a single set for the recursive test.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B R T : Finset V}
variable {P m s t v U q ε : ℝ} {k L l : ℕ} {F F' : Bucket.Filter V} {x : V → Bool}


namespace Bucket

variable (o : Overhead (Fintype.card V) P ε 400 L l)

lemma cost_one {a b : ℝ} (h : ActiveVolume.Scale a b m s t) :
    1 ≤ ActiveVolume.cost a b t := by
  have ha := h.ha
  have hb := h.hb
  have ht := h.ht
  have hh := h.high.trans (mul_le_of_le_one_right (by positivity) h.small)
  exact Real.one_le_rpow ((one_le_div (by positivity)).mpr hh) (by norm_num)

include o in
lemma support_budget (d : ActiveVolume.Scale A.card B.card m s t) :
    1 + L * raise A.card B.card P t ≤ P ^ 520 * ActiveVolume.cost A.card B.card t := by
  have hp := o.pos
  have h1 := o.one
  have hc := cost_one d
  have h0 := zero_lt_one.trans_le hc
  have hP : P ^ 500 ≤ P ^ 519 := pow_le_pow_right₀ h1 (by decide)
  have hm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1 (n := 500)) hc
  unfold raise
  calc
    _ ≤ (L + 1 : ℝ) * (P ^ 500 * ActiveVolume.cost A.card B.card t) := by
      rw [add_mul,one_mul,add_comm]
      exact add_le_add_right hm _
    _ ≤ P * (P ^ 519 * ActiveVolume.cost A.card B.card t) := by
      have := o.levels
      gcongr
    _ = _ := by rw [← mul_assoc,← pow_succ']

include o in
lemma total_error : ((L : ℝ) + 1) * stepError P ε ≤ P ^ 3 * ε := by
  have hp := o.pos
  have he := o.error
  have hc : 32 * (1 + P) ≤ P ^ 2 := by nlinarith [o.large]
  unfold stepError
  rw [← mul_assoc (1 + P),mul_comm (1 + P) 32,pow_succ' P 2, mul_assoc P (P ^ 2)]
  exact mul_le_mul o.levels (mul_le_mul_of_nonneg_right hc he.le) (by positivity) hp.le

include o in
lemma total_rows (a : ℕ) :
    ((L : ℝ) + 1) * P * (a / P ^ 410) ≤ a / P ^ 400 := by
  have hp := o.pos
  have hP : ((L : ℝ) + 1) * P ≤ P ^ 10 :=
    (mul_le_mul_of_nonneg_right o.levels hp.le).trans (by
      rw [← sq]; exact pow_le_pow_right₀ o.one (by decide))
  refine (mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ (a : ℝ) / P ^ 410)).trans_eq ?_
  rw [show (410 : ℕ) = 400 + 10 by decide,pow_add]
  field_simp

include o in
lemma total_quota (hk : 4100 ≤ k) (ht : 1 ≤ t) :
    (L + 1) * stepQuota P t ≤ coreBudget k P t := by
  have hp := o.pos
  have h1 := o.one
  have ht' := zero_lt_one.trans_le ht
  have he : 1 + (⌊P⌋₊ : ℝ) ≤ P ^ 2 := by nlinarith [o.large,Nat.floor_le hp.le]
  have hq : (quota P t : ℝ) ≤ P * (P ^ 4000 * t) := by
    have h₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1 (n := 4000)) ht
    have h₂ : 2 ≤ P := by linarith [o.large]
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ P ^ 4000 * t)).le.trans ?_
    exact le_trans (by linarith : P ^ 4000 * t + 1 ≤ 2 * (P ^ 4000 * t))
      (mul_le_mul_of_nonneg_right h₂ (by positivity))
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (Nat.le_ceil _))
  simp only [stepQuota,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hl := o.levels
  calc
    _ ≤ P * (P ^ 2 * (P * (P ^ 4000 * t))) := by gcongr
    _ = P ^ 4004 * t := by
      simp only [← mul_assoc,← pow_succ',← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) ht'.le

include o in
lemma start [DecidableRel G.Adj] (c : Context G A B k P m s q t)
    (hx : LocalInput G A B k P m s q t x) :
    Pre G A B k P m s q t id (2 ^ L) x := by
  have h := c.scale
  have hb : (B.card : ℝ) ≤ 2 ^ L :=
    (Nat.cast_le.mpr (card_le_univ B)).trans o.level.le
  have hs : s ^ 2 ≤ 1 := h.order.trans h.hq1
  refine ⟨hx,fun hn => (hx.1.2 hn).2.2.1.trans ?_⟩
  calc
    _ ≤ m := mul_le_of_le_one_left h.hm.le hs
    _ ≤ _ := c.size.trans (by rw [mul_comm (2 ^ L : ℝ)]; gcongr; exact h.size)

end Bucket

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
