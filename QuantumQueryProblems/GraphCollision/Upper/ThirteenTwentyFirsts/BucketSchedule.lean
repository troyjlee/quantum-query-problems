import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.ActiveRound
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.ActiveLinear
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.PreliminaryFit

set_option linter.style.header false

/-!
# Parameters for a filtered bucket

The original mark cap is used on both signs throughout. A negative input
has an additional cap on active marks in this degree range. The enlarged
query budget covers all calls in the bucket.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset

namespace Bucket

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B X Y : Finset V} {F F' : Filter V}
variable {P m s t g v U ε η θ a b Z : ℝ} {k L l : ℕ}

def marks (a s P : ℝ) := a * (P * s ^ 2)

def carried (U P Z : ℝ) := U + P ^ 500 * Z

def accuracy (η P : ℝ) := η / P ^ 30

def energy (η θ P : ℝ) := P ^ 430 * η ^ 2 / θ

def cutoff (v t b P : ℝ) := v * (t ^ 2 / b) / P ^ 6

def seedRate (θ : ℝ) := 1 / θ

def sampleRate (P θ : ℝ) := P ^ 800 / θ

def heavy (P s Z : ℝ) := 1 / (P ^ 110 * Z * s)

def draws (P Z : ℝ) := ⌈P ^ 100 * Z⌉₊

def smallQuota (P t : ℝ) := ⌈P ^ 2000 * t⌉₊

def last (v : ℝ) := decide (v ≤ 1)

namespace Frame

variable (c : Frame G A B F k P m s t g v U)
include c

omit [DecidableEq V] in
theorem cost_one : 1 ≤ ActiveVolume.cost A.card B.card t := by
  have ht := c.dense.ht
  have hstep := c.dense.high.trans
    (mul_le_of_le_one_right (by positivity) c.dense.small)
  exact Real.one_le_rpow ((one_le_div (by positivity)).mpr hstep) (by norm_num)

omit [DecidableEq V] in
theorem size : (A.card : ℝ) ≤ t ^ 2 :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ c.cost_one (n := 2))).trans
    (c.dense.budget c.group).2.count

omit [DecidableEq V] in
theorem tol_pos : 0 < ActiveVolume.tolerance A.card B.card m s t g := by
  have ha := c.dense.ha
  have hb := c.dense.hb
  have ht := c.dense.ht
  have hs := c.dense.hs
  have h := c.kept
  unfold ActiveVolume.tolerance ActiveVolume.base
  positivity

omit [DecidableEq V] in
theorem theta_pos : 0 < A.card * s / t := by
  have ha := c.dense.ha
  have ht := c.dense.ht
  have hs := c.dense.hs
  positivity

omit [DecidableEq V] in
theorem theta_large (hp : 1 ≤ P) (hk : 4100 ≤ k) : P ^ 800 ≤ A.card * s / t := by
  have h := c.sample
  rw [sampleTime,mul_comm (P ^ _),← div_div] at h
  have h1 : 1 ≤ 4 * P ^ 120 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp)
  exact (pow_le_pow_right₀ hp (show 800 ≤ k + 10 by omega)).trans
    ((one_le_div (by positivity)).mp (h1.trans h))

omit [DecidableEq V] in
theorem support_bound (hp : 128 ≤ P) :
    carried U P (ActiveVolume.cost A.card B.card t) ≤
      P ^ 600 * ActiveVolume.cost A.card B.card t := by
  have hp1 : 1 ≤ P := by linarith
  have hz := c.cost_one
  unfold carried
  have h : P ^ 520 + P ^ 500 ≤ P ^ 600 := by
    have h1 : P ^ 500 ≤ P ^ 520 := by gcongr; norm_num
    have h2 : 2 * P ^ 520 ≤ P ^ 521 := by rw [pow_succ' P 520]; gcongr; linarith
    linarith only [h1,h2,pow_le_pow_right₀ hp1 (show 521 ≤ 600 by decide)]
  exact (add_le_add c.support le_rfl).trans (by rw [← add_mul]; gcongr)

omit [DecidableEq V] in
theorem round (hp : 128 ≤ P) :
    ActiveVolume.Round A.card B.card m s t g v (P ^ 6) (P ^ 600)
      (carried U P (ActiveVolume.cost A.card B.card t))
      (P * ActiveVolume.count A.card m s t g v) (P * (m / B.card))
      (cutoff v t B.card P)
      (accuracy (ActiveVolume.tolerance A.card B.card m s t g) P) (last v) := by
  have hp1 : 1 ≤ P := by linarith
  have hp' : 0 < P := by linarith
  have ht := c.dense.ht
  have hs := c.dense.hs
  have ha := c.dense.ha
  have hm := c.dense.hm
  have hb := c.dense.hb
  have hz := c.cost_one
  have hu := c.positive
  have hv := c.volume
  have he := c.tol_pos
  have hn : 0 < ActiveVolume.count A.card m s t g v := by
    have := c.kept
    unfold ActiveVolume.count
    positivity
  refine ⟨c.dense,c.group,c.kept,c.volume,one_le_pow₀ hp1,pow_le_pow_right₀ hp1 (by decide),
    by unfold carried; positivity,c.support_bound hp,by positivity,?_,by positivity,?_,
    by unfold accuracy; positivity,?_,le_rfl,?_,fun _ => le_rfl⟩
  · exact mul_le_mul_of_nonneg_right (le_self_pow₀ hp1 (by decide)) hn.le
  · exact mul_le_mul_of_nonneg_right (le_self_pow₀ hp1 (by decide)) (by positivity)
  · unfold accuracy
    field_simp
    exact (by linarith : (4 : ℝ) ≤ P).trans (le_self_pow₀ hp1 (by decide))
  · intro h
    have heq := hv.antisymm' (of_decide_eq_true h)
    rw [cutoff,heq,one_mul]
    exact div_le_self (by positivity) (one_le_pow₀ hp1)

end Frame

theorem signed_budget {n : ℕ} (o : Overhead n P ε 400 L l) (ht : 1 ≤ t) :
    ActiveVolume.queryCap (P ^ 600) t l ≤ smallQuota P t := by
  have hp := o.pos
  have hp1 := o.one
  have h1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1 (n := 1800)) ht
  have h2 : (⌈90112 * ((P ^ 600) ^ 3 * t)⌉₊ : ℝ) ≤ 90113 * P ^ 1800 * t := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    linarith only [h1]
  have h3 : (360452 : ℝ) ≤ P ^ 3 := (by norm_num : (360452 : ℝ) ≤ 128 ^ 3).trans
    (pow_le_pow_left₀ (by norm_num) o.large 3)
  have hl := o.amp_le
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  unfold ActiveVolume.queryCap
  push_cast
  calc
    _ ≤ 4 * P * (90113 * P ^ 1800 * t) := by gcongr
    _ = 360452 * P ^ 1801 * t := by ring
    _ ≤ P ^ 3 * P ^ 1801 * t := by gcongr
    _ = P ^ 1804 * t := by ring
    _ ≤ _ := by gcongr; norm_num

end Bucket

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
