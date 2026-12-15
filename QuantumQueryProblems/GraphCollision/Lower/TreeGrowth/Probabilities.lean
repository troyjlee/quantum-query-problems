import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Sizes
import QuantumQueryProblems.GraphCollision.Lower.Parameters

set_option linter.style.header false

/-!
# Three probabilities in the tree adversary

The choice of the point probability balances the empty word at a planted
label. A bound exponential in the number of levels is absorbed by R.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

open Real
noncomputable section

def intensity (z : ℕ) : ℝ := log z / 10
def activate (z : ℕ) : ℝ := intensity z / z
def mark (z d : ℕ) : ℝ := intensity z / d
def plant (z k d : ℕ) : ℝ :=
  mark z d / ((1 - activate z) ^ (k * (z - 1)) * (1 - mark z d) ^ (d - 1))

structure Balanced (z k d : ℕ) (p r s : ℝ) : Prop where
  active : 0 < r
  active_cap : r ≤ 1/2
  label : 0 < s
  label_cap : s ≤ 1/2
  point : 0 < p
  order : s ≤ p
  point_cap : p * d ≤ radix z k
  level_mean : z * r = log z / 10
  terminal_mean : d * s = log z / 10
  balance : p * (1-r) ^ (k * (z-1)) * (1-s) ^ (d-1) = s

variable {z k d : ℕ}

private theorem survival {u : ℝ} {a b : ℕ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (hab : a ≤ b) : exp (-2 * (b * u)) ≤ (1-u) ^ a := by
  calc
    _ = (exp (-2 * u)) ^ b := by rw [← exp_nat_mul]; congr 1; ring
    _ ≤ (1-u) ^ b := pow_le_pow_left₀ (exp_pos _).le (exp_neg_two_mul_le_one_sub hu hu') b
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hab

theorem balanced (hz : 1 < z) (hd : z ≤ d) (k : ℕ) :
    Balanced z k d (plant z k d) (activate z) (mark z d) := by
  have hz' : 1 < (z : ℝ) := by exact_mod_cast hz
  have hzd : (z : ℝ) ≤ d := by exact_mod_cast hd
  have hz0 : (0 : ℝ) < z := by linarith
  have hd0 := hz0.trans_le hzd
  have hl := log_pos hz'
  have hls := log_le_sub_one_of_pos hz0
  let r := activate z
  let s := mark z d
  let p := plant z k d
  have hr : 0 < r := by unfold r activate intensity; positivity
  have hs : 0 < s := by unfold s mark intensity; positivity
  have hr' : r ≤ 1/2 := by
    unfold r activate intensity
    rw [div_le_iff₀ hz0]; linarith
  have hs' : s ≤ 1/2 := by
    unfold s mark intensity
    rw [div_le_iff₀ hd0]; linarith
  have hzr : z * r = log z / 10 := by unfold r activate intensity; field_simp
  have hds : d * s = log z / 10 := by unfold s mark intensity; field_simp
  let D := (1-r) ^ (k * (z-1)) * (1-s) ^ (d-1)
  have hx : 0 < 1-r := by linarith
  have hy : 0 < 1-s := by linarith
  have hD : 0 < D := by unfold D; positivity
  have hd1 : D ≤ 1 :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ (1-r) ^ (k*(z-1)))
      (pow_le_one₀ hy.le (by linarith))).trans (pow_le_one₀ hx.le (by linarith))
  have hp : p * D = s := div_mul_cancel₀ _ hD.ne'
  have hpp : 0 < p := div_pos hs hD
  refine ⟨hr,hr',hs,hs',hpp,hp.symm.le.trans (mul_le_of_le_one_right hpp.le hd1),
    ?_,hzr,hds,?_⟩
  · have h₁ := survival (a := k*(z-1)) (b := k*z) hr.le hr' (Nat.mul_le_mul_left _ (by omega))
    have h₂ := survival (a := d-1) (b := d) hs.le hs' (by omega)
    have hDl : exp (-2 * ((k+1 : ℝ) * (log z / 10))) ≤ D := by
      have h := mul_le_mul h₁ h₂ (exp_pos _).le (by positivity)
      rw [← exp_add, Nat.cast_mul,mul_assoc, hzr,hds] at h
      convert h using 2
      ring
    have hc : log z / 10 ≤ exp ((k+1 : ℝ) * log z) * D := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hDl (exp_pos _).le)
      rw [← exp_add]
      apply le_trans _ (add_one_le_exp _)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hl.le]
    have hR : (radix z k : ℝ) = exp ((k + 1 : ℝ) * log z) := by
      rw [radix,Nat.cast_pow,← exp_log hz0,← exp_nat_mul,log_exp]
      push_cast
      rfl
    apply le_of_mul_le_mul_right _ hD
    change p * d * D ≤ (radix z k : ℝ) * D
    rw [mul_comm p,mul_assoc,hp,hds,hR]
    exact hc
  · rw [mul_assoc]
    exact hp

theorem label_count_ge (hz : 1 ≤ z) (k : ℕ) : z ≤ labels z k :=
  (z_le_terminal hz k).trans ((terminal_le_width hz k).trans (Nat.le_self_pow (by decide) _))

theorem balanced_tree (hz : 1 < z) (k : ℕ) :
    Balanced z k (labels z k) (plant z k (labels z k)) (activate z) (mark z (labels z k)) :=
  balanced hz (label_count_ge hz.le k) k

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
