import QuantumQueryProblems.ImageSize.Lower.Nodes
import QuantumQueryProblems.ImageSize.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false

/-! # The dual stencil for arbitrary image-size profiles

Center the stencil at any Boolean change. Its factorial ratio compensates
for the exponential dependence of the centering error on the squared distance
from the change. The same stencil retains constant correlation independently
of the values of the profile on all other nodes.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Real QuantumQueryComplexity

noncomputable section

variable {k s j : ℕ}

private theorem factorial_ratio_choose (hj : j ≤ s) :
    (s.factorial : ℝ) * s.factorial /
      ((s + j).factorial * ((s - j).factorial : ℝ)) =
      (s.choose j : ℝ) / (s + j).choose j := by
  rw [choose_ratio_eq_descFactorial]
  have h₀ : ((s - j).factorial : ℝ) * s.descFactorial j = s.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hj
  have h₁ : (s.factorial : ℝ) * (s + j).descFactorial j = (s + j).factorial := by
    have h := Nat.factorial_mul_descFactorial (show j ≤ s + j by omega)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  conv_rhs =>
    rw [← mul_div_mul_left _ _
      (show (s.factorial : ℝ) * (s - j).factorial ≠ 0 by positivity)]
  congr 1
  · rw [mul_assoc, h₀]
  · rw [mul_right_comm, h₁]

/-- The factorial ratio from the grid compensates for the Gaussian weight.
It suffices that the exponential denominator be at least `s+j`. -/
theorem grid_factorial_decay (hj : 1 ≤ j) (hjs : j ≤ s) (hsk : s + j ≤ k + 1) :
    (s.factorial : ℝ) * s.factorial /
        ((s + j).factorial * ((s - j).factorial : ℝ)) *
      exp ((j : ℝ) ^ 2 / (k + 1 : ℝ)) ≤ 1 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hpos : 0 < (s : ℝ) + j := by positivity
  have hle : (s : ℝ) + j ≤ k + 1 := by exact_mod_cast hsk
  rw [factorial_ratio_choose hjs]
  have hratio := choose_ratio_le_pow (show s ≤ s + j by omega) j
  rw [Nat.cast_add] at hratio
  refine (mul_le_mul_of_nonneg_right hratio (exp_pos _).le).trans ?_
  have hbase : (s : ℝ) / (s + (j : ℝ)) ≤ exp (-((j : ℝ) / (s + (j : ℝ)))) := by
    refine le_trans (le_of_eq ?_) (add_one_le_exp _)
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase j)
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add, exp_le_one_iff]
  have h := div_le_div_of_nonneg_left (sq_nonneg (j : ℝ)) hpos hle
  rw [mul_neg, ← mul_div_assoc, ← sq]
  linarith

/-- A weighted grid term is still bounded by a telescoping difference. -/
theorem thresholdNodes_weighted_offset_le (hk : 1 ≤ k) (hs : 64 * s ≤ k)
    (hj : j ∈ range s) :
    |dualWeight (thresholdNodes k s) k (k + 32 * (j + 1))| *
      exp (((j : ℝ) + 1) ^ 2 / (k + 1 : ℝ)) ≤
      (1 / 4) * (1 / ((j : ℝ) + 1) - 1 / (j + 1 + 1)) := by
  have hjs := mem_range.mp hj
  have hdec := grid_factorial_decay (show 1 ≤ j + 1 by omega)
    (show j + 1 ≤ s by omega) (show s + (j + 1) ≤ k + 1 by omega)
  rw [Nat.cast_add j 1, Nat.cast_one] at hdec
  have hpos : 0 < (32 * ((j : ℝ) + 1)) ^ 2 - 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [thresholdNodes_abs_offset hk hs (by omega) (by omega), Nat.cast_add j 1, Nat.cast_one,
    mul_comm ((32 * ((j : ℝ) + 1)) ^ 2 - 1), div_mul_eq_div_div, div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right hdec hpos.le).trans ?_
  field_simp
  rw [← mul_pow, div_le_iff₀ hpos]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem thresholdNodes_weighted_tail_le (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    ∑ j ∈ range s, |dualWeight (thresholdNodes k s) k (k + 32 * (j + 1))| *
      exp (((j : ℝ) + 1) ^ 2 / (k + 1 : ℝ)) ≤ 1 / 4 := by
  refine (sum_le_sum (s := range s)
    (fun _ hj => thresholdNodes_weighted_offset_le hk hs hj)).trans ?_
  have h := sum_range_sub' (fun j : ℕ => 1 / ((j : ℝ) + 1)) s
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one] at h
  rw [← mul_sum, h]
  linarith [show 0 ≤ 1 / ((s : ℝ) + 1) by positivity]

private theorem unit_exp_bound (k : ℕ) : exp (1 / (1024 * (k + 1 : ℝ))) ≤ 3 := by
  apply le_trans _ exp_one_lt_three.le
  rw [exp_le_exp, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Uniform weighted absolute mass for the integer stencil. -/
theorem thresholdNodes_weighted_sum_le (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    ∑ h ∈ thresholdNodes k s, |dualWeight (thresholdNodes k s) k h| *
      exp (((h : ℝ) - k) ^ 2 / (1024 * (k + 1 : ℝ))) ≤ 8 := by
  let w := dualWeight (thresholdNodes k s) k
  let U := fun h : ℕ => |w h| * exp (((h : ℝ) - k) ^ 2 / (1024 * (k + 1 : ℝ)))
  have hc : U k = 1 := by simp [U, w, dualWeight_self]
  have hplus : U (k + 1) = |w (k + 1)| * exp (1 / (1024 * (k + 1 : ℝ))) := by simp [U]
  have hminus : U (k - 1) = U (k + 1) := by
    rw [hplus]
    unfold U
    rw [show w (k - 1) = w (k + 1) from thresholdNodes_unit hk hs, Nat.cast_sub hk,
      Nat.cast_one, show ((k : ℝ) - 1 - k) ^ 2 = 1 by ring]
  have hpair :
      ∑ i ∈ range s, (U (k - 32 * (i + 1)) + U (k + 32 * (i + 1))) =
      2 * ∑ i ∈ range s, |w (k + 32 * (i + 1))| *
        exp (((i : ℝ) + 1) ^ 2 / (k + 1 : ℝ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold U
    rw [show w (k - 32 * (i + 1)) = w (k + 32 * (i + 1)) from thresholdNodes_offset hk hs hi,
      Nat.cast_sub (by omega : 32 * (i + 1) ≤ k)]
    push_cast
    rw [show ((k : ℝ) - 32 * (i + 1) - k) ^ 2 / (1024 * (k + 1)) =
        ((i : ℝ) + 1) ^ 2 / (k + 1 : ℝ) by field_simp; ring,
      show ((k : ℝ) + 32 * (i + 1) - k) ^ 2 / (1024 * (k + 1)) =
        ((i : ℝ) + 1) ^ 2 / (k + 1 : ℝ) by field_simp; ring]
    ring
  have htail := thresholdNodes_tail_le hk hs
  have habs := (abs_sum_le_sum_abs ..).trans htail
  have hunit : |w (k + 1)| ≤ 3 / 4 := by
    unfold w
    rw [abs_le] at habs ⊢
    constructor <;> linarith [thresholdNodes_right_sum hk hs]
  have hu : U (k + 1) ≤ 3 / 4 * 3 := by
    rw [hplus]
    exact mul_le_mul hunit (unit_exp_bound k) (exp_pos _).le (by norm_num)
  change ∑ h ∈ thresholdNodes k s, U h ≤ 8
  rw [thresholdNodes_sum hk hs, hminus, hc, hpair]
  have hd : ∑ i ∈ range s, |w (k + 32 * (i + 1))| *
      exp (((i : ℝ) + 1) ^ 2 / (k + 1 : ℝ)) ≤ 1 / 4 :=
    thresholdNodes_weighted_tail_le hk hs
  linarith


private theorem bit_gap (x y z : Bool) (hyz : y ≠ z) :
    (1 : ℝ) / 4 + 1 / 4 * (1 + |bit x + bit z - 1|) ≤ |bit y - (bit x + bit z) / 2| := by
  cases x <;> cases y <;> cases z <;> first | contradiction | norm_num

/-- Every Boolean change at the center yields a correlation bounded away
from zero, irrespective of all other values of the profile. -/
theorem thresholdNodes_profile_gap (hk : 1 ≤ k) (hs : 64 * s ≤ k) (g : ℕ → Bool)
    (hg : g k ≠ g (k + 1)) :
    1 / 4 ≤ |∑ h ∈ thresholdNodes k s, dualWeight (thresholdNodes k s) k h * bit (g h)| := by
  let w := dualWeight (thresholdNodes k s) k
  let G := fun h => bit (g h)
  let a := G (k - 1) + G (k + 1)
  let Q := 1 + |a - 1|
  let W := fun i => w (k + 32 * (i + 1))
  let H := fun i => G (k - 32 * (i + 1)) + G (k + 32 * (i + 1)) - a
  have hgap : 1 / 4 + 1 / 4 * Q ≤ |G k - a / 2| := bit_gap _ _ _ hg
  have hb (i : ℕ) : |H i| ≤ Q := by
    rw [abs_le]
    dsimp only [H, Q, G]
    constructor <;> linarith [le_abs_self (a - 1), neg_le_abs (a - 1),
      bit_nonneg (g (k - 32 * (i + 1))), bit_nonneg (g (k + 32 * (i + 1))),
      bit_le_one (g (k - 32 * (i + 1))), bit_le_one (g (k + 32 * (i + 1)))]
  have hr : |∑ i ∈ range s, W i * H i| ≤ 1 / 4 * Q := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show ∑ i ∈ range s, |W i| ≤ 1 / 4 from thresholdNodes_tail_le hk hs)
      (show 0 ≤ Q by unfold Q; positivity))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  have hp (i : ℕ) (hi : i ∈ range s) :
      w (k - 32 * (i + 1)) * G (k - 32 * (i + 1)) +
        w (k + 32 * (i + 1)) * G (k + 32 * (i + 1)) = W i * H i + W i * a := by
    rw [show w (k - 32 * (i + 1)) = w (k + 32 * (i + 1)) from thresholdNodes_offset hk hs hi]
    unfold W H
    ring
  have he : (∑ h ∈ thresholdNodes k s, w h * G h) - (∑ i ∈ range s, W i * H i) =
      G k - a / 2 := by
    have hw : w (k + 1) + ∑ i ∈ range s, W i = -1 / 2 := thresholdNodes_right_sum hk hs
    rw [thresholdNodes_sum hk hs, show w (k - 1) = w (k + 1) from thresholdNodes_unit hk hs,
      show w k = 1 from dualWeight_self _ _, sum_congr rfl hp, sum_add_distrib, ← sum_mul]
    have hu := congrArg (fun x : ℝ => x * a) hw
    dsimp only [a] at hu ⊢
    linarith
  have hh := abs_sub_le (∑ h ∈ thresholdNodes k s, w h * G h) 0
    (∑ i ∈ range s, W i * H i)
  rw [he, sub_zero, zero_sub, abs_neg] at hh
  change 1 / 4 ≤ |∑ h ∈ thresholdNodes k s, w h * G h|
  linarith


/-- A normalized dual for an arbitrary change, with an exponential weight
on the squared distance from the center. The two nodes `0,1` cover the
endpoint case. -/
theorem exists_weighted_nodes (k : ℕ) (g : ℕ → Bool) (hg : g k ≠ g (k + 1)) :
    ∃ (q : ℕ) (nodes : Finset ℕ),
      0 < q ∧ k + 1 ≤ 32 * q ∧ q ≤ 2 * (k + 1) ∧ q + 1 = nodes.card ∧
      (∀ h ∈ nodes, k / 2 ≤ h ∧ h ≤ 2 * (k + 1)) ∧
      (∑ h ∈ nodes, |dualWeight nodes k h|) ≤ 3 ∧
      (∑ h ∈ nodes, |dualWeight nodes k h| *
        exp (((h : ℝ) - k) ^ 2 / (1024 * (k + 1 : ℝ)))) ≤ 8 ∧
      1 / 4 ≤ |∑ h ∈ nodes, dualWeight nodes k h * bit (g h)| := by
  by_cases hk : 1 ≤ k
  · let s := k / 64
    have hs : 64 * s ≤ k := by unfold s; omega
    refine ⟨2 * s + 2, thresholdNodes k s, by omega, ?_, by omega, ?_, ?_,
      thresholdNodes_abs_sum_le hk hs, thresholdNodes_weighted_sum_le hk hs,
      thresholdNodes_profile_gap hk hs g hg⟩
    · unfold s
      omega
    · rw [card_thresholdNodes hk hs]
    · intro h hh
      obtain ⟨hl, hu⟩ := thresholdNodes_bounds hk hs hh
      exact ⟨hl, by omega⟩
  have hk₀ : k = 0 := by omega
  subst k
  let H : Finset ℕ := {0, 1}
  have h₀ : dualWeight H 0 0 = 1 := dualWeight_self _ _
  have h₁ : dualWeight H 0 1 = -1 := by
    rw [dualWeight, show H.erase 1 = {0} by decide]
    norm_num [H]
  refine ⟨1, H, by norm_num, by norm_num, by norm_num, by norm_num [H], ?_, ?_, ?_, ?_⟩
  · intro h hh
    simp only [H, mem_insert, mem_singleton] at hh
    omega
  · rw [show H = {0, 1} from rfl, sum_pair (by decide), h₀, h₁]
    norm_num
  · rw [show H = {0, 1} from rfl, sum_pair (by decide), h₀, h₁]
    have he := unit_exp_bound 0
    norm_num at he ⊢
    linarith
  · rw [show H = {0, 1} from rfl, sum_pair (by decide), h₀, h₁]
    change g 0 ≠ g 1 at hg
    cases h : g 0 <;> cases h' : g 1 <;> rw [h, h'] at hg <;> first | contradiction | norm_num

end
end QuantumQueryProblems.ImageSize.Lower
