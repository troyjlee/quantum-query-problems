import Mathlib.RingTheory.Binomial
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-! # Centering signed Bernstein coefficients

The signed corrections in equations (9) and (10) of the proof draft are purely
finite binomial transforms. In particular the top argument of the resulting
binomial coefficient is a difference in the reals, even when the layer lies
strictly below the chosen change.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset

noncomputable section

/-- The coefficient of the term with exactly `j` signed factors, before truncation. -/
def signedChoose (h k j : ℕ) : ℝ :=
  ∑ i ∈ range (j + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((h - i).choose (j - i) : ℝ)

private theorem signedChoose_succ (h k j : ℕ) :
    signedChoose (h + 1) (k + 1) (j + 1) =
      signedChoose (h + 1) k (j + 1) - signedChoose h k j := by
  unfold signedChoose
  rw [sum_range_succ' _ (j + 1), sum_range_succ' _ (j + 1)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
  rw [add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- The centered binomial identity, valid on both sides of the chosen center `k`. -/
theorem signedChoose_eq (h k j : ℕ) (hj : j ≤ h) :
    signedChoose h k j = Ring.choose ((h : ℝ) - k) j := by
  induction k generalizing h j with
  | zero =>
    unfold signedChoose
    rw [sum_range_succ']
    simp [Ring.choose_natCast]
  | succ k ih =>
    cases j with
    | zero => simp [signedChoose]
    | succ j =>
      cases h with
      | zero => omega
      | succ h =>
        rw [signedChoose_succ, ih _ _ hj, ih h j (by omega), Nat.cast_succ, Nat.cast_succ,
          show (h : ℝ) + 1 - k = (h - k : ℝ) + 1 by ring,
          show (h : ℝ) + 1 - (k + 1) = h - k by ring, Ring.choose_succ_succ]
        ring

/-- Expansion of a layer of `h` distinguished coordinates with `i` fixed signed
factors. Each remaining coordinate contributes either a point mass or a signed
factor. `F j` denotes the symmetric pairing with a total of `j` signed factors. -/
def expandedLayer (h i : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (h - i + 1), ((h - i).choose a : ℝ) * F (i + a)

/-- Truncated alternating correction at the desired center `k`. -/
def centeredLayer (h k J : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (J + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * expandedLayer h i F

/-- The weight of a single term after collecting like signed factors. -/
def layerWeight (h k J j : ℕ) : ℝ :=
  ∑ i ∈ range (J + 1), if i ≤ j then
    (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((h - i).choose (j - i) : ℝ) else 0

/-- The correcting sum produces the generalized binomial coefficient through
the specified order, including at the last term retained. -/
theorem layerWeight_eq {h J j : ℕ} (k : ℕ) (hj : j ≤ J) (hJ : J ≤ h) :
    layerWeight h k J j = Ring.choose ((h : ℝ) - k) j := by
  rw [← signedChoose_eq _ _ _ (hj.trans hJ)]
  unfold layerWeight signedChoose
  rw [← sum_subset (range_mono (Nat.succ_le_succ hj)) (by
    intro i _ hi
    simp only [mem_range] at hi
    rw [ite_eq_right (by omega)])]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [ite_eq_left (by omega)]

/-- Reindex the triangular expansion by the total number of signed factors. -/
theorem centeredLayer_eq_sum {h J : ℕ} (k : ℕ) (hJ : J ≤ h) (F : ℕ → ℝ) :
    centeredLayer h k J F = ∑ j ∈ range (h + 1), layerWeight h k J j * F j := by
  unfold centeredLayer layerWeight
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [← sum_range_add_sum_Ico _ (show i ≤ h + 1 by omega)]
  rw [sum_eq_zero (s := range i) (by
    intro j hj
    have := mem_range.mp hj
    rw [ite_eq_right (by omega), zero_mul]), zero_add, sum_Ico_eq_sum_range]
  unfold expandedLayer
  rw [show h + 1 - i = h - i + 1 by omega, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  simp only [mul_assoc]


private theorem sum_natChoose (h : ℕ) :
    ∑ j ∈ range (h + 1), (h.choose j : ℝ) = 2 ^ h := by
  exact_mod_cast Nat.sum_range_choose h

/-- A pointwise binomial majorant for every collected weight. -/
theorem abs_layerWeight_le {h k J j : ℕ} (hj : j ≤ h) (hk : J ≤ k) :
    |layerWeight h k J j| ≤ 2 ^ k * (h.choose j : ℝ) := by
  unfold layerWeight
  rw [← sum_natChoose, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
      (fun _ _ _ => by positivity))
  intro i _
  by_cases hi : i ≤ j
  · rw [ite_eq_left hi, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    rw [← Nat.choose_symm (show j - i ≤ h - i by omega), ← Nat.choose_symm hj,
      show h - i - (j - i) = h - j by omega]
    exact Nat.choose_le_choose _ (Nat.sub_le ..)
  · rw [ite_eq_right hi, abs_zero]
    positivity

/-- Total absolute weight across all layers, used to discard the upper tail. -/
theorem sum_abs_layerWeight_le (h : ℕ) {k J : ℕ} (hk : J ≤ k) :
    ∑ j ∈ range (h + 1), |layerWeight h k J j| ≤ (2 : ℝ) ^ (k + h) := by
  rw [pow_add, ← sum_natChoose h, mul_sum]
  exact sum_le_sum fun j hj => abs_layerWeight_le (Nat.le_of_lt_succ (mem_range.mp hj)) hk

/-- The centering identity with an explicit expression for the remainder. -/
theorem centeredLayer_eq_main_add_tail {h J : ℕ} (k : ℕ) (hJ : J ≤ h) (F : ℕ → ℝ) :
    centeredLayer h k J F =
      (∑ j ∈ range (J + 1), Ring.choose ((h : ℝ) - k) j * F j) +
      ∑ j ∈ Ico (J + 1) (h + 1), layerWeight h k J j * F j := by
  rw [centeredLayer_eq_sum k hJ,
    ← sum_range_add_sum_Ico _ (Nat.succ_le_succ hJ)]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [layerWeight_eq k (Nat.le_of_lt_succ (mem_range.mp hj)) hJ]

/-- Equation (10), including all discarded terms. Only the pairings above
the truncation order need the uniform bound `δ`. -/
theorem abs_centeredLayer_sub_main_le {h k J : ℕ} (hJ : J ≤ h) (hk : J ≤ k)
    {F : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hF : ∀ j, J < j → j ≤ h → |F j| ≤ δ) :
    |centeredLayer h k J F -
      ∑ j ∈ range (J + 1), Ring.choose ((h : ℝ) - k) j * F j| ≤
      2 ^ (k + h) * δ := by
  rw [centeredLayer_eq_main_add_tail k hJ, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_layerWeight_le h hk) hδ)
  rw [sum_mul]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (show Ico (J + 1) (h + 1) ⊆ range (h + 1) from
      fun _ hj => mem_range.mpr (mem_Ico.mp hj).2) (fun _ _ _ => by positivity))
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hF j hj₁ (Nat.le_of_lt_succ hj₂)) (abs_nonneg _)

end
end QuantumQueryProblems.ImageSize.Lower
