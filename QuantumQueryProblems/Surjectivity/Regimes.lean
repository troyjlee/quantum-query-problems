import QuantumQueryProblems.Surjectivity.Tight

set_option linter.style.header false

/-! # Three consequences for different alphabet sizes

These specialize the same uniform estimate. All exponents are real,
including the exponent inside the floor in the intermediate example.
-/

namespace QuantumQueryProblems.Surjectivity

open Real

variable {N R : ℕ}

private theorem weighted_power (hn : 0 < N) (a : ℝ) :
    √(N : ℝ) * ((N : ℝ) ^ a) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 + a * (1 / 4) : ℝ) := by
  rw [sqrt_eq_rpow, ← rpow_mul (by positivity), ← rpow_add (by positivity)]

private theorem double_power {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ 2 * y) (ha : 0 ≤ a) (ha' : a ≤ 1) : x ^ a ≤ 2 * y ^ a := by
  apply (rpow_le_rpow hx h ha).trans
  rw [mul_rpow (by norm_num) hy]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha'

private theorem specialize_bound {x : ℝ} (hR : 2 ≤ R) (hN : R ≤ N)
    (h₁ : x ≤ 2 * scale N R) (h₂ : scale N R ≤ 2 * x) :
    x / 2 ^ 47 ≤ (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 12 * x := by
  obtain ⟨hl, hu⟩ := approxDegree_tight hR hN
  constructor <;> linarith

/-- When the range is at most half the list, the degree is of order √N R^(1/4). -/
theorem small_alphabet (hR : 2 ≤ R) (hN : 2 * R ≤ N) :
    √(N : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) / 2 ^ 47 ≤ (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 12 * (√(N : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) := by
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have he : (R : ℝ) ^ (2 / 3 : ℝ) ≤ √(N : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) := by
    apply le_trans (b := √(R : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ))
    · rw [sqrt_eq_rpow, ← rpow_add (by linarith)]
      exact rpow_le_rpow_of_exponent_le hr (by norm_num)
    · exact mul_le_mul_of_nonneg_right
        (sqrt_le_sqrt (by exact_mod_cast (show R ≤ N by omega))) (by positivity)
  apply specialize_bound hR (by omega)
  all_goals
    unfold scale
    rw [min_eq_right (show R ≤ N - R by omega)]
    linarith [show 0 ≤ (R : ℝ) ^ (2 / 3 : ℝ) by positivity]

/-- The degree stays of order N^(2/3) throughout the near-square range. -/
theorem near_square (hR : 2 ≤ R) (hN : R ≤ N) (hr : N ≤ 2 * R)
    (hs : ((N - R : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ)) :
    (N : ℝ) ^ (2 / 3 : ℝ) / 2 ^ 47 ≤ (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 12 * (N : ℝ) ^ (2 / 3 : ℝ) := by
  have hn : 0 < N := by omega
  have he : √(N : ℝ) * ((N - R : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    apply (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hs (by norm_num : (0 : ℝ) ≤ 1 / 4)) (sqrt_nonneg _)).trans
    rw [weighted_power hn, show (1 / 2 + 2 / 3 * (1 / 4) : ℝ) = 2 / 3 by norm_num]
  apply specialize_bound hR hN
  · unfold scale
    apply le_trans (double_power (a := 2 / 3) (by positivity) (Nat.cast_nonneg R)
      (by exact_mod_cast hr) (by norm_num) (by norm_num))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  · unfold scale
    rw [min_eq_left (show N - R ≤ R by omega), two_mul]
    exact add_le_add (rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)) he

/-- The example with slack floor(N^(5/6)) has degree of order N^(17/24)
for every N ≥ 64. This includes the rounding of the alphabet size. -/
theorem intermediate_range (hN : 64 ≤ N) :
    let R := N - ⌊(N : ℝ) ^ (5 / 6 : ℝ)⌋₊
    (N : ℝ) ^ (17 / 24 : ℝ) / 2 ^ 47 ≤ (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 12 * (N : ℝ) ^ (17 / 24 : ℝ) := by
  intro R
  let x := (N : ℝ) ^ (5 / 6 : ℝ)
  let s := ⌊x⌋₊
  have hn : 0 < N := by omega
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have h₁ : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 6 ≠ 0)).mp
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
    exact_mod_cast hN
  have hx : 2 ≤ x := h₁.trans (rpow_le_rpow_of_exponent_le hn' (by norm_num))
  have hs : (s : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hs' : x ≤ 2 * (s : ℝ) := by
    have h : x < (s : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hsn : 2 * s ≤ N := by
    have h : 2 * (s : ℝ) ≤ N := by
      apply (mul_le_mul h₁ hs (Nat.cast_nonneg s) (by positivity)).trans
      unfold x
      rw [← rpow_add (by positivity)]
      norm_num
    exact_mod_cast h
  have hr : R = N - s := rfl
  have hm : min (N - R) R = s := by omega
  have he : √(N : ℝ) * x ^ (1 / 4 : ℝ) = (N : ℝ) ^ (17 / 24 : ℝ) := by
    unfold x
    rw [weighted_power hn]
    norm_num
  have hR : R ≤ N := by omega
  apply specialize_bound (by omega : 2 ≤ R) hR
  · unfold scale
    rw [hm, ← he]
    have h := double_power (a := 1 / 4) (by linarith) (Nat.cast_nonneg s) hs'
      (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg (N : ℝ)),
      show 0 ≤ (R : ℝ) ^ (2 / 3 : ℝ) by positivity]
  · unfold scale
    rw [hm, two_mul]
    apply add_le_add
    · exact (rpow_le_rpow (Nat.cast_nonneg R) (Nat.cast_le.mpr hR)
        (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans
        (rpow_le_rpow_of_exponent_le hn' (by norm_num))
    · rw [← he]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg s) hs (by norm_num))
        (sqrt_nonneg _)

end QuantumQueryProblems.Surjectivity
