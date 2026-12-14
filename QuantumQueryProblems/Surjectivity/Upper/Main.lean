import QuantumQueryProblems.Surjectivity.Upper.Finite

set_option linter.style.header false

/-! # Uniform upper bound for the approximate degree of surjectivity -/

namespace QuantumQueryProblems.Surjectivity.Upper

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R k : ℕ}

private theorem rounded_root {x : ℝ} (hx : 1 ≤ x) :
    √(⌈x⌉₊ : ℝ) ≤ 2 * √x := by
  have hx₀ : 0 ≤ x := by linarith
  rw [sqrt_le_iff, mul_pow, sq_sqrt hx₀]
  exact ⟨by positivity, by linarith [Nat.ceil_lt_add_one hx₀]⟩

private theorem root_square {x : ℝ} (h : √(R : ℝ) ≤ x) : R ≤ ⌈x⌉₊ ^ 2 := by
  have h' := (sqrt_le_iff.mp (h.trans (Nat.le_ceil x))).2
  exact_mod_cast h'

private theorem quarter (m : ℕ) : √(√(m : ℝ)) = (m : ℝ) ^ (1 / 4 : ℝ) := by
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul (by positivity)]
  norm_num

private theorem weighted_root (hn : 0 < N) :
    √(N : ℝ) * √((N : ℝ) ^ (1 / 3 : ℝ)) = (N : ℝ) ^ (2 / 3 : ℝ) := by
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
  norm_num

private theorem alphabet_cost (h : N ≤ 2 * R) :
    (N : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * (R : ℝ) ^ (2 / 3 : ℝ) := by
  apply (rpow_le_rpow (by positivity) (show (N : ℝ) ≤ 2 * R by exact_mod_cast h)
    (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans
  rw [mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (2 / 3 : ℝ) ≤ 1)

private theorem additional_cost (hk : 0 < k) (hkn : k ≤ N) (hnk : N ≤ k ^ 3) :
    (N : ℝ) / k + k ≤ 2 * (√(N : ℝ) * √(k : ℝ)) := by
  have h₁ : (k : ℝ) ≤ √(N : ℝ) * √(k : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) (by positivity)
  have h₂ : (N : ℝ) / k ≤ √(N : ℝ) * √(k : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left
      (show (N : ℝ) ≤ (k : ℝ) ^ 3 by exact_mod_cast hnk) (Nat.cast_nonneg (α := ℝ) N)]
  linarith

private theorem small_case (hR : 2 ≤ R) (h : 2 * R ≤ N) :
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 11 * scale N R := by
  have hr : 1 ≤ √(R : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast (show 1 ≤ R by omega)
  have hk : 0 < ⌈√(R : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have he := small_upper (by omega : 0 < N) hk (root_square (le_refl √(R : ℝ)))
  have hd := rounded_root hr
  rw [quarter] at hd
  unfold scale
  rw [min_eq_right (show R ≤ N - R by omega)]
  linarith [mul_le_mul_of_nonneg_left hd (sqrt_nonneg (N : ℝ)),
    show 0 ≤ (R : ℝ) ^ (2 / 3 : ℝ) by positivity,
    show 0 ≤ √(N : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) by positivity]

private theorem large_case (hR : 2 ≤ R) (hN : R ≤ N) (h : N ≤ 2 * R) :
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 11 * scale N R := by
  let s := N - R
  let z := (N : ℝ) ^ (1 / 3 : ℝ)
  let x := max z (√(s : ℝ))
  let k := ⌈x⌉₊
  have hn : 0 < N := by omega
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hz : 1 ≤ z := one_le_rpow hn' (by norm_num)
  have hx : 1 ≤ x := hz.trans (le_max_left _ _)
  have hk : 0 < k := Nat.ceil_pos.mpr (by linarith)
  have hkn : k ≤ N := by
    apply Nat.ceil_le.mpr
    apply max_le
    · simpa [z] using rpow_le_rpow_of_exponent_le hn' (by norm_num : (1 / 3 : ℝ) ≤ 1)
    · rw [sqrt_le_iff]
      have hs : (s : ℝ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
      exact ⟨by positivity, by nlinarith⟩
  have hnk : N ≤ k ^ 3 := by
    have h₁ : z ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.le_ceil x)
    have h₂ := pow_le_pow_left₀ (zero_le_one.trans hz) h₁ 3
    have he : z ^ 3 = (N : ℝ) := by
      unfold z
      rw [← rpow_mul_natCast (by positivity)]
      norm_num
    rw [he] at h₂
    exact_mod_cast h₂
  have hs : N - R ≤ k ^ 2 := root_square (le_max_right z √(s : ℝ))
  have hmain := large_upper hn hN hk hs
  have hcost := additional_cost hk hkn hnk
  have hscale : √(N : ℝ) * √x ≤ 2 * scale N R := by
    unfold scale
    rw [min_eq_left (show N - R ≤ R by omega)]
    change _ ≤ 2 * ((R : ℝ) ^ (2 / 3 : ℝ) + √(N : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))
    by_cases hx' : √(s : ℝ) ≤ z
    · unfold x
      rw [max_eq_left hx', show √(N : ℝ) * √z = _ from weighted_root hn]
      linarith [alphabet_cost h, show 0 ≤ √(N : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) by positivity]
    · unfold x
      rw [max_eq_right (le_of_not_ge hx'), quarter]
      linarith [show 0 ≤ (R : ℝ) ^ (2 / 3 : ℝ) by positivity,
        show 0 ≤ √(N : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) by positivity]
  have hr : √(k : ℝ) ≤ 2 * √x := rounded_root hx
  linarith [mul_le_mul_of_nonneg_left hr (sqrt_nonneg (N : ℝ)),
    show 0 ≤ scale N R by unfold scale; positivity]

/-- The upper bound of Sections 5–6 with an explicit constant for all
list lengths and alphabet sizes in the nonconstant regime. -/
theorem degree_upper (hR : 2 ≤ R) (hN : R ≤ N) :
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 11 * scale N R := by
  rcases le_total (2 * R) N with h | h
  · exact small_case hR h
  · exact large_case hR hN h

end
end QuantumQueryProblems.Surjectivity.Upper
