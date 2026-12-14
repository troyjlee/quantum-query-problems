import QuantumQueryProblems.Surjectivity.Restrictions
import QuantumQueryProblems.Surjectivity.Lower.Scale

set_option linter.style.header false

/-! # Constant-error lower bound for surjectivity

Combine the two elementary restrictions with the large-slack experiment.
The bound holds for every polynomial on the list indicators, including
when N = R or R = 2.
-/

namespace QuantumQueryProblems.Surjectivity

open Real QuantumQueryComplexity

variable {N R : ℕ}

namespace Lower

private theorem cube (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← rpow_mul_natCast hx]
  norm_num

private theorem restrictions (hR : 2 ≤ R) (hN : R ≤ N) :
    let d := approxDegree N R (1 / 3)
    R ^ 2 ≤ (64 * d) ^ 3 ∧ N ≤ (128 * d) ^ 2 := by
  intro d
  have hor : N - R + 1 ≤ 32 * d ^ 2 := by
    have h := or_lower hR hN
    have h' : ((N - R : ℕ) : ℝ) + 1 ≤ 32 * (d : ℝ) ^ 2 := by
      change (((N - R : ℕ) : ℝ) + 1) / 32 ≤ (d : ℝ) ^ 2 at h
      linarith
    exact_mod_cast h'
  have hd : 1 ≤ d := by
    by_contra! hn
    have : d = 0 := by omega
    simp [this] at hor
  have hed : R ^ 2 ≤ (64 * d) ^ 3 := by
    by_cases h : 3 ≤ R
    · have h₁ := element_lower h hN (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
      have hv : 1 / 2 ≤ √(1 - 2 * (1 / 3 : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have h₂ : ((R - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ 32 * (d : ℝ) := by
        change _ ≤ (d : ℝ) at h₁
        linarith [mul_le_mul_of_nonneg_right hv
          (show 0 ≤ ((R - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) by positivity)]
      have h₃ := pow_le_pow_left₀ (by positivity) h₂ 3
      rw [cube _ (by positivity)] at h₃
      have h₄ : (R - 1) ^ 2 ≤ (32 * d) ^ 3 := by exact_mod_cast h₃
      calc
        R ^ 2 ≤ (2 * (R - 1)) ^ 2 := Nat.pow_le_pow_left (by omega) _
        _ = 4 * (R - 1) ^ 2 := by ring
        _ ≤ 4 * (32 * d) ^ 3 := Nat.mul_le_mul_left _ h₄
        _ ≤ (64 * d) ^ 3 := by ring_nf; omega
    · calc
        R ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ 64 ^ 3 := by decide
        _ ≤ (64 * d) ^ 3 := Nat.pow_le_pow_left (by omega) _
  refine ⟨hed, ?_⟩
  have hr : R ≤ (64 * d) ^ 2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact hed.trans (Nat.pow_le_pow_right (by omega) (by decide))
  rw [mul_pow] at hr ⊢
  omega

/-- The integer form of the second term, valid across the entire range. -/
theorem fourth_power_lower (hR : 2 ≤ R) (hN : R ≤ N) :
    N ^ 2 * min (N - R) R ≤ (2 ^ 45 * approxDegree N R (1 / 3)) ^ 4 := by
  let d := approxDegree N R (1 / 3)
  obtain ⟨hed, hsize⟩ := restrictions hR hN
  by_cases hu : 2 ^ 40 ≤ min (N - R) R
  · by_cases hs : N ^ 2 ≤ (N - R) ^ 3
    · exact large_slack hN hu hs
    have hn : N ≤ 2 * R := by
      by_contra! h
      have h₁ := Nat.pow_le_pow_left (show N ≤ 2 * (N - R) by omega) 2
      have h₂ := Nat.mul_le_mul_right ((N - R) ^ 2) (show 4 ≤ N - R by omega)
      exact hs (h₁.trans (by rw [mul_pow, pow_succ (N - R) 2, mul_comm ((N - R) ^ 2)]; exact h₂))
    have hn' : N ^ 2 ≤ (128 * d) ^ 3 := by
      calc
        N ^ 2 ≤ (2 * R) ^ 2 := Nat.pow_le_pow_left hn _
        _ = 4 * R ^ 2 := by ring
        _ ≤ 4 * (64 * d) ^ 3 := Nat.mul_le_mul_left _ hed
        _ ≤ (128 * d) ^ 3 := by ring_nf; omega
    have hu' : min (N - R) R ≤ 128 * d := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      exact (Nat.pow_le_pow_left (min_le_left _ _) 3).trans ((le_of_not_ge hs).trans hn')
    calc
      _ ≤ (128 * d) ^ 3 * (128 * d) := Nat.mul_le_mul hn' hu'
      _ = (128 * d) ^ 4 := by ring
      _ ≤ (2 ^ 45 * d) ^ 4 := Nat.pow_le_pow_left (by omega) _
  · calc
      _ ≤ ((128 * d) ^ 2) ^ 2 * 2 ^ 40 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hsize _) (le_of_not_ge hu)
      _ = (2 ^ 17 * d) ^ 4 := by ring
      _ ≤ (2 ^ 45 * d) ^ 4 := Nat.pow_le_pow_left (by omega) _

/-- Polynomial approximation on a list of length N over R labels must
have degree at least the scale in Sections 1–4 divided by 2^46. -/
theorem degree_lower (hR : 2 ≤ R) (hN : R ≤ N) :
    scale N R / 2 ^ 46 ≤ (approxDegree N R (1 / 3) : ℝ) := by
  let d := approxDegree N R (1 / 3)
  let u := min (N - R) R
  have h₁ : (R : ℝ) ^ (2 / 3 : ℝ) ≤ 64 * (d : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [cube _ (by positivity)]
    exact_mod_cast (restrictions hR hN).1
  have h₂ : √(N : ℝ) * (u : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ 45 * (d : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    have hu : ((u : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (u : ℝ) := by
      rw [← rpow_mul_natCast (by positivity)]
      norm_num
    have hn : (√(N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_sqrt (by positivity)]
    rw [mul_pow, hu, hn]
    exact_mod_cast fourth_power_lower hR hN
  rw [div_le_iff₀ (by positivity)]
  change (R : ℝ) ^ (2 / 3 : ℝ) + √(N : ℝ) * (u : ℝ) ^ (1 / 4 : ℝ) ≤ (d : ℝ) * 2 ^ 46
  linarith [Nat.cast_nonneg (α := ℝ) d]

end Lower

/-- Uniform lower bound for the approximate degree at Boolean error 1/3. -/
theorem approxDegree_lower (hR : 2 ≤ R) (hN : R ≤ N) :
    scale N R / 2 ^ 46 ≤ (approxDegree N R (1 / 3) : ℝ) :=
  Lower.degree_lower hR hN

/-- Lower bound for each approximating polynomial. Only valid lists
are tested, with no hypothesis on the polynomial elsewhere. -/
theorem polynomial_lower (hR : 2 ≤ R) (hN : R ≤ N)
    {p : MvPolynomial (Fin N × Fin R) ℝ} (ha : OneHotApproximatesOn p id surjFun (1 / 3)) :
    scale N R / 2 ^ 46 ≤ (p.totalDegree : ℝ) := by
  apply (approxDegree_lower hR hN).trans
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨p, le_rfl, ha⟩)

end QuantumQueryProblems.Surjectivity
