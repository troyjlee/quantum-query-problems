import QuantumQueryProblems.GraphCollision.Lower.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

/-!
# Explicit estimates for the parameters (6.1)

[CGKLPZ26, proof of Theorem 6.1]. Write `L = ln q` and assume the conditions (6.1) (`ParamCond q`,
which holds for every `q ≥ 2^20` by `paramCond_of_le`). The paper's proof combines

    max_v ‖Γ ∘ Δ_v‖ / ‖Γ‖ = O(1/(q √L) + √p (1 + q r)/k),     √p (1 + q r)/k ≤ q p^{5/2} (1 + q r),

and uses `p = q^{−7/8+o(1)}` and `q r = L/8`. This file replaces the `o(1)` by explicit bounds, with
no threshold beyond (6.1):

* `r ≤ 1/16` (`ParamCond.gcR_le`), from `4r ≤ p < 1/4`; and `q r = L/8` (`ParamCond.cast_mul_gcR`).
* **The upper bound on `p`:** `p ≤ r q^{1/7}` (`ParamCond.gcP_le_rpow`). Indeed
  `ln(1 − r) ≥ −r/(1 − r) ≥ −(8/7) r`, so `(1 − r)^{q−1} ≥ e^{−(8/7) q r} = q^{−1/7}`, and
  `p = r (1 − r)^{−(q−1)}`. (The lower bound is `4r ≤ p`, part of (6.1).)
* `1/k ≤ q p²` (`ParamCond.one_div_gcK_le`), since `k = ⌈1/(q p²)⌉`; hence
  `2 √p (1 + q r)/k ≤ 2 q p^{5/2} (1 + q r)` (`ParamCond.denominator_le_rpow`).
* **The numerator:** `√(q³ r r̄) ≥ q √L / 3` (`ParamCond.div_three_le_sqrt`), from `q r = L/8` and
  `r̄ ≥ 15/16`.
* **The denominator:** `2 √p (1 + q r)/k ≤ 100/(q √L)` (`ParamCond.denominator_le`). With
  `p ≤ r q^{1/7}` and `r = L/(8q)`,
  `2 q p^{5/2} (1 + q r) · q √L ≤ L³ (8 + L) q^{−1/7}/(512 √2)`, and `L³ (8 + L) ≤ 72000 e^{L/7}`
  for every `L ≥ 0` (`cube_mul_le_exp`, from `e^y ≥ y³/6 + y⁴/24`), while `72000 ≤ 51200 √2`.

Here `ln` is the natural logarithm (`Real.log`), and powers with real exponents are `Real.rpow`.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

/-- `r ≤ 1/16` under (6.1): `4r ≤ p < 1/4`. -/
theorem ParamCond.gcR_le {q : ℕ} (h : ParamCond q) : gcR q ≤ 1 / 16 := by
  linarith [h.four_r_le_p, h.p_lt]

/-- `ln q > 0` under (6.1). -/
theorem ParamCond.log_pos {q : ℕ} (h : ParamCond q) : 0 < Real.log q := by
  have hr := h.r_pos
  unfold gcR at hr
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp at hr
  · have h8 : (0 : ℝ) < 8 * q := by positivity
    exact (div_pos_iff_of_pos_right h8).mp hr

/-- `q r = ln q / 8` [CGKLPZ26, proof of Theorem 6.1]. -/
theorem ParamCond.cast_mul_gcR {q : ℕ} (h : ParamCond q) : (q : ℝ) * gcR q = Real.log q / 8 := by
  have hq : (q : ℝ) ≠ 0 := by
    intro h0
    have hr := h.r_pos
    rw [gcR, h0] at hr
    simp at hr
  unfold gcR
  field_simp

/-- **The upper bound on `p`** [CGKLPZ26, Section 6.1, `p = q^{−7/8+o(1)}`]: `p ≤ r q^{1/7}`. -/
theorem ParamCond.gcP_le_rpow {q : ℕ} (h : ParamCond q) :
    gcP q ≤ gcR q * (q : ℝ) ^ ((1 : ℝ) / 7) := by
  have hr0 := h.r_pos
  have hr16 := h.gcR_le
  have hL := h.log_pos
  have hqr := h.cast_mul_gcR
  set r := gcR q with hr_def
  set L := Real.log q with hL_def
  have hq0 : (0 : ℝ) < q := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · rw [hq, Nat.cast_zero, Real.log_zero] at hL_def
      linarith
    · exact_mod_cast hq
  have hE : (q : ℝ) ^ ((1 : ℝ) / 7) = Real.exp (L / 7) := by
    rw [Real.rpow_def_of_pos hq0, hL_def]
    ring_nf
  rw [hE]
  -- `log (1 - r) ≥ -(8/7) r`
  have h1r : 0 < 1 - r := by linarith
  have hlog : -(8 / 7) * r ≤ Real.log (1 - r) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1r)
    rw [show 1 - (1 - r)⁻¹ = -r / (1 - r) by field_simp; ring, le_div_iff₀ h1r]
    nlinarith
  have hexp : Real.exp (-(8 / 7) * r) ≤ 1 - r := by
    calc Real.exp (-(8 / 7) * r) ≤ Real.exp (Real.log (1 - r)) := Real.exp_le_exp.mpr hlog
      _ = 1 - r := Real.exp_log h1r
  set D := (1 - r) ^ (q - 1) with hD_def
  have hD : Real.exp (-(L / 7)) ≤ D := by
    have h1 : Real.exp (-(8 / 7) * r) ^ (q - 1) ≤ D :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp _
    rw [← Real.exp_nat_mul] at h1
    refine le_trans (Real.exp_le_exp.mpr ?_) h1
    have hn : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
    nlinarith
  have hDE : 1 ≤ D * Real.exp (L / 7) := by
    calc (1 : ℝ) = Real.exp (-(L / 7)) * Real.exp (L / 7) := by rw [← Real.exp_add]; simp
      _ ≤ D * Real.exp (L / 7) := mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
  have hpD : gcP q * D = r := gcP_mul_pow h.r_lt_one
  have hp := h.p_pos
  calc gcP q ≤ gcP q * (D * Real.exp (L / 7)) := le_mul_of_one_le_right hp.le hDE
    _ = r * Real.exp (L / 7) := by rw [← mul_assoc, hpD]

/-- `1/k ≤ q p²`, since `k = ⌈1/(q p²)⌉`. -/
theorem ParamCond.one_div_gcK_le {q : ℕ} (h : ParamCond q) :
    1 / (gcK q : ℝ) ≤ q * gcP q ^ 2 := by
  have hpos := h.qp2_pos
  have hk : 1 / ((q : ℝ) * gcP q ^ 2) ≤ (gcK q : ℝ) := Nat.le_ceil _
  have hk0 : 0 < (gcK q : ℝ) := lt_of_lt_of_le (by positivity) hk
  exact (one_div_le hpos hk0).mp hk

/-- **The numerator** [CGKLPZ26, Lemma 6.4 and proof of Theorem 6.1]: `√(q³ r r̄) ≥ q √(ln q)/3`. -/
theorem ParamCond.div_three_le_sqrt {q : ℕ} (h : ParamCond q) :
    q * √(Real.log q) / 3 ≤ √((q : ℝ) ^ 3 * gcR q * (1 - gcR q)) := by
  have hr0 := h.r_pos
  have hr16 := h.gcR_le
  have hL := h.log_pos
  have hqr := h.cast_mul_gcR
  set r := gcR q with hr_def
  set L := Real.log q with hL_def
  have hkey : (q : ℝ) ^ 3 * r * (1 - r) = (q : ℝ) ^ 2 * (L / 8) * (1 - r) := by
    rw [← hqr]
    ring
  have hrhs : 0 ≤ (q : ℝ) ^ 3 * r * (1 - r) := by
    rw [hkey]
    have : 0 ≤ 1 - r := by linarith
    positivity
  rw [Real.le_sqrt (by positivity) hrhs, div_pow, mul_pow, Real.sq_sqrt hL.le, hkey]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (q : ℝ)) hL.le) (by linarith : (0 : ℝ) ≤ 1 / 16 - r)]

/-- [CGKLPZ26, proof of Theorem 6.1]: `2 √p (1 + q r)/k ≤ 2 q p^{5/2} (1 + q r)`. -/
theorem ParamCond.denominator_le_rpow {q : ℕ} (h : ParamCond q) :
    2 * √(gcP q) * (1 + q * gcR q) / gcK q ≤ 2 * q * gcP q ^ ((5 : ℝ) / 2) * (1 + q * gcR q) := by
  have hp := h.p_pos
  have h52 : gcP q ^ ((5 : ℝ) / 2) = gcP q ^ 2 * √(gcP q) := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_two,
      Real.sqrt_eq_rpow]
  have hX : 0 ≤ 2 * √(gcP q) * (1 + q * gcR q) :=
    mul_nonneg (by positivity) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg q) h.r_pos.le))
  rw [h52]
  calc 2 * √(gcP q) * (1 + q * gcR q) / gcK q
      = 2 * √(gcP q) * (1 + q * gcR q) * (1 / gcK q) := by ring
    _ ≤ 2 * √(gcP q) * (1 + q * gcR q) * (q * gcP q ^ 2) :=
      mul_le_mul_of_nonneg_left h.one_div_gcK_le hX
    _ = 2 * q * (gcP q ^ 2 * √(gcP q)) * (1 + q * gcR q) := by ring

/-- The Taylor lower bound `y³/6 + y⁴/24 ≤ e^y` for `y ≥ 0` (degree-four partial sum). -/
private theorem ex_cube_quartic_le_exp {y : ℝ} (hy : 0 ≤ y) :
    y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [sq_nonneg y]

/-- `L³ (8 + L) ≤ 72000 e^{L/7}` for every `L ≥ 0`, from `e^y ≥ y³/6 + y⁴/24`. -/
theorem cube_mul_le_exp {L : ℝ} (hL : 0 ≤ L) : L ^ 3 * (8 + L) ≤ 72000 * Real.exp (L / 7) := by
  have h := ex_cube_quartic_le_exp (div_nonneg hL (by norm_num : (0 : ℝ) ≤ 7))
  nlinarith [pow_nonneg hL 3, pow_nonneg hL 4]

/-- **The denominator with an explicit constant** [CGKLPZ26, proof of Theorem 6.1]:
`2 √p (1 + q r)/k ≤ 100/(q √(ln q))`. -/
theorem ParamCond.denominator_le {q : ℕ} (h : ParamCond q) :
    2 * √(gcP q) * (1 + q * gcR q) / gcK q ≤ 100 / (q * √(Real.log q)) := by
  have hL := h.log_pos
  have hq : (0 : ℝ) < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero] at hL
      exact absurd hL (lt_irrefl 0)
    · exact_mod_cast h0
  have hp := h.p_pos
  have hqr := h.cast_mul_gcR
  have hpE := h.gcP_le_rpow
  have hk := h.one_div_gcK_le
  have hEexp : (q : ℝ) ^ ((1 : ℝ) / 7) = Real.exp (Real.log q / 7) := by
    rw [Real.rpow_def_of_pos hq, mul_one_div]
  have hE7 : ((q : ℝ) ^ ((1 : ℝ) / 7)) ^ 7 = q := by
    rw [hEexp, ← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (Real.log q / 7) = Real.log q by
      push_cast; ring]
    exact Real.exp_log hq
  have hcube := cube_mul_le_exp hL.le
  rw [← hEexp] at hcube
  have hs := Real.sq_sqrt hp.le
  have ht := Real.sq_sqrt hL.le
  have hs0 := Real.sqrt_nonneg (gcP q)
  have ht0 : 0 < √(Real.log q) := Real.sqrt_pos.mpr hL
  have hE0 : 0 < (q : ℝ) ^ ((1 : ℝ) / 7) := Real.rpow_pos_of_pos hq _
  rw [hqr]
  generalize (q : ℝ) ^ ((1 : ℝ) / 7) = E at hpE hE7 hcube hE0
  generalize gcP q = p at hp hpE hk hs hs0
  generalize gcR q = r at hqr hpE
  generalize √p = s at hs hs0
  generalize Real.log q = L at hL hqr hcube ht ht0
  generalize √L = t at ht ht0
  generalize (q : ℝ) = Q at hq hqr hpE hk hE7
  have hK : 2 * s * (1 + L / 8) / ↑(gcK q) ≤ 2 * s * (1 + L / 8) * (Q * p ^ 2) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  refine hK.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have key : 4 * p ^ 5 * (1 + L / 8) ^ 2 * Q ^ 4 * L ≤ 10000 := by
    have h2 : (r * E) ^ 5 * Q ^ 4 * E ^ 2 = (L / 8) ^ 5 := by
      rw [← hqr]
      linear_combination r ^ 5 * Q ^ 4 * hE7
    have h4 : 4 * p ^ 5 * (1 + L / 8) ^ 2 * Q ^ 4 * L * E ^ 2 ≤ 10000 * E ^ 2 := by
      calc 4 * p ^ 5 * (1 + L / 8) ^ 2 * Q ^ 4 * L * E ^ 2
          ≤ 4 * (r * E) ^ 5 * (1 + L / 8) ^ 2 * Q ^ 4 * L * E ^ 2 := by gcongr
        _ = (L ^ 3 * (8 + L)) ^ 2 / 524288 := by
          linear_combination 4 * (1 + L / 8) ^ 2 * L * h2
        _ ≤ (72000 * E) ^ 2 / 524288 := by gcongr
        _ ≤ 10000 * E ^ 2 := by nlinarith [sq_nonneg E]
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hX0 : 0 ≤ 2 * s * (1 + L / 8) * (Q * p ^ 2) * (Q * t) := by positivity
  have hX2 : (2 * s * (1 + L / 8) * (Q * p ^ 2) * (Q * t)) ^ 2 =
      4 * p ^ 5 * (1 + L / 8) ^ 2 * Q ^ 4 * L := by
    linear_combination 4 * (1 + L / 8) ^ 2 * Q ^ 4 * p ^ 4 * (s ^ 2 * ht + L * hs)
  generalize 2 * s * (1 + L / 8) * (Q * p ^ 2) * (Q * t) = X at hX0 hX2 ⊢
  nlinarith

end QuantumQueryProblems.GraphCollision.Lower
