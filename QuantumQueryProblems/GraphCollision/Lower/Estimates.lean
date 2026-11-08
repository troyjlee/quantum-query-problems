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
  sorry

/-- `ln q > 0` under (6.1). -/
theorem ParamCond.log_pos {q : ℕ} (h : ParamCond q) : 0 < Real.log q := by
  sorry

/-- `q r = ln q / 8` [CGKLPZ26, proof of Theorem 6.1]. -/
theorem ParamCond.cast_mul_gcR {q : ℕ} (h : ParamCond q) : (q : ℝ) * gcR q = Real.log q / 8 := by
  sorry

/-- **The upper bound on `p`** [CGKLPZ26, Section 6.1, `p = q^{−7/8+o(1)}`]: `p ≤ r q^{1/7}`. -/
theorem ParamCond.gcP_le_rpow {q : ℕ} (h : ParamCond q) :
    gcP q ≤ gcR q * (q : ℝ) ^ ((1 : ℝ) / 7) := by
  sorry

/-- `1/k ≤ q p²`, since `k = ⌈1/(q p²)⌉`. -/
theorem ParamCond.one_div_gcK_le {q : ℕ} (h : ParamCond q) :
    1 / (gcK q : ℝ) ≤ q * gcP q ^ 2 := by
  sorry

/-- **The numerator** [CGKLPZ26, Lemma 6.4 and proof of Theorem 6.1]: `√(q³ r r̄) ≥ q √(ln q)/3`. -/
theorem ParamCond.div_three_le_sqrt {q : ℕ} (h : ParamCond q) :
    q * √(Real.log q) / 3 ≤ √((q : ℝ) ^ 3 * gcR q * (1 - gcR q)) := by
  sorry

/-- [CGKLPZ26, proof of Theorem 6.1]: `2 √p (1 + q r)/k ≤ 2 q p^{5/2} (1 + q r)`. -/
theorem ParamCond.denominator_le_rpow {q : ℕ} (h : ParamCond q) :
    2 * √(gcP q) * (1 + q * gcR q) / gcK q ≤ 2 * q * gcP q ^ ((5 : ℝ) / 2) * (1 + q * gcR q) := by
  sorry

/-- `L³ (8 + L) ≤ 72000 e^{L/7}` for every `L ≥ 0`, from `e^y ≥ y³/6 + y⁴/24`. -/
theorem cube_mul_le_exp {L : ℝ} (hL : 0 ≤ L) : L ^ 3 * (8 + L) ≤ 72000 * Real.exp (L / 7) := by
  sorry

/-- **The denominator with an explicit constant** [CGKLPZ26, proof of Theorem 6.1]:
`2 √p (1 + q r)/k ≤ 100/(q √(ln q))`. -/
theorem ParamCond.denominator_le {q : ℕ} (h : ParamCond q) :
    2 * √(gcP q) * (1 + q * gcR q) / gcK q ≤ 100 / (q * √(Real.log q)) := by
  sorry

end QuantumQueryProblems.GraphCollision.Lower
