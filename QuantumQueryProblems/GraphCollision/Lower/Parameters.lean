import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

set_option linter.style.header false

/-!
# The parameters of the lower bound

[CGKLPZ26, Section 6.1, (6.1)]. For the field size `q`:

    r = ln q / (8q),     p = r (1 − r)^{−(q−1)},     k = ⌈1/(q p²)⌉.

`r` is the probability of marking a line and `p` the probability of marking an uncovered point.
The identity `p (1 − r)^{q−1} = r` (`gcP_mul_pow`) makes a given point marked with probability
`r(1 − r)`, close to the line probability `r`. The paper's conditions (6.1),

    0 < r < 1,     4r ≤ p < 1/4,     1 ≤ q p,     q p² ≤ 1,

are bundled as `ParamCond q`. The downstream estimates assume `ParamCond q`, and
`paramCond_of_le` discharges it for every `q ≥ 2^20`, with no asymptotic side condition. The
binding condition is `4r ≤ p`, that is `(1 − r)^{q−1} ≤ 1/4`, which needs
`((q − 1)/q) ln q ≥ 8 ln 4`; at `q = 2^20`, `(1 − r)^{q−1} ≤ e^{−1.73} < 0.18`.

Here `ln` is the natural logarithm (`Real.log`), as in the paper's `r = ln q/(8q)`.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

/-- **The line probability** `r = ln q / (8q)` [CGKLPZ26, Section 6.1]. -/
noncomputable def gcR (q : ℕ) : ℝ := Real.log q / (8 * q)

/-- **The point probability** `p = r (1 − r)^{−(q−1)}` [CGKLPZ26, Section 6.1]. -/
noncomputable def gcP (q : ℕ) : ℝ := gcR q / (1 - gcR q) ^ (q - 1)

/-- **The weight parameter** `k = ⌈1/(q p²)⌉` [CGKLPZ26, Section 6.1]. -/
noncomputable def gcK (q : ℕ) : ℕ := ⌈1 / ((q : ℝ) * gcP q ^ 2)⌉₊

/-- **The conditions (6.1)** [CGKLPZ26]: `0 < r < 1`, `4r ≤ p < 1/4`, `1 ≤ q p` and `q p² ≤ 1`. -/
structure ParamCond (q : ℕ) : Prop where
  r_pos : 0 < gcR q
  r_lt_one : gcR q < 1
  four_r_le_p : 4 * gcR q ≤ gcP q
  p_lt : gcP q < 1 / 4
  one_le_qp : 1 ≤ (q : ℝ) * gcP q
  qp2_le_one : (q : ℝ) * gcP q ^ 2 ≤ 1

/-- **The balance identity** `p (1 − r)^{q−1} = r` [CGKLPZ26, Section 6.1], for `r < 1`. -/
theorem gcP_mul_pow {q : ℕ} (h : gcR q < 1) : gcP q * (1 - gcR q) ^ (q - 1) = gcR q := by
  sorry

/-- **The conditions (6.1) hold for every `q ≥ 2^20`.** -/
theorem paramCond_of_le {q : ℕ} (hq : 2 ^ 20 ≤ q) : ParamCond q := by
  sorry

/-- `p > 0` under (6.1). -/
theorem ParamCond.p_pos {q : ℕ} (h : ParamCond q) : 0 < gcP q := by
  sorry

/-- `k ≥ 1`. -/
theorem ParamCond.one_le_gcK {q : ℕ} (h : ParamCond q) : 1 ≤ gcK q := by
  sorry

/-- `k q p² ≤ 2`, since `1/(q p²) ≥ 1` and `⌈y⌉ ≤ 2y` for `y ≥ 1`. -/
theorem ParamCond.gcK_mul_le_two {q : ℕ} (h : ParamCond q) :
    (gcK q : ℝ) * q * gcP q ^ 2 ≤ 2 := by
  sorry

/-- `1 ≤ k q p²`: the ceiling is at least `1/(q p²)`. -/
theorem ParamCond.one_le_gcK_mul {q : ℕ} (h : ParamCond q) :
    1 ≤ (gcK q : ℝ) * q * gcP q ^ 2 := by
  sorry

end QuantumQueryProblems.GraphCollision.Lower
