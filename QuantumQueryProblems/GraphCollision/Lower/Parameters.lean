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
binding condition is `4r ≤ p`, that is `(1 − r)^{q−1} ≤ 1/4`, which is guaranteed by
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
  have : (1 - gcR q) ^ (q - 1) ≠ 0 := pow_ne_zero _ (by linarith)
  exact div_mul_cancel₀ _ this

/-- `exp (-2r) ≤ 1 - r` for `0 ≤ r ≤ 1/2`. -/
theorem exp_neg_two_mul_le_one_sub {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    Real.exp (-2 * r) ≤ 1 - r := by
  have hpos : 0 < 1 - r := by linarith
  have h2 : -2 * r ≤ 1 - (1 - r)⁻¹ := by
    rw [show 1 - (1 - r)⁻¹ = -r / (1 - r) by field_simp; ring, le_div_iff₀ hpos]
    nlinarith
  calc Real.exp (-2 * r) ≤ Real.exp (Real.log (1 - r)) :=
        Real.exp_le_exp.mpr (h2.trans (Real.one_sub_inv_le_log_of_pos hpos))
    _ = 1 - r := Real.exp_log hpos

/-- (6.1) in real variables: `x ≥ 2^20`, `n = x − 1`, `r = ln x/(8x)`, `p = r/(1 − r)^n`. -/
theorem paramCond_real {x r p : ℝ} {n : ℕ} (hx : 2 ^ 20 ≤ x) (hn : (n : ℝ) = x - 1)
    (hR : r = Real.log x / (8 * x)) (hP : p = r / (1 - r) ^ n) :
    0 < r ∧ r < 1 ∧ 4 * r ≤ p ∧ p < 1 / 4 ∧ 1 ≤ x * p ∧ x * p ^ 2 ≤ 1 := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  set L := Real.log x with hL
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  have hL20 : 20 * Real.log 2 ≤ L := by
    have h : Real.log ((2 : ℝ) ^ 20) = 20 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [← h]
    exact Real.log_le_log (by norm_num) hx
  have hLx : L < x := (Real.log_le_sub_one_of_pos hxpos).trans_lt (by linarith)
  have hrpos : 0 < r := by rw [hR]; apply div_pos <;> linarith
  have hr8 : r ≤ 1 / 8 := by rw [hR, div_le_iff₀ (by linarith)]; linarith
  have hxr : x * r = L / 8 := by rw [hR]; field_simp
  -- E = exp (L/4), x = E^4
  set E := Real.exp (L / 4) with hE
  have hxE : x = E ^ 4 := by
    rw [hE, ← Real.exp_nat_mul]; push_cast
    rw [show (4 : ℝ) * (L / 4) = L by ring, hL, Real.exp_log hxpos]
  have hE1 : L / 4 + 1 ≤ E := Real.add_one_le_exp _
  set D := (1 - r) ^ n
  have hDpos : 0 < D := pow_pos (by linarith) _
  -- upper bound D ≤ 1/4
  have hDup : D ≤ 1 / 4 := by
    have h1 : D ≤ Real.exp (-r) ^ n :=
      pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg r) n
    rw [← Real.exp_nat_mul] at h1
    have h2 : (n : ℝ) * -r ≤ -(2 * Real.log 2) := by
      rw [hn]
      have h9 : x * r ≤ 9 * ((x - 1) * r) := by nlinarith
      have : 2 * Real.log 2 ≤ (x - 1) * r := by
        have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
        nlinarith
      linarith
    have h3 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    calc D ≤ _ := h1
      _ ≤ _ := Real.exp_le_exp.mpr h2
      _ = 1 / 4 := h3
  have hDle1 : D ≤ 1 := by linarith
  -- lower bound D * E ≥ 1
  have hDlo : 1 ≤ D * E := by
    have h1 : Real.exp (-2 * r) ^ n ≤ D :=
      pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub hrpos.le (by linarith)) n
    rw [← Real.exp_nat_mul] at h1
    have h2 : -(L / 4) ≤ (n : ℝ) * (-2 * r) := by
      rw [hn]; nlinarith
    have h3 : Real.exp (-(L / 4)) * E = 1 := by
      rw [hE, ← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (-(L / 4)) * E := h3.symm
      _ ≤ D * E := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (Real.exp_le_exp.mpr h2).trans h1
  have hpD : p * D = r := by rw [hP]; field_simp
  have hp_ge : r ≤ p := by nlinarith
  have hp_le : p ≤ r * E := by nlinarith
  have hrE : r * E ^ 4 = L / 8 := by rw [← hxE, mul_comm, hxr]
  have hEpos : 0 < E := Real.exp_pos _
  have hE3 : 3 ≤ E := by linarith
  refine ⟨hrpos, by linarith, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · -- p ≤ r E = L / (8 E^3) < 1/4
    have h9 : 9 * E ≤ E ^ 3 := by
      have : 9 ≤ E ^ 2 := by nlinarith
      nlinarith
    have hkey : r * E * E ^ 3 = L / 8 := by rw [← hrE]; ring
    have : r * E < 1 / 4 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.mp h) (pow_pos hEpos 3).le
      linarith
    linarith
  · nlinarith
  · -- x p² ≤ x r² E² = L² / (64 E²) ≤ 1
    have h1 : x * p ^ 2 ≤ x * (r * E) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hxpos.le
      exact pow_le_pow_left₀ (by linarith) hp_le 2
    have hkey : x * (r * E) ^ 2 * E ^ 2 = (L / 8) ^ 2 := by rw [← hrE, hxE]; ring
    have h3 : (L / 8) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : x * (r * E) ^ 2 ≤ 1 :=
      le_of_mul_le_mul_right (by rw [hkey, one_mul]; exact h3) (pow_pos hEpos 2)
    linarith

/-- **The conditions (6.1) hold for every `q ≥ 2^20`.** -/
theorem paramCond_of_le {q : ℕ} (hq : 2 ^ 20 ≤ q) : ParamCond q := by
  have hx : (2 : ℝ) ^ 20 ≤ q := by exact_mod_cast hq
  have hn : ((q - 1 : ℕ) : ℝ) = q - 1 := by
    rw [Nat.cast_sub (le_trans Nat.one_le_two_pow hq), Nat.cast_one]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := paramCond_real hx hn rfl rfl
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- `p > 0` under (6.1). -/
theorem ParamCond.p_pos {q : ℕ} (h : ParamCond q) : 0 < gcP q := by
  linarith [h.r_pos, h.four_r_le_p]

/-- `q p² > 0` under (6.1). -/
theorem ParamCond.qp2_pos {q : ℕ} (h : ParamCond q) : 0 < (q : ℝ) * gcP q ^ 2 := by
  have hqp : 0 < (q : ℝ) * gcP q := by linarith [h.one_le_qp]
  rw [show (q : ℝ) * gcP q ^ 2 = (q : ℝ) * gcP q * gcP q by ring]
  exact mul_pos hqp h.p_pos

/-- `k ≥ 1`. -/
theorem ParamCond.one_le_gcK {q : ℕ} (h : ParamCond q) : 1 ≤ gcK q := by
  unfold gcK
  rw [Nat.one_le_ceil_iff]
  exact div_pos one_pos h.qp2_pos

/-- `k q p² ≤ 2`, since `1/(q p²) ≥ 1` and `⌈y⌉ ≤ 2y` for `y ≥ 1`. -/
theorem ParamCond.gcK_mul_le_two {q : ℕ} (h : ParamCond q) :
    (gcK q : ℝ) * q * gcP q ^ 2 ≤ 2 := by
  have hpos := h.qp2_pos
  have hy : 1 ≤ 1 / ((q : ℝ) * gcP q ^ 2) := by
    rw [le_div_iff₀ hpos, one_mul]; exact h.qp2_le_one
  have hk : (gcK q : ℝ) < 1 / ((q : ℝ) * gcP q ^ 2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hk2 : (gcK q : ℝ) ≤ 2 * (1 / ((q : ℝ) * gcP q ^ 2)) := by linarith
  calc (gcK q : ℝ) * q * gcP q ^ 2 = (gcK q : ℝ) * ((q : ℝ) * gcP q ^ 2) := by ring
    _ ≤ 2 * (1 / ((q : ℝ) * gcP q ^ 2)) * ((q : ℝ) * gcP q ^ 2) :=
      mul_le_mul_of_nonneg_right hk2 hpos.le
    _ = 2 := by rw [mul_assoc, one_div_mul_cancel hpos.ne', mul_one]

/-- `1 ≤ k q p²`: the ceiling is at least `1/(q p²)`. -/
theorem ParamCond.one_le_gcK_mul {q : ℕ} (h : ParamCond q) :
    1 ≤ (gcK q : ℝ) * q * gcP q ^ 2 := by
  have hpos := h.qp2_pos
  have hk : 1 / ((q : ℝ) * gcP q ^ 2) ≤ (gcK q : ℝ) := Nat.le_ceil _
  calc (1 : ℝ) = 1 / ((q : ℝ) * gcP q ^ 2) * ((q : ℝ) * gcP q ^ 2) :=
        (one_div_mul_cancel hpos.ne').symm
    _ ≤ (gcK q : ℝ) * ((q : ℝ) * gcP q ^ 2) := mul_le_mul_of_nonneg_right hk hpos.le
    _ = (gcK q : ℝ) * q * gcP q ^ 2 := by ring

end QuantumQueryProblems.GraphCollision.Lower
