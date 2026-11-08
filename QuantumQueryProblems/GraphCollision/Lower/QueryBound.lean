import QuantumQueryProblems.GraphCollision.Lower.QueryCount

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Lemma 6.9 and the uniform bound on `‖E_v D‖`

[CGKLPZ26, Section 6.2]. For a source `(S, T)` write `s = |S|`, `t = |T|`, `q = |F|`.

**Combining the cases.** A point query has five contributions and a line query four
(`queryErr_point_eq`, `queryErr_line_eq`); by Cauchy–Schwarz, `‖∑_{k ≤ m} A_k f‖² ≤ m ∑_k ‖A_k f‖²`.
With the weighted bounds of `QueryCount`:
- `‖E_u f‖² ≤ 5 ∑ (1 + p s + q² p² r² s² + q p² t + 8 q p r t) |f_{S,T}|²`
  (`queryErr_point_weighted`);
- `‖E_h f‖² ≤ 4 ∑ (1 + p t + q p r² s² + r t) |f_{S,T}|²` (`queryErr_line_weighted`).

**Lemma 6.9 with an explicit constant.** If `r ≤ p` and `q p ≥ 1`, then `p ≤ q p²`,
`q² p² r² ≤ (q p²)²`, `q p r² ≤ (q p²)²`, `r ≤ q p²` and `8 q p r ≤ 8 q p²`, so both weights are at
most `25 (1 + q p² (s + t))²` (`queryErr_weighted_le`): for every vector `f`,
`‖E_v f‖² ≤ 25 ∑_{S,T} (1 + q p² (|S| + |T|))² |f_{S,T}|²`.

**The column weight.** If `k q p² ≤ 2`, then `d_{S,T} (1 + q p² (|S| + |T|)) ≤ 2`
(`weight_mul_le_two`), so `‖E_v D‖ ≤ 2 √25 = 10` (`norm_queryErr_mul_weightD_le`).

**The parameters (6.1).** Under `ParamCond q`, with `r = ln q / (8q)`, `p = r (1 − r)^{−(q−1)}` and
`k = ⌈1/(q p²)⌉`, all hypotheses hold: `‖E_v D‖ ≤ 10` for every vertex `v`
(`ParamCond.norm_queryErr_mul_weightD_le`), and with (6.6) and Lemma 6.6,
`‖Γ ∘ Δ_v‖ ≤ 10 + ‖Γ‖ · 2 √p (1 + q r) / k` (`ParamCond.norm_hadamard_queryMask_le_ten`). The
constants do not depend on `q` or `v`.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Combining the cases -/

/-- `(a₁ + ⋯ + a₅)² ≤ 5 (a₁² + ⋯ + a₅²)`, summed over the rows. -/
private lemma qb_sum_sq_add5 {ι : Type*} [Fintype ι] (a b c d e : ι → ℝ) :
    ∑ y, (a + b + c + d + e) y ^ 2 ≤
      5 * (∑ y, a y ^ 2 + ∑ y, b y ^ 2 + ∑ y, c y ^ 2 + ∑ y, d y ^ 2 + ∑ y, e y ^ 2) := by
  have key : ∀ y, (a + b + c + d + e) y ^ 2 ≤
      5 * (a y ^ 2 + b y ^ 2 + c y ^ 2 + d y ^ 2 + e y ^ 2) := by
    intro y
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (a y - b y), sq_nonneg (a y - c y), sq_nonneg (a y - d y),
      sq_nonneg (a y - e y), sq_nonneg (b y - c y), sq_nonneg (b y - d y),
      sq_nonneg (b y - e y), sq_nonneg (c y - d y), sq_nonneg (c y - e y),
      sq_nonneg (d y - e y)]
  calc ∑ y, (a + b + c + d + e) y ^ 2
      ≤ ∑ y, 5 * (a y ^ 2 + b y ^ 2 + c y ^ 2 + d y ^ 2 + e y ^ 2) :=
        Finset.sum_le_sum fun y _ => key y
    _ = _ := by rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]

/-- `(a₁ + ⋯ + a₄)² ≤ 4 (a₁² + ⋯ + a₄²)`, summed over the rows. -/
private lemma qb_sum_sq_add4 {ι : Type*} [Fintype ι] (a b c d : ι → ℝ) :
    ∑ y, (a + b + c + d) y ^ 2 ≤
      4 * (∑ y, a y ^ 2 + ∑ y, b y ^ 2 + ∑ y, c y ^ 2 + ∑ y, d y ^ 2) := by
  have key : ∀ y, (a + b + c + d) y ^ 2 ≤ 4 * (a y ^ 2 + b y ^ 2 + c y ^ 2 + d y ^ 2) := by
    intro y
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (a y - b y), sq_nonneg (a y - c y), sq_nonneg (a y - d y),
      sq_nonneg (b y - c y), sq_nonneg (b y - d y), sq_nonneg (c y - d y)]
  calc ∑ y, (a + b + c + d) y ^ 2
      ≤ ∑ y, 4 * (a y ^ 2 + b y ^ 2 + c y ^ 2 + d y ^ 2) :=
        Finset.sum_le_sum fun y _ => key y
    _ = _ := by rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]

/-- **Lemma 6.9, point queries** [CGKLPZ26]: the five contributions, combined. -/
theorem queryErr_point_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (u : F × F)
    (f : NegIdx F → ℝ) :
    ∑ y, (queryErr F r p (Sum.inl u) *ᵥ f) y ^ 2 ≤
      5 * ∑ i, (1 + p * i.1.1.card +
        (Fintype.card F : ℝ) ^ 2 * p ^ 2 * r ^ 2 * (i.1.1.card : ℝ) ^ 2 +
        (Fintype.card F : ℝ) * p ^ 2 * i.1.2.card +
        8 * (Fintype.card F : ℝ) * p * r * i.1.2.card) * f i ^ 2 := by
  rw [queryErr_point_eq hr0 hr1 hp0 hp1 hbal u, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.add_mulVec]
  refine (qb_sum_sq_add5 _ _ _ _ _).trans ?_
  have h1 := errPtPlanted_weighted hr0 hr1 hp0 hp1 u f
  have h2 := errPtRemoval_weighted hr0 hr1 hp0 hp1 u f
  have h3 := errPtEmpty_weighted hr0 hr1 hp0 hp1 hbal u f
  have h4 := errPtNonempty_weighted hr0 hr1 hp0 hp1 u f
  have h5 := errPtOff_weighted hr0 hr1 hp0 hp1 u f
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  linarith

/-- **Lemma 6.9, line queries** [CGKLPZ26]: the four contributions, combined. -/
theorem queryErr_line_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (h : F × F)
    (f : NegIdx F → ℝ) :
    ∑ y, (queryErr F r p (Sum.inr h) *ᵥ f) y ^ 2 ≤
      4 * ∑ i, (1 + p * i.1.2.card + (Fintype.card F : ℝ) * p * r ^ 2 * (i.1.1.card : ℝ) ^ 2 +
        r * i.1.2.card) * f i ^ 2 := by
  rw [queryErr_line_eq hr0 hr1 hp0 hp1 hbal h, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec]
  refine (qb_sum_sq_add4 _ _ _ _).trans ?_
  have h1 := errLnPlanted_weighted hp0 hp1 h f
  have h2 := errLnNonempty_weighted hr0 hr1 hp0 hp1 h f
  have h3 := errLnEmpty_weighted hr0 hr1 hp0 hp1 hbal h f
  have h4 := errLnThrough_weighted hr0 hr1 hp0 hp1 h f
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  linarith

/-- The point weight of Lemma 6.9 is at most `5 (1 + q p² (s + t))²`, when `r ≤ p` and
`1 ≤ q p`. -/
private lemma qb_point_weight_le {q p r s t : ℝ} (hp0 : 0 < p) (hr0 : 0 < r) (hrp : r ≤ p)
    (hqp : 1 ≤ q * p) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    5 * (1 + p * s + q ^ 2 * p ^ 2 * r ^ 2 * s ^ 2 + q * p ^ 2 * t + 8 * q * p * r * t) ≤
      25 * (1 + q * p ^ 2 * (s + t)) ^ 2 := by
  have hq0 : 0 ≤ q := by
    by_contra hq
    push Not at hq
    nlinarith
  have h1 : p * s ≤ q * p ^ 2 * s := by
    nlinarith [mul_nonneg (mul_nonneg hp0.le hs) (sub_nonneg.mpr hqp)]
  have h2 : q ^ 2 * p ^ 2 * r ^ 2 * s ^ 2 ≤ (q * p ^ 2 * s) ^ 2 := by
    have hr2 : r ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hr0.le hrp 2
    nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg (q * p * s))]
  have h3 : 8 * q * p * r * t ≤ 8 * q * p ^ 2 * t := by
    nlinarith [mul_le_mul_of_nonneg_left hrp (mul_nonneg (mul_nonneg hq0 hp0.le) ht)]
  have hx : 0 ≤ q * p ^ 2 * s := by positivity
  have hy : 0 ≤ q * p ^ 2 * t := by positivity
  nlinarith [mul_nonneg hx hy, sq_nonneg (q * p ^ 2 * s), sq_nonneg (q * p ^ 2 * t)]

/-- The line weight of Lemma 6.9 is at most `4 (1 + q p² (s + t))²`, when `r ≤ p` and
`1 ≤ q p`. -/
private lemma qb_line_weight_le {q p r s t : ℝ} (hp0 : 0 < p) (hr0 : 0 < r) (hrp : r ≤ p)
    (hqp : 1 ≤ q * p) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    4 * (1 + p * t + q * p * r ^ 2 * s ^ 2 + r * t) ≤ 25 * (1 + q * p ^ 2 * (s + t)) ^ 2 := by
  have hq0 : 0 ≤ q := by
    by_contra hq
    push Not at hq
    nlinarith
  have h1 : p * t ≤ q * p ^ 2 * t := by
    nlinarith [mul_nonneg (mul_nonneg hp0.le ht) (sub_nonneg.mpr hqp)]
  have h2 : q * p * r ^ 2 * s ^ 2 ≤ (q * p ^ 2 * s) ^ 2 := by
    have hr2 : r ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hr0.le hrp 2
    have hp2 : p ^ 2 ≤ q * p ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hqp (sq_nonneg p)]
    nlinarith [mul_le_mul_of_nonneg_left (hr2.trans hp2)
      (mul_nonneg (mul_nonneg hq0 hp0.le) (sq_nonneg s))]
  have h3 : r * t ≤ q * p ^ 2 * t := by
    nlinarith [mul_le_mul_of_nonneg_right hrp ht]
  have hx : 0 ≤ q * p ^ 2 * s := by positivity
  have hy : 0 ≤ q * p ^ 2 * t := by positivity
  nlinarith [mul_nonneg hx hy, sq_nonneg (q * p ^ 2 * s), sq_nonneg (q * p ^ 2 * t)]

/-- **Lemma 6.9 with an explicit constant** [CGKLPZ26]: for every vertex `v` and every vector `f`
in the negative basis, `‖E_v f‖² ≤ 25 ∑_{S,T} (1 + q p² (|S| + |T|))² |f_{S,T}|²`, when `r ≤ p` and
`q p ≥ 1`. -/
theorem queryErr_weighted_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (hrp : r ≤ p)
    (hqp : 1 ≤ (Fintype.card F : ℝ) * p) (v : IncVertex F) (f : NegIdx F → ℝ) :
    ∑ y, (queryErr F r p v *ᵥ f) y ^ 2 ≤
      25 * ∑ i, (1 + (Fintype.card F : ℝ) * p ^ 2 * (i.1.1.card + i.1.2.card)) ^ 2 * f i ^ 2 := by
  rcases v with u | h
  · refine (queryErr_point_weighted hr0 hr1 hp0 hp1 hbal u f).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hw := qb_point_weight_le hp0 hr0 hrp hqp (s := (i.1.1.card : ℝ))
      (t := (i.1.2.card : ℝ)) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (f i))]
  · refine (queryErr_line_weighted hr0 hr1 hp0 hp1 hbal h f).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hw := qb_line_weight_le hp0 hr0 hrp hqp (s := (i.1.1.card : ℝ))
      (t := (i.1.2.card : ℝ)) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (f i))]

/-! ## The column weight -/

/-- **The column weight** [CGKLPZ26, Section 6.2]: if `k c ≤ 2`, then
`d_{S,T} (1 + c (|S| + |T|)) ≤ 2`, where `d_{S,T} = k/(k + |S| + |T|)`. -/
theorem weight_mul_le_two {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) (hkc : (k : ℝ) * c ≤ 2)
    (i : NegIdx F) :
    (k : ℝ) / (k + i.1.1.card + i.1.2.card) * (1 + c * (i.1.1.card + i.1.2.card)) ≤ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ i.1.1.card + i.1.2.card := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hcn : 0 ≤ c * ((i.1.1.card : ℝ) + i.1.2.card) := mul_nonneg hc hn
  nlinarith [mul_le_mul_of_nonneg_right hkc hn, hcn]

/-- **The uniform bound on `‖E_v D‖`** [CGKLPZ26, Section 6.2]: `‖E_v D‖ ≤ 2 √25 = 10`, when
`r ≤ p`, `q p ≥ 1` and `k q p² ≤ 2`. -/
theorem norm_queryErr_mul_weightD_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (hrp : r ≤ p)
    (hqp : 1 ≤ (Fintype.card F : ℝ) * p) {k : ℕ} (hk : 0 < k)
    (hkqp : (k : ℝ) * Fintype.card F * p ^ 2 ≤ 2) (v : IncVertex F) :
    ‖queryErr F r p v * weightD F k‖ ≤ 10 := by
  have hc : 0 ≤ (Fintype.card F : ℝ) * p ^ 2 := by positivity
  have hkc : (k : ℝ) * ((Fintype.card F : ℝ) * p ^ 2) ≤ 2 := by rw [← mul_assoc]; exact hkqp
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  change ‖(EuclideanSpace.equiv _ ℝ).symm ((queryErr F r p v * weightD F k) *ᵥ x)‖ ≤ 10 * ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  change ∑ y, ‖((queryErr F r p v * weightD F k) *ᵥ x) y‖ ^ 2 ≤ _
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Matrix.mulVec_mulVec]
  refine (queryErr_weighted_le hr0 hr1 hp0 hp1 hbal hrp hqp v _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [weightD, mulVec_diagonal]
  set d := (k : ℝ) / (k + i.1.1.card + i.1.2.card)
  set W := 1 + (Fintype.card F : ℝ) * p ^ 2 * (i.1.1.card + i.1.2.card)
  have hw : d * W ≤ 2 := weight_mul_le_two hk hc hkc i
  have hw0 : 0 ≤ d * W := by positivity
  have h4 : (d * W) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw0 hw 2
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (x.ofLp i))]

/-! ## The parameters (6.1) -/

/-- **`‖E_v D‖ ≤ 10` for the parameters of the paper** [CGKLPZ26, Section 6.2]. -/
theorem ParamCond.norm_queryErr_mul_weightD_le {q : ℕ} (h : ParamCond q)
    (hF : Fintype.card F = q) (v : IncVertex F) :
    ‖queryErr F (gcR q) (gcP q) v * weightD F (gcK q)‖ ≤ 10 := by
  subst hF
  have hp1 : gcP (Fintype.card F) < 1 := by linarith [h.p_lt]
  have hrp : gcR (Fintype.card F) ≤ gcP (Fintype.card F) := by
    linarith [h.r_pos, h.four_r_le_p]
  exact QuantumQueryProblems.GraphCollision.Lower.norm_queryErr_mul_weightD_le h.r_pos
    h.r_lt_one h.p_pos hp1 (gcP_mul_pow h.r_lt_one) hrp h.one_le_qp h.one_le_gcK
    h.gcK_mul_le_two v

/-- **The denominator with explicit constants** [CGKLPZ26, (6.6), Lemmas 6.6 and 6.9]: for the
parameters of the paper and every vertex `v`, `‖Γ ∘ Δ_v‖ ≤ 10 + ‖Γ‖ · 2 √p (1 + q r) / k`. -/
theorem ParamCond.norm_hadamard_queryMask_le_ten {q : ℕ} (h : ParamCond q)
    (hF : Fintype.card F = q) (v : IncVertex F) :
    ‖adversaryGamma F (gcR q) (gcP q) (gcK q) ⊙ queryMask F v‖ ≤
      10 + ‖adversaryGamma F (gcR q) (gcP q) (gcK q)‖ *
        (2 * √(gcP q) * (1 + q * gcR q)) / gcK q := by
  have hE := h.norm_queryErr_mul_weightD_le hF v
  subst hF
  have hp1 : gcP (Fintype.card F) < 1 := by linarith [h.p_lt]
  have hrp : gcR (Fintype.card F) ≤ gcP (Fintype.card F) := by
    linarith [h.r_pos, h.four_r_le_p]
  exact (norm_hadamard_queryMask_le_count h.r_pos h.r_lt_one h.p_pos hp1 hrp h.one_le_gcK
    v).trans (add_le_add_left hE _)

end

end QuantumQueryProblems.GraphCollision.Lower
