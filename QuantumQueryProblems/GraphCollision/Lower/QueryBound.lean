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

/-- **Lemma 6.9, point queries** [CGKLPZ26]: the five contributions, combined. -/
theorem queryErr_point_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (u : F × F)
    (f : NegIdx F → ℝ) :
    ∑ y, (queryErr F r p (Sum.inl u) *ᵥ f) y ^ 2 ≤
      5 * ∑ i, (1 + p * i.1.1.card +
        (Fintype.card F : ℝ) ^ 2 * p ^ 2 * r ^ 2 * (i.1.1.card : ℝ) ^ 2 +
        (Fintype.card F : ℝ) * p ^ 2 * i.1.2.card +
        8 * (Fintype.card F : ℝ) * p * r * i.1.2.card) * f i ^ 2 := by
  sorry

/-- **Lemma 6.9, line queries** [CGKLPZ26]: the four contributions, combined. -/
theorem queryErr_line_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (h : F × F)
    (f : NegIdx F → ℝ) :
    ∑ y, (queryErr F r p (Sum.inr h) *ᵥ f) y ^ 2 ≤
      4 * ∑ i, (1 + p * i.1.2.card + (Fintype.card F : ℝ) * p * r ^ 2 * (i.1.1.card : ℝ) ^ 2 +
        r * i.1.2.card) * f i ^ 2 := by
  sorry

/-- **Lemma 6.9 with an explicit constant** [CGKLPZ26]: for every vertex `v` and every vector `f`
in the negative basis, `‖E_v f‖² ≤ 25 ∑_{S,T} (1 + q p² (|S| + |T|))² |f_{S,T}|²`, when `r ≤ p` and
`q p ≥ 1`. -/
theorem queryErr_weighted_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (hrp : r ≤ p)
    (hqp : 1 ≤ (Fintype.card F : ℝ) * p) (v : IncVertex F) (f : NegIdx F → ℝ) :
    ∑ y, (queryErr F r p v *ᵥ f) y ^ 2 ≤
      25 * ∑ i, (1 + (Fintype.card F : ℝ) * p ^ 2 * (i.1.1.card + i.1.2.card)) ^ 2 * f i ^ 2 := by
  sorry

/-! ## The column weight -/

/-- **The column weight** [CGKLPZ26, Section 6.2]: if `k c ≤ 2`, then
`d_{S,T} (1 + c (|S| + |T|)) ≤ 2`, where `d_{S,T} = k/(k + |S| + |T|)`. -/
theorem weight_mul_le_two {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) (hkc : (k : ℝ) * c ≤ 2)
    (i : NegIdx F) :
    (k : ℝ) / (k + i.1.1.card + i.1.2.card) * (1 + c * (i.1.1.card + i.1.2.card)) ≤ 2 := by
  sorry

/-- **The uniform bound on `‖E_v D‖`** [CGKLPZ26, Section 6.2]: `‖E_v D‖ ≤ 2 √25 = 10`, when
`r ≤ p`, `q p ≥ 1` and `k q p² ≤ 2`. -/
theorem norm_queryErr_mul_weightD_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (hrp : r ≤ p)
    (hqp : 1 ≤ (Fintype.card F : ℝ) * p) {k : ℕ} (hk : 0 < k)
    (hkqp : (k : ℝ) * Fintype.card F * p ^ 2 ≤ 2) (v : IncVertex F) :
    ‖queryErr F r p v * weightD F k‖ ≤ 10 := by
  sorry

/-! ## The parameters (6.1) -/

/-- **`‖E_v D‖ ≤ 10` for the parameters of the paper** [CGKLPZ26, Section 6.2]. -/
theorem ParamCond.norm_queryErr_mul_weightD_le {q : ℕ} (h : ParamCond q)
    (hF : Fintype.card F = q) (v : IncVertex F) :
    ‖queryErr F (gcR q) (gcP q) v * weightD F (gcK q)‖ ≤ 10 := by
  sorry

/-- **The denominator with explicit constants** [CGKLPZ26, (6.6), Lemmas 6.6 and 6.9]: for the
parameters of the paper and every vertex `v`, `‖Γ ∘ Δ_v‖ ≤ 10 + ‖Γ‖ · 2 √p (1 + q r) / k`. -/
theorem ParamCond.norm_hadamard_queryMask_le_ten {q : ℕ} (h : ParamCond q)
    (hF : Fintype.card F = q) (v : IncVertex F) :
    ‖adversaryGamma F (gcR q) (gcP q) (gcK q) ⊙ queryMask F v‖ ≤
      10 + ‖adversaryGamma F (gcR q) (gcP q) (gcK q)‖ *
        (2 * √(gcP q) * (1 + q * gcR q)) / gcK q := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
