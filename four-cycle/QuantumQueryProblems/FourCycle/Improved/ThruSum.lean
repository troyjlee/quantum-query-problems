import QuantumQueryProblems.FourCycle.Improved.QuerySplit

/-!
# The through-`e` class bound, instantiated at the three families (manuscript §8)

`QuerySplit.sum_thru_le` regroups the sum of the squared per-block discrepancies over the
rectangles through the queried slot `e = (u, v)` onto the three admissible through-`e`
families of `Partition.lean`. This file instantiates the family theorems
(`FamilySecondSum.lean` for `P₂(h)`, `QueryBound.lean` for `B₀(q)`, `B₁(q)` and `P₂(q)`) at
those families, giving the through-`e` class bound

  `∑_{C ∈ rectThrough e} ‖g_C‖² ≤ thruK₁ n q R ‖f‖² + thruK₂ n q R · b ‖f‖∞²`.

The constants are packaged by the six defs `p2hK₁`, `p2hK₂` (the two coefficients of `P₂(h)`),
`b1qK₁`, `b1qK₂` (those of `B₁(q)`) and `p2qK₁`, `p2qK₂` (those of `P₂(q)`), copied verbatim
from the family theorems; `thruK₁` and `thruK₂` combine them with the per-block coefficients
of `sum_thru_le` (`408/p²` for the three `P₂(h)` families, `2210 + 2210/p` for `B₀(q)` over
family 1 contracted to `n² ‖f‖²`, `2210/p + 221/p²` for `B₁(q)` over families 1 and 2, and
`221/p²` for `P₂(q)` over families 1, 2 and 3).
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset
open scoped Matrix MatrixOrder ComplexOrder

/-! ## The family constants

Each def copies the corresponding coefficient of the family theorem verbatim, so that the
instantiation below is a definitional unfolding. -/

/-- **The `K₁` coefficient of `P₂(h)`** (`FamilySecondSum.lean`,
`sum_jNormSq_condDiff_condDiff_rectSmooth_family_le`). -/
noncomputable def p2hK₁ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  (4704 * R ^ 2 + 192 * q.p * (R⁻¹ : ℝ) ^ 2 * (56 * (n : ℝ) * R
      + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) + 1600 * q.p ^ 2 * (n : ℝ) ^ 2
      * (R⁻¹ : ℝ) ^ 2 + 32 * q.p * (R⁻¹ : ℝ) ^ 2 * (28 * (n : ℝ) * R ^ 2
      + 224 * (n : ℝ) + 2 * q.p * (n : ℝ) ^ 2 + 16 * q.p * (n : ℝ) ^ 2
        * (R⁻¹ : ℝ) ^ 2) + 48 * q.p ^ 2 * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))

/-- **The `K₂` coefficient of `P₂(h)`**. -/
noncomputable def p2hK₂ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  (4 * (57456 * R * q.p ^ 2 * ((dThr n q : ℝ) ^ 2 + (n : ℝ)) * (n : ℝ) ^ 3
      + 256 * q.p * (n : ℝ) ^ 4)
      + 192 * q.p * (R⁻¹ : ℝ) ^ 2 * (48 * q.p ^ 2
          * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
        + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
      + 32 * q.p * (R⁻¹ : ℝ) ^ 2 * (24 * R * q.p ^ 2
          * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
        + 192 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
        + 864 * q.p * (n : ℝ) ^ 3 + 2304 * q.p ^ 2 * (n : ℝ) ^ 4)
      + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ)))
        * (n : ℝ) ^ 2)

/-- **The `K₁` coefficient of `B₁(q)`** (`QueryBound.lean`,
`sum_jNormSq_condDiff_queryErr_family_le`). -/
noncomputable def b1qK₁ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (56 * (n : ℝ) * R
      + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
      + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (n : ℝ) ^ 2
      + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (n : ℝ) ^ 2)

/-- **The `K₂` coefficient of `B₁(q)`**. -/
noncomputable def b1qK₂ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (48 * q.p ^ 2
      * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
    + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
    + 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
    + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ))

/-- **The `K₁` coefficient of `P₂(q)`** (`QueryBound.lean`,
`sum_jNormSq_condDiff_condDiff_queryErr_family_le`). -/
noncomputable def p2qK₁ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  ((256 * q.p * (R⁻¹ : ℝ) ^ 2 * (4704 * R ^ 2 + 192 * q.p * (R⁻¹ : ℝ) ^ 2
          * (56 * (n : ℝ) * R + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
          + 1600 * q.p ^ 2 * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 + 32 * q.p * (R⁻¹ : ℝ) ^ 2
          * (28 * (n : ℝ) * R ^ 2 + 224 * (n : ℝ) + 2 * q.p * (n : ℝ) ^ 2
            + 16 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2) + 48 * q.p ^ 2 * (n : ℝ) ^ 2
          * (R⁻¹ : ℝ)) + 256 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (56 * (n : ℝ) * R
          + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
      + 1024 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (n : ℝ) ^ 2)
      + (2048 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (56 * (n : ℝ) * R
          + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) + 4096 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2
          * (R⁻¹ : ℝ) * (n : ℝ) ^ 2)
      + (192 * q.p * (R⁻¹ : ℝ) ^ 2 + 128 * q.p * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ))
        * (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
          + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (n : ℝ) ^ 2
          + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (n : ℝ) ^ 2)
      + 25600 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (n : ℝ) ^ 2
      + 3072 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (n : ℝ) ^ 2
      + 4096 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (n : ℝ) ^ 2)

/-- **The `K₂` coefficient of `P₂(q)`**. -/
noncomputable def p2qK₂ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  ((256 * q.p * (R⁻¹ : ℝ) ^ 2 * (4 * (57456 * R * q.p ^ 2
      * ((dThr n q : ℝ) ^ 2 + (n : ℝ)) * (n : ℝ) ^ 3
    + 256 * q.p * (n : ℝ) ^ 4) + 192 * q.p * (R⁻¹ : ℝ) ^ 2 * (48 * q.p ^ 2
      * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
    + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
    + 32 * q.p * (R⁻¹ : ℝ) ^ 2 * (24 * R * q.p ^ 2
      * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
    + 192 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
    + 864 * q.p * (n : ℝ) ^ 3 + 2304 * q.p ^ 2 * (n : ℝ) ^ 4)
    + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ)))
      * (n : ℝ) ^ 2) + 256 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (48 * q.p ^ 2
    * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
  + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4))
  + 2048 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (48 * q.p ^ 2
    * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
  + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
  + (192 * q.p * (R⁻¹ : ℝ) ^ 2 + 128 * q.p * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ))
    * (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (48 * q.p ^ 2
      * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
    + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
    + 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
    + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ))
  + 64 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
    + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ)))
    * (n : ℝ) ^ 2
  + 2048 * q.p * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ)
    * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) ^ 2)

/-! ## Nonnegativity

All six family constants are nonnegative for `R ≥ 0` (every factor is). -/
section Nonneg

variable (n : ℕ) (q : Density) (R : ℝ)

theorem p2hK₁_nonneg (hR : 0 ≤ R) : 0 ≤ p2hK₁ n q R := by
  unfold p2hK₁
  have hp : 0 ≤ q.p := q.pos.le
  positivity

theorem p2hK₂_nonneg (hR : 0 ≤ R) : 0 ≤ p2hK₂ n q R := by
  unfold p2hK₂
  have hp : 0 ≤ q.p := q.pos.le
  positivity

theorem b1qK₁_nonneg (hR : 0 ≤ R) : 0 ≤ b1qK₁ n q R := by
  unfold b1qK₁
  have hp : 0 ≤ q.p := q.pos.le
  positivity

theorem b1qK₂_nonneg (_hR : 0 ≤ R) : 0 ≤ b1qK₂ n q R := by
  unfold b1qK₂
  have hp : 0 ≤ q.p := q.pos.le
  positivity

theorem p2qK₁_nonneg (hR : 0 ≤ R) : 0 ≤ p2qK₁ n q R := by
  unfold p2qK₁
  have hp : 0 ≤ q.p := q.pos.le
  positivity

theorem p2qK₂_nonneg (hR : 0 ≤ R) : 0 ≤ p2qK₂ n q R := by
  unfold p2qK₂
  have hp : 0 ≤ q.p := q.pos.le
  positivity

end Nonneg

/-! ## The through-`e` class bound -/

/-- **The `K₁` coefficient of the through-`e` class bound**: the three `P₂(h)` family bounds
at `408/p²`, the `B₀(q)` bound contracted to `n² ‖f‖²` at `2210 + 2210/p`, the two `B₁(q)`
family bounds (families 1 and 2) at `2210/p + 221/p²`, and the three `P₂(q)` family bounds
(families 1, 2 and 3) at `221/p²`. -/
noncomputable def thruK₁ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  408 / q.p ^ 2 * (3 * p2hK₁ n q R)
    + (2210 + 2210 / q.p) * (16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2)
    + (2210 / q.p + 221 / q.p ^ 2) * (2 * b1qK₁ n q R)
    + 221 / q.p ^ 2 * (3 * p2qK₁ n q R)

/-- **The `K₂` coefficient of the through-`e` class bound** (`B₀(q)` contributes no error
term). -/
noncomputable def thruK₂ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  408 / q.p ^ 2 * (3 * p2hK₂ n q R)
    + (2210 / q.p + 221 / q.p ^ 2) * (2 * b1qK₂ n q R)
    + 221 / q.p ^ 2 * (3 * p2qK₂ n q R)

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A]

/-- **The through-`e` class bound at the family theorems** (manuscript §8, the class `𝒜`):
under the standing hypotheses, the sum of the squared per-block discrepancies over the
rectangles through `e = (u, v)` obeys

  `∑_{C ∈ rectThrough e} ‖g_C‖² ≤ thruK₁ n q R ‖f‖² + thruK₂ n q R · b ‖f‖∞²`.

Route: `sum_thru_le` regroups the sum onto the three families; `P₂(h)` is applied to each of
them, `B₀(q)` to family 1 followed by the smoothed family sum `∑ ‖h_C‖² ≤ n² ‖f‖²`, `B₁(q)`
to families 1 and 2 (the second only through the joint form, dominating its second-slot sum),
and `P₂(q)` to families 1, 2 and 3. -/
theorem sum_thru_inst_le (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    {R : ℝ} (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2) (u v : Fin n)
    (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ rectThrough (u, v), jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ thruK₁ n q R * jNormSq f + thruK₂ n q R * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hR2 : 8 ≤ R ^ 2 := le_trans (by norm_num : (8 : ℝ) ≤ 96) hR96
  -- the regrouped through-`e` sum
  have hST := sum_thru_le (u := u) (v := v) (R := R) hn h1 h2 f
  -- P₂(h) at the three families
  have hP₂h₁ : ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
      ≤ p2hK₁ n q R * jNormSq f + p2hK₂ n q R * b * (negDist n q).infNormSq f :=
    sum_jNormSq_condDiff_condDiff_rectSmooth_family_le hb0 hbg h1 h2 hR hR96
      (famA_sub_star u v) (fam1_adm hn u v) (fam1_ne u v) f
  have hP₂h₂ : ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
      ≤ p2hK₁ n q R * jNormSq f + p2hK₂ n q R * b * (negDist n q).infNormSq f :=
    sum_jNormSq_condDiff_condDiff_rectSmooth_family_le (v := fun i => Sum.inr i.2) hb0 hbg
      h1 h2 hR hR96 (famA_sub_star u v) (fam2_adm hn u v) (fam2_ne u v) f
  have hP₂h₃ : ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j, jNormSq ((negDist n q).condDiff i
        * ((negDist n q).condDiff j * rectSmooth n q R (famC3 hn u v j i) f))
      ≤ p2hK₁ n q R * jNormSq f + p2hK₂ n q R * b * (negDist n q).infNormSq f :=
    sum_jNormSq_condDiff_condDiff_rectSmooth_family_le (v := fun i => Sum.inl i.1) hb0 hbg
      h1 h2 hR hR96 (famA'_sub_star u v) (fam3_adm hn u v) (fam3_ne u v) f
  -- B₀(q) at family 1, contracted by the smoothed family sum
  have hB₀q : ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
        jNormSq (queryErr n q R (famC1 hn u v i j) (u, v) f)
      ≤ 16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2 * jNormSq f := by
    have h0 : ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
          jNormSq (queryErr n q R (famC1 hn u v i j) (u, v) f)
        ≤ 16 * q.p / R ^ 2 * ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
            jNormSq (rectSmooth n q R (famC1 hn u v i j) f) :=
      sum_jNormSq_queryErr_family_le n q hR0 (u, v) f
    have hs : ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
          jNormSq (rectSmooth n q R (famC1 hn u v i j) f)
      ≤ (n : ℝ) * (n : ℝ) * jNormSq f :=
      p2q_smooth_sum_le n q hR (famA_sub_star u v) (fam1_adm hn u v) f
    have hnn : 0 ≤ 16 * q.p / R ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) q.pos.le) (sq_nonneg R)
    exact (h0.trans (mul_le_mul_of_nonneg_left hs hnn)).trans_eq (by ring)
  -- B₁(q) at families 1 and 2
  have hB₁q₁ : ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
        (jNormSq ((negDist n q).condDiff i * queryErr n q R (famC1 hn u v i j) (u, v) f)
          + jNormSq ((negDist n q).condDiff j * queryErr n q R (famC1 hn u v i j) (u, v) f))
      ≤ b1qK₁ n q R * jNormSq f + b1qK₂ n q R * b * (negDist n q).infNormSq f :=
    sum_jNormSq_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR2
      (famA_sub_star u v) (fam1_adm hn u v) (u, v) (famA_ne_e u v)
      (fun _ _ j hj => famA'_ne_e u v j hj) f
  have hB₁q₂ : ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i,
        jNormSq ((negDist n q).condDiff j * queryErr n q R (famC1 hn u v i j) (u, v) f)
      ≤ b1qK₁ n q R * jNormSq f + b1qK₂ n q R * b * (negDist n q).infNormSq f := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      le_add_of_nonneg_left (jNormSq_nonneg _)).trans
      (sum_jNormSq_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR2
        (v := fun i => Sum.inr i.2) (famA_sub_star u v) (fam2_adm hn u v) (u, v)
        (famA_ne_e u v) (fun i _ => famS2_ne_e u v i) f)
  -- P₂(q) at families 1, 2 and 3
  have hP₂q₁ : ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * queryErr n q R (famC1 hn u v i j) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f :=
    sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
      (famA_sub_star u v) (fam1_adm hn u v) (fam1_ne u v) (u, v) (famA_ne_e u v)
      (fun _ _ j hj => famA'_ne_e u v j hj) f
  have hP₂q₂ : ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * queryErr n q R (famC1 hn u v i j) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f :=
    sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
      (v := fun i => Sum.inr i.2) (famA_sub_star u v) (fam2_adm hn u v) (fam2_ne u v)
      (u, v) (famA_ne_e u v) (fun i _ => famS2_ne_e u v i) f
  have hP₂q₃ : ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j, jNormSq ((negDist n q).condDiff i
        * ((negDist n q).condDiff j * queryErr n q R (famC3 hn u v j i) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f :=
    sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
      (v := fun i => Sum.inl i.1) (famA'_sub_star u v) (fam3_adm hn u v) (fam3_ne u v)
      (u, v) (famA'_ne_e u v) (fun i _ => famS3_ne_e u v i) f
  -- the four coefficient blocks
  have hnncA : 0 ≤ 408 / q.p ^ 2 := div_nonneg (by norm_num) (sq_nonneg q.p)
  have hnncB : 0 ≤ 2210 + 2210 / q.p :=
    add_nonneg (by norm_num) (div_nonneg (by norm_num) q.pos.le)
  have hnncC : 0 ≤ 2210 / q.p + 221 / q.p ^ 2 :=
    add_nonneg (div_nonneg (by norm_num) q.pos.le)
      (div_nonneg (by norm_num) (sq_nonneg q.p))
  have hnncD : 0 ≤ 221 / q.p ^ 2 := div_nonneg (by norm_num) (sq_nonneg q.p)
  have hA : 408 / q.p ^ 2 * ((∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq
          ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
        + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f)))
        + ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j, jNormSq ((negDist n q).condDiff i
          * ((negDist n q).condDiff j * rectSmooth n q R (famC3 hn u v j i) f)))
      ≤ 408 / q.p ^ 2 * (3 * p2hK₁ n q R) * jNormSq f
        + 408 / q.p ^ 2 * (3 * p2hK₂ n q R) * b * (negDist n q).infNormSq f := by
    have hX : ((∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
          + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f)))
        + ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j, jNormSq ((negDist n q).condDiff i
          * ((negDist n q).condDiff j * rectSmooth n q R (famC3 hn u v j i) f)))
      ≤ 3 * p2hK₁ n q R * jNormSq f
        + 3 * p2hK₂ n q R * b * (negDist n q).infNormSq f :=
      (add_le_add (add_le_add hP₂h₁ hP₂h₂) hP₂h₃).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hX hnncA).trans_eq (by ring)
  have hB : (2210 + 2210 / q.p) * ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
        jNormSq (queryErr n q R (famC1 hn u v i j) (u, v) f)
      ≤ (2210 + 2210 / q.p) * (16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2) * jNormSq f :=
    (mul_le_mul_of_nonneg_left hB₀q hnncB).trans_eq (by ring)
  have hC : (2210 / q.p + 221 / q.p ^ 2) * ((∑ i ∈ famA u v, ∑ j ∈ famA' u v,
          (jNormSq ((negDist n q).condDiff i
              * queryErr n q R (famC1 hn u v i j) (u, v) f)
            + jNormSq ((negDist n q).condDiff j
              * queryErr n q R (famC1 hn u v i j) (u, v) f)))
        + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i,
          jNormSq ((negDist n q).condDiff j
            * queryErr n q R (famC1 hn u v i j) (u, v) f))
      ≤ (2210 / q.p + 221 / q.p ^ 2) * (2 * b1qK₁ n q R) * jNormSq f
        + (2210 / q.p + 221 / q.p ^ 2) * (2 * b1qK₂ n q R) * b
          * (negDist n q).infNormSq f := by
    have hX : (∑ i ∈ famA u v, ∑ j ∈ famA' u v,
          (jNormSq ((negDist n q).condDiff i
              * queryErr n q R (famC1 hn u v i j) (u, v) f)
            + jNormSq ((negDist n q).condDiff j
              * queryErr n q R (famC1 hn u v i j) (u, v) f)))
        + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i,
          jNormSq ((negDist n q).condDiff j
            * queryErr n q R (famC1 hn u v i j) (u, v) f)
      ≤ 2 * b1qK₁ n q R * jNormSq f
        + 2 * b1qK₂ n q R * b * (negDist n q).infNormSq f :=
      (add_le_add hB₁q₁ hB₁q₂).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hX hnncC).trans_eq (by ring)
  have hD : 221 / q.p ^ 2 * (((∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq
            ((negDist n q).condDiff j
              * ((negDist n q).condDiff i
                * queryErr n q R (famC1 hn u v i j) (u, v) f)))
          + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i
              * queryErr n q R (famC1 hn u v i j) (u, v) f)))
        + ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j, jNormSq ((negDist n q).condDiff i
          * ((negDist n q).condDiff j
            * queryErr n q R (famC3 hn u v j i) (u, v) f)))
      ≤ 221 / q.p ^ 2 * (3 * p2qK₁ n q R) * jNormSq f
        + 221 / q.p ^ 2 * (3 * p2qK₂ n q R) * b * (negDist n q).infNormSq f := by
    have hX : ((∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i
              * queryErr n q R (famC1 hn u v i j) (u, v) f)))
          + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i
              * queryErr n q R (famC1 hn u v i j) (u, v) f)))
        + ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j, jNormSq ((negDist n q).condDiff i
          * ((negDist n q).condDiff j
            * queryErr n q R (famC3 hn u v j i) (u, v) f))
      ≤ 3 * p2qK₁ n q R * jNormSq f
        + 3 * p2qK₂ n q R * b * (negDist n q).infNormSq f :=
      (add_le_add (add_le_add hP₂q₁ hP₂q₂) hP₂q₃).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hX hnncD).trans_eq (by ring)
  -- assembly
  refine hST.trans ((add_le_add hA (add_le_add hB (add_le_add hC hD))).trans
    (le_of_eq ?_))
  unfold thruK₁ thruK₂
  ring

/-- `thruK₁ ≥ 0` for `R ≥ 0`. -/
theorem thruK₁_nonneg (n : ℕ) (q : Density) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ thruK₁ n q R := by
  unfold thruK₁
  have hp : 0 ≤ q.p := q.pos.le
  have h1 := p2hK₁_nonneg n q R hR
  have h2 := b1qK₁_nonneg n q R hR
  have h3 := p2qK₁_nonneg n q R hR
  positivity

/-- `thruK₂ ≥ 0` for `R ≥ 0`. -/
theorem thruK₂_nonneg (n : ℕ) (q : Density) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ thruK₂ n q R := by
  unfold thruK₂
  have hp : 0 ≤ q.p := q.pos.le
  have h1 := p2hK₂_nonneg n q R hR
  have h2 := b1qK₂_nonneg n q R hR
  have h3 := p2qK₂_nonneg n q R hR
  positivity

end QuantumQueryProblems.FourCycle.Improved
