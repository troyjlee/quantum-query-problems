import QuantumQueryProblems.FourCycle.Quadratic.QueryError
import QuantumQueryProblems.FourCycle.Quadratic.Interpolation
import QuantumQueryProblems.FourCycle.Lower.QueryError

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The query bound ([Ta, §8], Route R)

[Ta] is The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle Detection*
(29 December 2026). This is milestone Q7 of `four-cycle/LOWER_BOUND_13_12_PLAN.md`. Under
Route R (Decision D1) the heat operator `S_C(T)` of [Ta] is replaced by the four-star average
`F_C = (I + H_C/R)⁻¹` (`rectAvg n q R C`), so the comparison map of [Ta, §8] becomes
`(Υf)_C = T_C F_C f`, with the eleven-point map `T_C` (`elevenMap`, [Ta, (2)]).

**Notation** as in `Quadratic.Smoothing` and `Quadratic.QueryError`: `μ = negCB n q`,
`Dᵢ = (negDist n q).condDiff i`, the phase query `Qₑ` (`readPhase`, read through the identity on
negative inputs and through `y` on positive inputs `(C, y)`), `h_C = F_C f` (the smoothed state),
`q_C = [Qₑ, F_C] f` (`queryErr n q R e f C`), the family sums `P₀², P₁², P₂²` (`famNormSq`,
`famDiffSq`, `famMixSq`), `N = ‖f‖²`, `I = ‖f‖∞²`, and `M` the number of rectangles.

## Main results

* **The comparison map.** `upsilonOf n q Φ` for any family of per-rectangle maps
  `Φ C : X → Y_C`: the block of `(C, y)` is `M^{-1/2}` times row `y` of `Φ C`. The five-point map
  of `Lower` is a case (`upsilon_eq_upsilonOf`). It preserves constants when every `Φ C` does
  (`upsilonOf_mulVec_ket`), and its query error splits over the rectangles,
  `‖(Q⁺ₑΥ − ΥQₑ) f‖² = M⁻¹ ∑_C ‖(Q⁺ₑΦ_C − Φ_CQₑ) f‖²` (`jNormSq_phaseComm_upsilonOf`).
  The map of [Ta, §8] is `upsilon13 n q R`, with `Φ C = T_C F_C`; it preserves constants
  (`upsilon13_mulVec_ket`, from `elevenMap_mulVec_ket` and `rectAvg_mulVec_ket`).
* **The per-rectangle discrepancy [Ta, (45)].** `phaseComm_elevenMap_rectAvg`:
  `Q⁺ₑT_CF_C − T_CF_CQₑ = (Q⁺ₑT_C − T_CQₑ)F_C + T_C[Qₑ, F_C]`; applied to `f`
  (`phaseComm_elevenMap_rectAvg_mul`), `g_C = (Q⁺ₑT_C − T_CQₑ) h_C + T_C q_C`. It vanishes when
  `C` contains neither endpoint of `e` (`h_C(e) = 0`, `phaseComm_elevenMap_rectAvg_eq_zero`).
* **The three class sums** ([Ta, §8.1–8.2], Lemma 18), for `e = (u, v)`, under the hypotheses
  of `Quadratic.Smoothing` (`np ≥ 1`, `1000 n² p³ ≤ 1`, the tail `b`, `1 ≤ R ≤ n`, `R² ≥ 12`,
  `(np)² ≤ R³`):
  - `sum_rectThrough_phaseComm_le` (`𝒜 = rectThrough e`):
    `∑_𝒜 ‖g_C‖² ≤ (2.5·10⁶ R²/p² + 3·10⁷ n²/R² + 8·10⁸ n/(pR)) N + 3·10¹⁰ n⁶ b I`;
  - `sum_oneEndRow_phaseComm_le` (`𝓑_u = oneEndRow u v`) and `sum_oneEndCol_phaseComm_le`
    (`𝓑_v = oneEndCol u v`): each
    `∑ ‖g_C‖² ≤ (6·10⁸ n/p + 2·10⁸ n²/R + 3·10⁷ p n³/R²) N + 3·10¹⁰ n⁷ b I`.
* **The query bound** `queryBound13`: on every finite workspace, `upsilon13 n q R` satisfies the
  comparison criterion (the library's `CompBound`, [CGZ, (4.1)]) for every queried edge, with
  `α₁₃ = alpha13 qb13K₁ n q R = (K₁/M)(R²/p² + n³p/R² + n²/R)` and
  `β₁₃ = beta13 qb13K₂ n b = K₂ n⁷ b/M`, `K₁ = 2·10⁹`, `K₂ = 10¹¹`.

At `p = n^{-2/3}/100` (`pOf`) and `R = n^{1/4}` (milestone Q8) the three monomials of `α₁₃` are
`10⁴ n^{11/6}`, `n^{11/6}/100` and `n^{7/4}`: `M α₁₃ = O(n^{11/6})`, the order of [Ta, Table 3],
and `M ≥ n⁴/16` gives `α₁₃ = O(n^{-13/6})`.

## Proofs

For `C ∈ 𝒜` (`e ∈ C`, `h_C(e) = 2`), (45) and `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²` split `‖g_C‖²` into the
local discrepancy and the query error. The local part is [Ta, (9)]
(`jNormSq_phaseComm_elevenMap_mul_le`) with the order `throughOrder e`, summed over `𝒜` by
`sum_throughFamily_pairs` (each pair of `C ∖ {e}` is one triple of the three families
`throughFamily e k`) and bounded by Proposition 16′ (`famMixSq_smoothed_le`). The query part is
[Ta, (8)] (`jNormSq_elevenMap_mul_le`) with the order `throughOrder e`, which orients the pairs
through `e` as `(i, e)` (`sum_powersetCard_throughOrder`); the differences at `e` are dropped by
`‖Dₑ x‖ ≤ ‖x‖` (`FinDist.jNormSq_condDiff_mul_le`), as in [Ta, §8.2, (48)]. Then the
multiplicities of Lemma 18 (a) (`sum_throughFamily_rects`, `sum_throughFamily_slots`,
`sum_throughFamily_pairs`: `3`, `2`, `1`) turn the sums over `𝒜` into the family sums, and
Proposition 17′ (`famNormSq_queryErr_le`, `famDiffSq_queryErr_le`, `famMixSq_queryErr_le`; the
families have `i, j ≠ e`, `throughFamily_mem`) bounds them.

For `C ∈ 𝓑_u` (`e ∉ C`, `h_C(e) = 1`) the local part vanishes (`phaseComm_elevenMap_of_not_mem`),
so `g_C = T_C q_C`, bounded by (8) with the order `rowOrder u` of [Ta, Table 2]; the
multiplicities of Lemma 18 (b) (`sum_oneEndRowFamily_rects`, `_slots`, `_pairs`: `6`, `3`, `1`)
and Proposition 17′ on the `6n` families `oneEndRowFamily u v k s` give the bound. `𝓑_v` is the
same with `colOrder v` and `oneEndColFamily`. The rectangles outside the three classes
contribute nothing, and `jNormSq_phaseComm_upsilonOf` divides by `M`.

**Constants.** `r_C ≤ 17` (`rC_le`) turns the factors `11 r_C` of (8) and `12 r_C` of (9) into
`187` and `204`. Exactly, the class sums are at most
* `𝒜`: `(2448000 R²/p² + 27263104 n²/R² + 766694016 n/(pR)) N + 22634004000 n⁶ b I`, from the
  monomials `R²/p²` (local part, order `n^{11/6}`), and `n²/R²`, `pn²/R²` (into `n²/R²`, as
  `p ≤ 1`), `n/(pR)`, `n/R`, `1/p` (into `n/(pR)`, as `p ≤ 1` and `R ≤ n`), of orders
  `n^{3/2}`, `n^{5/6}`, `n^{17/12}`, `n^{3/4}`, `n^{2/3}` (query part, `O(n^{3/2})` as in
  [Ta, §8.2, (48)]);
* `𝓑_u`, `𝓑_v`: `(583440000 n/p + 180764672 n²/R + 27038704 pn³/R²) N + 22455708000 n⁷ b I`,
  of orders `n^{5/3}`, `n^{7/4}`, `n^{11/6}`;
the stated numerals round these up. The exceptional terms use `1/p ≤ n` (from `np ≥ 1`). In
`queryBound13`, `n²/R² ≤ n²/R` (`R ≥ 1`), `n/(pR) ≤ n²/R` (`1/p ≤ n`) and `n/p ≤ R²/p²`
(`np ≤ R²`, from `(np)² ≤ R³`) leave the three monomials of `α₁₃`, with coefficients at most
`1.2025·10⁹ ≤ K₁` (`R²/p²`), `1.23·10⁹ ≤ K₁` (`n²/R`) and `6·10⁷` (`n³p/R²`), and the exceptional
coefficient `9·10¹⁰ ≤ K₂`.

**Deviation from [Ta].** [Ta] concludes with its Lemma 2 and the row sum `17` of `T_C`; the plan
uses the library's comparison theorem instead (Decision D5), which needs exactly this
`CompBound`. [Ta]'s remainder `ρ = n⁴√b` is never formed: the exceptional terms are explicit
`c n⁷ b I` (plan, §4.3).
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity Finset
open scoped Matrix MatrixOrder ComplexOrder

/-! ## The comparison map -/

section ComparisonMap

variable (n : ℕ) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-- **The comparison map of a family of per-rectangle maps** `Φ C : X → Y_C`: the block of
`(C, y)` is `M^{-1/2}` times row `y` of `Φ C`, where `M` is the number of rectangles. For
`Φ C = T_C F_C` with the five-point map this is `upsilon` (`upsilon_eq_upsilonOf`), and with the
eleven-point map it is `upsilon13`. -/
noncomputable def upsilonOf [Nonempty (Rect (Fin n) (Fin n))]
    (Φ : (C : Rect (Fin n) (Fin n)) → Matrix (posDist n q C).Supp (negDist n q).Supp ℂ) :
    Matrix (posMix n q).Supp (negDist n q).Supp ℂ :=
  fun cy x => ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ) *
    Φ cy.1.1 ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ x

/-- **The five-point comparison map is a case of `upsilonOf`.** -/
theorem upsilon_eq_upsilonOf [Nonempty (Rect (Fin n) (Fin n))] (R : ℝ) :
    upsilon n q R = upsilonOf n q (fun C => fiveMap n q C * rectAvg n q R C) := rfl

/-- `√μ⁺(C, y) = M^{-1/2} √μ_C(y)`. -/
private lemma sqrt_posMix_mass' [Nonempty (Rect (Fin n) (Fin n))] (cy : (posMix n q).Supp) :
    Real.sqrt ((posMix n q).mass cy.1)
      = (Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹
        * Real.sqrt ((posDist n q cy.1.1).mass cy.1.2) := by
  have hM : (0 : ℝ) < Fintype.card (Rect (Fin n) (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : (posMix n q).mass cy.1
      = (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹ * (posDist n q cy.1.1).mass cy.1.2 := by
    rw [← one_div]
    rfl
  rw [hmass, Real.sqrt_mul (inv_nonneg.mpr hM.le), Real.sqrt_inv]

/-- **Constant preservation**: if every `Φ C` maps `|μ⟩` to `|μ_C⟩`, then `Υ_Φ|μ⟩ = |μ⁺⟩`. -/
theorem upsilonOf_mulVec_ket [Nonempty (Rect (Fin n) (Fin n))]
    {Φ : (C : Rect (Fin n) (Fin n)) → Matrix (posDist n q C).Supp (negDist n q).Supp ℂ}
    (hΦ : ∀ C, Φ C *ᵥ (negDist n q).ket = (posDist n q C).ket) :
    upsilonOf n q Φ *ᵥ (negDist n q).ket = (posMix n q).ket := by
  funext cy
  have hrow : (upsilonOf n q Φ *ᵥ (negDist n q).ket) cy
      = ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ) *
        (Φ cy.1.1 *ᵥ (negDist n q).ket) ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ := by
    simp only [Matrix.mulVec, dotProduct, upsilonOf, Finset.mul_sum, mul_assoc]
  rw [hrow, hΦ, FinDist.ket, FinDist.ket, sqrt_posMix_mass', Complex.ofReal_mul,
    Complex.ofReal_inv]

private lemma phaseComm_upsilonOf_apply [Nonempty (Rect (Fin n) (Fin n))]
    (Φ : (C : Rect (Fin n) (Fin n)) → Matrix (posDist n q C).Supp (negDist n q).Supp ℂ)
    (e : Fin n × Fin n) (cy : (posMix n q).Supp) (x : (negDist n q).Supp) :
    phaseComm (fun cy : (posMix n q).Supp => cy.1.2) (fun x : (negDist n q).Supp => x.1)
        (upsilonOf n q Φ) e cy x
      = ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ) *
        phaseComm (fun y : (posDist n q cy.1.1).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
          (Φ cy.1.1) e ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ x := by
  simp only [phaseComm, readPhase, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    upsilonOf]
  ring

private lemma phaseComm_upsilonOf_mul_row [Nonempty (Rect (Fin n) (Fin n))]
    (Φ : (C : Rect (Fin n) (Fin n)) → Matrix (posDist n q C).Supp (negDist n q).Supp ℂ)
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) (cy : (posMix n q).Supp) :
    (phaseComm (fun cy : (posMix n q).Supp => cy.1.2) (fun x : (negDist n q).Supp => x.1)
        (upsilonOf n q Φ) e * f) cy
      = ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ) •
        (phaseComm (fun y : (posDist n q cy.1.1).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
          (Φ cy.1.1) e * f) ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ := by
  funext a
  simp only [Matrix.mul_apply, phaseComm_upsilonOf_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The support of `μ⁺` is the disjoint union of the supports of the `μ_C`. -/
private noncomputable def posMixSuppEquiv' [Nonempty (Rect (Fin n) (Fin n))] :
    (posMix n q).Supp ≃ Σ C : Rect (Fin n) (Fin n), (posDist n q C).Supp where
  toFun cy := ⟨cy.1.1, ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩⟩
  invFun Cy := ⟨(Cy.1, Cy.2.1), (FinDist.mass_pos_mixture_iff _ _ _ _).mpr
    ⟨(one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos) :
        (0 : ℝ) < 1 / Fintype.card (Rect (Fin n) (Fin n))), Cy.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A sum over the support of `μ⁺` is a sum over `C`, then over the support of `μ_C`. -/
private lemma sum_posMix_supp' [Nonempty (Rect (Fin n) (Fin n))]
    (F : (C : Rect (Fin n) (Fin n)) → (posDist n q C).Supp → ℝ) :
    ∑ cy : (posMix n q).Supp, F cy.1.1 ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩
      = ∑ C, ∑ y, F C y := by
  rw [← Fintype.sum_sigma' F]
  exact Fintype.sum_equiv (posMixSuppEquiv' n q) _ _ fun _ => rfl

/-- **The query error splits over rectangles**:
`‖(Q⁺ₑΥ_Φ − Υ_ΦQₑ) f‖² = M⁻¹ ∑_C ‖(Q⁺ₑΦ_C − Φ_CQₑ) f‖²`. -/
theorem jNormSq_phaseComm_upsilonOf [Nonempty (Rect (Fin n) (Fin n))]
    (Φ : (C : Rect (Fin n) (Fin n)) → Matrix (posDist n q C).Supp (negDist n q).Supp ℂ)
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun cy : (posMix n q).Supp => cy.1.2)
        (fun x : (negDist n q).Supp => x.1) (upsilonOf n q Φ) e * f)
      = (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹ * ∑ C : Rect (Fin n) (Fin n),
          jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
            (fun x : (negDist n q).Supp => x.1) (Φ C) e * f) := by
  have hc : Complex.normSq ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ)
      = (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [jNormSq, Finset.mul_sum]
  simp only [jNormSq, phaseComm_upsilonOf_mul_row, qNormSq_smul, hc, ← Finset.mul_sum]
  exact congrArg (_ * ·) (sum_posMix_supp' n q fun C y =>
    qNormSq ((phaseComm (fun y : (posDist n q C).Supp => y.1)
      (fun x : (negDist n q).Supp => x.1) (Φ C) e * f : JVec (posDist n q C).Supp A) y))

/-- **The comparison map of [Ta, §8]** under Route R: `(Υf)_C = T_C F_C f`, with the eleven-point
map `T_C` (`elevenMap`) and the four-star average `F_C = (I + H_C/R)⁻¹` (`rectAvg`). -/
noncomputable def upsilon13 [Nonempty (Rect (Fin n) (Fin n))] (R : ℝ) :
    Matrix (posMix n q).Supp (negDist n q).Supp ℂ :=
  upsilonOf n q fun C => elevenMap n q C * rectAvg n q R C

/-- **The comparison map preserves constants**: `Υ|μ⟩ = |μ⁺⟩` for `R > 0`. -/
theorem upsilon13_mulVec_ket [Nonempty (Rect (Fin n) (Fin n))] {R : ℝ} (hR : 0 < R) :
    upsilon13 n q R *ᵥ (negDist n q).ket = (posMix n q).ket :=
  upsilonOf_mulVec_ket n q fun C => by
    rw [← Matrix.mulVec_mulVec, rectAvg_mulVec_ket hR, elevenMap_mulVec_ket]

end ComparisonMap

/-! ## The per-rectangle discrepancy ([Ta, (45)]) -/

section Discrepancy

variable (n : ℕ) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-- **[Ta, (45)]**, the per-rectangle discrepancy:
`Q⁺ₑT_CF_C − T_CF_CQₑ = (Q⁺ₑT_C − T_CQₑ)F_C + T_C[Qₑ, F_C]`. -/
theorem phaseComm_elevenMap_rectAvg (R : ℝ) (C : Rect (Fin n) (Fin n)) (e : Fin n × Fin n) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) e
      = phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
            (elevenMap n q C) e * rectAvg n q R C
        + elevenMap n q C * (readPhase (fun x : (negDist n q).Supp => x.1) e * rectAvg n q R C
            - rectAvg n q R C * readPhase (fun x : (negDist n q).Supp => x.1) e) := by
  simp only [phaseComm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **[Ta, (45)] applied to `f`**: `g_C = (Q⁺ₑT_C − T_CQₑ) h_C + T_C q_C`, with the smoothed state
`h_C = F_C f` and the query error `q_C = [Qₑ, F_C] f` (`queryErr`). -/
theorem phaseComm_elevenMap_rectAvg_mul (R : ℝ) (C : Rect (Fin n) (Fin n)) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) e * f
      = phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
            (elevenMap n q C) e * (rectAvg n q R C * f)
        + elevenMap n q C * queryErr n q R e f C := by
  rw [phaseComm_elevenMap_rectAvg, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, queryErr]

/-- An edge of `C` has both endpoints in `C`, so `h_C(e) ≠ 0`. -/
private lemma notMem_edges_of_hC_eq_zero {C : Rect (Fin n) (Fin n)} {e : Fin n × Fin n}
    (he : hC C e = 0) : e ∉ C.edges := by
  intro hmem
  have h := Rect.mem_edges.mp hmem
  rw [hC_eq, ite_eq_left h.1, ite_eq_left h.2] at he
  norm_num at he

/-- **Rectangles away from the queried edge contribute nothing**: if `C` contains neither
endpoint of `e` (`h_C(e) = 0`), then `Q⁺ₑT_CF_C = T_CF_CQₑ`. -/
theorem phaseComm_elevenMap_rectAvg_eq_zero {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (he : hC C e = 0) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
      (elevenMap n q C * rectAvg n q R C) e = 0 := by
  rw [phaseComm_elevenMap_rectAvg, rectAvg_phase_comm hR, he,
    phaseComm_elevenMap_of_not_mem n q C (notMem_edges_of_hC_eq_zero n he)]
  simp only [zero_div, Complex.ofReal_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero]

end Discrepancy

/-! ## Scalar inequalities -/

section Scalar

/-- (8) for a rectangle through `e`, after dropping the differences at `e`. -/
private lemma scalar_eleven_through {r p N Se S1 S1' S2 T : ℝ} (hp : 0 < p) (hr : r ≤ 17)
    (hN : 0 ≤ N) (hSe0 : 0 ≤ Se) (hS1 : 0 ≤ S1) (hS1'0 : 0 ≤ S1') (hS2 : 0 ≤ S2)
    (hSe : Se ≤ N) (hS1' : S1' ≤ S1)
    (hT : T ≤ 11 * r * (N + 1 / p * (Se + S1) + 1 / p ^ 2 * (S1' + S2))) :
    T ≤ 187 * ((1 + 1 / p) * N + (1 / p + 1 / p ^ 2) * S1 + 1 / p ^ 2 * S2) := by
  have hX0 : 0 ≤ N + 1 / p * (Se + S1) + 1 / p ^ 2 * (S1' + S2) := by positivity
  have hXY : N + 1 / p * (Se + S1) + 1 / p ^ 2 * (S1' + S2)
      ≤ N + 1 / p * (N + S1) + 1 / p ^ 2 * (S1 + S2) := by gcongr
  have h17 := mul_le_mul_of_nonneg_right hr hX0
  calc T ≤ 11 * r * (N + 1 / p * (Se + S1) + 1 / p ^ 2 * (S1' + S2)) := hT
    _ ≤ 11 * (17 * (N + 1 / p * (N + S1) + 1 / p ^ 2 * (S1 + S2))) := by nlinarith
    _ = _ := by ring

/-- (8) with `r_C ≤ 17`. -/
private lemma scalar_eleven {r X T : ℝ} (hr : r ≤ 17) (hX : 0 ≤ X) (hT : T ≤ 11 * r * X) :
    T ≤ 187 * X := by
  nlinarith

/-- The class sum over `𝒜`. -/
private lemma scalar_through {p R m b N I Y X0 X1 X2 : ℝ} (hp : 0 < p) (hp1 : p ≤ 1 / 2)
    (hR : 1 ≤ R) (hRm : R ≤ m) (hmp : 1 ≤ m * p) (hb : 0 ≤ b) (hN : 0 ≤ N) (hI : 0 ≤ I)
    (hY : Y ≤ 3 * (2000 * R ^ 2 * N + 120000 * m ^ 4 * b * I))
    (hX0 : 3 * X0 ≤ 3 * (16 * p * m ^ 2 / R ^ 2 * N))
    (hX1 : 2 * X1 ≤ 3 * ((3328 * p * m / R + 288 * p ^ 2 * m ^ 2 / R ^ 2) * N
      + 42000 * m ^ 4 * b * I))
    (hX2 : X2 ≤ 3 * ((520000 * p + 160000 * p ^ 2 * m / R + 24000 * p ^ 3 * m ^ 2 / R ^ 2) * N
      + 20000000 * m ^ 4 * b * I)) :
    408 / p ^ 2 * Y + 374 * ((1 + 1 / p) * X0 + (1 / p + 1 / p ^ 2) * X1 + 1 / p ^ 2 * X2)
      ≤ (2500000 * R ^ 2 / p ^ 2 + 30000000 * m ^ 2 / R ^ 2 + 800000000 * m / (p * R)) * N
        + 30000000000 * m ^ 6 * b * I := by
  have hp0 : p ≠ 0 := hp.ne'
  have hR0 : 0 < R := by linarith
  have hR0' : R ≠ 0 := hR0.ne'
  have hm : 1 ≤ m := hR.trans hRm
  have hm0 : 0 ≤ m := by linarith
  have hinv : 1 / p ≤ m := by rw [div_le_iff₀ hp]; linarith
  -- each part, in fixed monomials
  have e1 : 408 / p ^ 2 * Y
      ≤ 2448000 * (R ^ 2 / p ^ 2 * N) + 146880000 * (m ^ 4 * b / p ^ 2 * I) := by
    calc 408 / p ^ 2 * Y ≤ 408 / p ^ 2 * (3 * (2000 * R ^ 2 * N + 120000 * m ^ 4 * b * I)) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ = _ := by ring
  have e2 : (1 + 1 / p) * X0 ≤ 16 * (p * m ^ 2 / R ^ 2 * N) + 16 * (m ^ 2 / R ^ 2 * N) := by
    have h : X0 ≤ 16 * p * m ^ 2 / R ^ 2 * N := by linarith
    calc (1 + 1 / p) * X0 ≤ (1 + 1 / p) * (16 * p * m ^ 2 / R ^ 2 * N) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  have e3 : (1 / p + 1 / p ^ 2) * X1
      ≤ 4992 * (m / R * N) + 432 * (p * m ^ 2 / R ^ 2 * N) + 4992 * (m / (p * R) * N)
        + 432 * (m ^ 2 / R ^ 2 * N) + 63000 * (m ^ 4 * b / p * I)
        + 63000 * (m ^ 4 * b / p ^ 2 * I) := by
    have h : X1 ≤ 3 / 2 * ((3328 * p * m / R + 288 * p ^ 2 * m ^ 2 / R ^ 2) * N
        + 42000 * m ^ 4 * b * I) := by linarith
    calc (1 / p + 1 / p ^ 2) * X1
        ≤ (1 / p + 1 / p ^ 2) * (3 / 2 * ((3328 * p * m / R + 288 * p ^ 2 * m ^ 2 / R ^ 2) * N
          + 42000 * m ^ 4 * b * I)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp; ring
  have e4 : 1 / p ^ 2 * X2
      ≤ 1560000 * (1 / p * N) + 480000 * (m / R * N) + 72000 * (p * m ^ 2 / R ^ 2 * N)
        + 60000000 * (m ^ 4 * b / p ^ 2 * I) := by
    calc 1 / p ^ 2 * X2
        ≤ 1 / p ^ 2 * (3 * ((520000 * p + 160000 * p ^ 2 * m / R + 24000 * p ^ 3 * m ^ 2 / R ^ 2)
          * N + 20000000 * m ^ 4 * b * I)) := mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = _ := by field_simp; ring
  -- the reductions
  have r1 : p * m ^ 2 / R ^ 2 * N ≤ m ^ 2 / R ^ 2 * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    rw [mul_div_assoc]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have r2 : m / R * N ≤ m / (p * R) * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    exact div_le_div_of_nonneg_left hm0 (by positivity)
      (mul_le_of_le_one_left hR0.le (by linarith))
  have r3 : 1 / p * N ≤ m / (p * R) * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    rw [div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right hp]
    rw [le_div_iff₀ hR0]
    linarith
  have r4 : m ^ 4 * b / p * I ≤ m ^ 6 * b * I := by
    refine mul_le_mul_of_nonneg_right ?_ hI
    calc m ^ 4 * b / p = m ^ 4 * b * (1 / p) := by ring
      _ ≤ m ^ 4 * b * m := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = m ^ 5 * b := by ring
      _ ≤ m ^ 6 * b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by norm_num)) hb
  have r5 : m ^ 4 * b / p ^ 2 * I ≤ m ^ 6 * b * I := by
    refine mul_le_mul_of_nonneg_right ?_ hI
    calc m ^ 4 * b / p ^ 2 = m ^ 4 * b * (1 / p) ^ 2 := by ring
      _ ≤ m ^ 4 * b * m ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 2) (by positivity)
      _ = m ^ 6 * b := by ring
  have n1 : 0 ≤ m ^ 2 / R ^ 2 * N := by positivity
  have n2 : 0 ≤ m / (p * R) * N := by positivity
  have n3 : 0 ≤ m ^ 6 * b * I := by positivity
  have n4 : 0 ≤ R ^ 2 / p ^ 2 * N := by positivity
  have eG : (2500000 * R ^ 2 / p ^ 2 + 30000000 * m ^ 2 / R ^ 2 + 800000000 * m / (p * R)) * N
        + 30000000000 * m ^ 6 * b * I
      = 2500000 * (R ^ 2 / p ^ 2 * N) + 30000000 * (m ^ 2 / R ^ 2 * N)
        + 800000000 * (m / (p * R) * N) + 30000000000 * (m ^ 6 * b * I) := by ring
  rw [eG]
  linarith

/-- The class sum over `𝓑_u` or `𝓑_v`. -/
private lemma scalar_oneEnd {p R m b N I X0 X1 X2 : ℝ} (hp : 0 < p) (hR : 1 ≤ R)
    (hmp : 1 ≤ m * p) (hm : 1 ≤ m) (hb : 0 ≤ b) (hN : 0 ≤ N) (hI : 0 ≤ I)
    (hX0 : 6 * X0 ≤ 6 * m * (16 * p * m ^ 2 / R ^ 2 * N))
    (hX1 : 3 * X1 ≤ 6 * m * ((3328 * p * m / R + 288 * p ^ 2 * m ^ 2 / R ^ 2) * N
      + 42000 * m ^ 4 * b * I))
    (hX2 : X2 ≤ 6 * m * ((520000 * p + 160000 * p ^ 2 * m / R + 24000 * p ^ 3 * m ^ 2 / R ^ 2)
      * N + 20000000 * m ^ 4 * b * I)) :
    187 * (X0 + 1 / p * X1 + 1 / p ^ 2 * X2)
      ≤ (600000000 * m / p + 200000000 * m ^ 2 / R + 30000000 * p * m ^ 3 / R ^ 2) * N
        + 30000000000 * m ^ 7 * b * I := by
  have hp0 : p ≠ 0 := hp.ne'
  have hR0 : 0 < R := by linarith
  have hR0' : R ≠ 0 := hR0.ne'
  have hm0 : 0 ≤ m := by linarith
  have hinv : 1 / p ≤ m := by rw [div_le_iff₀ hp]; linarith
  have e1 : X0 ≤ 16 * (p * m ^ 3 / R ^ 2 * N) := by
    have h : X0 ≤ m * (16 * p * m ^ 2 / R ^ 2 * N) := by linarith
    exact h.trans_eq (by ring)
  have e2 : 1 / p * X1
      ≤ 6656 * (m ^ 2 / R * N) + 576 * (p * m ^ 3 / R ^ 2 * N) + 84000 * (m ^ 5 * b / p * I) := by
    have h : X1 ≤ 2 * m * ((3328 * p * m / R + 288 * p ^ 2 * m ^ 2 / R ^ 2) * N
        + 42000 * m ^ 4 * b * I) := by linarith
    calc 1 / p * X1 ≤ 1 / p * (2 * m * ((3328 * p * m / R + 288 * p ^ 2 * m ^ 2 / R ^ 2) * N
          + 42000 * m ^ 4 * b * I)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp; ring
  have e3 : 1 / p ^ 2 * X2
      ≤ 3120000 * (m / p * N) + 960000 * (m ^ 2 / R * N) + 144000 * (p * m ^ 3 / R ^ 2 * N)
        + 120000000 * (m ^ 5 * b / p ^ 2 * I) := by
    calc 1 / p ^ 2 * X2
        ≤ 1 / p ^ 2 * (6 * m * ((520000 * p + 160000 * p ^ 2 * m / R
          + 24000 * p ^ 3 * m ^ 2 / R ^ 2) * N + 20000000 * m ^ 4 * b * I)) :=
          mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = _ := by field_simp; ring
  have r1 : m ^ 5 * b / p * I ≤ m ^ 7 * b * I := by
    refine mul_le_mul_of_nonneg_right ?_ hI
    calc m ^ 5 * b / p = m ^ 5 * b * (1 / p) := by ring
      _ ≤ m ^ 5 * b * m := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = m ^ 6 * b := by ring
      _ ≤ m ^ 7 * b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by norm_num)) hb
  have r2 : m ^ 5 * b / p ^ 2 * I ≤ m ^ 7 * b * I := by
    refine mul_le_mul_of_nonneg_right ?_ hI
    calc m ^ 5 * b / p ^ 2 = m ^ 5 * b * (1 / p) ^ 2 := by ring
      _ ≤ m ^ 5 * b * m ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 2) (by positivity)
      _ = m ^ 7 * b := by ring
  have n1 : 0 ≤ m / p * N := by positivity
  have n2 : 0 ≤ m ^ 2 / R * N := by positivity
  have n3 : 0 ≤ p * m ^ 3 / R ^ 2 * N := by positivity
  have n4 : 0 ≤ m ^ 7 * b * I := by positivity
  have eG : (600000000 * m / p + 200000000 * m ^ 2 / R + 30000000 * p * m ^ 3 / R ^ 2) * N
        + 30000000000 * m ^ 7 * b * I
      = 600000000 * (m / p * N) + 200000000 * (m ^ 2 / R * N)
        + 30000000 * (p * m ^ 3 / R ^ 2 * N) + 30000000000 * (m ^ 7 * b * I) := by ring
  rw [eG]
  linarith

/-- The query bound from the three class sums. -/
private lemma scalar_final13 {M p R m b N I S SA SB SC : ℝ} (hM : 0 < M) (hp : 0 < p)
    (hR : 1 ≤ R) (hm : 1 ≤ m) (hmp : 1 ≤ m * p) (hmpR : m * p ≤ R ^ 2) (hb : 0 ≤ b)
    (hN : 0 ≤ N) (hI : 0 ≤ I) (hS : S ≤ SA + SB + SC)
    (hA : SA ≤ (2500000 * R ^ 2 / p ^ 2 + 30000000 * m ^ 2 / R ^ 2 + 800000000 * m / (p * R))
        * N + 30000000000 * m ^ 6 * b * I)
    (hB : SB ≤ (600000000 * m / p + 200000000 * m ^ 2 / R + 30000000 * p * m ^ 3 / R ^ 2) * N
        + 30000000000 * m ^ 7 * b * I)
    (hC : SC ≤ (600000000 * m / p + 200000000 * m ^ 2 / R + 30000000 * p * m ^ 3 / R ^ 2) * N
        + 30000000000 * m ^ 7 * b * I) :
    M⁻¹ * S ≤ 2 * 10 ^ 9 / M * (R ^ 2 / p ^ 2 + m ^ 3 * p / R ^ 2 + m ^ 2 / R) * N
      + 10 ^ 11 * m ^ 7 * b / M * I := by
  have hp0 : p ≠ 0 := hp.ne'
  have hR0 : 0 < R := by linarith
  have hR0' : R ≠ 0 := hR0.ne'
  have hm0 : 0 ≤ m := by linarith
  have hinv : 1 / p ≤ m := by rw [div_le_iff₀ hp]; linarith
  have eA : (2500000 * R ^ 2 / p ^ 2 + 30000000 * m ^ 2 / R ^ 2 + 800000000 * m / (p * R)) * N
        + 30000000000 * m ^ 6 * b * I
      = 2500000 * (R ^ 2 / p ^ 2 * N) + 30000000 * (m ^ 2 / R ^ 2 * N)
        + 800000000 * (m / (p * R) * N) + 30000000000 * (m ^ 6 * b * I) := by ring
  have eB : (600000000 * m / p + 200000000 * m ^ 2 / R + 30000000 * p * m ^ 3 / R ^ 2) * N
        + 30000000000 * m ^ 7 * b * I
      = 600000000 * (m / p * N) + 200000000 * (m ^ 2 / R * N)
        + 30000000 * (m ^ 3 * p / R ^ 2 * N) + 30000000000 * (m ^ 7 * b * I) := by ring
  rw [eA] at hA
  rw [eB] at hB hC
  -- the reductions
  have r1 : m ^ 2 / R ^ 2 * N ≤ m ^ 2 / R * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    exact div_le_div_of_nonneg_left (by positivity) hR0
      (by nlinarith : R ≤ R ^ 2)
  have r2 : m / (p * R) * N ≤ m ^ 2 / R * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    have : m / (p * R) = m * (1 / p) / R := by field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    calc m * (1 / p) ≤ m * m := mul_le_mul_of_nonneg_left hinv hm0
      _ = m ^ 2 := by ring
  have r3 : m / p * N ≤ R ^ 2 / p ^ 2 * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    have : m / p = m * p / p ^ 2 := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hmpR (by positivity)
  have r4 : m ^ 6 * b * I ≤ m ^ 7 * b * I := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hb) hI
    exact pow_le_pow_right₀ hm (by norm_num)
  have n1 : 0 ≤ R ^ 2 / p ^ 2 * N := by positivity
  have n2 : 0 ≤ m ^ 3 * p / R ^ 2 * N := by positivity
  have n3 : 0 ≤ m ^ 2 / R * N := by positivity
  have n4 : 0 ≤ m ^ 7 * b * I := by positivity
  have n5 : 0 ≤ m / (p * R) * N := by positivity
  have n6 : 0 ≤ m ^ 2 / R ^ 2 * N := by positivity
  have n7 : 0 ≤ m / p * N := by positivity
  have n8 : 0 ≤ m ^ 6 * b * I := by positivity
  have key : S ≤ 2 * 10 ^ 9 * (R ^ 2 / p ^ 2 * N) + 2 * 10 ^ 9 * (m ^ 3 * p / R ^ 2 * N)
      + 2 * 10 ^ 9 * (m ^ 2 / R * N) + 10 ^ 11 * (m ^ 7 * b * I) := by
    norm_num
    linarith
  calc M⁻¹ * S
      ≤ M⁻¹ * (2 * 10 ^ 9 * (R ^ 2 / p ^ 2 * N) + 2 * 10 ^ 9 * (m ^ 3 * p / R ^ 2 * N)
        + 2 * 10 ^ 9 * (m ^ 2 / R * N) + 10 ^ 11 * (m ^ 7 * b * I)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hM.le)
    _ = _ := by ring

/-- Summing a constant bound over `k : Fin a`. -/
private lemma sum_fin_le {a : ℕ} {X : Fin a → ℝ} {c : ℝ} (h : ∀ k, X k ≤ c) :
    ∑ k, X k ≤ a * c := by
  calc ∑ k, X k ≤ ∑ _k : Fin a, c := sum_le_sum fun k _ => h k
    _ = a * c := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Summing a constant bound over `k : Fin 6` and `s : Fin a`. -/
private lemma sum_fin_fin_le {a : ℕ} {X : Fin 6 → Fin a → ℝ} {c : ℝ} (h : ∀ k s, X k s ≤ c) :
    ∑ k, ∑ s, X k s ≤ 6 * a * c := by
  calc ∑ k, ∑ s, X k s ≤ ∑ _k : Fin 6, ∑ _s : Fin a, c :=
        sum_le_sum fun k _ => sum_le_sum fun s _ => h k s
    _ = 6 * a * c := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Splitting a nonnegative sum over three index sets outside which it vanishes. -/
private lemma sum_le_three' {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (s₁ s₂ s₃ : Finset ι) (h0 : ∀ i, i ∉ s₁ → i ∉ s₂ → i ∉ s₃ → g i = 0) :
    ∑ i, g i ≤ ∑ i ∈ s₁, g i + ∑ i ∈ s₂, g i + ∑ i ∈ s₃, g i := by
  have h : ∀ s : Finset ι, ∑ i ∈ s, g i = ∑ i, if i ∈ s then g i else 0 := fun s => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h s₁, h s₂, h s₃, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hgi := hg i
  by_cases h₁ : i ∈ s₁ <;> by_cases h₂ : i ∈ s₂ <;> by_cases h₃ : i ∈ s₃ <;>
    simp only [h₁, h₂, h₃, ↓reduceIte] <;>
    first | linarith | linarith [h0 i h₁ h₂ h₃]

end Scalar

/-! ## One rectangle -/

section OneRectangle

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A]

/-- **[Ta, (8)] with `r_C ≤ 17`**, for any order `o` of the pairs of `C`:
`‖T_C g‖² ≤ 187 (‖g‖² + p⁻¹ ∑_{i∈C} ‖Dᵢ g‖² + p⁻² ∑_S ‖D_{o(S)₂} D_{o(S)₁} g‖²)`. -/
private lemma jNormSq_elevenMap_mul_le_order (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) (C : Rect (Fin n) (Fin n))
    (o : Finset (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n))
    (ho : ∀ S ∈ C.edges.powersetCard 2, S = {(o S).1, (o S).2})
    (g : JVec (negDist n q).Supp A) :
    jNormSq (elevenMap n q C * g)
      ≤ 187 * (jNormSq g + 1 / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * g)
        + 1 / q.p ^ 2 * ∑ S ∈ C.edges.powersetCard 2,
            jNormSq ((negDist n q).condDiff (o S).2 * ((negDist n q).condDiff (o S).1 * g))) := by
  have hp := q.pos
  refine scalar_eleven (rC_le n q C h1 h2) ?_ (jNormSq_elevenMap_mul_le n q C o ho g)
  exact add_nonneg (add_nonneg (jNormSq_nonneg g)
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => jNormSq_nonneg _)))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => jNormSq_nonneg _))

/-- **[Ta, (8)] for a rectangle through `e`**, with the order `throughOrder e` (the pairs
through `e` as `(i, e)`) and the differences at `e` dropped by `‖Dₑ x‖ ≤ ‖x‖`:
`‖T_C g‖² ≤ 187 ((1 + p⁻¹)‖g‖² + (p⁻¹ + p⁻²) ∑_{i∈C∖e} ‖Dᵢ g‖²
  + p⁻² ∑_{S ⊆ C∖e, |S| = 2} ‖D_{o(S)₂} D_{o(S)₁} g‖²)`. -/
private lemma jNormSq_elevenMap_mul_le_through (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∈ C.edges) (g : JVec (negDist n q).Supp A) :
    jNormSq (elevenMap n q C * g)
      ≤ 187 * ((1 + 1 / q.p) * jNormSq g
        + (1 / q.p + 1 / q.p ^ 2) * ∑ i ∈ C.edges.erase e,
            jNormSq ((negDist n q).condDiff i * g)
        + 1 / q.p ^ 2 * ∑ S ∈ (C.edges.erase e).powersetCard 2,
            jNormSq ((negDist n q).condDiff (throughOrder e S).2
              * ((negDist n q).condDiff (throughOrder e S).1 * g))) := by
  have hp := q.pos
  have h8 := jNormSq_elevenMap_mul_le n q C (throughOrder e) (throughOrder_spec he) g
  have hsplit : ∑ S ∈ C.edges.powersetCard 2,
        jNormSq ((negDist n q).condDiff (throughOrder e S).2
          * ((negDist n q).condDiff (throughOrder e S).1 * g))
      = ∑ i ∈ C.edges.erase e,
          jNormSq ((negDist n q).condDiff e * ((negDist n q).condDiff i * g))
        + ∑ S ∈ (C.edges.erase e).powersetCard 2,
          jNormSq ((negDist n q).condDiff (throughOrder e S).2
            * ((negDist n q).condDiff (throughOrder e S).1 * g)) :=
    sum_powersetCard_throughOrder he fun i j =>
      jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
  have hslots : ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * g)
      = jNormSq ((negDist n q).condDiff e * g)
        + ∑ i ∈ C.edges.erase e, jNormSq ((negDist n q).condDiff i * g) :=
    (add_sum_erase _ _ he).symm
  rw [hsplit, hslots] at h8
  exact scalar_eleven_through hp (rC_le n q C h1 h2) (jNormSq_nonneg g) (jNormSq_nonneg _)
    (sum_nonneg fun _ _ => jNormSq_nonneg _) (sum_nonneg fun _ _ => jNormSq_nonneg _)
    (sum_nonneg fun _ _ => jNormSq_nonneg _) ((negDist n q).jNormSq_condDiff_mul_le e g)
    (sum_le_sum fun i _ => (negDist n q).jNormSq_condDiff_mul_le e _) h8

/-- **[Ta, (9)] with `r_C ≤ 17`** for a rectangle through `e`, in the order `throughOrder e`:
`‖(Q⁺ₑT_C − T_CQₑ) g‖² ≤ 204 p⁻² ∑_{S ⊆ C∖e, |S| = 2} ‖D_{o(S)₂} D_{o(S)₁} g‖²`. -/
private lemma jNormSq_phaseComm_elevenMap_mul_le_through (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∈ C.edges) (g : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C) e * g)
      ≤ 204 / q.p ^ 2 * ∑ S ∈ (C.edges.erase e).powersetCard 2,
          jNormSq ((negDist n q).condDiff (throughOrder e S).2
            * ((negDist n q).condDiff (throughOrder e S).1 * g)) := by
  have hp := q.pos
  refine (jNormSq_phaseComm_elevenMap_mul_le n q C he (throughOrder e)
    (throughOrder_spec_erase he) g).trans
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => jNormSq_nonneg _))
  have hr := rC_le n q C h1 h2
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **One rectangle through `e`**: by (45), `‖g_C‖² ≤ 2‖(Q⁺ₑT_C − T_CQₑ) h_C‖² + 2‖T_C q_C‖²`,
with (9) for the first term and (8) for the second. -/
private lemma jNormSq_phaseComm_through_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) (R : ℝ) (C : Rect (Fin n) (Fin n))
    {e : Fin n × Fin n} (he : e ∈ C.edges) (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C * rectAvg n q R C) e * f)
      ≤ 408 / q.p ^ 2 * ∑ S ∈ (C.edges.erase e).powersetCard 2,
            jNormSq ((negDist n q).condDiff (throughOrder e S).2
              * ((negDist n q).condDiff (throughOrder e S).1 * (rectAvg n q R C * f)))
        + 374 * ((1 + 1 / q.p) * jNormSq (queryErr n q R e f C)
          + (1 / q.p + 1 / q.p ^ 2) * ∑ i ∈ C.edges.erase e,
              jNormSq ((negDist n q).condDiff i * queryErr n q R e f C)
          + 1 / q.p ^ 2 * ∑ S ∈ (C.edges.erase e).powersetCard 2,
              jNormSq ((negDist n q).condDiff (throughOrder e S).2
                * ((negDist n q).condDiff (throughOrder e S).1 * queryErr n q R e f C))) := by
  rw [phaseComm_elevenMap_rectAvg_mul]
  refine (jNormSq_add_le_two _ _).trans ?_
  have hA := jNormSq_phaseComm_elevenMap_mul_le_through h1 h2 C he (rectAvg n q R C * f)
  have hB := jNormSq_elevenMap_mul_le_through h1 h2 C he (queryErr n q R e f C)
  refine (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))).trans (le_of_eq ?_)
  ring

/-- **One rectangle not through `e`** (`e ∉ C`): the local part vanishes, `g_C = T_C q_C`, and
(8) in the order `o`. -/
private lemma jNormSq_phaseComm_oneEnd_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) (R : ℝ) (C : Rect (Fin n) (Fin n))
    {e : Fin n × Fin n} (he : e ∉ C.edges)
    (o : Finset (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n))
    (ho : ∀ S ∈ C.edges.powersetCard 2, S = {(o S).1, (o S).2})
    (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C * rectAvg n q R C) e * f)
      ≤ 187 * (jNormSq (queryErr n q R e f C)
        + 1 / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * queryErr n q R e f C)
        + 1 / q.p ^ 2 * ∑ S ∈ C.edges.powersetCard 2,
            jNormSq ((negDist n q).condDiff (o S).2
              * ((negDist n q).condDiff (o S).1 * queryErr n q R e f C))) := by
  rw [phaseComm_elevenMap_rectAvg_mul, phaseComm_elevenMap_of_not_mem n q C he,
    Matrix.zero_mul, zero_add]
  exact jNormSq_elevenMap_mul_le_order h1 h2 C o ho _

end OneRectangle

/-! ## The three classes -/

section Classes

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A] {R b : ℝ}

/-- **The rectangles through the queried edge** (`𝒜 = rectThrough e`, [Ta, §8.1]): under the
hypotheses of `Quadratic.Smoothing`,
`∑_𝒜 ‖g_C‖² ≤ (2.5·10⁶ R²/p² + 3·10⁷ n²/R² + 8·10⁸ n/(pR)) ‖f‖² + 3·10¹⁰ n⁶ b ‖f‖∞²`, where
`g_C = (Q⁺ₑT_CF_C − T_CF_CQₑ) f`. The first monomial is the local discrepancy, the other two the
query error. -/
theorem sum_rectThrough_phaseComm_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ rectThrough e, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C * rectAvg n q R C) e * f)
      ≤ (2500000 * R ^ 2 / q.p ^ 2 + 30000000 * n ^ 2 / R ^ 2 + 800000000 * n / (q.p * R))
          * jNormSq f
        + 30000000000 * n ^ 6 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  -- one rectangle at a time
  have hsum := sum_le_sum fun C (hC : C ∈ rectThrough e) =>
    jNormSq_phaseComm_through_le h1 h2 R C (mem_rectThrough.mp hC) f
  simp only [sum_add_distrib, ← mul_sum] at hsum
  -- the sums over `𝒜` as family sums ([Ta, Lemma 18 (a)])
  have iY : ∑ C ∈ rectThrough e, ∑ S ∈ (C.edges.erase e).powersetCard 2,
        jNormSq ((negDist n q).condDiff (throughOrder e S).2
          * ((negDist n q).condDiff (throughOrder e S).1 * (rectAvg n q R C * f)))
      = ∑ k : Fin 3, famMixSq q (throughFamily e k) (fun C => rectAvg n q R C * f) :=
    sum_throughFamily_pairs e fun C i j =>
      jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * (rectAvg n q R C * f)))
  have i0 : 3 * ∑ C ∈ rectThrough e, jNormSq (queryErr n q R e f C)
      = ∑ k : Fin 3, famNormSq q (throughFamily e k) (queryErr n q R e f) :=
    sum_throughFamily_rects e fun C => jNormSq (queryErr n q R e f C)
  have i1 : 2 * ∑ C ∈ rectThrough e, ∑ i ∈ C.edges.erase e,
        jNormSq ((negDist n q).condDiff i * queryErr n q R e f C)
      = ∑ k : Fin 3, famDiffSq q (throughFamily e k) (queryErr n q R e f) :=
    sum_throughFamily_slots e fun C i => jNormSq ((negDist n q).condDiff i * queryErr n q R e f C)
  have i2 : ∑ C ∈ rectThrough e, ∑ S ∈ (C.edges.erase e).powersetCard 2,
        jNormSq ((negDist n q).condDiff (throughOrder e S).2
          * ((negDist n q).condDiff (throughOrder e S).1 * queryErr n q R e f C))
      = ∑ k : Fin 3, famMixSq q (throughFamily e k) (queryErr n q R e f) :=
    sum_throughFamily_pairs e fun C i j =>
      jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * queryErr n q R e f C))
  -- Propositions 16′ and 17′ on each family
  have hJ : ∀ k : Fin 3, ∀ t ∈ (throughFamily e k).triples, t.2.1 ≠ e ∧ t.2.2 ≠ e :=
    fun k t ht => (throughFamily_mem ht).2
  have bY := sum_fin_le fun k : Fin 3 =>
    famMixSq_smoothed_le h1 h2 hb hR hRn hR12 hnp (throughFamily e k) f
  have b0 := sum_fin_le fun k : Fin 3 => famNormSq_queryErr_le hR0 (throughFamily e k) e f
  have b1 := sum_fin_le fun k : Fin 3 =>
    famDiffSq_queryErr_le h1 h2 hb hR hnp (throughFamily e k) (hJ k) f
  have b2 := sum_fin_le fun k : Fin 3 =>
    famMixSq_queryErr_le h1 h2 hb hR hRn hR12 hnp (throughFamily e k) (hJ k) f
  simp only [Nat.cast_ofNat] at bY b0 b1 b2
  rw [← iY] at bY
  rw [← i0] at b0
  rw [← i1] at b1
  rw [← i2] at b2
  exact hsum.trans (scalar_through q.pos q.le_half hR hRn h1 hb0 (jNormSq_nonneg f)
    ((negDist n q).infNormSq_nonneg f) bY b0 b1 b2)

/-- **A one-endpoint class**, abstractly: rectangles `𝒞` avoiding `e`, with an order `o` of
their pairs and `6 × n` admissible families `J k s` with `i, j ≠ e` that count each rectangle
six times, each slot three times and each pair once. -/
private lemma sum_oneEnd_phaseComm_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) (𝒞 : Finset (Rect (Fin n) (Fin n)))
    (o : Finset (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n))
    (J : Fin 6 → Fin n → AdmFamily n) (hnot : ∀ C ∈ 𝒞, e ∉ C.edges)
    (ho : ∀ C ∈ 𝒞, ∀ S ∈ C.edges.powersetCard 2, S = {(o S).1, (o S).2})
    (hJ : ∀ k s, ∀ t ∈ (J k s).triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (hrects : ∀ Φ : Rect (Fin n) (Fin n) → ℝ,
      6 * ∑ C ∈ 𝒞, Φ C = ∑ k, ∑ s, ∑ t ∈ (J k s).triples, Φ t.1)
    (hslots : ∀ Φ : Rect (Fin n) (Fin n) → Fin n × Fin n → ℝ,
      3 * ∑ C ∈ 𝒞, ∑ i ∈ C.edges, Φ C i
        = ∑ k, ∑ s, ∑ t ∈ (J k s).triples, (Φ t.1 t.2.1 + Φ t.1 t.2.2))
    (hpairs : ∀ Φ : Rect (Fin n) (Fin n) → Fin n × Fin n → Fin n × Fin n → ℝ,
      ∑ C ∈ 𝒞, ∑ S ∈ C.edges.powersetCard 2, Φ C (o S).1 (o S).2
        = ∑ k, ∑ s, ∑ t ∈ (J k s).triples, Φ t.1 t.2.1 t.2.2) :
    ∑ C ∈ 𝒞, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C * rectAvg n q R C) e * f)
      ≤ (600000000 * n / q.p + 200000000 * n ^ 2 / R + 30000000 * q.p * n ^ 3 / R ^ 2)
          * jNormSq f
        + 30000000000 * n ^ 7 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hn1 : (1 : ℝ) ≤ n := by
    have := q.le_half
    have := q.pos
    nlinarith
  -- one rectangle at a time
  have hsum := sum_le_sum fun C (hC : C ∈ 𝒞) =>
    jNormSq_phaseComm_oneEnd_le h1 h2 R C (hnot C hC) o (ho C hC) f
  rw [← mul_sum] at hsum
  simp only [sum_add_distrib, ← mul_sum] at hsum
  -- the sums over `𝒞` as family sums ([Ta, Lemma 18 (b)])
  have i0 : 6 * ∑ C ∈ 𝒞, jNormSq (queryErr n q R e f C)
      = ∑ k, ∑ s, famNormSq q (J k s) (queryErr n q R e f) :=
    hrects fun C => jNormSq (queryErr n q R e f C)
  have i1 : 3 * ∑ C ∈ 𝒞, ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * queryErr n q R e f C)
      = ∑ k, ∑ s, famDiffSq q (J k s) (queryErr n q R e f) :=
    hslots fun C i => jNormSq ((negDist n q).condDiff i * queryErr n q R e f C)
  have i2 : ∑ C ∈ 𝒞, ∑ S ∈ C.edges.powersetCard 2,
        jNormSq ((negDist n q).condDiff (o S).2
          * ((negDist n q).condDiff (o S).1 * queryErr n q R e f C))
      = ∑ k, ∑ s, famMixSq q (J k s) (queryErr n q R e f) :=
    hpairs fun C i j =>
      jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * queryErr n q R e f C))
  -- Proposition 17′ on each family
  have b0 := sum_fin_fin_le fun k s => famNormSq_queryErr_le hR0 (J k s) e f
  have b1 := sum_fin_fin_le fun k s => famDiffSq_queryErr_le h1 h2 hb hR hnp (J k s) (hJ k s) f
  have b2 := sum_fin_fin_le fun k s =>
    famMixSq_queryErr_le h1 h2 hb hR hRn hR12 hnp (J k s) (hJ k s) f
  rw [← i0] at b0
  rw [← i1] at b1
  rw [← i2] at b2
  exact hsum.trans (scalar_oneEnd q.pos hR h1 hn1 hb0 (jNormSq_nonneg f)
    ((negDist n q).infNormSq_nonneg f) b0 b1 b2)

/-- **The rectangles through the row endpoint only** (`𝓑_u = oneEndRow u v`, [Ta, §8.2]): under
the hypotheses of `Quadratic.Smoothing`,
`∑_{𝓑_u} ‖g_C‖² ≤ (6·10⁸ n/p + 2·10⁸ n²/R + 3·10⁷ p n³/R²) ‖f‖² + 3·10¹⁰ n⁷ b ‖f‖∞²`. -/
theorem sum_oneEndRow_phaseComm_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (u v : Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndRow u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ (600000000 * n / q.p + 200000000 * n ^ 2 / R + 30000000 * q.p * n ^ 3 / R ^ 2)
          * jNormSq f
        + 30000000000 * n ^ 7 * b * (negDist n q).infNormSq f :=
  sum_oneEnd_phaseComm_le h1 h2 hb hR hRn hR12 hnp (u, v) f (oneEndRow u v) (rowOrder u)
    (oneEndRowFamily u v) (fun _ hC => notMem_edges_of_mem_oneEndRow hC)
    (fun C hC => rowOrder_spec (by
      simp only [oneEndRow, mem_filter, mem_univ, true_and] at hC
      exact hC.1))
    (fun _ _ _ ht => (oneEndRowFamily_mem ht).2) (sum_oneEndRowFamily_rects u v)
    (sum_oneEndRowFamily_slots u v) (sum_oneEndRowFamily_pairs u v)

/-- **The rectangles through the column endpoint only** (`𝓑_v = oneEndCol u v`, [Ta, §8.2]):
under the hypotheses of `Quadratic.Smoothing`,
`∑_{𝓑_v} ‖g_C‖² ≤ (6·10⁸ n/p + 2·10⁸ n²/R + 3·10⁷ p n³/R²) ‖f‖² + 3·10¹⁰ n⁷ b ‖f‖∞²`. -/
theorem sum_oneEndCol_phaseComm_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (u v : Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndCol u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ (600000000 * n / q.p + 200000000 * n ^ 2 / R + 30000000 * q.p * n ^ 3 / R ^ 2)
          * jNormSq f
        + 30000000000 * n ^ 7 * b * (negDist n q).infNormSq f :=
  sum_oneEnd_phaseComm_le h1 h2 hb hR hRn hR12 hnp (u, v) f (oneEndCol u v) (colOrder v)
    (oneEndColFamily u v) (fun _ hC => notMem_edges_of_mem_oneEndCol hC)
    (fun C hC => colOrder_spec (by
      simp only [oneEndCol, mem_filter, mem_univ, true_and] at hC
      exact hC.1))
    (fun _ _ _ ht => (oneEndColFamily_mem ht).2) (sum_oneEndColFamily_rects u v)
    (sum_oneEndColFamily_slots u v) (sum_oneEndColFamily_pairs u v)

end Classes

/-! ## The query bound -/

section QueryBound

/-- The explicit coefficient `K₁ = 2·10⁹` of `α₁₃`. -/
noncomputable def qb13K₁ : ℝ := 2 * 10 ^ 9

/-- The explicit coefficient `K₂ = 10¹¹` of `β₁₃`. -/
noncomputable def qb13K₂ : ℝ := 10 ^ 11

/-- **The coefficient `α₁₃`** of the comparison criterion:
`α₁₃ = K₁/M · (R²/p² + n³p/R² + n²/R)`, where `M` is the number of rectangles. At
`p = n^{-2/3}/100` and `R = n^{1/4}` the three monomials are `10⁴ n^{11/6}`, `n^{11/6}/100` and
`n^{7/4}`. -/
noncomputable def alpha13 (K₁ : ℝ) (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  K₁ / (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)
    * (R ^ 2 / q.p ^ 2 + (n : ℝ) ^ 3 * q.p / R ^ 2 + (n : ℝ) ^ 2 / R)

/-- **The exceptional coefficient `β₁₃`** of the comparison criterion: `β₁₃ = K₂ n⁷ b / M`,
where `M` is the number of rectangles and `b` the degree tail. -/
noncomputable def beta13 (K₂ : ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  K₂ * (n : ℝ) ^ 7 * b / (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)

/-- `α₁₃ ≥ 0` for `K₁ ≥ 0` and `R > 0`. -/
theorem alpha13_nonneg {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (n : ℕ) (q : Density) {R : ℝ} (hR : 0 < R) :
    0 ≤ alpha13 K₁ n q R := by
  unfold alpha13
  have := q.pos
  positivity

/-- `β₁₃ ≥ 0` for `K₂ ≥ 0` and `b ≥ 0`. -/
theorem beta13_nonneg {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ beta13 K₂ n b := by
  unfold beta13
  positivity

variable (n : ℕ) (q : Density)

/-- **The query bound (one queried edge)**, [Ta, §8] under Route R. Assume `np ≥ 1`,
`1000 n² p³ ≤ 1`, `μ(max degree > D) ≤ b`, `1 ≤ R ≤ n`, `R² ≥ 12` and `(np)² ≤ R³`. On every
finite workspace `W`, the comparison map `Υ = upsilon13 n q R` satisfies the comparison criterion
with `αₑ = alpha13 qb13K₁ n q R` and `βₑ = beta13 qb13K₂ n b` for every queried edge `e`:
`‖(Q⁺ₑΥ − ΥQₑ) f‖² ≤ α₁₃ ‖f‖² + β₁₃ ‖f‖∞²`. -/
theorem queryBound13 [Nonempty (Rect (Fin n) (Fin n))] (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {R : ℝ} (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (W : Type) [Fintype W] [DecidableEq W] :
    CompBound (negDist n q) (fun cy : (posMix n q).Supp => cy.1.2) (fun x => x)
      (upsilon13 n q R) (fun _ => alpha13 qb13K₁ n q R) (fun _ => beta13 qb13K₂ n b) W := by
  intro e f
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hn1 : (1 : ℝ) ≤ n := by
    have := q.le_half
    have := q.pos
    nlinarith
  have hmpR : (n : ℝ) * q.p ≤ R ^ 2 := by
    have h0 : 0 ≤ (n : ℝ) * q.p := mul_nonneg (Nat.cast_nonneg n) q.pos.le
    have h3 : R ^ 3 ≤ (R ^ 2) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨u, v⟩ := e
  have hsplit := sum_le_three' (fun C : Rect (Fin n) (Fin n) => jNormSq (phaseComm
      (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
      (elevenMap n q C * rectAvg n q R C) (u, v) * f))
    (fun C => jNormSq_nonneg _) (rectThrough (u, v)) (oneEndRow u v) (oneEndCol u v)
    fun C h₁ h₂ h₃ => by
      rw [phaseComm_elevenMap_rectAvg_eq_zero n q hR0 C (u, v) (hC_eq_zero_of_notMem h₁ h₂ h₃),
        Matrix.zero_mul]
      simp [jNormSq, qNormSq_def]
  have hA := sum_rectThrough_phaseComm_le h1 h2 hb hR hRn hR12 hnp (u, v) f
  have hBu := sum_oneEndRow_phaseComm_le h1 h2 hb hR hRn hR12 hnp u v f
  have hBv := sum_oneEndCol_phaseComm_le h1 h2 hb hR hRn hR12 hnp u v f
  refine (jNormSq_phaseComm_upsilonOf n q
    (fun C => elevenMap n q C * rectAvg n q R C) (u, v) f).trans_le ?_
  change _ ≤ alpha13 qb13K₁ n q R * jNormSq f + beta13 qb13K₂ n b * (negDist n q).infNormSq f
  unfold alpha13 beta13 qb13K₁ qb13K₂
  exact scalar_final13 (Nat.cast_pos.mpr Fintype.card_pos) q.pos hR hn1 h1 hmpR hb0
    (jNormSq_nonneg f) ((negDist n q).infNormSq_nonneg f) hsplit hA hBu hBv

end QueryBound

end QuantumQueryProblems.FourCycle.Quadratic
