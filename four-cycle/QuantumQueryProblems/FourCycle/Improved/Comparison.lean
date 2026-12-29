import QuantumQueryProblems.FourCycle.Improved.OneEndInst
import QuantumQueryProblems.FourCycle.Improved.Ups
import QuantumQueryComplexity.Quantum.Transfer.Sector

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The query bound (resolvent route)

The comparison map `Υ = ups n q R`, `(Υf)_C = T_C F_C f`, satisfies the comparison criterion
(the library's `CompBound`, [CGZ, (4.1)]) for every queried edge `e` and every finite workspace,
with coefficients

  `α = (thruK₁ n q R + 2 · oneEndK₁ n q R) / M` and
  `β = (thruK₂ n q R + 2 · oneEndK₂ n q R) · b / M`

  (`compAlpha n q R` and `compBeta n q R b`), where `M` is the number of rectangles and `b`
  bounds the degree tail.

Route: the query error splits over the rectangles (`jNormSq_phaseComm_ups`),
`‖(Q⁺ₑΥ − ΥQₑ) f‖² = M⁻¹ ∑_C ‖g_C‖²` with `g_C = (Q⁺ₑT_CF_C − T_CF_CQₑ) f`. A rectangle
containing neither endpoint of `e = (u, v)` contributes nothing
(`phaseComm_elevenMap_rectAvg_eq_zero`, `hC_eq_zero_of_notMem`), so the sum splits into the
three classes `rectThrough (u, v)`, `oneEndRow u v` and `oneEndCol u v` (`sum_le_three`). The
class bounds `sum_thru_inst_le`, `sum_oneEndRow_inst_le` and `sum_oneEndCol_inst_le` bound the
three parts, and the two one-endpoint classes have the same constants.
-/

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A]

/-! ### Private helpers -/

section Helpers

variable {X : Type} [Fintype X]

private lemma jNormSq_zero_comp : jNormSq (0 : JVec X A) = 0 := by
  simp [jNormSq, qNormSq_def]

end Helpers

/-- Splitting a nonnegative sum over three index sets outside which it vanishes. -/
private lemma sum_le_three {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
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

/-- **A rectangle exists** in the `n × n` square instance once `n ≥ 2`. -/
theorem nonempty_rect_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nonempty (Rect (Fin n) (Fin n)) := by
  refine Fintype.card_pos_iff.mp ?_
  rw [card_rect_fin]
  exact pow_pos (Nat.choose_pos hn) 2

/-! ### The coefficients of the criterion -/

/-- **The total `K₁` coefficient of the comparison criterion** (resolvent route): the sum of the
through-`e` class constant and twice the one-endpoint class constant. -/
noncomputable def compK₁ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  thruK₁ n q R + 2 * oneEndK₁ n q R

/-- **The total `K₂` coefficient of the comparison criterion**: the sum of the through-`e` class
constant and twice the one-endpoint class constant. -/
noncomputable def compK₂ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  thruK₂ n q R + 2 * oneEndK₂ n q R

/-- `compK₁ ≥ 0` for `R ≥ 0`. -/
theorem compK₁_nonneg (n : ℕ) (q : Density) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ compK₁ n q R := by
  unfold compK₁
  linarith [thruK₁_nonneg n q R hR, oneEndK₁_nonneg n q R hR]

/-- `compK₂ ≥ 0` for `R ≥ 0`. -/
theorem compK₂_nonneg (n : ℕ) (q : Density) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ compK₂ n q R := by
  unfold compK₂
  linarith [thruK₂_nonneg n q R hR, oneEndK₂_nonneg n q R hR]

/-- **The `α` coefficient of the comparison criterion**: the total `K₁` coefficient over the
number `M` of rectangles. -/
noncomputable def compAlpha (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  compK₁ n q R / (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)

/-- **The `β` coefficient of the comparison criterion**: the total `K₂` coefficient times the
degree tail `b`, over the number `M` of rectangles. -/
noncomputable def compBeta (n : ℕ) (q : Density) (R : ℝ) (b : ℝ) : ℝ :=
  compK₂ n q R * b / (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)

/-- `compAlpha ≥ 0` for `R ≥ 0`. -/
theorem compAlpha_nonneg (n : ℕ) (q : Density) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ compAlpha n q R := by
  unfold compAlpha
  exact div_nonneg (compK₁_nonneg n q R hR) (Nat.cast_nonneg _)

/-- `compBeta ≥ 0` for `R ≥ 0` and `b ≥ 0`. -/
theorem compBeta_nonneg (n : ℕ) (q : Density) (R : ℝ) (hR : 0 ≤ R) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ compBeta n q R b := by
  unfold compBeta
  exact div_nonneg (mul_nonneg (compK₂_nonneg n q R hR) hb) (Nat.cast_nonneg _)

/-! ### The query bound -/

/-- **The query bound** (resolvent route): under the standing hypotheses (`np ≥ 1`,
`1000n²p³ ≤ 1`, the degree tail `b`, `R ≥ 1` and `96 ≤ R²`), the comparison map `Υ = ups n q R`
satisfies the comparison criterion for every finite workspace, with `α = compAlpha n q R` and
`β = compBeta n q R b` for every queried edge. -/
theorem queryBound [Nonempty (Rect (Fin n) (Fin n))] (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    {R : ℝ} (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2)
    (W : Type) [Fintype W] [DecidableEq W] :
    CompBound (negDist n q) (fun cy : (posMix n q).Supp => cy.1.2) (fun x => x)
      (ups n q R) (fun _ => compAlpha n q R) (fun _ => compBeta n q R b) W := by
  intro e f
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨u, v⟩ := e
  have hsplit := sum_le_three (fun C : Rect (Fin n) (Fin n) => jNormSq (phaseComm
      (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
      (elevenMap n q C * rectAvg n q R C) (u, v) * f))
    (fun C => jNormSq_nonneg _) (rectThrough (u, v)) (oneEndRow u v) (oneEndCol u v)
    fun C h₁ h₂ h₃ => by
      rw [phaseComm_elevenMap_rectAvg_eq_zero n q hR0 C (u, v) (hC_eq_zero_of_notMem h₁ h₂ h₃),
        Matrix.zero_mul, jNormSq_zero_comp]
  have hA := sum_thru_inst_le hn h1 h2 hb0 hbg hR hR96 u v f
  have hBu := sum_oneEndRow_inst_le (u := u) (v := v) hn h1 h2 hb0 hbg hR hR96 f
  have hBv := sum_oneEndCol_inst_le (u := u) (v := v) hn h1 h2 hb0 hbg hR hR96 f
  refine (jNormSq_phaseComm_ups n q R (u, v) f).trans_le ?_
  have hMpos : (0 : ℝ) < (Fintype.card (Rect (Fin n) (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hMinv : (0 : ℝ) ≤ (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹ :=
    inv_nonneg.mpr hMpos.le
  have hComb := add_le_add (add_le_add hA hBu) hBv
  calc (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹
        * ∑ C : Rect (Fin n) (Fin n), jNormSq (phaseComm
          (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
          (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹
          * ((∑ C ∈ rectThrough (u, v), jNormSq (phaseComm
              (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
              (elevenMap n q C * rectAvg n q R C) (u, v) * f)
            + ∑ C ∈ oneEndRow u v, jNormSq (phaseComm
              (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
              (elevenMap n q C * rectAvg n q R C) (u, v) * f))
            + ∑ C ∈ oneEndCol u v, jNormSq (phaseComm
              (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
              (elevenMap n q C * rectAvg n q R C) (u, v) * f)) :=
        mul_le_mul_of_nonneg_left hsplit hMinv
    _ ≤ (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹
          * (((thruK₁ n q R * jNormSq f + thruK₂ n q R * b * (negDist n q).infNormSq f)
            + (oneEndK₁ n q R * jNormSq f + oneEndK₂ n q R * b * (negDist n q).infNormSq f))
            + (oneEndK₁ n q R * jNormSq f + oneEndK₂ n q R * b * (negDist n q).infNormSq f)) :=
        mul_le_mul_of_nonneg_left hComb hMinv
    _ = compAlpha n q R * jNormSq f + compBeta n q R b * (negDist n q).infNormSq f := by
          unfold compAlpha compBeta compK₁ compK₂
          field_simp
          ring

end QuantumQueryProblems.FourCycle.Improved
