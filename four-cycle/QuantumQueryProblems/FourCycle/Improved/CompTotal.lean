import QuantumQueryProblems.FourCycle.Improved.OneEndInst

/-!
# The query bound for the improved comparison map (manuscript §8, end)

The rectangles not meeting the queried edge `e = (u, v)` contribute nothing
(`phaseComm_elevenMap_rectAvg_eq_zero`), so the total query error splits over the three
classes `𝒜` (through `e`), `𝓑_u` and `𝓑_v` (one endpoint), each bounded by the instantiated
class sums of `ThruSum.lean` and `OneEndInst.lean`. Dividing by the number `M` of rectangles
(`jNormSq_phaseComm_ups`) gives the comparison criterion of [CGZ, (4.1)] for the improved
comparison map `Υ = ups n q R`, with the coefficients

  `α = (thruK₁ + 2·oneEndK₁)/M`   and   `β = (thruK₂ + 2·oneEndK₂)·b/M`,

uniform in the queried edge (`alphaI`, `betaI`).
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density}

/-! ### Private helpers -/

section Helpers

private lemma jNormSq_zero_ct {X : Type} [Fintype X] {A : Type} [Fintype A] [DecidableEq A] :
    jNormSq (0 : JVec X A) = 0 := by
  simp [jNormSq, qNormSq_def]

/-- Splitting a nonnegative sum over three index sets outside which it vanishes. -/
private lemma sum_le_three_ct {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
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

/-- Monotonicity of the probability of an event. -/
private lemma probOf_mono_ct {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    {s t : Ω → Prop} [DecidablePred s] [DecidablePred t] (h : ∀ ω, s ω → t ω) :
    ρ.probOf s ≤ ρ.probOf t := by
  unfold FinDist.probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hs : s ω
  · rw [ite_eq_left hs, ite_eq_left (h ω hs)]
  · rw [ite_eq_right hs]
    split_ifs
    exacts [ρ.mass_nonneg ω, le_rfl]

/-- The failure probability of the threshold-degree event, in the form the class sums expect. -/
private lemma prob_filter_maxDegIn_le_ct {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) :
    (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b := by
  rw [FinDist.prob_filter_eq_probOf _ (fun x => ¬ maxDegIn x ≤ dThr n q)]
  refine le_trans (probOf_mono_ct _ fun x hx => not_le.mp hx) hb

end Helpers

/-! ### The coefficients of the criterion -/

/-- **The coefficient `α` of the comparison criterion**: the sum of the three class
coefficients of the `‖f‖²` terms, divided by the number of rectangles. -/
noncomputable def alphaI (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  (thruK₁ n q R + 2 * oneEndK₁ n q R)
    / (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)

/-- **The coefficient `β` of the comparison criterion**: the sum of the three class
coefficients of the `b‖f‖∞²` terms, divided by the number of rectangles. -/
noncomputable def betaI (n : ℕ) (q : Density) (R : ℝ) (b : ℝ) : ℝ :=
  (thruK₂ n q R + 2 * oneEndK₂ n q R) * b
    / (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)

/-- `α ≥ 0` for `R ≥ 0`. -/
theorem alphaI_nonneg (n : ℕ) (q : Density) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ alphaI n q R := by
  unfold alphaI
  exact div_nonneg (add_nonneg (thruK₁_nonneg n q R hR)
    (mul_nonneg (by norm_num) (oneEndK₁_nonneg n q R hR))) (Nat.cast_nonneg _)

/-- `β ≥ 0` for `b ≥ 0` and `R ≥ 0`. -/
theorem betaI_nonneg (n : ℕ) (q : Density) (R : ℝ) {b : ℝ} (hb : 0 ≤ b) (hR : 0 ≤ R) :
    0 ≤ betaI n q R b := by
  unfold betaI
  exact div_nonneg (mul_nonneg (add_nonneg (thruK₂_nonneg n q R hR)
    (mul_nonneg (by norm_num) (oneEndK₂_nonneg n q R hR))) hb) (Nat.cast_nonneg _)

/-! ### The query bound -/

variable {A : Type} [Fintype A] [DecidableEq A]

/-- **The query bound (one queried edge), improved map.** Assume `n ≥ 2`, `np ≥ 1`,
`1000n²p³ ≤ 1`, `μ(max degree > D) ≤ b`, `R ≥ 1` and `96 ≤ R²`. On every finite workspace
`W`, the improved comparison map `Υ = ups n q R` satisfies the comparison criterion with
`α = alphaI n q R` and `β = betaI n q R b` for every queried edge `e`:
`‖(Q⁺ₑΥ − ΥQₑ) f‖² ≤ α‖f‖² + β‖f‖∞²`. -/
theorem queryBoundI [Nonempty (Rect (Fin n) (Fin n))] (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {R : ℝ} (hR : 1 ≤ R)
    (hR96 : 96 ≤ R ^ 2) (W : Type) [Fintype W] [DecidableEq W] :
    CompBound (negDist n q) (fun cy : (posMix n q).Supp => cy.1.2) (fun x => x)
      (ups n q R) (fun _ => alphaI n q R) (fun _ => betaI n q R b) W := by
  intro e f
  obtain ⟨u, v⟩ := e
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hb0 : 0 ≤ b := le_trans ((negDist n q).probOf_nonneg _) hb
  have hbg := prob_filter_maxDegIn_le_ct hb
  have hM : (0 : ℝ) < Fintype.card (Rect (Fin n) (Fin n)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- the class split: rectangles away from e contribute nothing
  have hsplit := sum_le_three_ct (fun C : Rect (Fin n) (Fin n) => jNormSq (phaseComm
      (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
      (elevenMap n q C * rectAvg n q R C) (u, v) * f))
    (fun C => jNormSq_nonneg _) (rectThrough (u, v)) (oneEndRow u v) (oneEndCol u v)
    fun C h₁ h₂ h₃ => by
      rw [phaseComm_elevenMap_rectAvg_eq_zero n q hR0 C (u, v)
          (hC_eq_zero_of_notMem h₁ h₂ h₃),
        Matrix.zero_mul, jNormSq_zero_ct]
  -- the three class bounds
  have hA := sum_thru_inst_le hn h1 h2 hb0 hbg hR hR96 u v f
  have hBu := sum_oneEndRow_inst_le (u := u) (v := v) hn h1 h2 hb0 hbg hR hR96 f
  have hBv := sum_oneEndCol_inst_le (u := u) (v := v) hn h1 h2 hb0 hbg hR hR96 f
  have hsum : ∑ C : Rect (Fin n) (Fin n), jNormSq (phaseComm
      (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
      (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ (thruK₁ n q R + 2 * oneEndK₁ n q R) * jNormSq f
        + (thruK₂ n q R + 2 * oneEndK₂ n q R) * b * (negDist n q).infNormSq f :=
    hsplit.trans ((add_le_add (add_le_add hA hBu) hBv).trans_eq (by ring))
  refine (jNormSq_phaseComm_ups n q R (u, v) f).trans_le ?_
  change _ ≤ alphaI n q R * jNormSq f + betaI n q R b * (negDist n q).infNormSq f
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM.le)).trans_eq ?_
  unfold alphaI betaI
  field_simp

end QuantumQueryProblems.FourCycle.Improved
