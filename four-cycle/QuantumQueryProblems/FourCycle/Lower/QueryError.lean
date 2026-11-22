import QuantumQueryProblems.FourCycle.Lower.LocalComparison
import QuantumQueryProblems.FourCycle.Lower.RectangleSums
import QuantumQueryComplexity.Quantum.Records.PhaseCommutator

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The comparison map and the structure of the query error

The comparison map of the paper's Section 3 ("Resampling the four vertex stars": "Set
`(Υf)_C = T_C F_C f`") averages first, with the four-star average `F_C` (`rectAvg`, Section 3), and
applies the five-point local comparison `T_C` (`fiveMap`, Section 2, "A local comparison map")
afterwards. With `M` the number of rectangles, in the ket
representation of the labelled positive law `μ⁺` (`posMix`),

  `Υ f = M^{-1/2} ∑_C ∑_{y ∈ supp μ_C} √μ_C(y) (T_C F_C f)ʸ ⊗ |C, y⟩`   (`upsilon`).

Its workspace vector at `(C, y)` under `μ⁺` is `(T_C F_C f)ʸ` (`wvec_upsilon_mul`).
`F_C|μ⟩ = |μ⟩` and `T_C|μ⟩ = |μ_C⟩` give `Υ|μ⟩ = |μ⁺⟩` (`upsilon_mulVec_ket`): `Υ` preserves
constants, as required by the comparison criterion (paper, "The comparison criterion").

For a queried coordinate `e`, the query error splits over the rectangles. On positive inputs a
vector `g = (g_C)_C` has squared norm `M⁻¹ ∑_C ‖g_C‖²_{L²(μ_C)}`; writing
`g_C = (Q⁺ₑT_CF_C − T_CF_CQₑ) f`, we have `‖(Q⁺ₑΥ − ΥQₑ) f‖² = M⁻¹ ∑_C ‖g_C‖²`
(`jNormSq_phaseComm_upsilon`), and (paper, Section "The lower bound")

  `g_C = (Q⁺ₑT_C − T_CQₑ) F_C f + T_C [Qₑ, F_C] f`         (`phaseComm_fiveMap_rectAvg`),
  `[Qₑ, F_C] = (h_C(e)/R) F_C Kₑ F_C`                     (the paper's (res), `rectAvg_phase_comm`),

where `Kₑ = [Dₑ, Qₑ]` is the library's `FinDist.recordComm` and (res) is the library's
`FinDist.phaseOp_comm_resolvent` for the weights `h_C`. If `C` contains neither endpoint of `e`
(`h_C(e) = 0`), then `e ∉ C` and `g_C = 0` (`phaseComm_fiveMap_rectAvg_eq_zero`).

The phase queries read the negative input through the identity and the positive input `(C, y)`
through `y`; the label `C` is hidden.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder

variable (n : ℕ) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-! ## The comparison map -/

/-- A support point `(C, y)` of `μ⁺` has `y` in the support of `μ_C`. -/
theorem posDist_mass_pos_of_posMix [Nonempty (Rect (Fin n) (Fin n))] (cy : (posMix n q).Supp) :
    0 < (posDist n q cy.1.1).mass cy.1.2 :=
  ((FinDist.mass_pos_mixture_iff _ _ cy.1.1 cy.1.2).mp cy.2).2

/-- **The comparison map** `Υ : X → Y`, `(Υf)_C = T_C F_C f` (paper, Section 3): the block of
`(C, y)` is `M^{-1/2}` times row `y` of `T_C F_C`, where `M` is the number of rectangles. -/
noncomputable def upsilon [Nonempty (Rect (Fin n) (Fin n))] (R : ℝ) :
    Matrix (posMix n q).Supp (negDist n q).Supp ℂ :=
  fun cy x => ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ) *
    (fiveMap n q cy.1.1 * rectAvg n q R cy.1.1) ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ x

/-- `√μ⁺(C, y) = M^{-1/2} √μ_C(y)`. -/
private lemma sqrt_posMix_mass [Nonempty (Rect (Fin n) (Fin n))] (cy : (posMix n q).Supp) :
    Real.sqrt ((posMix n q).mass cy.1)
      = (Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹
        * Real.sqrt ((posDist n q cy.1.1).mass cy.1.2) := by
  have hM : (0 : ℝ) < Fintype.card (Rect (Fin n) (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : (posMix n q).mass cy.1
      = (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹ * (posDist n q cy.1.1).mass cy.1.2 := by
    rw [← one_div]
    rfl
  rw [hmass, Real.sqrt_mul (inv_nonneg.mpr hM.le), Real.sqrt_inv]

private lemma sqrt_card_ne_zero [Nonempty (Rect (Fin n) (Fin n))] :
    ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'

/-- The workspace vector of `Υ f` at `(C, y)` is `(T_C F_C f)ʸ`. -/
theorem wvec_upsilon_mul [Nonempty (Rect (Fin n) (Fin n))] (R : ℝ)
    (f : JVec (negDist n q).Supp A) (cy : (posMix n q).Supp) :
    (posMix n q).wvec (upsilon n q R * f) cy
      = (posDist n q cy.1.1).wvec (fiveMap n q cy.1.1 * (rectAvg n q R cy.1.1 * f))
          ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ := by
  funext a
  have hrow : (upsilon n q R * f) cy a
      = ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ) *
        (fiveMap n q cy.1.1 * (rectAvg n q R cy.1.1 * f))
          ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ a := by
    rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [upsilon]
    ring
  simp only [FinDist.wvec, Pi.smul_apply, smul_eq_mul]
  rw [hrow, sqrt_posMix_mass, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv, inv_inv]
  calc _ = ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ)) *
          ((Real.sqrt ((posDist n q cy.1.1).mass cy.1.2))⁻¹ : ℂ) *
        (fiveMap n q cy.1.1 * (rectAvg n q R cy.1.1 * f))
          ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ a := by ring
    _ = _ := by rw [mul_inv_cancel₀ (sqrt_card_ne_zero n), one_mul]

/-- **The comparison map preserves constants**: `Υ|μ⟩ = |μ⁺⟩`. -/
theorem upsilon_mulVec_ket [Nonempty (Rect (Fin n) (Fin n))] {R : ℝ} (hR : 0 < R) :
    upsilon n q R *ᵥ (negDist n q).ket = (posMix n q).ket := by
  funext cy
  have hF : (fiveMap n q cy.1.1 * rectAvg n q R cy.1.1) *ᵥ (negDist n q).ket
      = (posDist n q cy.1.1).ket := by
    rw [← Matrix.mulVec_mulVec, rectAvg_mulVec_ket hR, fiveMap_mulVec_ket]
  have hrow : (upsilon n q R *ᵥ (negDist n q).ket) cy
      = ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ) *
        ((fiveMap n q cy.1.1 * rectAvg n q R cy.1.1) *ᵥ (negDist n q).ket)
          ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ := by
    simp only [Matrix.mulVec, dotProduct, upsilon, Finset.mul_sum, mul_assoc]
  rw [hrow, hF, FinDist.ket, FinDist.ket, sqrt_posMix_mass, Complex.ofReal_mul,
    Complex.ofReal_inv]

/-! ## The query error -/

private lemma phaseComm_upsilon_apply [Nonempty (Rect (Fin n) (Fin n))] (R : ℝ)
    (e : Fin n × Fin n) (cy : (posMix n q).Supp) (x : (negDist n q).Supp) :
    phaseComm (fun cy : (posMix n q).Supp => cy.1.2) (fun x : (negDist n q).Supp => x.1)
        (upsilon n q R) e cy x
      = ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ) *
        phaseComm (fun y : (posDist n q cy.1.1).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
          (fiveMap n q cy.1.1 * rectAvg n q R cy.1.1) e
          ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ x := by
  simp only [phaseComm, readPhase, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    upsilon]
  ring

private lemma phaseComm_upsilon_mul_row [Nonempty (Rect (Fin n) (Fin n))] (R : ℝ)
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) (cy : (posMix n q).Supp) :
    (phaseComm (fun cy : (posMix n q).Supp => cy.1.2) (fun x : (negDist n q).Supp => x.1)
        (upsilon n q R) e * f) cy
      = ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ) •
        (phaseComm (fun y : (posDist n q cy.1.1).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
          (fiveMap n q cy.1.1 * rectAvg n q R cy.1.1) e * f)
          ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩ := by
  funext a
  simp only [Matrix.mul_apply, phaseComm_upsilon_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The support of `μ⁺` is the disjoint union of the supports of the `μ_C`. -/
private noncomputable def posMixSuppEquiv [Nonempty (Rect (Fin n) (Fin n))] :
    (posMix n q).Supp ≃ Σ C : Rect (Fin n) (Fin n), (posDist n q C).Supp where
  toFun cy := ⟨cy.1.1, ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩⟩
  invFun Cy := ⟨(Cy.1, Cy.2.1), (FinDist.mass_pos_mixture_iff _ _ _ _).mpr
    ⟨(one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos) :
        (0 : ℝ) < 1 / Fintype.card (Rect (Fin n) (Fin n))), Cy.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A sum over the support of `μ⁺` is a sum over `C`, then over the support of `μ_C`. -/
private lemma sum_posMix_supp [Nonempty (Rect (Fin n) (Fin n))]
    (F : (C : Rect (Fin n) (Fin n)) → (posDist n q C).Supp → ℝ) :
    ∑ cy : (posMix n q).Supp, F cy.1.1 ⟨cy.1.2, posDist_mass_pos_of_posMix n q cy⟩
      = ∑ C, ∑ y, F C y := by
  rw [← Fintype.sum_sigma' F]
  exact Fintype.sum_equiv (posMixSuppEquiv n q) _ _ fun _ => rfl

/-- **The query error splits over rectangles**:
`‖(Q⁺ₑΥ − ΥQₑ) f‖² = M⁻¹ ∑_C ‖(Q⁺ₑT_CF_C − T_CF_CQₑ) f‖²`. -/
theorem jNormSq_phaseComm_upsilon [Nonempty (Rect (Fin n) (Fin n))] (R : ℝ) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun cy : (posMix n q).Supp => cy.1.2)
        (fun x : (negDist n q).Supp => x.1) (upsilon n q R) e * f)
      = (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹ * ∑ C : Rect (Fin n) (Fin n),
          jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
            (fun x : (negDist n q).Supp => x.1) (fiveMap n q C * rectAvg n q R C) e * f) := by
  have hc : Complex.normSq ((Real.sqrt (Fintype.card (Rect (Fin n) (Fin n)) : ℝ))⁻¹ : ℂ)
      = (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [jNormSq, Finset.mul_sum]
  simp only [jNormSq, phaseComm_upsilon_mul_row, qNormSq_smul, hc, ← Finset.mul_sum]
  exact congrArg (_ * ·) (sum_posMix_supp n q fun C y =>
    qNormSq ((phaseComm (fun y : (posDist n q C).Supp => y.1)
      (fun x : (negDist n q).Supp => x.1) (fiveMap n q C * rectAvg n q R C) e * f
        : JVec (posDist n q C).Supp A) y))

/-- **The per-rectangle discrepancy** (paper, Section "The lower bound"):
`Q⁺ₑT_CF_C − T_CF_CQₑ = (Q⁺ₑT_C − T_CQₑ)F_C + T_C[Qₑ, F_C]`. -/
theorem phaseComm_fiveMap_rectAvg (R : ℝ) (C : Rect (Fin n) (Fin n)) (e : Fin n × Fin n) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
        (fiveMap n q C * rectAvg n q R C) e
      = phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
            (fiveMap n q C) e * rectAvg n q R C
        + fiveMap n q C * (readPhase (fun x : (negDist n q).Supp => x.1) e * rectAvg n q R C
            - rectAvg n q R C * readPhase (fun x : (negDist n q).Supp => x.1) e) := by
  simp only [phaseComm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- An edge of `C` has both endpoints in `C`, so `h_C(e) ≠ 0`. -/
private lemma not_mem_edges_of_hC_eq_zero {C : Rect (Fin n) (Fin n)} {e : Fin n × Fin n}
    (he : hC C e = 0) : e ∉ C.edges := by
  intro hmem
  have h := Rect.mem_edges.mp hmem
  rw [hC_eq, ite_eq_left h.1, ite_eq_left h.2] at he
  norm_num at he

/-- **Rectangles away from the queried edge contribute nothing**: if `C` contains neither
endpoint of `e` (`h_C(e) = 0`), then `Q⁺ₑT_CF_C = T_CF_CQₑ`. -/
theorem phaseComm_fiveMap_rectAvg_eq_zero {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (he : hC C e = 0) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
      (fiveMap n q C * rectAvg n q R C) e = 0 := by
  rw [phaseComm_fiveMap_rectAvg, rectAvg_phase_comm hR, he,
    phaseComm_fiveMap_of_not_mem n q C (not_mem_edges_of_hC_eq_zero n he)]
  simp only [zero_div, Complex.ofReal_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero]

end QuantumQueryProblems.FourCycle
