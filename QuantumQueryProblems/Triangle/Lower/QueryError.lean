import QuantumQueryProblems.Triangle.Lower.TriangleSums
import QuantumQueryProblems.Triangle.Lower.LocalComparison
import QuantumQueryComplexity.Quantum.Records.PhaseCommutator

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The comparison map and the structure of the query error

The comparison map of Cornelissen–Gilani–Zhou [CGZ, (5.25)] averages first and applies the
four-input comparison afterwards:

  `Υ f = M^{-1/2} ∑_T ∑_{y ∈ supp μ_T} √μ_T(y) (T_T F_T f)ʸ ⊗ |T, y⟩`   (`upsilon`).

Its workspace vector at `(T, y)` under the labelled positive distribution `μ⁺` is `(T_T F_T f)ʸ`
(`wvec_upsilon_mul`).  `F_T|μ₋⟩ = |μ₋⟩` and `T_T|μ₋⟩ = |μ_T⟩` give `Υ|μ₋⟩ = |μ⁺⟩`
(`upsilon_mulVec_ket`).

For a queried coordinate `e`, the query error splits over the candidates.  Writing
`g_T = (Q⁺ₑT_TF_T − T_TF_TQ⁻ₑ) f`, we have `‖(Q⁺ₑΥ − ΥQ⁻ₑ) f‖² = M⁻¹ ∑_T ‖g_T‖²`
(`jNormSq_phaseComm_upsilon`, CGZ (5.3)), and

  `g_T = (Q⁺ₑT_T − T_TQ⁻ₑ) F_T f + T_T [Q⁻ₑ, F_T] f`   (5.26), (`phaseComm_fourMap_triAvg`),
  `[Q⁻ₑ, F_T] = (h_T(e)/R) F_T Kₑ F_T`                    (5.30), (`triAvg_phase_comm`),

where `Kₑ = [Dₑ, Q⁻ₑ]` is the library's `FinDist.recordComm`.  If `T` contains neither endpoint of
`e`, then `g_T = 0` (`phaseComm_fourMap_triAvg_eq_zero`).

The phase queries read the negative input through the identity and the positive input `(T, y)`
through `y`; the label `T` is hidden.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-! ## The comparison map -/

/-- A support point `(T, y)` of `μ⁺` has `y` in the support of `μ_T`. -/
theorem posDist_mass_pos_of_posMix [Nonempty (Tri G)] (ty : (posMix G q).Supp) :
    0 < (posDist G q ty.1.1).mass ty.1.2 :=
  ((FinDist.mass_pos_mixture_iff _ _ ty.1.1 ty.1.2).mp ty.2).2

/-- **The comparison map** `Υ : X → Y` of CGZ (5.25): the block of `(T, y)` is `M^{-1/2}` times
row `y` of `T_T F_T`. -/
noncomputable def upsilon [Nonempty (Tri G)] (R : ℝ) :
    Matrix (posMix G q).Supp (negDist G q).Supp ℂ :=
  fun ty x => ((Real.sqrt (Fintype.card (Tri G) : ℝ))⁻¹ : ℂ) *
    (fourMap G q ty.1.1 * triAvg G q R ty.1.1) ⟨ty.1.2, posDist_mass_pos_of_posMix G q ty⟩ x

/-- `√μ⁺(T, y) = M^{-1/2} √μ_T(y)`. -/
private lemma sqrt_posMix_mass [Nonempty (Tri G)] (ty : (posMix G q).Supp) :
    Real.sqrt ((posMix G q).mass ty.1)
      = (Real.sqrt (Fintype.card (Tri G) : ℝ))⁻¹
        * Real.sqrt ((posDist G q ty.1.1).mass ty.1.2) := by
  have hM : (0 : ℝ) < Fintype.card (Tri G) := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : (posMix G q).mass ty.1
      = (Fintype.card (Tri G) : ℝ)⁻¹ * (posDist G q ty.1.1).mass ty.1.2 := by
    rw [← one_div]
    rfl
  rw [hmass, Real.sqrt_mul (inv_nonneg.mpr hM.le), Real.sqrt_inv]

private lemma sqrt_card_ne_zero [Nonempty (Tri G)] :
    ((Real.sqrt (Fintype.card (Tri G) : ℝ) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'

/-- **(5.25)**: the workspace vector of `Υ f` at `(T, y)` is `(T_T F_T f)ʸ`. -/
theorem wvec_upsilon_mul [Nonempty (Tri G)] (R : ℝ) (f : JVec (negDist G q).Supp A)
    (ty : (posMix G q).Supp) :
    (posMix G q).wvec (upsilon G q R * f) ty
      = (posDist G q ty.1.1).wvec (fourMap G q ty.1.1 * (triAvg G q R ty.1.1 * f))
          ⟨ty.1.2, posDist_mass_pos_of_posMix G q ty⟩ := by
  funext a
  have hrow : (upsilon G q R * f) ty a
      = ((Real.sqrt (Fintype.card (Tri G) : ℝ))⁻¹ : ℂ) *
        (fourMap G q ty.1.1 * (triAvg G q R ty.1.1 * f))
          ⟨ty.1.2, posDist_mass_pos_of_posMix G q ty⟩ a := by
    rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [upsilon]
    ring
  simp only [FinDist.wvec, Pi.smul_apply, smul_eq_mul]
  rw [hrow, sqrt_posMix_mass, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv, inv_inv]
  calc _ = ((Real.sqrt (Fintype.card (Tri G) : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card (Tri G) : ℝ))⁻¹ : ℂ)) *
          ((Real.sqrt ((posDist G q ty.1.1).mass ty.1.2))⁻¹ : ℂ) *
        (fourMap G q ty.1.1 * (triAvg G q R ty.1.1 * f))
          ⟨ty.1.2, posDist_mass_pos_of_posMix G q ty⟩ a := by ring
    _ = _ := by rw [mul_inv_cancel₀ (sqrt_card_ne_zero G), one_mul]

/-- **The initial states match**: `Υ|μ₋⟩ = |μ⁺⟩`. -/
theorem upsilon_mulVec_ket [Nonempty (Tri G)] {R : ℝ} (hR : 0 < R) :
    upsilon G q R *ᵥ (negDist G q).ket = (posMix G q).ket := by
  funext ty
  have hF : (fourMap G q ty.1.1 * triAvg G q R ty.1.1) *ᵥ (negDist G q).ket
      = (posDist G q ty.1.1).ket := by
    rw [← Matrix.mulVec_mulVec, triAvg, triOp,
      (negDist G q).resolvent_varOp_mulVec_ket hR (hT_nonneg G _), fourMap_mulVec_ket]
  have hrow : (upsilon G q R *ᵥ (negDist G q).ket) ty
      = ((Real.sqrt (Fintype.card (Tri G) : ℝ))⁻¹ : ℂ) *
        ((fourMap G q ty.1.1 * triAvg G q R ty.1.1) *ᵥ (negDist G q).ket)
          ⟨ty.1.2, posDist_mass_pos_of_posMix G q ty⟩ := by
    simp only [Matrix.mulVec, dotProduct, upsilon, Finset.mul_sum, mul_assoc]
  rw [hrow, hF, FinDist.ket, FinDist.ket, sqrt_posMix_mass, Complex.ofReal_mul,
    Complex.ofReal_inv]

/-! ## The query error -/

private lemma phaseComm_upsilon_apply [Nonempty (Tri G)] (R : ℝ) (e : Coord G)
    (ty : (posMix G q).Supp) (x : (negDist G q).Supp) :
    phaseComm (fun ty : (posMix G q).Supp => ty.1.2) (fun x : (negDist G q).Supp => x.1)
        (upsilon G q R) e ty x
      = ((Real.sqrt (Fintype.card (Tri G) : ℝ))⁻¹ : ℂ) *
        phaseComm (fun y : (posDist G q ty.1.1).Supp => y.1) (fun x : (negDist G q).Supp => x.1)
          (fourMap G q ty.1.1 * triAvg G q R ty.1.1) e
          ⟨ty.1.2, posDist_mass_pos_of_posMix G q ty⟩ x := by
  simp only [phaseComm, readPhase, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    upsilon]
  ring

private lemma phaseComm_upsilon_mul_row [Nonempty (Tri G)] (R : ℝ) (e : Coord G)
    (f : JVec (negDist G q).Supp A) (ty : (posMix G q).Supp) :
    (phaseComm (fun ty : (posMix G q).Supp => ty.1.2) (fun x : (negDist G q).Supp => x.1)
        (upsilon G q R) e * f) ty
      = ((Real.sqrt (Fintype.card (Tri G) : ℝ))⁻¹ : ℂ) •
        (phaseComm (fun y : (posDist G q ty.1.1).Supp => y.1) (fun x : (negDist G q).Supp => x.1)
          (fourMap G q ty.1.1 * triAvg G q R ty.1.1) e * f)
          ⟨ty.1.2, posDist_mass_pos_of_posMix G q ty⟩ := by
  funext a
  simp only [Matrix.mul_apply, phaseComm_upsilon_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The support of `μ⁺` is the disjoint union of the supports of the `μ_T`. -/
private noncomputable def posMixSuppEquiv [Nonempty (Tri G)] :
    (posMix G q).Supp ≃ Σ T : Tri G, (posDist G q T).Supp where
  toFun ty := ⟨ty.1.1, ⟨ty.1.2, posDist_mass_pos_of_posMix G q ty⟩⟩
  invFun Ty := ⟨(Ty.1, Ty.2.1), (FinDist.mass_pos_mixture_iff _ _ _ _).mpr
    ⟨(one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos) : (0 : ℝ) < 1 / Fintype.card (Tri G)),
      Ty.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A sum over the support of `μ⁺` is a sum over `T`, then over the support of `μ_T`. -/
private lemma sum_posMix_supp [Nonempty (Tri G)] (F : (T : Tri G) → (posDist G q T).Supp → ℝ) :
    ∑ ty : (posMix G q).Supp, F ty.1.1 ⟨ty.1.2, posDist_mass_pos_of_posMix G q ty⟩
      = ∑ T, ∑ y, F T y := by
  rw [← Fintype.sum_sigma' F]
  exact Fintype.sum_equiv (posMixSuppEquiv G q) _ _ fun _ => rfl

/-- **The query error splits over candidates** (CGZ (5.3)):
`‖(Q⁺ₑΥ − ΥQ⁻ₑ) f‖² = M⁻¹ ∑_T ‖(Q⁺ₑT_TF_T − T_TF_TQ⁻ₑ) f‖²`. -/
theorem jNormSq_phaseComm_upsilon [Nonempty (Tri G)] (R : ℝ) (e : Coord G)
    (f : JVec (negDist G q).Supp A) :
    jNormSq (phaseComm (fun ty : (posMix G q).Supp => ty.1.2)
        (fun x : (negDist G q).Supp => x.1) (upsilon G q R) e * f)
      = (Fintype.card (Tri G) : ℝ)⁻¹ * ∑ T : Tri G,
          jNormSq (phaseComm (fun y : (posDist G q T).Supp => y.1)
            (fun x : (negDist G q).Supp => x.1) (fourMap G q T * triAvg G q R T) e * f) := by
  have hc : Complex.normSq ((Real.sqrt (Fintype.card (Tri G) : ℝ))⁻¹ : ℂ)
      = (Fintype.card (Tri G) : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [jNormSq, Finset.mul_sum]
  simp only [jNormSq, phaseComm_upsilon_mul_row, qNormSq_smul, hc, ← Finset.mul_sum]
  exact congrArg (_ * ·) (sum_posMix_supp G q fun T y =>
    qNormSq ((phaseComm (fun y : (posDist G q T).Supp => y.1)
      (fun x : (negDist G q).Supp => x.1) (fourMap G q T * triAvg G q R T) e * f
        : JVec (posDist G q T).Supp A) y))

/-- **(5.26)**: `Q⁺ₑT_TF_T − T_TF_TQ⁻ₑ = (Q⁺ₑT_T − T_TQ⁻ₑ)F_T + T_T[Q⁻ₑ, F_T]`. -/
theorem phaseComm_fourMap_triAvg (R : ℝ) (T : Tri G) (e : Coord G) :
    phaseComm (fun y : (posDist G q T).Supp => y.1) (fun x : (negDist G q).Supp => x.1)
        (fourMap G q T * triAvg G q R T) e
      = phaseComm (fun y : (posDist G q T).Supp => y.1) (fun x : (negDist G q).Supp => x.1)
            (fourMap G q T) e * triAvg G q R T
        + fourMap G q T * (readPhase (fun x : (negDist G q).Supp => x.1) e * triAvg G q R T
            - triAvg G q R T * readPhase (fun x : (negDist G q).Supp => x.1) e) := by
  simp only [phaseComm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private lemma readPhase_eq_phaseOp (e : Coord G) :
    readPhase (fun x : (negDist G q).Supp => x.1) e = (negDist G q).phaseOp e :=
  rfl

/-- **(5.30)**: `[Q⁻ₑ, F_T] = (h_T(e)/R) F_T Kₑ F_T` with `Kₑ = [Dₑ, Q⁻ₑ]`. -/
theorem triAvg_phase_comm {R : ℝ} (hR : 0 < R) (T : Tri G) (e : Coord G) :
    readPhase (fun x : (negDist G q).Supp => x.1) e * triAvg G q R T
        - triAvg G q R T * readPhase (fun x : (negDist G q).Supp => x.1) e
      = ((hT G T e / R : ℝ) : ℂ) •
          (triAvg G q R T * (negDist G q).recordComm e * triAvg G q R T) := by
  rw [readPhase_eq_phaseOp, triAvg, triOp]
  exact (negDist G q).phaseOp_comm_resolvent hR (hT_nonneg G T) e

/-- An edge of `T` has an endpoint in `T`, so `h_T(e) ≠ 0`. -/
private lemma not_mem_triEdges_of_hT_eq_zero {T : Tri G} {e : Coord G} (he : hT G T e = 0) :
    e ∉ triEdges G T := by
  intro hmem
  have hall : ∀ v ∈ (e.1 : Sym2 V), v ∈ T.1 := (Finset.mem_filter.mp hmem).2
  have hpos : 0 < (T.1.filter fun v => v ∈ (e.1 : Sym2 V)).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr
      ⟨hall _ (Sym2.out_fst_mem (e.1 : Sym2 V)), Sym2.out_fst_mem (e.1 : Sym2 V)⟩⟩
  have h0 : (T.1.filter fun v => v ∈ (e.1 : Sym2 V)).card = 0 := by
    unfold hT at he
    exact_mod_cast he
  omega

/-- **Candidates away from the queried edge contribute nothing**: if `T` contains neither
endpoint of `e` (`h_T(e) = 0`), then `Q⁺ₑT_TF_T = T_TF_TQ⁻ₑ`. -/
theorem phaseComm_fourMap_triAvg_eq_zero {R : ℝ} (hR : 0 < R) (T : Tri G) (e : Coord G)
    (he : hT G T e = 0) :
    phaseComm (fun y : (posDist G q T).Supp => y.1) (fun x : (negDist G q).Supp => x.1)
      (fourMap G q T * triAvg G q R T) e = 0 := by
  rw [phaseComm_fourMap_triAvg, triAvg_phase_comm G q hR, he,
    phaseComm_fourMap_of_not_mem G q T (not_mem_triEdges_of_hT_eq_zero G he)]
  simp only [zero_div, Complex.ofReal_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero]

end QuantumQueryProblems.Triangle.Lower
