import QuantumQueryProblems.FourCycle.Quadratic.SecondOrder

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Resolvent comparisons ([Ta, §6.1], Route R)

For `H = ∑ⱼ wⱼ Dⱼ` (`FinDist.varOp`) with weights `w ≥ 0` and `R > 0`, the averaging operator
`F = (I + H/R)⁻¹` (`resolvent R H`, [CGZ, Lemma 4.2]) is the resolvent `F_H(t) = (Id + tH)⁻¹` of
[Ta, §6.1] at `t = 1/R`; [Ta] is The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for
Four-Cycle Detection* (29 December 2026). Under Route R of `four-cycle/LOWER_BOUND_13_12_PLAN.md`
(Decision D1) it also replaces the heat semigroup `S_C(T) = e^{−T H_C}` of [Ta]'s comparison map.
The file proves [Ta, (21)] and [Ta, Lemma 12, (22)], which [Ta] states for `F_H(t)` itself, with
explicit constants; Lemma 13′, the analogue of [Ta, Lemma 13] with `F_H` in place of `S_C`; and
the two estimates by which Route R replaces the time integration of [Ta, §7]: moving two
differences through `F` (an absorption in place of the Duhamel formula (32) and the Grönwall
step (34)) and the energy of a first difference (in place of the integral in (38)).

Notation: `N = ‖g‖²`, `I = ‖g‖∞²` (both for `μ.dist`), `E_H(g) = ∑ⱼ wⱼ ‖Dⱼ g‖²` (`energy`),
`Aᵢ = [H, Dᵢ] = H Dᵢ − Dᵢ H`, and `W = wmax`. Every estimate holds for joint vectors on every
finite workspace. The bounds that use the second-order calculus assume `InteractionBound` of
`Quadratic.SecondOrder` (weights `w ≥ 0` with `∑ w ≤ W`, an event failing with probability at
most `b`, the weighted interaction bound `d` on it, `0 ≤ d ≤ W` and `pd ≤ 2/5`).

## Main results

* **(21)**, for every positive semidefinite `H` and `R > 0`:
  `resolvent_mul_mul_resolvent_le_resolvent` (`F H F ⪯ R F`) and
  `conjTranspose_mul_resolvent_mul_le` (`(H F)ᴴ (H F) ⪯ R² I`); on vectors,
  `energy_resolvent_le_re_jInner` (`E_H(F g) ≤ R ⟨g, F g⟩`) and `jNormSq_varOp_mul_resolvent_le`
  (`‖H F g‖² ≤ R² ‖g‖²`). With them: `energy_resolvent_le` (`E_H(F g) ≤ (R/4) ‖g‖²`, the
  library's (4.10)) and `jNormSq_resolvent_mul_le_re_jInner` (`‖F g‖² ≤ ⟨g, F g⟩`).
* **Lemma 12, (22)** `sum_jNormSq_resolvent_condDiff_le`, for `R ≥ 1`:
  `∑ᵢ wᵢ ‖F Dᵢ g‖² ≤ 3 E_H(F g) + (32 p² W³ b / R²) ‖g‖∞²`.
* **Lemma 13′** `jNormSq_resolvent_le_partial`: for weights `0 ≤ l ≤ w`, `L = ∑ⱼ lⱼ Dⱼ` and
  `R ≥ 1`, `‖F_H v‖² ≤ 5 ‖F_L v‖² + (4 p W² b / R²) ‖v‖∞²`.
* **Moving two differences** `jNormSq_condDiff_condDiff_resolvent_le`: for `i ≠ j`, `wⱼ ≤ 2` and
  `R² ≥ 12`, with `g = F f`,
  `‖DⱼDᵢ g‖² ≤ 4 ‖F DⱼDᵢ f‖² + (4/R²) (3p (E_H(Dᵢ g) + E_H(Dⱼ g)) + 9p ‖Dᵢ g‖² + 36 p² E_H(g)
  + 140 p² ‖g‖² + 2400 p² (W + 1)² b ‖f‖∞²)`.
* **The first-difference energy** `energy_condDiff_resolvent_le`:
  `E_H(Dᵢ F f) ≤ 2R ⟨Dᵢ f, F Dᵢ f⟩ + (1/(2R)) ‖Aᵢ F f‖²`, and with (14)
  `energy_condDiff_resolvent_le'`:
  `E_H(Dᵢ F f) ≤ 2R ⟨Dᵢ f, F Dᵢ f⟩ + (1/(2R)) (‖Dᵢ F f‖²/4 + p E_H(F f) + 16 p² W² b ‖f‖∞²)`.

## Proofs

Everything is algebraic. The commutator identity `[B, F] = R⁻¹ F [H, B] F` (library
`commutator_resolvent`) gives `Dᵢ F = F Dᵢ + R⁻¹ F Aᵢ F` and `DⱼDᵢ F = F DⱼDᵢ + R⁻¹ F [H, DⱼDᵢ] F`;
`H F = R (I − F)` (`mul_resolvent`) gives (21); the contractions `‖F g‖ ≤ ‖g‖`,
`‖F g‖∞ ≤ ‖g‖∞` and the energy bound (4.10) are the library's Lemma 4.2. In (22) the commutator
term is (15). Moving two differences applies (17) to `F f`: its term `3 ‖DⱼDᵢ F f‖²` comes back
with the factor `2/R² ≤ 1/6` and is absorbed into the left side. Lemma 13′ follows [Ta, proof of
Lemma 13] with `F_H` in place of `S_C`: for `h = F_H v`, self-adjointness and
`F_L (I + L/R) = I` give `‖h‖² = ⟨F_L v, (I + L/R) F_H h⟩`; (25), (21) and (4.10) bound
`‖L F_H h‖² ≤ (R² + R/5) ‖h‖² + 8 p W² b ‖v‖∞²`, and `2 Re⟨a, b⟩ ≤ ε ‖a‖² + ε⁻¹ ‖b‖²` with
`ε = 22/5` closes the estimate.
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder
open Matrix

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

/-! ## Norm helpers -/

section Helpers

variable {X : Type} [Fintype X] [DecidableEq X]

private lemma jNormSq_neg (f : JVec X A) : jNormSq (-f) = jNormSq f := by
  have h : -f = ((-1 : ℂ)) • f := by simp
  rw [h, jNormSq_smul]
  simp

private lemma qNormSq_add_le_two (u v : A → ℂ) :
    qNormSq (u + v) ≤ 2 * qNormSq u + 2 * qNormSq v := by
  classical
  have h := sqrt_qNormSq_add_le u v
  have hu := Real.sq_sqrt (qNormSq_nonneg u)
  have hv := Real.sq_sqrt (qNormSq_nonneg v)
  have huv := Real.sq_sqrt (qNormSq_nonneg (u + v))
  have h0 := Real.sqrt_nonneg (qNormSq (u + v))
  have h2 := mul_self_le_mul_self h0 h
  nlinarith [sq_nonneg (√(qNormSq u) - √(qNormSq v))]

/-- `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
private lemma jNormSq_add_le_two (f g : JVec X A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qNormSq_add_le_two (f x) (g x)

/-- `‖f − g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
private lemma jNormSq_sub_le_two (f g : JVec X A) :
    jNormSq (f - g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  rw [sub_eq_add_neg, ← jNormSq_neg g]
  exact jNormSq_add_le_two f (-g)

/-- `‖f + g‖² = ‖f‖² + ‖g‖² + 2 Re⟨f, g⟩`. -/
private lemma jNormSq_add_eq (f g : JVec X A) :
    jNormSq (f + g) = jNormSq f + jNormSq g + 2 * (jInner f g).re := by
  classical
  unfold jNormSq jInner
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => qNormSq_add (f x) (g x)

/-- `Re⟨c f, −g⟩ = −c Re⟨f, g⟩` for real `c`. -/
private lemma re_jInner_ofReal_smul_neg (c : ℝ) (f g : JVec X A) :
    (jInner ((c : ℂ) • f) (-g)).re = -(c * (jInner f g).re) := by
  rw [jInner_eq_trace, jInner_eq_trace, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_neg,
    smul_neg, Matrix.trace_neg, Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul,
    Complex.neg_re, Complex.re_ofReal_mul]

/-- **Young's inequality for joint vectors**: `2 Re⟨f, g⟩ ≤ ε ‖f‖² + ε⁻¹ ‖g‖²` for `ε > 0`. -/
private lemma two_mul_re_jInner_le (f g : JVec X A) {ε : ℝ} (hε : 0 < ε) :
    2 * (jInner f g).re ≤ ε * jNormSq f + ε⁻¹ * jNormSq g := by
  have h := jNormSq_nonneg ((ε : ℂ) • f - g)
  rw [sub_eq_add_neg, jNormSq_add_eq, jNormSq_smul, jNormSq_neg, Complex.normSq_ofReal,
    re_jInner_ofReal_smul_neg] at h
  -- `0 ≤ ε² ‖f‖² + ‖g‖² − 2ε Re⟨f, g⟩`; divide by `ε`
  have hε' : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  have h2 : 0 ≤ ε⁻¹ * (ε * ε * jNormSq f + jNormSq g + 2 * -(ε * (jInner f g).re)) :=
    mul_nonneg (inv_nonneg.mpr hε.le) h
  have e : ε⁻¹ * (ε * ε * jNormSq f + jNormSq g + 2 * -(ε * (jInner f g).re))
      = (ε⁻¹ * ε) * (ε * jNormSq f) + ε⁻¹ * jNormSq g - (ε⁻¹ * ε) * (2 * (jInner f g).re) := by
    ring
  rw [e, hε', one_mul, one_mul] at h2
  linarith

end Helpers

/-! ## (21): the resolvent against `H` -/

section Order

variable {X : Type} [Fintype X] [DecidableEq X] {R : ℝ} {H : Matrix X X ℂ}

/-- `F H F = R (F − F²)`. -/
private lemma resolvent_mul_mul_resolvent_eq (hR : 0 < R) (hH : H.PosSemidef) :
    resolvent R H * H * resolvent R H
      = (R : ℂ) • (resolvent R H - resolvent R H * resolvent R H) := by
  rw [Matrix.mul_assoc, mul_resolvent hR hH, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]

/-- **[Ta, (21)]**: `F H F ⪯ R F`, for every positive semidefinite `H` and `R > 0`. -/
theorem resolvent_mul_mul_resolvent_le_resolvent (hR : 0 < R) (hH : H.PosSemidef) :
    resolvent R H * H * resolvent R H ≤ ((R : ℝ) : ℂ) • resolvent R H := by
  rw [resolvent_mul_mul_resolvent_eq hR hH, Matrix.le_iff, smul_sub, sub_sub_cancel]
  exact (Matrix.nonneg_iff_posSemidef.mp (resolvent_sq_nonneg hR hH)).smul
    (Complex.zero_le_real.mpr hR.le)

/-- **[Ta, (21)]**: `(H F)ᴴ (H F) ⪯ R² I`, i.e. `‖H F‖ ≤ R`, for every positive semidefinite `H`
and `R > 0`. -/
theorem conjTranspose_mul_resolvent_mul_le (hR : 0 < R) (hH : H.PosSemidef) :
    (H * resolvent R H)ᴴ * (H * resolvent R H) ≤ ((R ^ 2 : ℝ) : ℂ) • (1 : Matrix X X ℂ) := by
  have hF := resolvent_isHermitian hR hH
  have h1 : (1 - resolvent R H).IsHermitian := isHermitian_one.sub hF
  have hFF : (resolvent R H - resolvent R H * resolvent R H).PosSemidef :=
    Matrix.le_iff.mp (resolvent_sq_le hR hH)
  have hF0 : (resolvent R H).PosSemidef := (resolvent_posDef hR hH).posSemidef
  -- `R² I − (H F)ᴴ (H F) = R² (F + (F − F²))`, since `H F = R (I − F)`
  have key : ((R ^ 2 : ℝ) : ℂ) • (1 : Matrix X X ℂ) - (H * resolvent R H)ᴴ * (H * resolvent R H)
      = ((R ^ 2 : ℝ) : ℂ) • (resolvent R H + (resolvent R H - resolvent R H * resolvent R H)) := by
    rw [mul_resolvent hR hH, conjTranspose_smul, h1.eq, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul]
    push_cast
    module
  rw [Matrix.le_iff, key]
  exact (hF0.add hFF).smul (Complex.zero_le_real.mpr (sq_nonneg R))

end Order

/-! ## (21) on vectors, and the energy of a first difference -/

section Vectors

variable {σ : Type} [Fintype σ] [DecidableEq σ] {ρ : FinDist (ι → σ)} {w : ι → ℝ} {R : ℝ}

/-- `E_H(c g) = |c|² E_H(g)`. -/
private lemma energy_smul (c : ℂ) (g : JVec ρ.Supp A) :
    energy ρ w (c • g) = Complex.normSq c * energy ρ w g := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, jNormSq_smul]
  ring

/-- `E_H(f + g) ≤ 2 E_H(f) + 2 E_H(g)` for nonnegative weights. -/
private lemma energy_add_le_two (hw : ∀ j, 0 ≤ w j) (f g : JVec ρ.Supp A) :
    energy ρ w (f + g) ≤ 2 * energy ρ w f + 2 * energy ρ w g := by
  unfold energy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_add]
  calc w j * jNormSq (ρ.condDiff j * f + ρ.condDiff j * g)
      ≤ w j * (2 * jNormSq (ρ.condDiff j * f) + 2 * jNormSq (ρ.condDiff j * g)) :=
        mul_le_mul_of_nonneg_left (jNormSq_add_le_two _ _) (hw j)
    _ = 2 * (w j * jNormSq (ρ.condDiff j * f)) + 2 * (w j * jNormSq (ρ.condDiff j * g)) := by
        ring

/-- **[Ta, (21)] on vectors**: `E_H(F g) ≤ R ⟨g, F g⟩`. -/
theorem energy_resolvent_le_re_jInner (hw : ∀ j, 0 ≤ w j) (hR : 0 < R) (g : JVec ρ.Supp A) :
    energy ρ w (resolvent R (ρ.varOp w) * g)
      ≤ R * (jInner g (resolvent R (ρ.varOp w) * g)).re := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  have hFh := (resolvent_isHermitian hR hH).eq
  have h1 : jInner (resolvent R (ρ.varOp w) * g) (ρ.varOp w * (resolvent R (ρ.varOp w) * g))
      = jInner g (resolvent R (ρ.varOp w) * ρ.varOp w * resolvent R (ρ.varOp w) * g) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, jInner_mul_right (resolvent R (ρ.varOp w)) g, hFh]
  have h2 : (jInner g ((((R : ℝ) : ℂ) • resolvent R (ρ.varOp w)) * g)).re
      = R * (jInner g (resolvent R (ρ.varOp w) * g)).re := by
    rw [Matrix.smul_mul, jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, ← jInner_eq_trace,
      smul_eq_mul, Complex.re_ofReal_mul]
  rw [energy_eq, h1, ← h2]
  exact jInner_le_of_le (resolvent_mul_mul_resolvent_le_resolvent hR hH) g

/-- `E_H(F g) ≤ (R/4) ‖g‖²` ([CGZ, (4.10)], `FinDist.jInner_resolvent_varOp_le`). -/
theorem energy_resolvent_le (hw : ∀ j, 0 ≤ w j) (hR : 0 < R) (g : JVec ρ.Supp A) :
    energy ρ w (resolvent R (ρ.varOp w) * g) ≤ R / 4 * jNormSq g := by
  rw [energy_eq]
  exact FinDist.jInner_resolvent_varOp_le hR hw g

/-- **[Ta, (21)] on vectors**: `‖H F g‖² ≤ R² ‖g‖²`. -/
theorem jNormSq_varOp_mul_resolvent_le (hw : ∀ j, 0 ≤ w j) (hR : 0 < R) (g : JVec ρ.Supp A) :
    jNormSq (ρ.varOp w * (resolvent R (ρ.varOp w) * g)) ≤ R ^ 2 * jNormSq g := by
  rw [← Matrix.mul_assoc]
  exact jNormSq_mul_le_smul (conjTranspose_mul_resolvent_mul_le hR (FinDist.varOp_posSemidef hw)) g

/-- `‖F g‖² ≤ ⟨g, F g⟩`, from `F² ⪯ F`. -/
theorem jNormSq_resolvent_mul_le_re_jInner (hw : ∀ j, 0 ≤ w j) (hR : 0 < R)
    (g : JVec ρ.Supp A) :
    jNormSq (resolvent R (ρ.varOp w) * g) ≤ (jInner g (resolvent R (ρ.varOp w) * g)).re := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  apply jNormSq_mul_le
  rw [(resolvent_isHermitian hR hH).eq]
  exact resolvent_sq_le hR hH

/-- **The first-difference energy**, the resolvent form of the integrand of [Ta, (38)]:
`E_H(Dᵢ F f) ≤ 2R ⟨Dᵢ f, F Dᵢ f⟩ + (1/(2R)) ‖[H, Dᵢ] F f‖²`, from
`Dᵢ F = F Dᵢ + R⁻¹ F [H, Dᵢ] F`, (21) and (4.10). -/
theorem energy_condDiff_resolvent_le (hw : ∀ j, 0 ≤ w j) (hR : 0 < R) (i : ι)
    (f : JVec ρ.Supp A) :
    energy ρ w (ρ.condDiff i * (resolvent R (ρ.varOp w) * f))
      ≤ 2 * R * (jInner (ρ.condDiff i * f)
          (resolvent R (ρ.varOp w) * (ρ.condDiff i * f))).re
        + 1 / (2 * R) * jNormSq ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w)
          * (resolvent R (ρ.varOp w) * f)) := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  have hc := commutator_resolvent hR hH (ρ.condDiff i)
  set F := resolvent R (ρ.varOp w) with hF
  set Di := ρ.condDiff i with hDi
  set M := ρ.varOp w * Di - Di * ρ.varOp w with hM
  set c : ℂ := ((R⁻¹ : ℝ) : ℂ) with hc_def
  -- `Dᵢ F f = F Dᵢ f + R⁻¹ F Aᵢ F f`
  have hsplit : Di * (F * f) = F * (Di * f) + c • (F * (M * (F * f))) := by
    have E : Di * F = F * Di + c • (F * M * F) := (sub_eq_iff_eq_add').mp hc
    calc Di * (F * f) = (Di * F) * f := (Matrix.mul_assoc _ _ _).symm
      _ = (F * Di + c • (F * M * F)) * f := by rw [E]
      _ = F * (Di * f) + c • (F * (M * (F * f))) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_assoc]
  have h1 : energy ρ w (F * (Di * f)) ≤ R * (jInner (Di * f) (F * (Di * f))).re :=
    energy_resolvent_le_re_jInner hw hR (Di * f)
  have h2 : energy ρ w (F * (M * (F * f))) ≤ R / 4 * jNormSq (M * (F * f)) :=
    energy_resolvent_le hw hR (M * (F * f))
  have h3 : energy ρ w (Di * (F * f))
      ≤ 2 * energy ρ w (F * (Di * f)) + 2 * (R⁻¹ * R⁻¹ * energy ρ w (F * (M * (F * f)))) := by
    rw [hsplit]
    refine (energy_add_le_two hw _ _).trans_eq ?_
    rw [energy_smul, hc_def, Complex.normSq_ofReal]
  have hR' : R⁻¹ * R⁻¹ * (R / 4) = 1 / (2 * R) / 2 := by
    field_simp
    ring
  have hrr : 0 ≤ R⁻¹ * R⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 hrr
  rw [← mul_assoc, hR'] at h4
  linarith

end Vectors

/-! ## Estimates under the interaction bound -/

section Interaction

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
  {b d R : ℝ}

/-- **[Ta, Lemma 12, (22)]**: for `R ≥ 1`,
`∑ᵢ wᵢ ‖F Dᵢ g‖² ≤ 3 E_H(F g) + (32 p² W³ b / R²) ‖g‖∞²`, from `F Dᵢ = Dᵢ F − R⁻¹ F Aᵢ F` and
(15). -/
theorem sum_jNormSq_resolvent_condDiff_le (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (g : JVec μ.dist.Supp A) :
    ∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
      ≤ 3 * energy μ.dist w (resolvent R (μ.dist.varOp w) * g)
        + 32 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 * μ.dist.infNormSq g := by
  have hR0 : 0 < R := by linarith
  have hw := hI.weight_nonneg
  have hH := FinDist.varOp_posSemidef (ρ := μ.dist) hw
  have h15 := sum_jNormSq_varOp_comm_condDiff_le hI (resolvent R (μ.dist.varOp w) * g)
  have hinf : μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g) ≤ μ.dist.infNormSq g :=
    FinDist.infNormSq_resolvent_mul_le hR0 hw g
  set F := resolvent R (μ.dist.varOp w) with hF
  set H := μ.dist.varOp w with hHdef
  -- one coordinate: `‖F Dᵢ g‖² ≤ 2 ‖Dᵢ F g‖² + 2 R⁻² ‖Aᵢ F g‖²`
  have hterm : ∀ i, jNormSq (F * (μ.dist.condDiff i * g))
      ≤ 2 * jNormSq (μ.dist.condDiff i * (F * g))
        + 2 * (R⁻¹ * R⁻¹)
          * jNormSq ((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * (F * g)) := by
    intro i
    have hc := commutator_resolvent hR0 hH (μ.dist.condDiff i)
    have E : μ.dist.condDiff i * F
        = F * μ.dist.condDiff i
          + ((R⁻¹ : ℝ) : ℂ) • (F * (H * μ.dist.condDiff i - μ.dist.condDiff i * H) * F) :=
      (sub_eq_iff_eq_add').mp hc
    have hsplit : F * (μ.dist.condDiff i * g)
        = μ.dist.condDiff i * (F * g)
          - ((R⁻¹ : ℝ) : ℂ)
            • (F * ((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * (F * g))) := by
      rw [← Matrix.mul_assoc (μ.dist.condDiff i), E, Matrix.add_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
      abel
    have hW : jNormSq (F * ((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * (F * g)))
        ≤ jNormSq ((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * (F * g)) :=
      FinDist.jNormSq_resolvent_mul_le hR0 hw _
    rw [hsplit]
    refine (jNormSq_sub_le_two _ _).trans ?_
    rw [jNormSq_smul, Complex.normSq_ofReal]
    have hrr : 0 ≤ R⁻¹ * R⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hW hrr]
  -- sum with the weights
  have hsum : ∑ i, w i * jNormSq (F * (μ.dist.condDiff i * g))
      ≤ 2 * energy μ.dist w (F * g)
        + 2 * (R⁻¹ * R⁻¹) * ∑ i, w i
          * jNormSq ((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * (F * g)) := by
    unfold energy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    calc w i * jNormSq (F * (μ.dist.condDiff i * g))
        ≤ w i * (2 * jNormSq (μ.dist.condDiff i * (F * g))
          + 2 * (R⁻¹ * R⁻¹)
            * jNormSq ((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * (F * g))) :=
          mul_le_mul_of_nonneg_left (hterm i) (hw i)
      _ = _ := by ring
  -- the arithmetic
  set r : ℝ := R⁻¹ with hr
  have hE0 : 0 ≤ energy μ.dist w (F * g) := energy_nonneg μ.dist hw _
  have hI0 : 0 ≤ μ.dist.infNormSq g := μ.dist.infNormSq_nonneg g
  have hb0 : 0 ≤ b := hI.b_nonneg
  have hW0 : 0 ≤ wmax := hI.wmax_nonneg
  have hp0 := μ.p_pos
  have hpd0 : 0 ≤ μ.p * d := mul_nonneg hp0.le hI.d_nonneg
  have hpd : (μ.p * d) ^ 2 ≤ 4 / 25 := by
    have := pow_le_pow_left₀ hpd0 hI.p_mul_d_le 2
    norm_num at this ⊢
    linarith
  have hr0 : 0 < r := inv_pos.mpr hR0
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hR
  have hrr1 : r * r ≤ 1 := by nlinarith
  have hrr0 : 0 ≤ r * r := by positivity
  have hRr : 32 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 = 32 * μ.p ^ 2 * wmax ^ 3 * b * (r * r) := by
    rw [hr]
    field_simp
  have k1 : r * r * (3 * (μ.p * d) ^ 2 * energy μ.dist w (F * g))
      ≤ 12 / 25 * energy μ.dist w (F * g) := by
    have : r * r * (3 * (μ.p * d) ^ 2) ≤ 1 * (3 * (4 / 25)) :=
      mul_le_mul hrr1 (by linarith) (by positivity) (by norm_num)
    nlinarith
  have k2 : r * r * (16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq (F * g))
      ≤ r * r * (16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq g) := by
    have : 0 ≤ 16 * μ.p ^ 2 * wmax ^ 3 * b := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinf this) hrr0
  have k3 := mul_le_mul_of_nonneg_left h15 hrr0
  rw [hRr]
  nlinarith

/-- **[Ta, Lemma 13] for resolvents (Lemma 13′)**: for weights `0 ≤ l ≤ w` (so `L = varOp l`
is a partial sum of `H`) and `R ≥ 1`, `‖F_H v‖² ≤ 5 ‖F_L v‖² + (4 p W² b / R²) ‖v‖∞²`. The proof
is [Ta]'s with `F_H` in place of `S_C(t)`: for `h = F_H v`, `‖h‖² = ⟨F_L v, (I + L/R) F_H h⟩`. -/
theorem jNormSq_resolvent_le_partial (hI : InteractionBound μ w wmax G b d) {l : ι → ℝ}
    (hl0 : ∀ k, 0 ≤ l k) (hlw : ∀ k, l k ≤ w k) (hR : 1 ≤ R) (v : JVec μ.dist.Supp A) :
    jNormSq (resolvent R (μ.dist.varOp w) * v)
      ≤ 5 * jNormSq (resolvent R (μ.dist.varOp l) * v)
        + 4 * μ.p * wmax ^ 2 * b / R ^ 2 * μ.dist.infNormSq v := by
  have hR0 : 0 < R := by linarith
  have hw := hI.weight_nonneg
  have hH := FinDist.varOp_posSemidef (ρ := μ.dist) hw
  have hL := FinDist.varOp_posSemidef (ρ := μ.dist) hl0
  have hFh := (resolvent_isHermitian hR0 hH).eq
  have hFLh := (resolvent_isHermitian hR0 hL).eq
  have hinv := resolvent_mul_one_add_smul hR0 hL
  set H := μ.dist.varOp w with hHdef
  set L := μ.dist.varOp l with hLdef
  set F := resolvent R H with hF
  set FL := resolvent R L with hFL
  set c : ℂ := ((R⁻¹ : ℝ) : ℂ) with hc
  set h := F * v with hh
  -- the identity `‖h‖² = ⟨F_L v, (I + L/R) F h⟩`
  have hid : (jNormSq h : ℂ) = jInner (FL * v) ((1 + c • L) * (F * h)) := by
    rw [← jInner_self]
    calc jInner h h = jInner (Fᴴ * v) h := by rw [hFh]
      _ = jInner v (F * h) := (jInner_mul_right F v h).symm
      _ = jInner v (FL * ((1 + c • L) * (F * h))) := by
          rw [← Matrix.mul_assoc FL, hinv, Matrix.one_mul]
      _ = jInner (FLᴴ * v) ((1 + c • L) * (F * h)) := jInner_mul_right FL v _
      _ = jInner (FL * v) ((1 + c • L) * (F * h)) := by rw [hFLh]
  have hid' : jNormSq h = (jInner (FL * v) ((1 + c • L) * (F * h))).re := by
    rw [← hid, Complex.ofReal_re]
  -- `‖(I + L/R) F h‖² ≤ 2 ‖F h‖² + 2 R⁻² ‖L F h‖²`
  have hX : jNormSq ((1 + c • L) * (F * h))
      ≤ 2 * jNormSq (F * h) + 2 * (R⁻¹ * R⁻¹ * jNormSq (L * (F * h))) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    refine (jNormSq_add_le_two _ _).trans_eq ?_
    rw [jNormSq_smul, hc, Complex.normSq_ofReal]
  -- (25) at `F h`, with (21) and (4.10)
  have h25 := jNormSq_varOp_partial_le hI hl0 hlw (F * h)
  have h21 : jNormSq (H * (F * h)) ≤ R ^ 2 * jNormSq h :=
    jNormSq_varOp_mul_resolvent_le hw hR0 h
  have h410 : energy μ.dist w (F * h) ≤ R / 4 * jNormSq h := energy_resolvent_le hw hR0 h
  have hFh' : jNormSq (F * h) ≤ jNormSq h := FinDist.jNormSq_resolvent_mul_le hR0 hw h
  have hinf1 : μ.dist.infNormSq (F * h) ≤ μ.dist.infNormSq h :=
    FinDist.infNormSq_resolvent_mul_le hR0 hw h
  have hinf2 : μ.dist.infNormSq h ≤ μ.dist.infNormSq v :=
    FinDist.infNormSq_resolvent_mul_le hR0 hw v
  -- Young's inequality with `ε = 22/5`
  have hY := two_mul_re_jInner_le (FL * v) ((1 + c • L) * (F * h)) (by norm_num : (0 : ℝ) < 22 / 5)
  rw [← hid'] at hY
  -- the arithmetic
  set x := jNormSq h
  set a := jNormSq (FL * v)
  set I := μ.dist.infNormSq v
  have hx0 : 0 ≤ x := jNormSq_nonneg _
  have ha0 : 0 ≤ a := jNormSq_nonneg _
  have hI0 : 0 ≤ I := μ.dist.infNormSq_nonneg v
  have hb0 : 0 ≤ b := hI.b_nonneg
  have hp0 := μ.p_pos
  have hpd : μ.p * d ≤ 2 / 5 := hI.p_mul_d_le
  have hd0 : 0 ≤ d := hI.d_nonneg
  have hpd0 : 0 ≤ μ.p * d := mul_nonneg hp0.le hd0
  have hr0 : 0 < R⁻¹ := inv_pos.mpr hR0
  have hr1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hrR : R⁻¹ * R = 1 := inv_mul_cancel₀ hR0.ne'
  -- `R⁻² ‖L F h‖² ≤ (6/5) x + 8 p W² b R⁻² I`
  have hLFh : R⁻¹ * R⁻¹ * jNormSq (L * (F * h))
      ≤ 6 / 5 * x + 8 * μ.p * wmax ^ 2 * b * (R⁻¹ * R⁻¹) * I := by
    have e1 : R⁻¹ * R⁻¹ * (R ^ 2 * x) = x := by
      rw [show R⁻¹ * R⁻¹ * (R ^ 2 * x) = (R⁻¹ * R) * (R⁻¹ * R) * x by ring, hrR]; ring
    have e2 : R⁻¹ * R⁻¹ * (2 * μ.p * d * (R / 4 * x)) = R⁻¹ * (μ.p * d) * x / 2 := by
      rw [show R⁻¹ * R⁻¹ * (2 * μ.p * d * (R / 4 * x)) = (R⁻¹ * R) * R⁻¹ * (μ.p * d) * x / 2 by
        ring, hrR, one_mul]
    have e3 : R⁻¹ * (μ.p * d) * x / 2 ≤ 1 / 5 * x := by
      have : R⁻¹ * (μ.p * d) ≤ 1 * (2 / 5) := mul_le_mul hr1 hpd hpd0 (by norm_num)
      nlinarith
    have hrr : 0 ≤ R⁻¹ * R⁻¹ := by positivity
    have hpw : 0 ≤ 8 * μ.p * wmax ^ 2 * b := by positivity
    have s1 := mul_le_mul_of_nonneg_left h25 hrr
    have s2 := mul_le_mul_of_nonneg_left h21 hrr
    have s3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h410
      (by positivity : 0 ≤ 2 * μ.p * d)) hrr
    have s4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinf1.trans hinf2) hpw) hrr
    nlinarith
  have hRr : 4 * μ.p * wmax ^ 2 * b / R ^ 2 = 4 * μ.p * wmax ^ 2 * b * (R⁻¹ * R⁻¹) := by
    field_simp
  rw [hRr]
  have hpw0 : 0 ≤ μ.p * wmax ^ 2 * b * (R⁻¹ * R⁻¹) * I := by positivity
  -- `2x ≤ (22/5) a + (5/22) ((22/5) x + 16 p W² b R⁻² I)`
  nlinarith

/-- **Moving two differences through `F`** (Route R in place of [Ta, (32)–(34)]): for `i ≠ j`,
`wⱼ ≤ 2` and `R² ≥ 12`, with `g = F f`,
`‖DⱼDᵢ g‖² ≤ 4 ‖F DⱼDᵢ f‖² + (4/R²) (3p (E_H(Dᵢ g) + E_H(Dⱼ g)) + 9p ‖Dᵢ g‖² + 36 p² E_H(g)
+ 140 p² ‖g‖² + 2400 p² (W + 1)² b ‖f‖∞²)`. From `DⱼDᵢ F = F DⱼDᵢ + R⁻¹ F [H, DⱼDᵢ] F` and (17)
at `g`: the term `3 ‖DⱼDᵢ g‖²` of (17) returns with the factor `2/R² ≤ 1/6` and is absorbed. -/
theorem jNormSq_condDiff_condDiff_resolvent_le (hI : InteractionBound μ w wmax G b d) {i j : ι}
    (hij : i ≠ j) (hwj : w j ≤ 2) (hR : 0 < R) (hR12 : 12 ≤ R ^ 2) (f : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * f)))
      ≤ 4 * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff j * (μ.dist.condDiff i * f)))
        + 4 / R ^ 2 * (3 * μ.p * (energy μ.dist w (μ.dist.condDiff i
              * (resolvent R (μ.dist.varOp w) * f))
            + energy μ.dist w (μ.dist.condDiff j * (resolvent R (μ.dist.varOp w) * f)))
          + 9 * μ.p * jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * f))
          + 36 * μ.p ^ 2 * energy μ.dist w (resolvent R (μ.dist.varOp w) * f)
          + 140 * μ.p ^ 2 * jNormSq (resolvent R (μ.dist.varOp w) * f)
          + 2400 * μ.p ^ 2 * (wmax + 1) ^ 2 * b * μ.dist.infNormSq f) := by
  have hw := hI.weight_nonneg
  have hH := FinDist.varOp_posSemidef (ρ := μ.dist) hw
  have hc := commutator_resolvent hR hH (μ.dist.condDiff j * μ.dist.condDiff i)
  have h17 := jNormSq_varOp_comm_condDiff_mul_condDiff_le hI hij hwj
    (resolvent R (μ.dist.varOp w) * f)
  have hinf : μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * f) ≤ μ.dist.infNormSq f :=
    FinDist.infNormSq_resolvent_mul_le hR hw f
  set F := resolvent R (μ.dist.varOp w) with hF
  set H := μ.dist.varOp w with hHdef
  set Di := μ.dist.condDiff i with hDi
  set Dj := μ.dist.condDiff j with hDj
  set M := H * (Dj * Di) - Dj * Di * H with hM
  set g := F * f with hg
  set c : ℂ := ((R⁻¹ : ℝ) : ℂ) with hc_def
  -- `DⱼDᵢ F f = F DⱼDᵢ f + R⁻¹ F M F f`
  have hsplit : Dj * (Di * g) = F * (Dj * (Di * f)) + c • (F * (M * g)) := by
    have E : Dj * Di * F = F * (Dj * Di) + c • (F * M * F) := (sub_eq_iff_eq_add').mp hc
    calc Dj * (Di * g) = (Dj * Di * F) * f := by simp only [hg, Matrix.mul_assoc]
      _ = (F * (Dj * Di) + c • (F * M * F)) * f := by rw [E]
      _ = F * (Dj * (Di * f)) + c • (F * (M * g)) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc F, Matrix.mul_assoc Dj,
            Matrix.mul_assoc, Matrix.mul_assoc, hg]
  have hW : jNormSq (F * (M * g)) ≤ jNormSq (M * g) := FinDist.jNormSq_resolvent_mul_le hR hw _
  have h2 : jNormSq (Dj * (Di * g))
      ≤ 2 * jNormSq (F * (Dj * (Di * f))) + 2 * (R⁻¹ * R⁻¹ * jNormSq (F * (M * g))) := by
    rw [hsplit]
    refine (jNormSq_add_le_two _ _).trans_eq ?_
    rw [jNormSq_smul, hc_def, Complex.normSq_ofReal]
  -- the arithmetic
  set x := jNormSq (Dj * (Di * g))
  set y := jNormSq (F * (Dj * (Di * f)))
  set T := 3 * μ.p * (energy μ.dist w (Di * g) + energy μ.dist w (Dj * g))
    + 9 * μ.p * jNormSq (Di * g) + 36 * μ.p ^ 2 * energy μ.dist w g
    + 140 * μ.p ^ 2 * jNormSq g + 2400 * μ.p ^ 2 * (wmax + 1) ^ 2 * b * μ.dist.infNormSq f
    with hT
  have hx0 : 0 ≤ x := jNormSq_nonneg _
  have hb0 : 0 ≤ b := hI.b_nonneg
  have hk : 0 ≤ 2400 * μ.p ^ 2 * (wmax + 1) ^ 2 * b := by positivity
  have h17' : jNormSq (M * g) ≤ 3 * x + T := by
    have := mul_le_mul_of_nonneg_left hinf hk
    rw [hT]
    linarith
  set s := R⁻¹ * R⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs12 : s ≤ 1 / 12 := by
    rw [hs, ← mul_inv, ← sq]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 12) hR12
    simpa using this
  have hRs : 4 / R ^ 2 = 4 * s := by
    rw [hs, ← mul_inv, ← sq, div_eq_mul_inv]
  rw [hRs]
  have k1 := mul_le_mul_of_nonneg_left (hW.trans h17') hs0
  have k2 := mul_le_mul_of_nonneg_right hs12 hx0
  nlinarith

/-- **The first-difference energy with (14)**: under the interaction bound and for `R > 0`,
`E_H(Dᵢ F f) ≤ 2R ⟨Dᵢ f, F Dᵢ f⟩ + (1/(2R)) (‖Dᵢ F f‖²/4 + p E_H(F f) + 16 p² W² b ‖f‖∞²)`. -/
theorem energy_condDiff_resolvent_le' (hI : InteractionBound μ w wmax G b d) (hR : 0 < R)
    (i : ι) (f : JVec μ.dist.Supp A) :
    energy μ.dist w (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * f))
      ≤ 2 * R * (jInner (μ.dist.condDiff i * f)
          (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * f))).re
        + 1 / (2 * R) * (jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * f)) / 4
          + μ.p * energy μ.dist w (resolvent R (μ.dist.varOp w) * f)
          + 16 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq f) := by
  have hw := hI.weight_nonneg
  have h1 := energy_condDiff_resolvent_le hw hR i f
  have h14 := jNormSq_varOp_comm_condDiff_le' hI i (resolvent R (μ.dist.varOp w) * f)
  have hinf : μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * f) ≤ μ.dist.infNormSq f :=
    FinDist.infNormSq_resolvent_mul_le hR hw f
  have hk : 0 ≤ 16 * μ.p ^ 2 * wmax ^ 2 * b := by
    have := hI.b_nonneg
    positivity
  have h14' : jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        * (resolvent R (μ.dist.varOp w) * f))
      ≤ jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * f)) / 4
        + μ.p * energy μ.dist w (resolvent R (μ.dist.varOp w) * f)
        + 16 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq f := by
    have := mul_le_mul_of_nonneg_left hinf hk
    linarith
  set κ := 1 / (2 * R) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have := mul_le_mul_of_nonneg_left h14' hκ0
  linarith

end Interaction

end QuantumQueryProblems.FourCycle.Quadratic
