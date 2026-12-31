import QuantumQueryProblems.FourCycle.Subgraph.TwoSlot

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: comparing powers of resolvents

Milestone S6 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 6, "S6. Powers"): (9),
(10) and (11) of the notes (`subgraph-interpolation.tex`, pp. 5–6, "Comparing powers and summing
one star") for every power `k`, with constants depending on `k` and explicit tail terms, for an
arbitrary conditioned Bernoulli law `μ : CondBern ι`, and (9) and (11) for the law of copies
`subCB T H hE q` with the star weights `vertWeight U`. The general induction went through, so
the plan's stopping point (`k ≤ 4` only) is not needed; the statement checks evaluate the
constants at `k = 3, 4` (`d = 3, 4`).

**Notation** (as in `Subgraph.TwoSlot`). `Dᵢ = μ.dist.condDiff i`; `B = varOp w = ∑ᵢ wᵢ Dᵢ`
(the notes' `B`, weights `a = w`); `Aᵢ = B Dᵢ − Dᵢ B`; `E(h) = energy μ.dist w h`;
`M = mOp R B = I + B/R` (the notes' `M_B`) and `F = resolvent R B = M⁻¹` (`F_B`);
`J_k(h) = jPow R B k h = Re⟨h, M^k h⟩`; `S_k(h) = sPow μ.dist R w k h =
∑ᵢ wᵢ Re⟨Dᵢ h, F^k Dᵢ h⟩` (the notes' `∑ᵢ aᵢ ‖F^{k/2} Dᵢ h‖²`); `‖h‖² = jNormSq h`,
`‖h‖∞² = μ.dist.infNormSq h`; `p = μ.p`, `W = wmax`. The hypotheses are S3's degree event
`DegreeBound μ w W G' b' Λ` (for (6)) and Q1's `InteractionBound μ w W G b d` (for the summed
commutator bound [Ta, (15)], `Quadratic.sum_jNormSq_varOp_comm_condDiff_le`), with
`a = 2Λ + 2pW`, the growth parameter `ν ≥ 1 + (a + 1)/R` and `R ≥ 1`. This `ν` is not the notes'
`U₀ = D/R` up to an additive `1`: at the copies' parameters `W = vn` and `D = np`, so
`a = 2Λ + 2vD`, and a suitable `ν` is a pattern-dependent constant times `U₀` for large `D`
(for example `(12v + 2) U₀`, which is at least `1 + (a + 1)/R` once `U₀ ≥ 1`). The scale
conditions are `ν^(k−1) ≤ R²` for (10) at `k` and
for `S_{k+1}` in (11), and `ν^(k−2) ≤ R²` for (9) at `k`; they follow from the notes' (8),
`U₀^{k+1} ≤ R` for `k ≤ d`, up to constant factors. Every estimate holds on every finite
workspace and is homogeneous, `≤ C ‖h‖² + T ‖h‖∞²` (gap b of the plan).

## Main results

* **Gap c (no half powers).** `two_mul_re_jInner_mul_le` is the weighted Cauchy–Schwarz
  inequality `2 Re⟨a, T b⟩ ≤ ε ⟨a, T a⟩ + ε⁻¹ ⟨b, T b⟩` for `T ≥ 0` (its proof writes `T = Sᴴ S`
  with `S = CFC.sqrt T`; no square root of an operator enters any estimate), and
  `re_jInner_mul_add_le`, `re_jInner_mul_sub_le` are the seminorm property of such a form. The
  half powers `M^{k/2}` of the notes are avoided by treating the parities separately:
  `J_{2j+e}(h) = J_e(Mʲ h)` (`jPow_two_mul_add`).
* **Gap d (no spectral Jensen).** Under `E ≤ a ‖·‖² + c ‖·‖∞²`, one power of `F` costs at most the
  factor `1 + a/R`: `⟨h, F^s h⟩ ≤ (1 + a/R) ⟨h, F^(s+1) h⟩ + (c/R) ‖h‖∞²`
  (`re_jInner_resolvent_pow_le_succ`; for even `s` the weighted Cauchy–Schwarz inequality at
  `F^t h`, for odd `s` the bound `J₁ ≤ (1 + a/R) ‖·‖² + …` at `F^(t+1) h`), iterated in
  `re_jInner_resolvent_pow_le_add`. This one-step comparison replaces both the notes' spectral
  Jensen inequality and the plan's log-convexity route.
* **(11)** (`sPow_succ_le`): `S_{k+1}(h) ≤ (2^(⌊k/2⌋+2) − 1) R ⟨h, F^k h⟩
  + 2^k (k+1) ν₁^k ((32 p² W³ b + c)/R²) ‖h‖∞²` with `ν₁ = 1 + a/R` and `ν₁^(k−1) ≤ R²`. The
  recursion `S_{k+2}(h) ≤ 2 S_k(F h) + (2/R²) ∑ᵢ wᵢ ‖Aᵢ F h‖²` (`sPow_add_two_le`, from
  `F Dᵢ = Dᵢ F − R⁻¹ F Aᵢ F`) starts from `S₁` (S3, `sum_re_jInner_condDiff_resolvent_le`) and
  `S₂` (Q2, [Ta, Lemma 12] and (21)); [Ta, (15)] with `p d ≤ 2/5` gives
  `∑ᵢ wᵢ ‖Aᵢ g‖² ≤ (12/25) E(g) + 16 p² W³ b ‖g‖∞²`, `E(F h) ≤ R ⟨h, F h⟩`, and the Jensen
  replacement moves `⟨h, F h⟩` to `⟨h, F^(k+2) h⟩`. `sPow_succ_le_of_degreeBound` is the same
  under a degree bound, with `ν` and `c = 2Wb'`.
* **(10)** (`jPow_succ_le`, `le_jPow_succ`):
  `J_{k+1}(h) ≤ 2^(k+1) (J_k(h) + R⁻¹ ∑ᵢ wᵢ J_k(Dᵢ h)) + tenTail k ‖h‖∞²` and
  `J_k(h) + R⁻¹ ∑ᵢ wᵢ J_k(Dᵢ h) ≤ 2^(k+2) J_{k+1}(h) + tenTail k ‖h‖∞²`, with
  `tenTail k = (k+1)² 2^(k+1) Z Θ^(k+1)`, `Z = powZ` and `Θ = powTheta = ν² (2 + 8W²)`. With
  `g = Mʲ h`: for `k = 2j`, `J_{2j+1}(h) = ‖g‖² + R⁻¹ ∑ᵢ wᵢ ‖Dᵢ g‖²` and
  `J_{2j}(Dᵢ h) = ‖Mʲ Dᵢ h‖²`; for `k = 2j + 1`, `J_{2j+2}(h) − J_{2j+1}(h) =
  R⁻¹ ∑ᵢ wᵢ J₁(Dᵢ g) − R⁻² ∑ᵢ wᵢ Re⟨Dᵢ g, Aᵢ g⟩` (`sum_jPow_one_condDiff_eq`, from
  `‖B g‖² = ∑ᵢ wᵢ (E(Dᵢ g) − Re⟨Dᵢ g, Aᵢ g⟩)`, `jNormSq_varOp_mul_eq`), the cross term being at
  most `(37/50) J_{2j+1}` plus a tail by Young and [Ta, (15)], and
  `J_{2j+1}(Dᵢ h) = J₁(Mʲ Dᵢ h)`. In
  both parities the two sides differ by the commutators `eᵢ = Mʲ Dᵢ h − Dᵢ Mʲ h`, with
  `e_{t+1} = M eₜ + R⁻¹ Aᵢ Mᵗ h` (`mOp_pow_succ_comm`) and
  `ν² ∑ᵢ wᵢ ‖eᵢ‖² ≤ t 2ᵗ a ν^(2t) R⁻² ‖h‖² + ν² t² 2ᵗ Z Θᵗ ‖h‖∞²` (`sum_jNormSq_commErr_le`),
  from `‖M h‖² ≤ ν² ‖h‖² + 3τ ‖h‖∞²` (`jNormSq_mOp_mul_le`, (6) with `τ = degTail`) and
  `‖M h‖∞² ≤ (2 + 8W²) ‖h‖∞²`. The notes bound this error slot by slot by (7) and
  `∑ᵢ aᵢ = O(n)`; here the star sum [Ta, (15)] bounds `∑ᵢ wᵢ ‖Aᵢ g‖²` by the energy directly.
* **(9)** (`re_jInner_resolvent_pow_le_partial`): for weights `0 ≤ l ≤ w` (a partial sum `L` of
  `B`), `⟨h, F_B^k h⟩ ≤ 2^(k(k+2)) ⟨h, F_L^k h⟩ + nineTail k ‖h‖∞²` with
  `nineTail k = k³ Z Θ^(2k)`. `jPow_partial_le` is the induction in (10),
  `J_k(L, h) ≤ 2^(k(k+2)) (J_k(B, h) + nineTail k ‖h‖∞²)` (upper half for `L`, lower half for
  `B`, `DegreeBound.mono`, `InteractionBound.mono`), and the weighted Cauchy–Schwarz inequality
  at `z = F_B^k h`, with `J_k(B, z) = ⟨h, z⟩`, absorbs.
* **The law of copies.** `re_jInner_resolvent_pow_vertWeight_le` is (9) for the stars of
  `U' ⊆ U`, `|U| ≤ v`, and `sPow_succ_vertWeight_le` is (11) for the stars of `U`, under S2's
  hypotheses (`interactionBound_vertWeight`) and S3's degree event (`degreeBound_vertWeight`).

The cases `k ≤ 2` are the earlier ones with other constants: (11) at `k = 1` is S3's and `S₂` is
Q2's; (9) at `k = 2` is Q2's Lemma 13′ (`Quadratic.jNormSq_resolvent_le_partial`, constant `5`,
here `2⁸`).
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Quadratic (energy energy_eq energy_nonneg energy_mono
  InteractionBound jNormSq_neg jNormSq_add_le_two jNormSq_sub_le_two jNormSq_add_eq)
open scoped Matrix MatrixOrder ComplexOrder

namespace QuantumQueryProblems.FourCycle.Subgraph

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

/-! ## Positive semidefinite forms -/

section Forms

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A positive semidefinite matrix is `Sᴴ S` (with `S` its square root `CFC.sqrt T`). The square
root only serves the Cauchy–Schwarz inequality of the form; no half power of an operator enters
any estimate below. -/
private lemma exists_eq_conjTranspose_mul {T : Matrix X X ℂ} (hT : 0 ≤ T) :
    ∃ S : Matrix X X ℂ, T = Sᴴ * S := by
  refine ⟨CFC.sqrt T, ?_⟩
  have h1 := CFC.sqrt_mul_sqrt_self T hT
  have h2 : (CFC.sqrt T)ᴴ = CFC.sqrt T := (CFC.sqrt_nonneg T).isSelfAdjoint.star_eq
  rw [h2, h1]

private lemma jInner_conjTranspose_mul (S : Matrix X X ℂ) (a b : JVec X A) :
    jInner a (Sᴴ * S * b) = jInner (S * a) (S * b) := by
  rw [Matrix.mul_assoc, jInner_mul_right, Matrix.conjTranspose_conjTranspose]

/-- **Young's inequality for a positive semidefinite form** (the weighted Cauchy–Schwarz
inequality of gap c of the plan): `2 Re⟨a, T b⟩ ≤ ε Re⟨a, T a⟩ + ε⁻¹ Re⟨b, T b⟩` for `T ≥ 0` and
`ε > 0`. -/
theorem two_mul_re_jInner_mul_le {T : Matrix X X ℂ} (hT : 0 ≤ T) (a b : JVec X A) {ε : ℝ}
    (hε : 0 < ε) :
    2 * (jInner a (T * b)).re ≤ ε * (jInner a (T * a)).re + ε⁻¹ * (jInner b (T * b)).re := by
  obtain ⟨S, rfl⟩ := exists_eq_conjTranspose_mul hT
  rw [jInner_conjTranspose_mul, jInner_conjTranspose_mul, jInner_conjTranspose_mul, jInner_self,
    jInner_self, Complex.ofReal_re, Complex.ofReal_re]
  exact two_mul_re_jInner_le _ _ hε

/-- The form of a positive semidefinite `T` is a squared seminorm:
`Re⟨a + b, T (a + b)⟩ ≤ 2 Re⟨a, T a⟩ + 2 Re⟨b, T b⟩`. -/
theorem re_jInner_mul_add_le {T : Matrix X X ℂ} (hT : 0 ≤ T) (a b : JVec X A) :
    (jInner (a + b) (T * (a + b))).re
      ≤ 2 * (jInner a (T * a)).re + 2 * (jInner b (T * b)).re := by
  obtain ⟨S, rfl⟩ := exists_eq_conjTranspose_mul hT
  rw [jInner_conjTranspose_mul, jInner_conjTranspose_mul, jInner_conjTranspose_mul, jInner_self,
    jInner_self, jInner_self, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
    Matrix.mul_add]
  exact jNormSq_add_le_two _ _

/-- `Re⟨a − b, T (a − b)⟩ ≤ 2 Re⟨a, T a⟩ + 2 Re⟨b, T b⟩` for `T ≥ 0`. -/
theorem re_jInner_mul_sub_le {T : Matrix X X ℂ} (hT : 0 ≤ T) (a b : JVec X A) :
    (jInner (a - b) (T * (a - b))).re
      ≤ 2 * (jInner a (T * a)).re + 2 * (jInner b (T * b)).re := by
  obtain ⟨S, rfl⟩ := exists_eq_conjTranspose_mul hT
  rw [jInner_conjTranspose_mul, jInner_conjTranspose_mul, jInner_conjTranspose_mul, jInner_self,
    jInner_self, jInner_self, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
    Matrix.mul_sub]
  exact jNormSq_sub_le_two _ _

/-- The real part of the inner product is symmetric: `Re⟨a, b⟩ = Re⟨b, a⟩`. -/
theorem re_jInner_comm (a b : JVec X A) : (jInner a b).re = (jInner b a).re := by
  rw [jInner_eq_trace, jInner_eq_trace]
  have h : (bᴴ * a) = (aᴴ * b)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- For a Hermitian `T`, `Re⟨a, T b⟩ = Re⟨b, T a⟩`. -/
theorem re_jInner_mul_comm {T : Matrix X X ℂ} (hT : T.IsHermitian) (a b : JVec X A) :
    (jInner a (T * b)).re = (jInner b (T * a)).re := by
  rw [jInner_mul_right, hT.eq, re_jInner_comm]

/-- `Re⟨c a, T (c a)⟩ = c² Re⟨a, T a⟩` for real `c`. -/
theorem re_jInner_ofReal_smul_mul (c : ℝ) (T : Matrix X X ℂ) (a : JVec X A) :
    (jInner ((c : ℂ) • a) (T * ((c : ℂ) • a))).re = c ^ 2 * (jInner a (T * a)).re := by
  rw [Matrix.mul_smul, jInner_eq_trace, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, ← jInner_eq_trace, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, sq]

/-- A Hermitian power splits around the inner product:
`⟨h, T^(s + t + s) h⟩ = ⟨T^s h, T^t (T^s h)⟩`. -/
theorem jInner_pow_add_add {T : Matrix X X ℂ} (hT : T.IsHermitian) (s t : ℕ) (h : JVec X A) :
    jInner h (T ^ (s + t + s) * h) = jInner (T ^ s * h) (T ^ t * (T ^ s * h)) := by
  rw [pow_add, pow_add, Matrix.mul_assoc, Matrix.mul_assoc, jInner_mul_right, (hT.pow s).eq,
    ← Matrix.mul_assoc]

end Forms

/-! ## Sup-norm helpers -/

section SupNorm

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)

private lemma qNormSq_add_le_two' (u v : A → ℂ) :
    qNormSq (u + v) ≤ 2 * qNormSq u + 2 * qNormSq v := by
  classical
  have h := sqrt_qNormSq_add_le u v
  have hu := Real.sq_sqrt (qNormSq_nonneg u)
  have hv := Real.sq_sqrt (qNormSq_nonneg v)
  have huv := Real.sq_sqrt (qNormSq_nonneg (u + v))
  have h0 := Real.sqrt_nonneg (qNormSq (u + v))
  have h2 := mul_self_le_mul_self h0 h
  nlinarith [sq_nonneg (√(qNormSq u) - √(qNormSq v))]

/-- `‖f + g‖∞² ≤ 2 ‖f‖∞² + 2 ‖g‖∞²`. -/
theorem infNormSq_add_le_two (f g : JVec ρ.Supp A) :
    ρ.infNormSq (f + g) ≤ 2 * ρ.infNormSq f + 2 * ρ.infNormSq g := by
  refine ρ.infNormSq_le fun x => ?_
  rw [FinDist.wvec_add]
  refine (qNormSq_add_le_two' _ _).trans ?_
  have h1 := ρ.qNormSq_wvec_le_infNormSq f x
  have h2 := ρ.qNormSq_wvec_le_infNormSq g x
  linarith

/-- `‖f − g‖∞² ≤ 2 ‖f‖∞² + 2 ‖g‖∞²`. -/
theorem infNormSq_sub_le_two (f g : JVec ρ.Supp A) :
    ρ.infNormSq (f - g) ≤ 2 * ρ.infNormSq f + 2 * ρ.infNormSq g := by
  refine ρ.infNormSq_le fun x => ?_
  rw [FinDist.wvec_sub, sub_eq_add_neg]
  refine (qNormSq_add_le_two' _ _).trans ?_
  have h1 := ρ.qNormSq_wvec_le_infNormSq f x
  have h2 := ρ.qNormSq_wvec_le_infNormSq g x
  have e : qNormSq (-ρ.wvec g x) = qNormSq (ρ.wvec g x) := by simp [qNormSq_def]
  rw [e]
  linarith

/-- `‖c f‖∞² = |c|² ‖f‖∞²`, as an upper bound. -/
theorem infNormSq_smul_le (c : ℂ) (f : JVec ρ.Supp A) :
    ρ.infNormSq (c • f) ≤ Complex.normSq c * ρ.infNormSq f := by
  classical
  refine ρ.infNormSq_le fun x => ?_
  rw [FinDist.wvec_smul, qNormSq_smul]
  exact mul_le_mul_of_nonneg_left (ρ.qNormSq_wvec_le_infNormSq f x) (Complex.normSq_nonneg c)

end SupNorm

/-! ## The operator `M_B = I + B/R` and the forms `J_k` -/

section MOp

variable {X : Type} [Fintype X] [DecidableEq X] {R : ℝ} {H : Matrix X X ℂ}

/-- **The operator `M_B = I + B/R`** of the notes (p. 5), whose inverse is the averaging operator
`F_B = resolvent R B`. -/
noncomputable def mOp (R : ℝ) (H : Matrix X X ℂ) : Matrix X X ℂ := 1 + ((R⁻¹ : ℝ) : ℂ) • H

/-- **The form `J_k(B, h) = Re⟨h, M_B^k h⟩`** of the notes (p. 5). -/
noncomputable def jPow (R : ℝ) (H : Matrix X X ℂ) (k : ℕ) (h : JVec X A) : ℝ :=
  (jInner h (mOp R H ^ k * h)).re

theorem resolvent_mul_mOp (hR : 0 < R) (hH : H.PosSemidef) : resolvent R H * mOp R H = 1 :=
  resolvent_mul_one_add_smul hR hH

theorem mOp_mul_resolvent (hR : 0 < R) (hH : H.PosSemidef) : mOp R H * resolvent R H = 1 :=
  one_add_smul_mul_resolvent hR hH

theorem mOp_posSemidef (hR : 0 < R) (hH : H.PosSemidef) : (mOp R H).PosSemidef :=
  Matrix.PosSemidef.one.add (hH.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hR.le)))

theorem mOp_isHermitian (hR : 0 < R) (hH : H.PosSemidef) : (mOp R H).IsHermitian :=
  (mOp_posSemidef hR hH).isHermitian

theorem commute_mOp_resolvent (hR : 0 < R) (hH : H.PosSemidef) :
    Commute (mOp R H) (resolvent R H) := by
  unfold Commute SemiconjBy
  rw [mOp_mul_resolvent hR hH, resolvent_mul_mOp hR hH]

theorem commute_mOp (H : Matrix X X ℂ) : Commute H (mOp R H) := by
  unfold Commute SemiconjBy mOp
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- `M_B − I = R⁻¹ B`. -/
theorem mOp_sub_one (R : ℝ) (H : Matrix X X ℂ) : mOp R H - 1 = ((R⁻¹ : ℝ) : ℂ) • H := by
  rw [mOp, add_sub_cancel_left]

/-- `[M_B, C] = R⁻¹ [B, C]`. -/
theorem mOp_comm (R : ℝ) (H C : Matrix X X ℂ) :
    mOp R H * C - C * mOp R H = ((R⁻¹ : ℝ) : ℂ) • (H * C - C * H) := by
  rw [mOp, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub]
  abel

theorem resolvent_pow_mul_mOp_pow (hR : 0 < R) (hH : H.PosSemidef) (k : ℕ) :
    resolvent R H ^ k * mOp R H ^ k = 1 := by
  rw [← (commute_mOp_resolvent hR hH).symm.mul_pow, resolvent_mul_mOp hR hH, one_pow]

theorem mOp_pow_mul_resolvent_pow (hR : 0 < R) (hH : H.PosSemidef) (k : ℕ) :
    mOp R H ^ k * resolvent R H ^ k = 1 := by
  rw [← (commute_mOp_resolvent hR hH).mul_pow, mOp_mul_resolvent hR hH, one_pow]

theorem resolvent_pow_nonneg (hR : 0 < R) (hH : H.PosSemidef) (k : ℕ) :
    0 ≤ resolvent R H ^ k :=
  Matrix.nonneg_iff_posSemidef.mpr ((resolvent_posDef hR hH).posSemidef.pow k)

theorem mOp_pow_nonneg (hR : 0 < R) (hH : H.PosSemidef) (k : ℕ) : 0 ≤ mOp R H ^ k :=
  Matrix.nonneg_iff_posSemidef.mpr ((mOp_posSemidef hR hH).pow k)

theorem resolvent_pow_isHermitian (hR : 0 < R) (hH : H.PosSemidef) (k : ℕ) :
    (resolvent R H ^ k).IsHermitian :=
  (resolvent_isHermitian hR hH).pow k

/-- `J_0(B, h) = ‖h‖²`. -/
theorem jPow_zero (h : JVec X A) : jPow R H 0 h = jNormSq h := by
  rw [jPow, pow_zero, Matrix.one_mul, jInner_self, Complex.ofReal_re]

theorem jPow_nonneg (hR : 0 < R) (hH : H.PosSemidef) (k : ℕ) (h : JVec X A) :
    0 ≤ jPow R H k h :=
  jInner_nonneg_of_nonneg (mOp_pow_nonneg hR hH k) h

/-- `J_{2j+e}(B, h) = J_e(B, M_B^j h)`. -/
theorem jPow_two_mul_add (hR : 0 < R) (hH : H.PosSemidef) (j e : ℕ) (h : JVec X A) :
    jPow R H (2 * j + e) h = jPow R H e (mOp R H ^ j * h) := by
  rw [jPow, jPow, show 2 * j + e = j + e + j by ring,
    jInner_pow_add_add (mOp_isHermitian hR hH)]

/-- `F_B^k M_B^k = I` turns the form of `F_B^k` at `M_B^k z` into `J_k(B, z)`. -/
theorem re_jInner_resolvent_pow_mOp_pow (hR : 0 < R) (hH : H.PosSemidef) (k : ℕ)
    (z : JVec X A) :
    (jInner (mOp R H ^ k * z) (resolvent R H ^ k * (mOp R H ^ k * z))).re = jPow R H k z := by
  rw [← Matrix.mul_assoc, resolvent_pow_mul_mOp_pow hR hH, Matrix.one_mul, jPow,
    re_jInner_comm]

end MOp

/-! ## Powers of the resolvent -/

section ResolventPowers

variable {σ : Type} [Fintype σ] [DecidableEq σ] {ρ : FinDist (ι → σ)} {w : ι → ℝ} {R : ℝ}

/-- `‖F^k f‖² ≤ ‖f‖²`. -/
theorem jNormSq_resolvent_pow_mul_le (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (k : ℕ)
    (f : JVec ρ.Supp A) : jNormSq (resolvent R (ρ.varOp w) ^ k * f) ≤ jNormSq f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc]
    exact (FinDist.jNormSq_resolvent_mul_le hR hw _).trans ih

/-- `‖F^k f‖∞ ≤ ‖f‖∞`. -/
theorem infNormSq_resolvent_pow_mul_le (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (k : ℕ)
    (f : JVec ρ.Supp A) : ρ.infNormSq (resolvent R (ρ.varOp w) ^ k * f) ≤ ρ.infNormSq f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc]
    exact (FinDist.infNormSq_resolvent_mul_le hR hw _).trans ih

/-- The even and odd forms: `⟨h, F^(2t) h⟩ = ‖F^t h‖²`. -/
theorem re_jInner_resolvent_pow_two_mul (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (t : ℕ)
    (h : JVec ρ.Supp A) :
    (jInner h (resolvent R (ρ.varOp w) ^ (2 * t) * h)).re
      = jNormSq (resolvent R (ρ.varOp w) ^ t * h) := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  rw [show 2 * t = t + 0 + t by ring, jInner_pow_add_add (resolvent_isHermitian hR hH),
    pow_zero, Matrix.one_mul, jInner_self, Complex.ofReal_re]

/-- `⟨h, F^(2t+1) h⟩ = ⟨F^t h, F F^t h⟩`. -/
theorem re_jInner_resolvent_pow_two_mul_add_one (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (t : ℕ)
    (h : JVec ρ.Supp A) :
    (jInner h (resolvent R (ρ.varOp w) ^ (2 * t + 1) * h)).re
      = (jInner (resolvent R (ρ.varOp w) ^ t * h)
          (resolvent R (ρ.varOp w) * (resolvent R (ρ.varOp w) ^ t * h))).re := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  rw [show 2 * t + 1 = t + 1 + t by ring, jInner_pow_add_add (resolvent_isHermitian hR hH),
    pow_one]

/-- `⟨F h, F^k F h⟩ = ⟨h, F^(k+2) h⟩`. -/
theorem jInner_resolvent_mul_pow (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (k : ℕ)
    (h : JVec ρ.Supp A) :
    jInner (resolvent R (ρ.varOp w) * h)
        (resolvent R (ρ.varOp w) ^ k * (resolvent R (ρ.varOp w) * h))
      = jInner h (resolvent R (ρ.varOp w) ^ (k + 2) * h) := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  rw [show k + 2 = 1 + k + 1 by ring, jInner_pow_add_add (resolvent_isHermitian hR hH), pow_one]

/-- **The powers decrease**: `⟨h, F^(s+1) h⟩ ≤ ⟨h, F^s h⟩`. -/
theorem re_jInner_resolvent_pow_succ_le (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (s : ℕ)
    (h : JVec ρ.Supp A) :
    (jInner h (resolvent R (ρ.varOp w) ^ (s + 1) * h)).re
      ≤ (jInner h (resolvent R (ρ.varOp w) ^ s * h)).re := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [re_jInner_resolvent_pow_two_mul_add_one hR hw, re_jInner_resolvent_pow_two_mul hR hw]
    have := jInner_le_of_le (resolvent_le_one hR hH) (resolvent R (ρ.varOp w) ^ t * h)
    rwa [Matrix.one_mul, jInner_self, Complex.ofReal_re] at this
  · rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, re_jInner_resolvent_pow_two_mul hR hw,
      re_jInner_resolvent_pow_two_mul_add_one hR hw, pow_succ', Matrix.mul_assoc]
    exact Quadratic.jNormSq_resolvent_mul_le_re_jInner hw hR _

/-- `⟨h, F^s h⟩ ≤ ‖h‖²`. -/
theorem re_jInner_resolvent_pow_le (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (s : ℕ)
    (h : JVec ρ.Supp A) :
    (jInner h (resolvent R (ρ.varOp w) ^ s * h)).re ≤ jNormSq h := by
  induction s with
  | zero => rw [pow_zero, Matrix.one_mul, jInner_self, Complex.ofReal_re]
  | succ s ih => exact (re_jInner_resolvent_pow_succ_le hR hw s h).trans ih

theorem re_jInner_resolvent_pow_nonneg (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (s : ℕ)
    (h : JVec ρ.Supp A) : 0 ≤ (jInner h (resolvent R (ρ.varOp w) ^ s * h)).re :=
  jInner_nonneg_of_nonneg (resolvent_pow_nonneg hR (FinDist.varOp_posSemidef hw) s) h

/-- `J_1(B, h) = ‖h‖² + R⁻¹ E_B(h)`. -/
theorem jPow_one (w : ι → ℝ) (h : JVec ρ.Supp A) :
    jPow R (ρ.varOp w) 1 h = jNormSq h + R⁻¹ * energy ρ w h := by
  rw [jPow, pow_one, mOp, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, jInner_eq_trace,
    Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, ← jInner_eq_trace,
    ← jInner_eq_trace, jInner_self, Complex.add_re, Complex.ofReal_re, smul_eq_mul,
    Complex.re_ofReal_mul, energy_eq]

end ResolventPowers

/-! ## One-step comparison in place of spectral Jensen (gap d) -/

section Jensen

variable {σ : Type} [Fintype σ] [DecidableEq σ] {ρ : FinDist (ι → σ)} {w : ι → ℝ} {R a c : ℝ}

/-- `J_1(B, h) ≤ (1 + a/R) ‖h‖² + (c/R) ‖h‖∞²` from the energy bound `E_B ≤ a ‖·‖² + c ‖·‖∞²`
(the first part of (6)). -/
theorem jPow_one_le (hR : 0 < R)
    (hE : ∀ g : JVec ρ.Supp A, energy ρ w g ≤ a * jNormSq g + c * ρ.infNormSq g)
    (h : JVec ρ.Supp A) :
    jPow R (ρ.varOp w) 1 h ≤ (1 + a / R) * jNormSq h + c / R * ρ.infNormSq h := by
  rw [jPow_one]
  have := mul_le_mul_of_nonneg_left (hE h) (inv_nonneg.mpr hR.le)
  have e : R⁻¹ * (a * jNormSq h + c * ρ.infNormSq h)
      = a / R * jNormSq h + c / R * ρ.infNormSq h := by ring
  linarith

/-- `Re⟨M g, F (M g)⟩ = J_1(B, g)`. -/
theorem re_jInner_mOp_resolvent_mOp (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (g : JVec ρ.Supp A) :
    (jInner (mOp R (ρ.varOp w) * g) (resolvent R (ρ.varOp w) * (mOp R (ρ.varOp w) * g))).re
      = jPow R (ρ.varOp w) 1 g := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  rw [← Matrix.mul_assoc (resolvent R (ρ.varOp w)), resolvent_mul_mOp hR hH, Matrix.one_mul, jPow,
    pow_one, re_jInner_comm]

/-- **The base of the Jensen replacement**: `‖g‖² ≤ (1 + a/R) ⟨g, F g⟩ + (c/R) ‖g‖∞²`, by the
weighted Cauchy–Schwarz inequality `‖g‖² = Re⟨g, F (M g)⟩ ≤ (ε/2) ⟨g, F g⟩ + (1/2ε) J_1(g)` at
`ε = 1 + a/R` and the energy bound. -/
theorem jNormSq_le_re_jInner_resolvent (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hc : 0 ≤ c)
    (hE : ∀ g : JVec ρ.Supp A, energy ρ w g ≤ a * jNormSq g + c * ρ.infNormSq g)
    (g : JVec ρ.Supp A) :
    jNormSq g ≤ (1 + a / R) * (jInner g (resolvent R (ρ.varOp w) * g)).re
      + c / R * ρ.infNormSq g := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  have hν : 1 ≤ 1 + a / R := by have := div_nonneg ha hR.le; linarith
  have hcR : 0 ≤ c / R := div_nonneg hc hR.le
  have hgg : jNormSq g = (jInner g (resolvent R (ρ.varOp w) * (mOp R (ρ.varOp w) * g))).re := by
    rw [← Matrix.mul_assoc, resolvent_mul_mOp hR hH, Matrix.one_mul, jInner_self,
      Complex.ofReal_re]
  have hY := two_mul_re_jInner_mul_le (Matrix.nonneg_iff_posSemidef.mpr
    (resolvent_posDef hR hH).posSemidef) g (mOp R (ρ.varOp w) * g) (lt_of_lt_of_le one_pos hν)
  rw [re_jInner_mOp_resolvent_mOp hR hw, ← hgg] at hY
  have hJ1 := jPow_one_le hR hE g
  have hinv : (1 + a / R)⁻¹ * (1 + a / R) = 1 := inv_mul_cancel₀ (by linarith)
  have hinv0 : 0 ≤ (1 + a / R)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv1 : (1 + a / R)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hν
  have k1 := mul_le_mul_of_nonneg_left hJ1 hinv0
  have k2 : (1 + a / R)⁻¹ * (c / R * ρ.infNormSq g) ≤ c / R * ρ.infNormSq g := by
    have h0 := ρ.infNormSq_nonneg g
    calc (1 + a / R)⁻¹ * (c / R * ρ.infNormSq g) ≤ 1 * (c / R * ρ.infNormSq g) :=
          mul_le_mul_of_nonneg_right hinv1 (by positivity)
      _ = c / R * ρ.infNormSq g := one_mul _
  have e : (1 + a / R)⁻¹ * ((1 + a / R) * jNormSq g + c / R * ρ.infNormSq g)
      = jNormSq g + (1 + a / R)⁻¹ * (c / R * ρ.infNormSq g) := by
    rw [mul_add, ← mul_assoc, hinv, one_mul]
  linarith

/-- **One step of the Jensen replacement** (gap d of the plan): from the energy bound
`E_B ≤ a ‖·‖² + c ‖·‖∞²` with `a ≥ 0`, each power of `F` loses at most the factor `1 + a/R`:
`⟨h, F^s h⟩ ≤ (1 + a/R) ⟨h, F^(s+1) h⟩ + (c/R) ‖h‖∞²`. For even `s = 2t` this is
`jNormSq_le_re_jInner_resolvent` at `g = F^t h`; for odd `s = 2t + 1` the form of `F` at
`F^t h = M y` is `J_1(y) ≤ (1 + a/R) ‖y‖² + (c/R) ‖y‖∞²` at `y = F^(t+1) h`. -/
theorem re_jInner_resolvent_pow_le_succ (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hc : 0 ≤ c)
    (hE : ∀ g : JVec ρ.Supp A, energy ρ w g ≤ a * jNormSq g + c * ρ.infNormSq g) (s : ℕ)
    (h : JVec ρ.Supp A) :
    (jInner h (resolvent R (ρ.varOp w) ^ s * h)).re
      ≤ (1 + a / R) * (jInner h (resolvent R (ρ.varOp w) ^ (s + 1) * h)).re
        + c / R * ρ.infNormSq h := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  have hcR : 0 ≤ c / R := div_nonneg hc hR.le
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [re_jInner_resolvent_pow_two_mul hR hw, re_jInner_resolvent_pow_two_mul_add_one hR hw]
    have h1 := jNormSq_le_re_jInner_resolvent hR hw ha hc hE (resolvent R (ρ.varOp w) ^ t * h)
    have hIg := infNormSq_resolvent_pow_mul_le hR hw t h
    have := mul_le_mul_of_nonneg_left hIg hcR
    linarith
  · rw [re_jInner_resolvent_pow_two_mul_add_one hR hw,
      show 2 * t + 1 + 1 = 2 * (t + 1) by ring, re_jInner_resolvent_pow_two_mul hR hw]
    have hgy : resolvent R (ρ.varOp w) ^ t * h
        = mOp R (ρ.varOp w) * (resolvent R (ρ.varOp w) ^ (t + 1) * h) := by
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (mOp R (ρ.varOp w)),
        mOp_mul_resolvent hR hH, Matrix.one_mul]
    rw [hgy, re_jInner_mOp_resolvent_mOp hR hw]
    have hJ1 := jPow_one_le hR hE (resolvent R (ρ.varOp w) ^ (t + 1) * h)
    have hIy := infNormSq_resolvent_pow_mul_le hR hw (t + 1) h
    have := mul_le_mul_of_nonneg_left hIy hcR
    linarith

/-- **The Jensen replacement, iterated** (gap d): with `ν₁ = 1 + a/R`,
`⟨h, F^s h⟩ ≤ ν₁^t ⟨h, F^(s+t) h⟩ + t ν₁^t (c/R) ‖h‖∞²`; at `s = 0` this is the notes'
`‖h‖² ≲ U₀^(k−1) ⟨h, F^(k−1) h⟩`. -/
theorem re_jInner_resolvent_pow_le_add (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hc : 0 ≤ c)
    (hE : ∀ g : JVec ρ.Supp A, energy ρ w g ≤ a * jNormSq g + c * ρ.infNormSq g) (s t : ℕ)
    (h : JVec ρ.Supp A) :
    (jInner h (resolvent R (ρ.varOp w) ^ s * h)).re
      ≤ (1 + a / R) ^ t * (jInner h (resolvent R (ρ.varOp w) ^ (s + t) * h)).re
        + t * (1 + a / R) ^ t * (c / R) * ρ.infNormSq h := by
  have hν : 1 ≤ 1 + a / R := by have := div_nonneg ha hR.le; linarith
  have hcR : 0 ≤ c / R := div_nonneg hc hR.le
  have hI := ρ.infNormSq_nonneg h
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := re_jInner_resolvent_pow_le_succ hR hw ha hc hE (s + t) h
    set ν := 1 + a / R with hνdef
    set P := ν ^ t with hP
    set x := (jInner h (resolvent R (ρ.varOp w) ^ (s + t + 1) * h)).re with hx
    have hp0 : 0 ≤ P := pow_nonneg (by linarith) t
    have hp1 : P ≤ P * ν := by nlinarith
    have k1 := mul_le_mul_of_nonneg_left hstep hp0
    have hJ : 0 ≤ c / R * ρ.infNormSq h := by positivity
    have k2 : ((t : ℝ) + 1) * P * (c / R) * ρ.infNormSq h
        ≤ ((t : ℝ) + 1) * (P * ν) * (c / R) * ρ.infNormSq h := by
      have : ((t : ℝ) + 1) * P ≤ ((t : ℝ) + 1) * (P * ν) :=
        mul_le_mul_of_nonneg_left hp1 (by positivity)
      have := mul_le_mul_of_nonneg_right this hcR
      exact mul_le_mul_of_nonneg_right this hI
    rw [show s + (t + 1) = s + t + 1 by ring, pow_succ ν t, ← hP, ← hx]
    push_cast
    have e1 : P * (ν * x + c / R * ρ.infNormSq h) = P * ν * x + P * (c / R) * ρ.infNormSq h := by
      ring
    have e2 : (t : ℝ) * P * (c / R) * ρ.infNormSq h + P * (c / R) * ρ.infNormSq h
        = ((t : ℝ) + 1) * P * (c / R) * ρ.infNormSq h := by ring
    linarith

end Jensen

/-! ## (11): one difference removes one resolvent power -/

section Eleven

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **The notes' `S_k(h)`** (p. 5), `∑ᵢ wᵢ ‖F^{k/2} Dᵢ h‖²`, written without half powers as
`∑ᵢ wᵢ Re⟨Dᵢ h, F^k Dᵢ h⟩` (`F = resolvent R (varOp w)`). -/
noncomputable def sPow (ρ : FinDist (ι → σ)) (R : ℝ) (w : ι → ℝ) (k : ℕ) (h : JVec ρ.Supp A) :
    ℝ :=
  ∑ i, w i * (jInner (ρ.condDiff i * h) (resolvent R (ρ.varOp w) ^ k * (ρ.condDiff i * h))).re

/-- **The recursion behind (11)**: `F Dᵢ = Dᵢ F − R⁻¹ F Aᵢ F` and the seminorm property of the
form of `F^k` give `S_{k+2}(h) ≤ 2 S_k(F h) + (2/R²) ∑ᵢ wᵢ ‖Aᵢ F h‖²`. -/
theorem sPow_add_two_le {ρ : FinDist (ι → σ)} {w : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hw : ∀ i, 0 ≤ w i) (k : ℕ) (h : JVec ρ.Supp A) :
    sPow ρ R w (k + 2) h ≤ 2 * sPow ρ R w k (resolvent R (ρ.varOp w) * h)
      + 2 / R ^ 2 * ∑ i, w i * jNormSq ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w)
          * (resolvent R (ρ.varOp w) * h)) := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  have hterm : ∀ i, (jInner (ρ.condDiff i * h)
        (resolvent R (ρ.varOp w) ^ (k + 2) * (ρ.condDiff i * h))).re
      ≤ 2 * (jInner (ρ.condDiff i * (resolvent R (ρ.varOp w) * h))
          (resolvent R (ρ.varOp w) ^ k * (ρ.condDiff i * (resolvent R (ρ.varOp w) * h)))).re
        + 2 / R ^ 2 * jNormSq ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w)
          * (resolvent R (ρ.varOp w) * h)) := by
    intro i
    have hcr := commutator_resolvent hR hH (ρ.condDiff i)
    have E : ρ.condDiff i * resolvent R (ρ.varOp w)
        = resolvent R (ρ.varOp w) * ρ.condDiff i
          + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (ρ.varOp w)
            * (ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * resolvent R (ρ.varOp w)) :=
      (sub_eq_iff_eq_add').mp hcr
    have hsplit : resolvent R (ρ.varOp w) * (ρ.condDiff i * h)
        = ρ.condDiff i * (resolvent R (ρ.varOp w) * h)
          - ((R⁻¹ : ℝ) : ℂ) • (resolvent R (ρ.varOp w)
            * ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w)
              * (resolvent R (ρ.varOp w) * h))) := by
      rw [← Matrix.mul_assoc (ρ.condDiff i), E, Matrix.add_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [← jInner_resolvent_mul_pow hR hw k (ρ.condDiff i * h), hsplit]
    refine (re_jInner_mul_sub_le (resolvent_pow_nonneg hR hH k) _ _).trans ?_
    rw [re_jInner_ofReal_smul_mul, jInner_resolvent_mul_pow hR hw k]
    have h1 := re_jInner_resolvent_pow_le hR hw (k + 2)
      ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * (resolvent R (ρ.varOp w) * h))
    have h2 : (R⁻¹) ^ 2 = 1 / R ^ 2 := by rw [inv_pow, one_div]
    rw [h2]
    have h3 : 0 ≤ 1 / R ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h1 h3
    have e : 2 / R ^ 2 * jNormSq ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w)
        * (resolvent R (ρ.varOp w) * h)) = 2 * (1 / R ^ 2 * jNormSq ((ρ.varOp w * ρ.condDiff i
          - ρ.condDiff i * ρ.varOp w) * (resolvent R (ρ.varOp w) * h))) := by ring
    linarith
  unfold sPow
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left (hterm i) (hw i)
  linarith

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
  {b d R a c : ℝ}

/-- `S_1` is the sum of S3's (11) at `k = 1`. -/
private lemma sPow_one_le (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (h : JVec μ.dist.Supp A) :
    sPow μ.dist R w 1 h ≤ 3 * R * jNormSq h
      + 16 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 * μ.dist.infNormSq h := by
  unfold sPow
  simp only [pow_one]
  exact sum_re_jInner_condDiff_resolvent_le hI hR h

/-- `S_2(h) ≤ 3R ⟨h, F h⟩ + …`: [Ta, Lemma 12, (22)] followed by [Ta, (21)] (Q2). -/
private lemma sPow_two_le (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (h : JVec μ.dist.Supp A) :
    sPow μ.dist R w 2 h ≤ 3 * R * (jInner h (resolvent R (μ.dist.varOp w) ^ 1 * h)).re
      + 32 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 * μ.dist.infNormSq h := by
  have hR0 : 0 < R := by linarith
  have hw := hI.weight_nonneg
  have e : sPow μ.dist R w 2 h = ∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w)
      * (μ.dist.condDiff i * h)) := by
    unfold sPow
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (2 : ℕ) = 2 * 1 by rfl, re_jInner_resolvent_pow_two_mul hR0 hw, pow_one]
  rw [e, pow_one]
  have h12 := Quadratic.sum_jNormSq_resolvent_condDiff_le hI hR h
  have h21 := Quadratic.energy_resolvent_le_re_jInner hw hR0 h
  linarith

/-- The arithmetic of one two-step of (11). -/
private lemma eleven_step_arith {S3 S1F Asum E x I IF C R ν T κ c : ℝ} {k : ℕ}
    (hR : 1 ≤ R) (hν : 1 ≤ ν) (hT0 : 0 ≤ T) (hx : 0 ≤ x) (hI : 0 ≤ I) (hIF0 : 0 ≤ IF)
    (hIF : IF ≤ I)
    (hκ : 2 * κ / R ^ 2 ≤ T) (hcT : c / R ^ 2 ≤ T) (hc0 : 0 ≤ c) (hsc : ν ^ (k + 1) ≤ R ^ 2)
    (hrec : S3 ≤ 2 * S1F + 2 / R ^ 2 * Asum)
    (hih : S1F ≤ C * R * x + 2 ^ k * (k + 1) * ν ^ k * T * IF)
    (hA : Asum ≤ 12 / 25 * E + κ * I)
    (hEx : E ≤ R * (ν ^ (k + 1) * x + (k + 1) * ν ^ (k + 1) * (c / R) * I)) :
    S3 ≤ (2 * C + 1) * R * x + 2 ^ (k + 2) * ((k + 2 : ℕ) + 1 : ℝ) * ν ^ (k + 2) * T * I := by
  have hR0 : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have h2R : 0 ≤ 2 / R ^ 2 := by positivity
  have hν0 : 0 ≤ ν := by linarith
  have hk0 : (0 : ℝ) ≤ k + 1 := by positivity
  have p1 : ν ^ (k + 1) ≤ ν ^ (k + 2) := pow_le_pow_right₀ hν (by omega)
  have p2 : ν ^ k ≤ ν ^ (k + 2) := pow_le_pow_right₀ hν (by omega)
  have p3 : 1 ≤ ν ^ (k + 2) := one_le_pow₀ hν
  have hνk1 : 0 ≤ ν ^ (k + 1) := by positivity
  set m := ν ^ (k + 2) * T * I with hm
  have hm0 : 0 ≤ m := by positivity
  set y := ν ^ (k + 1) / R * x with hy
  set z := (k + 1) * ν ^ (k + 1) * (c / R ^ 2) * I with hz
  have q1 : 2 / R ^ 2 * Asum ≤ 2 / R ^ 2 * (12 / 25 * E) + 2 / R ^ 2 * (κ * I) := by
    have := mul_le_mul_of_nonneg_left hA h2R
    rw [mul_add] at this
    exact this
  have q2 : 2 / R ^ 2 * (12 / 25 * E) ≤ 24 / 25 * y + 24 / 25 * z := by
    have h1 := mul_le_mul_of_nonneg_left hEx (by positivity : (0 : ℝ) ≤ 2 / R ^ 2 * (12 / 25))
    have e : 2 / R ^ 2 * (12 / 25) * (R * (ν ^ (k + 1) * x + (k + 1) * ν ^ (k + 1) * (c / R) * I))
        = 24 / 25 * y + 24 / 25 * z := by
      rw [hy, hz]
      field_simp
      ring
    have e2 : 2 / R ^ 2 * (12 / 25 * E) = 2 / R ^ 2 * (12 / 25) * E := by ring
    rw [e2]
    exact h1.trans e.le
  have q3 : y ≤ R * x := by
    have : ν ^ (k + 1) / R ≤ R := by
      rw [div_le_iff₀ hR0]; nlinarith
    exact mul_le_mul_of_nonneg_right this hx
  have q4 : z ≤ (k + 1) * m := by
    have h1 : ν ^ (k + 1) * (c / R ^ 2) ≤ ν ^ (k + 2) * T :=
      mul_le_mul p1 hcT (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hI
    have h3 := mul_le_mul_of_nonneg_left h2 hk0
    have e1 : z = (k + 1) * (ν ^ (k + 1) * (c / R ^ 2) * I) := by rw [hz]; ring
    have e2 : (k + 1) * m = (k + 1) * (ν ^ (k + 2) * T * I) := by rw [hm]
    rw [e1, e2]
    exact h3
  have q5 : 2 / R ^ 2 * (κ * I) ≤ m := by
    have e : 2 / R ^ 2 * (κ * I) = 2 * κ / R ^ 2 * I := by ring
    rw [e, hm]
    have : 2 * κ / R ^ 2 ≤ ν ^ (k + 2) * T := hκ.trans (le_mul_of_one_le_left hT0 p3)
    exact mul_le_mul_of_nonneg_right this hI
  have q6 : 2 * ((2 : ℝ) ^ k * (k + 1) * ν ^ k * T * IF) ≤ 2 ^ (k + 1) * (k + 1) * m := by
    have h1 : ν ^ k * T * IF ≤ ν ^ (k + 2) * T * I := by
      have := mul_le_mul (mul_le_mul_of_nonneg_right p2 hT0) hIF hIF0 (by positivity)
      exact this
    have h2 : (0 : ℝ) ≤ 2 * (2 ^ k * (k + 1)) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have e1 : 2 * ((2 : ℝ) ^ k * (k + 1) * ν ^ k * T * IF)
        = 2 * (2 ^ k * (k + 1)) * (ν ^ k * T * IF) := by ring
    have e2 : (2 : ℝ) ^ (k + 1) * (k + 1) * m = 2 * (2 ^ k * (k + 1)) * (ν ^ (k + 2) * T * I) := by
      rw [hm, pow_succ]; ring
    rw [e1, e2]
    exact h3
  have q7 : (2 : ℝ) ^ (k + 1) * (k + 1) + (k + 1) + 1 ≤ 2 ^ (k + 2) * ((k + 2 : ℕ) + 1 : ℝ) := by
    have h2k : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    have e : (2 : ℝ) ^ (k + 2) * ((k + 2 : ℕ) + 1 : ℝ) = 2 ^ (k + 1) * (2 * k + 6) := by
      push_cast; rw [pow_succ]; ring
    rw [e]
    nlinarith
  have q8 := mul_le_mul_of_nonneg_right q7 hm0
  have e3 : 2 * (C * R * x + 2 ^ k * (k + 1) * ν ^ k * T * IF)
      = 2 * C * R * x + 2 * ((2 : ℝ) ^ k * (k + 1) * ν ^ k * T * IF) := by ring
  have e4 : (2 * C + 1) * R * x = 2 * C * R * x + R * x := by ring
  have e5 : ((2 : ℝ) ^ (k + 1) * (k + 1) + (k + 1) + 1) * m
      = 2 ^ (k + 1) * (k + 1) * m + (k + 1) * m + m := by ring
  have e6 : 2 ^ (k + 2) * ((k + 2 : ℕ) + 1 : ℝ) * ν ^ (k + 2) * T * I
      = 2 ^ (k + 2) * ((k + 2 : ℕ) + 1 : ℝ) * m := by rw [hm]; ring
  have hih2 := mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 2)
  have hRx : 0 ≤ R * x := mul_nonneg hR0.le hx
  have hkm : 0 ≤ (k + 1 : ℝ) * m := mul_nonneg hk0 hm0
  rw [e4, e6]
  linarith

/-- **(11) in the index form `S_{k+1}`**, under the energy bound `E ≤ a ‖·‖² + c ‖·‖∞²` and the
scale condition `ν₁^(k−1) ≤ R²` with `ν₁ = 1 + a/R`:
`S_{k+1}(h) ≤ (2^(⌊k/2⌋+2) − 1) R ⟨h, F^k h⟩ + 2^k (k+1) ν₁^k ((32 p² W³ b + c)/R²) ‖h‖∞²`. -/
theorem sPow_succ_le (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R) (ha : 0 ≤ a)
    (hc : 0 ≤ c)
    (hE : ∀ g : JVec μ.dist.Supp A, energy μ.dist w g ≤ a * jNormSq g + c * μ.dist.infNormSq g)
    (k : ℕ) (hscale : (1 + a / R) ^ (k - 1) ≤ R ^ 2) (h : JVec μ.dist.Supp A) :
    sPow μ.dist R w (k + 1) h
      ≤ (2 ^ (k / 2 + 2) - 1) * R * (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
        + 2 ^ k * (k + 1) * (1 + a / R) ^ k
          * ((32 * μ.p ^ 2 * wmax ^ 3 * b + c) / R ^ 2) * μ.dist.infNormSq h := by
  have hR0 : 0 < R := by linarith
  have hw := hI.weight_nonneg
  have hb0 := hI.b_nonneg
  have hW0 := hI.wmax_nonneg
  have hp0 := μ.p_pos
  have hν : 1 ≤ 1 + a / R := by have := div_nonneg ha hR0.le; linarith
  set ν := 1 + a / R with hνdef
  set T := (32 * μ.p ^ 2 * wmax ^ 3 * b + c) / R ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have hκT : 32 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 ≤ T := by
    rw [hT]; gcongr; linarith
  have hcT : c / R ^ 2 ≤ T := by
    rw [hT]; gcongr; have : 0 ≤ 32 * μ.p ^ 2 * wmax ^ 3 * b := by positivity
    linarith
  -- the statement, proved two steps at a time
  let P : ℕ → Prop := fun k => (1 + a / R) ^ (k - 1) ≤ R ^ 2 → ∀ h : JVec μ.dist.Supp A,
    sPow μ.dist R w (k + 1) h
      ≤ (2 ^ (k / 2 + 2) - 1) * R * (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
        + 2 ^ k * (k + 1) * ν ^ k * T * μ.dist.infNormSq h
  have base0 : P 0 := by
    intro _ h
    have h1 := sPow_one_le hI hR h
    have hI0 := μ.dist.infNormSq_nonneg h
    norm_num
    rw [jInner_self, Complex.ofReal_re]
    have : 16 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 ≤ T := by
      refine le_trans ?_ hκT
      gcongr; norm_num
    nlinarith
  have base1 : P 1 := by
    intro _ h
    have h1 := sPow_two_le hI hR h
    have hI0 := μ.dist.infNormSq_nonneg h
    simp only [pow_one] at h1
    norm_num
    have : 32 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 ≤ 2 * 2 * ν * T := by
      refine le_trans hκT ?_
      nlinarith
    nlinarith
  have step : ∀ k, P k → P (k + 2) := by
    intro k ih hsc h
    have hsc' : (1 + a / R) ^ (k - 1) ≤ R ^ 2 :=
      le_trans (pow_le_pow_right₀ hν (by omega)) hsc
    have hsc2 : ν ^ (k + 1) ≤ R ^ 2 := by
      have : k + 2 - 1 = k + 1 := by omega
      rw [this] at hsc; exact hsc
    have hrec := sPow_add_two_le hR0 hw (k + 1) h
    have hih := ih hsc' (resolvent R (μ.dist.varOp w) * h)
    rw [jInner_resolvent_mul_pow hR0 hw k] at hih
    have hinf : μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * h) ≤ μ.dist.infNormSq h :=
      FinDist.infNormSq_resolvent_mul_le hR0 hw h
    have h15 := Quadratic.sum_jNormSq_varOp_comm_condDiff_le hI (resolvent R (μ.dist.varOp w) * h)
    have hE21 := Quadratic.energy_resolvent_le_re_jInner hw hR0 h
    have hJ := re_jInner_resolvent_pow_le_add hR0 hw ha hc hE 1 (k + 1) h
    rw [pow_one, show 1 + (k + 1) = k + 2 by ring] at hJ
    have hx0 := re_jInner_resolvent_pow_nonneg hR0 hw (k + 2) h
    have hI0 := μ.dist.infNormSq_nonneg h
    have hE0 := energy_nonneg μ.dist hw (resolvent R (μ.dist.varOp w) * h)
    have hpd0 : 0 ≤ μ.p * d := mul_nonneg hp0.le hI.d_nonneg
    have hpd : 3 * (μ.p * d) ^ 2 ≤ 12 / 25 := by
      have := pow_le_pow_left₀ hpd0 hI.p_mul_d_le 2
      norm_num at this ⊢; linarith
    have hIF := mul_le_mul_of_nonneg_left hinf
      (by positivity : (0 : ℝ) ≤ 16 * μ.p ^ 2 * wmax ^ 3 * b)
    have hA : ∑ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
          - μ.dist.condDiff i * μ.dist.varOp w) * (resolvent R (μ.dist.varOp w) * h))
        ≤ 12 / 25 * energy μ.dist w (resolvent R (μ.dist.varOp w) * h)
          + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq h := by
      have := mul_le_mul_of_nonneg_right hpd hE0
      linarith
    have hEx : energy μ.dist w (resolvent R (μ.dist.varOp w) * h)
        ≤ R * (ν ^ (k + 1) * (jInner h (resolvent R (μ.dist.varOp w) ^ (k + 2) * h)).re
          + (k + 1) * ν ^ (k + 1) * (c / R) * μ.dist.infNormSq h) := by
      have := mul_le_mul_of_nonneg_left hJ hR0.le
      push_cast at this
      linarith
    have hCk : (2 : ℝ) ^ ((k + 2) / 2 + 2) - 1 = 2 * ((2 : ℝ) ^ (k / 2 + 2) - 1) + 1 := by
      rw [show (k + 2) / 2 + 2 = (k / 2 + 2) + 1 by omega, pow_succ]; ring
    rw [hCk, show k + 2 + 1 = k + 1 + 2 by ring]
    exact eleven_step_arith hR hν hT0 hx0 hI0 (μ.dist.infNormSq_nonneg _) hinf (by
      rw [hT]; gcongr; linarith) hcT hc hsc2 hrec hih hA hEx
  have hall : ∀ k, P k ∧ P (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨base0, base1⟩
    | succ k ih => exact ⟨ih.2, step k ih.1⟩
  exact (hall k).1 hscale h

end Eleven

/-! ## (10): comparing consecutive powers -/

section TenAux

variable {X : Type} [Fintype X] [DecidableEq X]

private lemma jInner_add_right_aux (f g h : JVec X A) :
    jInner f (g + h) = jInner f g + jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_add, Matrix.trace_add]

private lemma jInner_sub_right_aux (f g h : JVec X A) :
    jInner f (g - h) = jInner f g - jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_sub, Matrix.trace_sub]

private lemma jInner_smul_right_aux (c : ℂ) (f g : JVec X A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma jInner_sum_right_aux {κ : Type} (s : Finset κ) (f : JVec X A) (g : κ → JVec X A) :
    jInner f (∑ k ∈ s, g k) = ∑ k ∈ s, jInner f (g k) := by
  simp only [jInner_eq_trace, Matrix.mul_sum, Matrix.trace_sum]

private lemma re_jInner_neg_right_aux (f g : JVec X A) :
    (jInner f (-g)).re = -(jInner f g).re := by
  simp only [jInner_eq_trace, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

/-- `M x = x + R⁻¹ (B x)`. -/
theorem mOp_mul_eq (R : ℝ) (H : Matrix X X ℂ) (x : JVec X A) :
    mOp R H * x = x + ((R⁻¹ : ℝ) : ℂ) • (H * x) := by
  rw [mOp, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

end TenAux

/-- **The degree tail** `τ = (a + 1 + 2W²) · 2Wb'`, `a = 2Λ + 2pW`: S3's bound
`‖B h‖² ≤ (a + 1)² ‖h‖² + τ ‖h‖∞²` (`jNormSq_varOp_mul_le_of_degreeBound`). -/
noncomputable def degTail (p wmax b' Λ : ℝ) : ℝ :=
  (2 * Λ + 2 * p * wmax + 1 + 2 * wmax ^ 2) * (2 * wmax * b')

/-- **The growth factor of the tails** `Θ = ν² (2 + 8W²)`: one factor `M` gives
`‖M h‖² ≤ ν² ‖h‖² + 3τ ‖h‖∞²` (`jNormSq_mOp_mul_le`, with the degree tail `τ`) and multiplies
`‖·‖∞²` by at most `2 + 8W²`. -/
noncomputable def powTheta (ν wmax : ℝ) : ℝ := ν ^ 2 * (2 + 8 * wmax ^ 2)

/-- **The tail constant of (10)**, `Z = (128 W + 3a + 1) τ + 2κ` with `a = 2Λ + 2pW`,
`τ = degTail p W b' Λ` and `κ = 16 p² W³ b` (the tail of [Ta, (15)],
`Quadratic.sum_jNormSq_varOp_comm_condDiff_le`). -/
noncomputable def powZ (p wmax b' Λ b : ℝ) : ℝ :=
  (128 * wmax + 3 * (2 * Λ + 2 * p * wmax) + 1) * degTail p wmax b' Λ
    + 2 * (16 * p ^ 2 * wmax ^ 3 * b)

/-- **The tail of (10) at `k`**: `(k + 1)² 2^(k+1) Z Θ^(k+1)`. -/
noncomputable def tenTail (p wmax b' Λ b ν : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ 2 * 2 ^ (k + 1) * powZ p wmax b' Λ b * powTheta ν wmax ^ (k + 1)

section Ten

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G'] {b' Λ b d R ν : ℝ}

theorem degTail_nonneg (hD : DegreeBound μ w wmax G' b' Λ) :
    0 ≤ degTail μ.p wmax b' Λ := by
  have := hD.occ_nonneg; have := hD.wmax_nonneg; have := hD.b_nonneg; have := μ.p_pos
  unfold degTail; positivity

/-- `c = 2Wb' ≤ τ`. -/
theorem le_degTail (hD : DegreeBound μ w wmax G' b' Λ) :
    2 * wmax * b' ≤ degTail μ.p wmax b' Λ := by
  have := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hb := hD.b_nonneg; have := μ.p_pos
  unfold degTail
  have h1 : 1 ≤ 2 * Λ + 2 * μ.p * wmax + 1 + 2 * wmax ^ 2 := by nlinarith
  have h2 : 0 ≤ 2 * wmax * b' := by positivity
  nlinarith

theorem one_le_powTheta (hν : 1 ≤ ν) : 1 ≤ powTheta ν wmax := by
  unfold powTheta
  have h1 : 1 ≤ ν ^ 2 := one_le_pow₀ hν
  have h2 : (1 : ℝ) ≤ 2 + 8 * wmax ^ 2 := by nlinarith [sq_nonneg wmax]
  nlinarith

theorem sq_le_powTheta (ν wmax : ℝ) : ν ^ 2 ≤ powTheta ν wmax := by
  unfold powTheta
  have h1 : 0 ≤ ν ^ 2 := sq_nonneg ν
  have h2 : (1 : ℝ) ≤ 2 + 8 * wmax ^ 2 := by nlinarith [sq_nonneg wmax]
  nlinarith

theorem sigma_le_powTheta (hν : 1 ≤ ν) : 2 + 8 * wmax ^ 2 ≤ powTheta ν wmax := by
  unfold powTheta
  have h1 : 1 ≤ ν ^ 2 := one_le_pow₀ hν
  have h2 : (0 : ℝ) ≤ 2 + 8 * wmax ^ 2 := by positivity
  nlinarith

theorem powZ_nonneg (hD : DegreeBound μ w wmax G' b' Λ) (hb : 0 ≤ b) :
    0 ≤ powZ μ.p wmax b' Λ b := by
  have := hD.occ_nonneg; have := hD.wmax_nonneg; have := μ.p_pos
  have := degTail_nonneg hD
  unfold powZ; positivity

/-- `‖M h‖² = ‖h‖² + 2R⁻¹ E(h) + R⁻² ‖B h‖²`. -/
theorem jNormSq_mOp_mul_eq (ρ : FinDist (ι → Bool)) (w : ι → ℝ) (R : ℝ) (x : JVec ρ.Supp A) :
    jNormSq (mOp R (ρ.varOp w) * x)
      = jNormSq x + 2 * R⁻¹ * energy ρ w x + R⁻¹ ^ 2 * jNormSq (ρ.varOp w * x) := by
  rw [mOp_mul_eq, jNormSq_add_eq, jNormSq_smul, Complex.normSq_ofReal, jInner_smul_right_aux,
    Complex.re_ofReal_mul, ← energy_eq]
  ring

/-- **One factor `M` on `‖·‖²`**: under a degree bound, for `R ≥ 1` and
`ν ≥ 1 + (a + 1)/R` (`a = 2Λ + 2pW`), `‖M h‖² ≤ ν² ‖h‖² + 3τ ‖h‖∞²`. -/
theorem jNormSq_mOp_mul_le (hD : DegreeBound μ w wmax G' b' Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (x : JVec μ.dist.Supp A) :
    jNormSq (mOp R (μ.dist.varOp w) * x)
      ≤ ν ^ 2 * jNormSq x + 3 * degTail μ.p wmax b' Λ * μ.dist.infNormSq x := by
  rw [jNormSq_mOp_mul_eq]
  have hE := energy_le_of_degreeBound hD x
  have hB := jNormSq_varOp_mul_le_of_degreeBound hD x
  have hτ := le_degTail hD
  have hτ0 := degTail_nonneg hD
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hb := hD.b_nonneg
  have hp := μ.p_pos
  have hR0 : 0 < R := by linarith
  set r := R⁻¹ with hr
  have hr0 : 0 ≤ r := inv_nonneg.mpr hR0.le
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hR
  set a := 2 * Λ + 2 * μ.p * wmax with ha
  have ha0 : 0 ≤ a := by positivity
  have hν' : 1 + (a + 1) * r ≤ ν := by rw [hr, ← div_eq_mul_inv]; exact hν
  have hBτ : (a + 1) * (2 * wmax * b') + 2 * wmax ^ 2 * (2 * wmax * b')
      = degTail μ.p wmax b' Λ := by rw [degTail]; ring
  rw [hBτ] at hB
  set N := jNormSq x
  set I := μ.dist.infNormSq x
  have hN : 0 ≤ N := jNormSq_nonneg x
  have hI : 0 ≤ I := μ.dist.infNormSq_nonneg x
  have hνsq : (1 + (a + 1) * r) ^ 2 ≤ ν ^ 2 :=
    pow_le_pow_left₀ (by positivity) hν' 2
  have k1 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * r)
  have k2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ r ^ 2)
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have k3 : r ^ 2 * (degTail μ.p wmax b' Λ * I) ≤ degTail μ.p wmax b' Λ * I := by
    have : 0 ≤ degTail μ.p wmax b' Λ * I := by positivity
    nlinarith
  have k4 : 2 * r * (2 * wmax * b' * I) ≤ 2 * (degTail μ.p wmax b' Λ * I) := by
    have : 2 * wmax * b' * I ≤ degTail μ.p wmax b' Λ * I := mul_le_mul_of_nonneg_right hτ hI
    have : 0 ≤ 2 * wmax * b' * I := by positivity
    nlinarith
  have k5 : (1 + 2 * r * a + r ^ 2 * (a + 1) ^ 2) * N ≤ ν ^ 2 * N := by
    have : 1 + 2 * r * a + r ^ 2 * (a + 1) ^ 2 ≤ (1 + (a + 1) * r) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (this.trans hνsq) hN
  nlinarith

/-- **One factor `M` on `‖·‖∞²`**: `‖M h‖∞² ≤ (2 + 8W²) ‖h‖∞²` for `R ≥ 1`. -/
theorem infNormSq_mOp_mul_le (ρ : FinDist (ι → Bool)) (hw : ∀ j, 0 ≤ w j)
    (hW : ∑ j, w j ≤ wmax) (hR : 1 ≤ R) (x : JVec ρ.Supp A) :
    ρ.infNormSq (mOp R (ρ.varOp w) * x) ≤ (2 + 8 * wmax ^ 2) * ρ.infNormSq x := by
  rw [mOp_mul_eq]
  have h1 := infNormSq_add_le_two ρ x (((R⁻¹ : ℝ) : ℂ) • (ρ.varOp w * x))
  have h2 := infNormSq_smul_le ρ ((R⁻¹ : ℝ) : ℂ) (ρ.varOp w * x)
  have h3 := infNormSq_varOp_mul_le ρ hw hW x
  rw [Complex.normSq_ofReal] at h2
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hr1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hI := ρ.infNormSq_nonneg x
  have hIB := ρ.infNormSq_nonneg (ρ.varOp w * x)
  have hrr : R⁻¹ * R⁻¹ ≤ 1 := by nlinarith
  have k1 : R⁻¹ * R⁻¹ * ρ.infNormSq (ρ.varOp w * x) ≤ ρ.infNormSq (ρ.varOp w * x) := by
    nlinarith
  nlinarith

/-- **Powers of `M` on `‖·‖∞²`**: `‖M^t h‖∞² ≤ (2 + 8W²)^t ‖h‖∞²`. -/
theorem infNormSq_mOp_pow_mul_le (ρ : FinDist (ι → Bool)) (hw : ∀ j, 0 ≤ w j)
    (hW : ∑ j, w j ≤ wmax) (hR : 1 ≤ R) (t : ℕ) (x : JVec ρ.Supp A) :
    ρ.infNormSq (mOp R (ρ.varOp w) ^ t * x) ≤ (2 + 8 * wmax ^ 2) ^ t * ρ.infNormSq x := by
  induction t with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, one_mul]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_assoc, pow_succ', mul_assoc]
    exact (infNormSq_mOp_mul_le ρ hw hW hR _).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

/-- **Powers of `M` on `‖·‖²`**: `‖M^t h‖² ≤ ν^(2t) ‖h‖² + 3τ t Θ^t ‖h‖∞²`. -/
theorem jNormSq_mOp_pow_mul_le (hD : DegreeBound μ w wmax G' b' Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (t : ℕ) (x : JVec μ.dist.Supp A) :
    jNormSq (mOp R (μ.dist.varOp w) ^ t * x)
      ≤ ν ^ (2 * t) * jNormSq x
        + 3 * degTail μ.p wmax b' Λ * t * powTheta ν wmax ^ t * μ.dist.infNormSq x := by
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := μ.p_pos
  have hR0 : 0 < R := by linarith
  have hν1 : 1 ≤ ν := by
    have : 0 ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by positivity
    linarith
  have hτ0 := degTail_nonneg hD
  have hI := μ.dist.infNormSq_nonneg x
  have hΘ1 := one_le_powTheta (wmax := wmax) hν1
  have hνΘ := sq_le_powTheta ν wmax
  have hσΘ := sigma_le_powTheta (wmax := wmax) hν1
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Matrix.mul_assoc]
    have h1 := jNormSq_mOp_mul_le hD hR hν (mOp R (μ.dist.varOp w) ^ t * x)
    have h2 := infNormSq_mOp_pow_mul_le μ.dist hD.weight_nonneg hD.sum_weight_le hR t x
    set Θ := powTheta ν wmax
    set σ := 2 + 8 * wmax ^ 2
    set τ := degTail μ.p wmax b' Λ
    have hσt : σ ^ t ≤ Θ ^ t := pow_le_pow_left₀ (by positivity) hσΘ t
    have hΘt : Θ ^ t ≤ Θ ^ (t + 1) := pow_le_pow_right₀ hΘ1 (by omega)
    have hΘ0 : 0 ≤ Θ ^ t := by positivity
    have e1 : ν ^ (2 * (t + 1)) = ν ^ 2 * ν ^ (2 * t) := by ring
    have e2 : Θ ^ (t + 1) = Θ ^ t * Θ := pow_succ Θ t
    have k1 := mul_le_mul_of_nonneg_left ih (sq_nonneg ν)
    have k2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * τ)
    have k3 : ν ^ 2 * (3 * τ * t * Θ ^ t * μ.dist.infNormSq x)
        ≤ 3 * τ * t * Θ ^ (t + 1) * μ.dist.infNormSq x := by
      rw [e2]
      have : 0 ≤ 3 * τ * t * Θ ^ t * μ.dist.infNormSq x := by positivity
      have h := mul_le_mul_of_nonneg_left hνΘ this
      nlinarith
    have k4 : 3 * τ * (σ ^ t * μ.dist.infNormSq x) ≤ 3 * τ * Θ ^ (t + 1) * μ.dist.infNormSq x := by
      have : σ ^ t ≤ Θ ^ (t + 1) := hσt.trans hΘt
      have := mul_le_mul_of_nonneg_right this hI
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * τ)
      nlinarith
    rw [e1]
    push_cast
    nlinarith

/-- **The commutator of a power**: `eₜ = Mᵗ Dᵢ h − Dᵢ Mᵗ h` satisfies
`e_{t+1} = M eₜ + R⁻¹ Aᵢ Mᵗ h` with `Aᵢ = B Dᵢ − Dᵢ B`. -/
theorem mOp_pow_succ_comm {X : Type} [Fintype X] [DecidableEq X] (R : ℝ)
    (H C : Matrix X X ℂ) (t : ℕ) (h : JVec X A) :
    mOp R H ^ (t + 1) * (C * h) - C * (mOp R H ^ (t + 1) * h)
      = mOp R H * (mOp R H ^ t * (C * h) - C * (mOp R H ^ t * h))
        + ((R⁻¹ : ℝ) : ℂ) • ((H * C - C * H) * (mOp R H ^ t * h)) := by
  rw [← Matrix.smul_mul, ← mOp_comm, pow_succ']
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **The sup norm of the commutator**: `‖Mᵗ Dᵢ h − Dᵢ Mᵗ h‖∞² ≤ 16 (2 + 8W²)ᵗ ‖h‖∞²`. -/
theorem infNormSq_commErr_le (ρ : FinDist (ι → Bool)) (hw : ∀ j, 0 ≤ w j)
    (hW : ∑ j, w j ≤ wmax) (hR : 1 ≤ R) (i : ι) (t : ℕ) (h : JVec ρ.Supp A) :
    ρ.infNormSq (mOp R (ρ.varOp w) ^ t * (ρ.condDiff i * h)
        - ρ.condDiff i * (mOp R (ρ.varOp w) ^ t * h))
      ≤ 16 * (2 + 8 * wmax ^ 2) ^ t * ρ.infNormSq h := by
  have h1 := infNormSq_sub_le_two ρ (mOp R (ρ.varOp w) ^ t * (ρ.condDiff i * h))
    (ρ.condDiff i * (mOp R (ρ.varOp w) ^ t * h))
  have h2 := infNormSq_mOp_pow_mul_le ρ hw hW hR t (ρ.condDiff i * h)
  have h3 := ρ.infNormSq_condDiff_mul_le i h
  have h4 := ρ.infNormSq_condDiff_mul_le i (mOp R (ρ.varOp w) ^ t * h)
  have h5 := infNormSq_mOp_pow_mul_le ρ hw hW hR t h
  have hσ : (0 : ℝ) ≤ (2 + 8 * wmax ^ 2) ^ t := by positivity
  have k1 := mul_le_mul_of_nonneg_left h3 hσ
  nlinarith

/-- `∑ᵢ wᵢ ‖Aᵢ g‖² ≤ (12/25) E(g) + 16 p² W³ b ‖g‖∞²`: [Ta, (15)] with `p d ≤ 2/5`. -/
theorem sum_jNormSq_comm_le (hI : InteractionBound μ w wmax G b d) (g : JVec μ.dist.Supp A) :
    ∑ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
        - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ 12 / 25 * energy μ.dist w g + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq g := by
  have h15 := Quadratic.sum_jNormSq_varOp_comm_condDiff_le hI g
  have hpd0 : 0 ≤ μ.p * d := mul_nonneg μ.p_pos.le hI.d_nonneg
  have hpd : 3 * (μ.p * d) ^ 2 ≤ 12 / 25 := by
    have := pow_le_pow_left₀ hpd0 hI.p_mul_d_le 2
    norm_num at this ⊢; linarith
  have := mul_le_mul_of_nonneg_right hpd (energy_nonneg μ.dist hI.weight_nonneg g)
  linarith

private lemma ten_err_arith {X0 X1 N I SI SA E' NM IM a c τ κ W ν R σ Θ Z : ℝ} {t : ℕ}
    (hR : 1 ≤ R) (hν : 1 ≤ ν) (ha : 0 ≤ a) (hc : 0 ≤ c) (hcτ : c ≤ τ) (hκ : 0 ≤ κ)
    (hW : 0 ≤ W) (hN : 0 ≤ N) (hI : 0 ≤ I) (hσ : 1 ≤ σ) (hΘ : Θ = ν ^ 2 * σ)
    (hZ : Z = (128 * W + 3 * a + 1) * τ + 2 * κ)
    (h1 : X1 ≤ 2 * (ν ^ 2 * X0 + 3 * τ * SI) + 2 * (R⁻¹ ^ 2 * SA))
    (h2 : SI ≤ W * (16 * σ ^ t * I))
    (h3 : SA ≤ 12 / 25 * E' + κ * IM)
    (h4 : E' ≤ a * NM + c * IM)
    (h5 : NM ≤ ν ^ (2 * t) * N + 3 * τ * t * Θ ^ t * I)
    (h6 : IM ≤ σ ^ t * I)
    (ih : ν ^ 2 * X0 ≤ t * 2 ^ t * a * ν ^ (2 * t) * R⁻¹ ^ 2 * N
      + ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ t * Z * Θ ^ t * I) :
    ν ^ 2 * X1 ≤ ((t + 1 : ℕ) : ℝ) * 2 ^ (t + 1) * a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N
      + ν ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2 * 2 ^ (t + 1) * Z * Θ ^ (t + 1) * I := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hr1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hr2 : R⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  have hr20 : 0 ≤ R⁻¹ ^ 2 := by positivity
  have hτ : 0 ≤ τ := hc.trans hcτ
  have hν2 : 0 ≤ ν ^ 2 := sq_nonneg ν
  have hσ0 : 0 ≤ σ := by linarith
  have hΘ1 : 1 ≤ Θ := by rw [hΘ]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hν) hσ
  have hνΘ : ν ^ 2 ≤ Θ := by rw [hΘ]; exact le_mul_of_one_le_right hν2 hσ
  have hσΘ : σ ≤ Θ := by rw [hΘ]; exact le_mul_of_one_le_left hσ0 (one_le_pow₀ hν)
  have hσt : σ ^ t ≤ Θ ^ t := pow_le_pow_left₀ hσ0 hσΘ t
  have hΘt0 : 0 ≤ Θ ^ t := by positivity
  have hσt0 : 0 ≤ σ ^ t := by positivity
  have hΘs : Θ ^ (t + 1) = Θ ^ t * Θ := pow_succ Θ t
  have hΘt1 : Θ ^ t ≤ Θ ^ (t + 1) := pow_le_pow_right₀ hΘ1 (by omega)
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hνt : 0 ≤ ν ^ (2 * t) := by positivity
  have hIM : IM ≤ Θ ^ t * I := h6.trans (mul_le_mul_of_nonneg_right hσt hI)
  -- the three pieces of `ν² X1`
  set q := ν ^ 2 * (Θ ^ t * I) with hq
  have hq0 : 0 ≤ q := by positivity
  have p1 : 2 * ν ^ 2 * (ν ^ 2 * X0) ≤ t * 2 ^ (t + 1) * a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N
      + ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ (t + 1) * Z * Θ ^ (t + 1) * I := by
    have k := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 2 * ν ^ 2)
    have e1 : 2 * ν ^ 2 * (t * 2 ^ t * a * ν ^ (2 * t) * R⁻¹ ^ 2 * N)
        = t * 2 ^ (t + 1) * a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N := by ring
    have e2 : 2 * ν ^ 2 * (ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ t * Z * Θ ^ t * I)
        = ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ (t + 1) * Z * I * (ν ^ 2 * Θ ^ t) := by ring
    have e3 : ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ (t + 1) * Z * Θ ^ (t + 1) * I
        = ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ (t + 1) * Z * I * (Θ ^ t * Θ) := by rw [hΘs]; ring
    have k2 : ν ^ 2 * Θ ^ t ≤ Θ ^ t * Θ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hνΘ hΘt0
    have k3 := mul_le_mul_of_nonneg_left k2
      (by positivity : (0 : ℝ) ≤ ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ (t + 1) * Z * I)
    rw [mul_add, e1, e2] at k
    rw [e3]
    linarith
  have p2 : ν ^ 2 * (6 * τ * SI) ≤ 96 * W * τ * q := by
    have k := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ν ^ 2 * (6 * τ))
    have k2 : W * (16 * σ ^ t * I) ≤ W * (16 * Θ ^ t * I) := by gcongr
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ ν ^ 2 * (6 * τ))
    have e : ν ^ 2 * (6 * τ) * (W * (16 * Θ ^ t * I)) = 96 * W * τ * q := by rw [hq]; ring
    have e2 : ν ^ 2 * (6 * τ * SI) = ν ^ 2 * (6 * τ) * SI := by ring
    linarith
  have p3 : ν ^ 2 * (2 * (R⁻¹ ^ 2 * SA))
      ≤ a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N + (3 * a * τ * t + c + 2 * κ) * q := by
    have hSA : SA ≤ 12 / 25 * a * (ν ^ (2 * t) * N) + (12 / 25 * a * (3 * τ * t)
        + 12 / 25 * c + κ) * (Θ ^ t * I) := by
      have k1 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 12 / 25 * a)
      have k2 := mul_le_mul_of_nonneg_left hIM (by positivity : (0 : ℝ) ≤ 12 / 25 * c + κ)
      have k3 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 12 / 25)
      have k4 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 12 / 25 * c + κ)
      linarith
    have k := mul_le_mul_of_nonneg_left hSA (by positivity : (0 : ℝ) ≤ 2 * ν ^ 2 * R⁻¹ ^ 2)
    have e1 : ν ^ 2 * (2 * (R⁻¹ ^ 2 * SA)) = 2 * ν ^ 2 * R⁻¹ ^ 2 * SA := by ring
    have e2 : 2 * ν ^ 2 * R⁻¹ ^ 2 * (12 / 25 * a * (ν ^ (2 * t) * N) + (12 / 25 * a * (3 * τ * t)
        + 12 / 25 * c + κ) * (Θ ^ t * I))
        = 24 / 25 * (a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N)
          + R⁻¹ ^ 2 * ((72 / 25 * a * τ * t + 24 / 25 * c + 2 * κ) * q) := by rw [hq]; ring
    have hAN : 0 ≤ a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N := by positivity
    have hB : 0 ≤ (72 / 25 * a * τ * t + 24 / 25 * c + 2 * κ) * q := by positivity
    have k2 : R⁻¹ ^ 2 * ((72 / 25 * a * τ * t + 24 / 25 * c + 2 * κ) * q)
        ≤ (72 / 25 * a * τ * t + 24 / 25 * c + 2 * κ) * q := by
      have := mul_le_mul_of_nonneg_right hr2 hB
      linarith
    have k3 : (72 / 25 * a * τ * t + 24 / 25 * c + 2 * κ) * q
        ≤ (3 * a * τ * t + c + 2 * κ) * q := by
      have : (72 / 25 * a * τ * t + 24 / 25 * c + 2 * κ) ≤ (3 * a * τ * t + c + 2 * κ) := by
        have : 0 ≤ a * τ * t := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right this hq0
    rw [e1]
    linarith
  -- the coefficients
  have c1 : (3 * a * τ * t + c + 2 * κ) + 96 * W * τ ≤ ((t : ℝ) + 1) * Z := by
    rw [hZ]
    have : 0 ≤ (t : ℝ) * ((128 * W + 1) * τ + 2 * κ) := by positivity
    have : 0 ≤ 32 * W * τ := by positivity
    have : 0 ≤ 3 * a * τ := by positivity
    have : (t : ℝ) * (3 * a * τ) ≤ (t : ℝ) * ((128 * W + 3 * a + 1) * τ + 2 * κ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ (128 * W + 1) * τ + 2 * κ := by positivity
      linarith
    linarith
  have c2 : ((t : ℝ) + 1) * Z * q ≤ ν ^ 2 * ((t : ℝ) + 1) * Z * Θ ^ (t + 1) * I := by
    have : ((t : ℝ) + 1) * Z * q = ν ^ 2 * ((t : ℝ) + 1) * Z * I * Θ ^ t := by rw [hq]; ring
    rw [this]
    have h0 : 0 ≤ ν ^ 2 * ((t : ℝ) + 1) * Z * I := by positivity
    have := mul_le_mul_of_nonneg_left hΘt1 h0
    linarith
  have c3 : ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ (t + 1) * Z * Θ ^ (t + 1) * I
      + ν ^ 2 * ((t : ℝ) + 1) * Z * Θ ^ (t + 1) * I
      ≤ ν ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2 * 2 ^ (t + 1) * Z * Θ ^ (t + 1) * I := by
    have h0 : 0 ≤ ν ^ 2 * Z * Θ ^ (t + 1) * I := by positivity
    have h2t : (1 : ℝ) ≤ 2 ^ (t + 1) := one_le_pow₀ (by norm_num)
    have : (t : ℝ) ^ 2 * 2 ^ (t + 1) + ((t : ℝ) + 1) ≤ ((t + 1 : ℕ) : ℝ) ^ 2 * 2 ^ (t + 1) := by
      push_cast
      have : (0 : ℝ) ≤ t := by positivity
      have : (t : ℝ) + 1 ≤ (2 * t + 1) * 2 ^ (t + 1) := by
        have : (t : ℝ) + 1 ≤ 2 * t + 1 := by linarith
        exact this.trans (le_mul_of_one_le_right (by positivity) h2t)
      linarith
    have := mul_le_mul_of_nonneg_left this h0
    linarith
  have c4 : (t : ℝ) * 2 ^ (t + 1) * a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N
      + a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N
      ≤ ((t + 1 : ℕ) : ℝ) * 2 ^ (t + 1) * a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N := by
    have h0 : 0 ≤ a * ν ^ (2 * (t + 1)) * R⁻¹ ^ 2 * N := by positivity
    have h2t : (1 : ℝ) ≤ 2 ^ (t + 1) := one_le_pow₀ (by norm_num)
    have : (t : ℝ) * 2 ^ (t + 1) + 1 ≤ ((t + 1 : ℕ) : ℝ) * 2 ^ (t + 1) := by push_cast; linarith
    have := mul_le_mul_of_nonneg_left this h0
    linarith
  have hX1 := mul_le_mul_of_nonneg_left h1 hν2
  have e : ν ^ 2 * (2 * (ν ^ 2 * X0 + 3 * τ * SI) + 2 * (R⁻¹ ^ 2 * SA))
      = 2 * ν ^ 2 * (ν ^ 2 * X0) + ν ^ 2 * (6 * τ * SI) + ν ^ 2 * (2 * (R⁻¹ ^ 2 * SA)) := by ring
  have c5 : (3 * a * τ * t + c + 2 * κ) * q + 96 * W * τ * q ≤ ((t : ℝ) + 1) * Z * q := by
    have := mul_le_mul_of_nonneg_right c1 hq0
    linarith
  linarith

/-- **The commutator error** (the replacement of the notes' `‖V^(u) − V‖` bound): with
`eᵢ = Mᵗ Dᵢ h − Dᵢ Mᵗ h`, under the degree and interaction bounds, for `R ≥ 1` and
`ν ≥ 1 + (a + 1)/R`,
`ν² ∑ᵢ wᵢ ‖eᵢ‖² ≤ t 2ᵗ a ν^(2t) R⁻² ‖h‖² + ν² t² 2ᵗ Z Θᵗ ‖h‖∞²`. -/
theorem sum_jNormSq_commErr_le (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (t : ℕ) (h : JVec μ.dist.Supp A) :
    ν ^ 2 * ∑ i, w i * jNormSq (mOp R (μ.dist.varOp w) ^ t * (μ.dist.condDiff i * h)
        - μ.dist.condDiff i * (mOp R (μ.dist.varOp w) ^ t * h))
      ≤ t * 2 ^ t * (2 * Λ + 2 * μ.p * wmax) * ν ^ (2 * t) * R⁻¹ ^ 2 * jNormSq h
        + ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ t * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ t
          * μ.dist.infNormSq h := by
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := μ.p_pos
  have hb := hI.b_nonneg; have hb' := hD.b_nonneg
  have hw := hD.weight_nonneg
  have hν1 : 1 ≤ ν := by
    have : 0 ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by positivity
    linarith
  induction t with
  | zero =>
    simp only [pow_zero, Matrix.one_mul, sub_self]
    have : ∀ i, w i * jNormSq (0 : JVec μ.dist.Supp A) = 0 := fun i => by
      simp [jNormSq, qNormSq]
    simp only [this, Finset.sum_const_zero, mul_zero, CharP.cast_eq_zero, zero_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, le_refl]
  | succ t ih =>
    set H := μ.dist.varOp w
    set M := mOp R H
    have hstep : ∀ i, jNormSq (M ^ (t + 1) * (μ.dist.condDiff i * h)
          - μ.dist.condDiff i * (M ^ (t + 1) * h))
        ≤ 2 * (ν ^ 2 * jNormSq (M ^ t * (μ.dist.condDiff i * h)
            - μ.dist.condDiff i * (M ^ t * h))
          + 3 * degTail μ.p wmax b' Λ * μ.dist.infNormSq (M ^ t * (μ.dist.condDiff i * h)
            - μ.dist.condDiff i * (M ^ t * h)))
          + 2 * (R⁻¹ ^ 2 * jNormSq ((H * μ.dist.condDiff i - μ.dist.condDiff i * H)
            * (M ^ t * h))) := by
      intro i
      rw [mOp_pow_succ_comm]
      refine (jNormSq_add_le_two _ _).trans ?_
      rw [jNormSq_smul, Complex.normSq_ofReal, ← sq]
      have := jNormSq_mOp_mul_le hD hR hν (M ^ t * (μ.dist.condDiff i * h)
        - μ.dist.condDiff i * (M ^ t * h))
      linarith
    have h1 : ∑ i, w i * jNormSq (M ^ (t + 1) * (μ.dist.condDiff i * h)
          - μ.dist.condDiff i * (M ^ (t + 1) * h))
        ≤ 2 * (ν ^ 2 * ∑ i, w i * jNormSq (M ^ t * (μ.dist.condDiff i * h)
            - μ.dist.condDiff i * (M ^ t * h))
          + 3 * degTail μ.p wmax b' Λ * ∑ i, w i * μ.dist.infNormSq (M ^ t
            * (μ.dist.condDiff i * h) - μ.dist.condDiff i * (M ^ t * h)))
          + 2 * (R⁻¹ ^ 2 * ∑ i, w i * jNormSq ((H * μ.dist.condDiff i
            - μ.dist.condDiff i * H) * (M ^ t * h))) := by
      have e : 2 * (ν ^ 2 * ∑ i, w i * jNormSq (M ^ t * (μ.dist.condDiff i * h)
            - μ.dist.condDiff i * (M ^ t * h))
          + 3 * degTail μ.p wmax b' Λ * ∑ i, w i * μ.dist.infNormSq (M ^ t
            * (μ.dist.condDiff i * h) - μ.dist.condDiff i * (M ^ t * h)))
          + 2 * (R⁻¹ ^ 2 * ∑ i, w i * jNormSq ((H * μ.dist.condDiff i
            - μ.dist.condDiff i * H) * (M ^ t * h)))
          = ∑ i, w i * (2 * (ν ^ 2 * jNormSq (M ^ t * (μ.dist.condDiff i * h)
            - μ.dist.condDiff i * (M ^ t * h))
          + 3 * degTail μ.p wmax b' Λ * μ.dist.infNormSq (M ^ t * (μ.dist.condDiff i * h)
            - μ.dist.condDiff i * (M ^ t * h)))
          + 2 * (R⁻¹ ^ 2 * jNormSq ((H * μ.dist.condDiff i - μ.dist.condDiff i * H)
            * (M ^ t * h)))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstep i) (hw i)
    have h2 : ∑ i, w i * μ.dist.infNormSq (M ^ t * (μ.dist.condDiff i * h)
          - μ.dist.condDiff i * (M ^ t * h))
        ≤ wmax * (16 * (2 + 8 * wmax ^ 2) ^ t * μ.dist.infNormSq h) := by
      calc _ ≤ ∑ i, w i * (16 * (2 + 8 * wmax ^ 2) ^ t * μ.dist.infNormSq h) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (infNormSq_commErr_le μ.dist hw hD.sum_weight_le hR i t h) (hw i)
        _ = (∑ i, w i) * (16 * (2 + 8 * wmax ^ 2) ^ t * μ.dist.infNormSq h) := by
            rw [Finset.sum_mul]
        _ ≤ wmax * (16 * (2 + 8 * wmax ^ 2) ^ t * μ.dist.infNormSq h) :=
            mul_le_mul_of_nonneg_right hD.sum_weight_le
              (by have := μ.dist.infNormSq_nonneg h; positivity)
    have h3 := sum_jNormSq_comm_le hI (M ^ t * h)
    have h4 := energy_le_of_degreeBound hD (M ^ t * h)
    have h5 := jNormSq_mOp_pow_mul_le hD hR hν t h
    have h6 := infNormSq_mOp_pow_mul_le μ.dist hw hD.sum_weight_le hR t h
    exact ten_err_arith hR hν1 (by positivity) (by positivity) (le_degTail hD) (by positivity)
      hW (jNormSq_nonneg h) (μ.dist.infNormSq_nonneg h) (by nlinarith [sq_nonneg wmax])
      rfl rfl h1 h2 h3 h4 h5 h6 ih

/-! ### Identities for one step -/

/-- `B y = ∑ᵢ wᵢ Dᵢ y`. -/
theorem varOp_mul_eq_sum {σ : Type} [Fintype σ] [DecidableEq σ] (ρ : FinDist (ι → σ))
    (w : ι → ℝ) (y : JVec ρ.Supp A) :
    ρ.varOp w * y = ∑ i, ((w i : ℝ) : ℂ) • (ρ.condDiff i * y) := by
  rw [FinDist.varOp, Matrix.sum_mul]
  simp only [Matrix.smul_mul]

/-- **`‖B g‖²` through one difference at a time**:
`‖B g‖² = ∑ᵢ wᵢ (E(Dᵢ g) − Re⟨Dᵢ g, Aᵢ g⟩)`, `Aᵢ = B Dᵢ − Dᵢ B`. -/
theorem jNormSq_varOp_mul_eq {σ : Type} [Fintype σ] [DecidableEq σ] (ρ : FinDist (ι → σ))
    (hw : ∀ i, 0 ≤ w i) (g : JVec ρ.Supp A) :
    jNormSq (ρ.varOp w * g) = ∑ i, w i * (energy ρ w (ρ.condDiff i * g)
      - (jInner (ρ.condDiff i * g)
          ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * g)).re) := by
  have hH : (ρ.varOp w)ᴴ = ρ.varOp w := (FinDist.varOp_posSemidef hw).isHermitian.eq
  have key : ∀ i, (jInner g (ρ.condDiff i * (ρ.varOp w * g))).re
      = energy ρ w (ρ.condDiff i * g) - (jInner (ρ.condDiff i * g)
          ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * g)).re := by
    intro i
    have hD : (ρ.condDiff i)ᴴ = ρ.condDiff i := (ρ.condDiff_isHermitian i).eq
    have e : jInner g (ρ.condDiff i * (ρ.varOp w * g))
        = jInner (ρ.condDiff i * g) (ρ.varOp w * (ρ.condDiff i * g))
          - jInner (ρ.condDiff i * g)
            ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * g) := by
      calc jInner g (ρ.condDiff i * (ρ.varOp w * g))
          = jInner ((ρ.condDiff i)ᴴ * g) (ρ.varOp w * g) := jInner_mul_right _ _ _
        _ = jInner ((ρ.condDiff i)ᴴ * (ρ.condDiff i * g)) (ρ.varOp w * g) := by
            rw [hD, ← Matrix.mul_assoc, ρ.condDiff_mul_self]
        _ = jInner (ρ.condDiff i * g) (ρ.condDiff i * (ρ.varOp w * g)) :=
            (jInner_mul_right _ _ _).symm
        _ = jInner (ρ.condDiff i * g) (ρ.varOp w * (ρ.condDiff i * g)
              - (ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * g) := by
            congr 1
            simp only [Matrix.sub_mul, Matrix.mul_assoc]
            abel
        _ = _ := jInner_sub_right_aux _ _ _
    rw [e, Complex.sub_re, ← energy_eq]
  have e1 : jNormSq (ρ.varOp w * g) = (jInner g (ρ.varOp w * (ρ.varOp w * g))).re := by
    rw [jInner_mul_right, hH, jInner_self, Complex.ofReal_re]
  rw [e1, varOp_mul_eq_sum ρ w (ρ.varOp w * g), jInner_sum_right_aux, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jInner_smul_right_aux, Complex.re_ofReal_mul, key]

/-- **The odd step as an identity**: for every `g`,
`R⁻¹ ∑ᵢ wᵢ J₁(Dᵢ g) = (‖M g‖² − J₁(g)) + R⁻² ∑ᵢ wᵢ Re⟨Dᵢ g, Aᵢ g⟩`. -/
theorem sum_jPow_one_condDiff_eq (ρ : FinDist (ι → Bool)) (hw : ∀ i, 0 ≤ w i) (R : ℝ)
    (g : JVec ρ.Supp A) :
    R⁻¹ * ∑ i, w i * jPow R (ρ.varOp w) 1 (ρ.condDiff i * g)
      = (jNormSq (mOp R (ρ.varOp w) * g) - jPow R (ρ.varOp w) 1 g)
        + R⁻¹ ^ 2 * ∑ i, w i * (jInner (ρ.condDiff i * g)
          ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * g)).re := by
  simp only [jPow_one]
  rw [jNormSq_mOp_mul_eq, jNormSq_varOp_mul_eq ρ hw]
  have hEg : energy ρ w g = ∑ i, w i * jNormSq (ρ.condDiff i * g) := rfl
  have e1 : ∑ i, w i * (jNormSq (ρ.condDiff i * g) + R⁻¹ * energy ρ w (ρ.condDiff i * g))
      = energy ρ w g + R⁻¹ * ∑ i, w i * energy ρ w (ρ.condDiff i * g) := by
    rw [hEg, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, w i * (energy ρ w (ρ.condDiff i * g) - (jInner (ρ.condDiff i * g)
        ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * g)).re)
      = ∑ i, w i * energy ρ w (ρ.condDiff i * g) - ∑ i, w i * (jInner (ρ.condDiff i * g)
        ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * g)).re := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  ring

/-- `J_k ≤ J_{k+1}`: for `k = 2j` this is `‖g‖² ≤ ‖g‖² + R⁻¹ E(g)`, for `k = 2j + 1` it is
`J₁(g) ≤ ‖M g‖²`, with `g = Mʲ h`. -/
theorem jPow_le_jPow_succ (ρ : FinDist (ι → Bool)) (hw : ∀ i, 0 ≤ w i) (hR : 0 < R) (k : ℕ)
    (h : JVec ρ.Supp A) : jPow R (ρ.varOp w) k h ≤ jPow R (ρ.varOp w) (k + 1) h := by
  have hH := FinDist.varOp_posSemidef (ρ := ρ) hw
  have hr : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [show 2 * j = 2 * j + 0 by ring, jPow_two_mul_add hR hH, show 2 * j + 0 + 1 = 2 * j + 1
      by ring, jPow_two_mul_add hR hH, jPow_zero, jPow_one]
    have := energy_nonneg ρ hw (mOp R (ρ.varOp w) ^ j * h)
    have := mul_nonneg hr this
    linarith
  · rw [jPow_two_mul_add hR hH, show 2 * j + 1 + 1 = 2 * (j + 1) + 0 by ring,
      jPow_two_mul_add hR hH, jPow_zero, jPow_one, pow_succ', Matrix.mul_assoc,
      jNormSq_mOp_mul_eq]
    have h1 := energy_nonneg ρ hw (mOp R (ρ.varOp w) ^ j * h)
    have h2 := mul_nonneg hr h1
    have h3 := mul_nonneg (sq_nonneg R⁻¹) (jNormSq_nonneg (ρ.varOp w * (mOp R (ρ.varOp w) ^ j * h)))
    linarith

/-- `‖h‖² ≤ J_k(h)`. -/
theorem jNormSq_le_jPow (ρ : FinDist (ι → Bool)) (hw : ∀ i, 0 ≤ w i) (hR : 0 < R) (k : ℕ)
    (h : JVec ρ.Supp A) : jNormSq h ≤ jPow R (ρ.varOp w) k h := by
  induction k with
  | zero => rw [jPow_zero]
  | succ k ih => exact ih.trans (jPow_le_jPow_succ ρ hw hR k h)

/-- `∑ᵢ wᵢ ‖Mᵗ Dᵢ h − Dᵢ Mᵗ h‖∞² ≤ 16 W (2 + 8W²)ᵗ ‖h‖∞²`. -/
theorem sum_infNormSq_commErr_le (ρ : FinDist (ι → Bool)) (hw : ∀ j, 0 ≤ w j)
    (hW : ∑ j, w j ≤ wmax) (hR : 1 ≤ R) (t : ℕ) (h : JVec ρ.Supp A) :
    ∑ i, w i * ρ.infNormSq (mOp R (ρ.varOp w) ^ t * (ρ.condDiff i * h)
        - ρ.condDiff i * (mOp R (ρ.varOp w) ^ t * h))
      ≤ wmax * (16 * (2 + 8 * wmax ^ 2) ^ t * ρ.infNormSq h) := by
  calc _ ≤ ∑ i, w i * (16 * (2 + 8 * wmax ^ 2) ^ t * ρ.infNormSq h) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (infNormSq_commErr_le ρ hw hW hR i t h) (hw i)
    _ = (∑ i, w i) * (16 * (2 + 8 * wmax ^ 2) ^ t * ρ.infNormSq h) := by rw [Finset.sum_mul]
    _ ≤ wmax * (16 * (2 + 8 * wmax ^ 2) ^ t * ρ.infNormSq h) :=
        mul_le_mul_of_nonneg_right hW (by have := ρ.infNormSq_nonneg h; positivity)

/-! ### The two parities of (10) -/

/-- `j 2^(j+1) + 2 ≤ 2^(2j+1)`, from `j + 1 ≤ 2^j`. -/
theorem nat_mul_two_pow_add_two_le (j : ℕ) : (j : ℝ) * 2 ^ (j + 1) + 2 ≤ 2 ^ (2 * j + 1) := by
  have h : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
  have e : (2 : ℝ) ^ (2 * j + 1) = 2 ^ j * 2 ^ (j + 1) := by rw [← pow_add]; ring_nf
  have h2 : (2 : ℝ) ≤ 2 ^ (j + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ (j + 1))
  rw [e]
  nlinarith

/-- The error of the even step: from the commutator bound, `a/R ≤ ν` and `ν^(2j) ≤ ν R²`,
`2 R⁻¹ X ≤ j 2^(j+1) ‖h‖² + j² 2^(j+1) Z Θʲ ‖h‖∞²`. -/
private lemma even_err_arith {X N I a ν R Z Θ : ℝ} {j : ℕ} (hR : 1 ≤ R) (hν : 1 ≤ ν)
    (haR : a * R⁻¹ ≤ ν) (hN : 0 ≤ N) (hI : 0 ≤ I) (hZ : 0 ≤ Z) (hΘ : 0 ≤ Θ)
    (hsc : ν ^ (2 * j) ≤ ν * R ^ 2)
    (hX : ν ^ 2 * X ≤ j * 2 ^ j * a * ν ^ (2 * j) * R⁻¹ ^ 2 * N
      + ν ^ 2 * (j : ℝ) ^ 2 * 2 ^ j * Z * Θ ^ j * I) :
    2 * R⁻¹ * X ≤ j * 2 ^ (j + 1) * N + (j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ j * I := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hr1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hν2 : 0 < ν ^ 2 := by positivity
  have hRR : R ^ 2 * R⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow]
  have k1 : a * R⁻¹ * (ν ^ (2 * j) * R⁻¹ ^ 2) ≤ ν ^ 2 := by
    have h1 : ν ^ (2 * j) * R⁻¹ ^ 2 ≤ ν := by
      have := mul_le_mul_of_nonneg_right hsc (by positivity : (0 : ℝ) ≤ R⁻¹ ^ 2)
      rw [mul_assoc, hRR, mul_one] at this; exact this
    have h0 : 0 ≤ ν ^ (2 * j) * R⁻¹ ^ 2 := by positivity
    calc a * R⁻¹ * (ν ^ (2 * j) * R⁻¹ ^ 2) ≤ ν * ν :=
          mul_le_mul haR h1 h0 (by linarith)
      _ = ν ^ 2 := by ring
  have hc : ν ^ 2 * (2 * R⁻¹ * X)
      ≤ ν ^ 2 * (j * 2 ^ (j + 1) * N + (j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ j * I) := by
    have k := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 2 * R⁻¹)
    have e1 : 2 * R⁻¹ * (j * 2 ^ j * a * ν ^ (2 * j) * R⁻¹ ^ 2 * N)
        = (j * 2 ^ (j + 1) * N) * (a * R⁻¹ * (ν ^ (2 * j) * R⁻¹ ^ 2)) := by ring
    have e2 : 2 * R⁻¹ * (ν ^ 2 * (j : ℝ) ^ 2 * 2 ^ j * Z * Θ ^ j * I)
        = R⁻¹ * (ν ^ 2 * ((j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ j * I)) := by ring
    have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ j * 2 ^ (j + 1) * N)
    have h0 : 0 ≤ ν ^ 2 * ((j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ j * I) := by positivity
    have k3 := mul_le_mul_of_nonneg_right hr1 h0
    rw [mul_add, e1, e2] at k
    nlinarith
  exact le_of_mul_le_mul_left hc hν2

/-- **(10) at even `k = 2j`**, both directions:
`J_{2j+1} ≤ 2^(2j+1) (J_{2j} + R⁻¹ ∑ᵢ wᵢ J_{2j}(Dᵢ ·)) + j² 2^(j+1) Z Θʲ ‖h‖∞²` and
`J_{2j} + R⁻¹ ∑ᵢ wᵢ J_{2j}(Dᵢ ·) ≤ 2^(2j+2) J_{2j+1} + j² 2^(j+1) Z Θʲ ‖h‖∞²`, under the scale
condition `ν^(2j) ≤ ν R²`. Here `J_{2j+1}(h) = ‖g‖² + R⁻¹ ∑ᵢ wᵢ ‖Dᵢ g‖²` and
`J_{2j}(Dᵢ h) = ‖Mʲ Dᵢ h‖²` with `g = Mʲ h`, so the two sides differ by the commutators. -/
private lemma ten_even (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (j : ℕ) (hsc : ν ^ (2 * j) ≤ ν * R ^ 2)
    (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp w) (2 * j + 1) h
        ≤ 2 ^ (2 * j + 1) * (jPow R (μ.dist.varOp w) (2 * j) h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) (2 * j) (μ.dist.condDiff i * h))
          + (j : ℝ) ^ 2 * 2 ^ (j + 1) * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ j
            * μ.dist.infNormSq h ∧
      jPow R (μ.dist.varOp w) (2 * j) h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) (2 * j) (μ.dist.condDiff i * h)
        ≤ 2 ^ (2 * j + 2) * jPow R (μ.dist.varOp w) (2 * j + 1) h
          + (j : ℝ) ^ 2 * 2 ^ (j + 1) * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ j
            * μ.dist.infNormSq h := by
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := μ.p_pos
  have hb := hI.b_nonneg; have hw := hD.weight_nonneg
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hH := FinDist.varOp_posSemidef (ρ := μ.dist) hw
  have ha0 : 0 ≤ 2 * Λ + 2 * μ.p * wmax := by positivity
  have haR : (2 * Λ + 2 * μ.p * wmax) * R⁻¹ ≤ ν := by
    have : (2 * Λ + 2 * μ.p * wmax) * R⁻¹ ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) hr0
    linarith
  have hν1 : 1 ≤ ν := by
    have : 0 ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by positivity
    linarith
  set H := μ.dist.varOp w with hHdef
  set M := mOp R H with hM
  set g := M ^ j * h with hg
  have hJ1 : jPow R H (2 * j + 1) h = jNormSq g + R⁻¹ * energy μ.dist w g := by
    rw [jPow_two_mul_add hR0 hH, jPow_one]
  have hJ0 : ∀ x : JVec μ.dist.Supp A, jPow R H (2 * j) x = jNormSq (M ^ j * x) := by
    intro x
    rw [show 2 * j = 2 * j + 0 by ring, jPow_two_mul_add hR0 hH, jPow_zero]
  have hEg : energy μ.dist w g = ∑ i, w i * jNormSq (μ.dist.condDiff i * g) := rfl
  set X := ∑ i, w i * jNormSq (M ^ j * (μ.dist.condDiff i * h) - μ.dist.condDiff i * g)
    with hX
  set S := ∑ i, w i * jPow R H (2 * j) (μ.dist.condDiff i * h) with hS
  have hS' : S = ∑ i, w i * jNormSq (M ^ j * (μ.dist.condDiff i * h)) := by
    rw [hS]; exact Finset.sum_congr rfl fun i _ => by rw [hJ0]
  have hup : energy μ.dist w g ≤ 2 * S + 2 * X := by
    rw [hEg, hS', hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := jNormSq_sub_le_two (M ^ j * (μ.dist.condDiff i * h))
      (M ^ j * (μ.dist.condDiff i * h) - μ.dist.condDiff i * g)
    rw [sub_sub_cancel] at this
    have := mul_le_mul_of_nonneg_left this (hw i)
    linarith
  have hlo : S ≤ 2 * energy μ.dist w g + 2 * X := by
    rw [hEg, hS', hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := jNormSq_add_le_two (μ.dist.condDiff i * g)
      (M ^ j * (μ.dist.condDiff i * h) - μ.dist.condDiff i * g)
    rw [add_sub_cancel] at this
    have := mul_le_mul_of_nonneg_left this (hw i)
    linarith
  have herr := even_err_arith hR hν1 haR (jNormSq_nonneg h) (μ.dist.infNormSq_nonneg h)
    (powZ_nonneg hD hb) (by linarith [one_le_powTheta (wmax := wmax) hν1]) hsc
    (sum_jNormSq_commErr_le hD hI hR hν j h)
  rw [← hX] at herr
  have hNh0 : jNormSq h ≤ jNormSq g := by rw [← hJ0]; exact jNormSq_le_jPow μ.dist hw hR0 _ h
  have hNh1 : jNormSq h ≤ jPow R H (2 * j + 1) h := jNormSq_le_jPow μ.dist hw hR0 _ h
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (jPow_nonneg hR0 hH _ _)
  have hE0 := energy_nonneg μ.dist hw g
  have hg0 := jNormSq_nonneg g
  have hc := nat_mul_two_pow_add_two_le j
  have h2 : (2 : ℝ) ^ (2 * j + 2) = 2 * 2 ^ (2 * j + 1) := by rw [pow_succ]; ring
  set T := (j : ℝ) ^ 2 * 2 ^ (j + 1) * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ j
    * μ.dist.infNormSq h with hT
  have hjN : 0 ≤ (j : ℝ) * 2 ^ (j + 1) := by positivity
  rw [hJ0 h, ← hg]
  constructor
  · rw [hJ1]
    have k1 := mul_le_mul_of_nonneg_left hup hr0
    have k2 : (j : ℝ) * 2 ^ (j + 1) * jNormSq h ≤ (j : ℝ) * 2 ^ (j + 1) * jNormSq g :=
      mul_le_mul_of_nonneg_left hNh0 hjN
    have k3 : (1 + (j : ℝ) * 2 ^ (j + 1)) * jNormSq g ≤ 2 ^ (2 * j + 1) * jNormSq g :=
      mul_le_mul_of_nonneg_right (by linarith) hg0
    have k4 : 2 * (R⁻¹ * S) ≤ 2 ^ (2 * j + 1) * (R⁻¹ * S) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hr0 hS0)
    nlinarith
  · have k1 := mul_le_mul_of_nonneg_left hlo hr0
    have k2 : (j : ℝ) * 2 ^ (j + 1) * jNormSq h
        ≤ (j : ℝ) * 2 ^ (j + 1) * jPow R H (2 * j + 1) h :=
      mul_le_mul_of_nonneg_left hNh1 hjN
    have k3 : (2 + (j : ℝ) * 2 ^ (j + 1)) * jPow R H (2 * j + 1) h
        ≤ 2 ^ (2 * j + 2) * jPow R H (2 * j + 1) h :=
      mul_le_mul_of_nonneg_right (by linarith) (jPow_nonneg hR0 hH _ _)
    rw [hJ1] at k2 k3 ⊢
    nlinarith

/-- The error of the odd step: from the commutator bound, `a/R ≤ ν`, `ν ≤ Θ` and `ν^(2j) ≤ R²`,
`2 R⁻¹ ν X ≤ j 2^(j+1) ‖h‖² + j² 2^(j+1) Z Θ^(j+1) ‖h‖∞²`. -/
private lemma odd_err_arith {X N I a ν R Z Θ : ℝ} {j : ℕ} (hR : 1 ≤ R) (hν : 1 ≤ ν)
    (haR : a * R⁻¹ ≤ ν) (hN : 0 ≤ N) (hI : 0 ≤ I) (hZ : 0 ≤ Z) (hΘ : 0 ≤ Θ) (hνΘ : ν ≤ Θ)
    (hsc : ν ^ (2 * j) ≤ R ^ 2)
    (hX : ν ^ 2 * X ≤ j * 2 ^ j * a * ν ^ (2 * j) * R⁻¹ ^ 2 * N
      + ν ^ 2 * (j : ℝ) ^ 2 * 2 ^ j * Z * Θ ^ j * I) :
    2 * R⁻¹ * ν * X ≤ j * 2 ^ (j + 1) * N + (j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ (j + 1) * I := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hr1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hν2 : 0 < ν ^ 2 := by positivity
  have hRR : R ^ 2 * R⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow]
  have k1 : a * R⁻¹ * ν * (ν ^ (2 * j) * R⁻¹ ^ 2) ≤ ν ^ 2 := by
    have h1 : ν ^ (2 * j) * R⁻¹ ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hsc (by positivity : (0 : ℝ) ≤ R⁻¹ ^ 2)
      rw [hRR] at this; exact this
    have h0 : 0 ≤ ν ^ (2 * j) * R⁻¹ ^ 2 := by positivity
    have h2 : a * R⁻¹ * ν ≤ ν * ν := mul_le_mul_of_nonneg_right haR (by linarith)
    calc a * R⁻¹ * ν * (ν ^ (2 * j) * R⁻¹ ^ 2) ≤ ν * ν * 1 :=
          mul_le_mul h2 h1 h0 (by positivity)
      _ = ν ^ 2 := by ring
  have hΘj : ν * Θ ^ j ≤ Θ ^ (j + 1) := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hνΘ (by positivity)
  have hc : ν ^ 2 * (2 * R⁻¹ * ν * X)
      ≤ ν ^ 2 * (j * 2 ^ (j + 1) * N + (j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ (j + 1) * I) := by
    have k := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 2 * R⁻¹ * ν)
    have e1 : 2 * R⁻¹ * ν * (j * 2 ^ j * a * ν ^ (2 * j) * R⁻¹ ^ 2 * N)
        = (j * 2 ^ (j + 1) * N) * (a * R⁻¹ * ν * (ν ^ (2 * j) * R⁻¹ ^ 2)) := by ring
    have e2 : 2 * R⁻¹ * ν * (ν ^ 2 * (j : ℝ) ^ 2 * 2 ^ j * Z * Θ ^ j * I)
        = R⁻¹ * (ν ^ 2 * ((j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * I) * (ν * Θ ^ j)) := by ring
    have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ j * 2 ^ (j + 1) * N)
    have h0 : 0 ≤ ν ^ 2 * ((j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * I) := by positivity
    have k3 := mul_le_mul_of_nonneg_left hΘj h0
    have h00 : 0 ≤ ν ^ 2 * ((j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * I) * (ν * Θ ^ j) := by positivity
    have k4 := mul_le_mul_of_nonneg_right hr1 h00
    rw [mul_add, e1, e2] at k
    have e3 : ν ^ 2 * (j * 2 ^ (j + 1) * N + (j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ (j + 1) * I)
        = j * 2 ^ (j + 1) * N * ν ^ 2
          + ν ^ 2 * ((j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * I) * Θ ^ (j + 1) := by ring
    rw [e3]
    linarith
  exact le_of_mul_le_mul_left hc hν2

/-- The cross term of the odd step: from `2|C| ≤ R E + R⁻¹ ∑ᵢ wᵢ ‖Aᵢ g‖²`, [Ta, (15)] and
`R⁻¹ E ≤ J`, `|R⁻² C| ≤ (37/50) J + (κ/2) s ‖h‖∞²`. -/
private lemma cross_arith {C E SA Ig J κ s I R : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E) (hκ : 0 ≤ κ)
    (hIg0 : 0 ≤ Ig) (hC1 : 2 * C ≤ R * E + R⁻¹ * SA) (hC2 : 2 * (-C) ≤ R * E + R⁻¹ * SA)
    (hSA : SA ≤ 12 / 25 * E + κ * Ig) (hIg : Ig ≤ s * I) (hJ : R⁻¹ * E ≤ J) :
    R⁻¹ ^ 2 * C ≤ 37 / 50 * J + κ / 2 * (s * I) ∧
      -(R⁻¹ ^ 2 * C) ≤ 37 / 50 * J + κ / 2 * (s * I) := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hr1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hRr : R⁻¹ ^ 2 * R = R⁻¹ := by
    rw [sq, mul_assoc, inv_mul_cancel₀ hR0.ne', mul_one]
  have hr3 : R⁻¹ ^ 2 * R⁻¹ ≤ R⁻¹ := by
    have : R⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
    nlinarith
  have hr3' : R⁻¹ ^ 2 * R⁻¹ ≤ 1 := hr3.trans hr1
  have hr30 : 0 ≤ R⁻¹ ^ 2 * R⁻¹ := by positivity
  -- `R⁻² (R E + R⁻¹ SA) ≤ (37/25) J + κ s I`
  have key : R⁻¹ ^ 2 * (R * E + R⁻¹ * SA) ≤ 37 / 25 * J + κ * (s * I) := by
    have e : R⁻¹ ^ 2 * (R * E + R⁻¹ * SA) = R⁻¹ * E + R⁻¹ ^ 2 * R⁻¹ * SA := by
      rw [mul_add, ← mul_assoc, hRr, ← mul_assoc]
    rw [e]
    have k1 := mul_le_mul_of_nonneg_left hSA hr30
    have k2 : R⁻¹ ^ 2 * R⁻¹ * (12 / 25 * E) ≤ 12 / 25 * (R⁻¹ * E) := by
      have := mul_le_mul_of_nonneg_right hr3 hE
      nlinarith
    have k3 : R⁻¹ ^ 2 * R⁻¹ * (κ * Ig) ≤ κ * Ig := by
      have : 0 ≤ κ * Ig := mul_nonneg hκ hIg0
      nlinarith
    have k4 : κ * Ig ≤ κ * (s * I) := mul_le_mul_of_nonneg_left hIg hκ
    nlinarith
  have hr20 : 0 ≤ R⁻¹ ^ 2 := by positivity
  have m1 := mul_le_mul_of_nonneg_left hC1 hr20
  have m2 := mul_le_mul_of_nonneg_left hC2 hr20
  constructor <;> nlinarith

/-- **(10) at odd `k = 2j + 1`**, both directions, under the scale condition `ν^(2j) ≤ R²`:
with `g = Mʲ h`, `J_{2j+2}(h) − J_{2j+1}(h) = R⁻¹ ∑ᵢ wᵢ J₁(Dᵢ g) − R⁻² ∑ᵢ wᵢ Re⟨Dᵢ g, Aᵢ g⟩`
(`sum_jPow_one_condDiff_eq`) and `J_{2j+1}(Dᵢ h) = J₁(Mʲ Dᵢ h)`; the cross term is at most
`(37/50) J_{2j+1}` plus a tail by Young and [Ta, (15)]. -/
private lemma ten_odd (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (j : ℕ) (hsc : ν ^ (2 * j) ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp w) (2 * j + 2) h
        ≤ 2 ^ (2 * j + 2) * (jPow R (μ.dist.varOp w) (2 * j + 1) h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) (2 * j + 1) (μ.dist.condDiff i * h))
          + ((j : ℝ) ^ 2 * 2 ^ (j + 1) * powTheta ν wmax ^ (j + 1) + powTheta ν wmax ^ j)
            * powZ μ.p wmax b' Λ b * μ.dist.infNormSq h ∧
      jPow R (μ.dist.varOp w) (2 * j + 1) h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) (2 * j + 1) (μ.dist.condDiff i * h)
        ≤ 2 ^ (2 * j + 3) * jPow R (μ.dist.varOp w) (2 * j + 2) h
          + ((j : ℝ) ^ 2 * 2 ^ (j + 1) * powTheta ν wmax ^ (j + 1) + powTheta ν wmax ^ j)
            * powZ μ.p wmax b' Λ b * μ.dist.infNormSq h := by
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := μ.p_pos
  have hb := hI.b_nonneg; have hb' := hD.b_nonneg; have hw := hD.weight_nonneg
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hr1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hH := FinDist.varOp_posSemidef (ρ := μ.dist) hw
  have ha0 : 0 ≤ 2 * Λ + 2 * μ.p * wmax := by positivity
  have haR : (2 * Λ + 2 * μ.p * wmax) * R⁻¹ ≤ ν := by
    have : (2 * Λ + 2 * μ.p * wmax) * R⁻¹ ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) hr0
    linarith
  have hν1 : 1 ≤ ν := by
    have : 0 ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by positivity
    linarith
  have h1a : 1 + (2 * Λ + 2 * μ.p * wmax) / R ≤ ν := by
    have : (2 * Λ + 2 * μ.p * wmax) / R ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R :=
      div_le_div_of_nonneg_right (by linarith) hR0.le
    linarith
  have hΘ1 := one_le_powTheta (wmax := wmax) hν1
  have hνΘ : ν ≤ powTheta ν wmax := by
    have : ν ≤ ν ^ 2 := by nlinarith
    exact this.trans (sq_le_powTheta ν wmax)
  have hσΘ := sigma_le_powTheta (wmax := wmax) hν1
  have hZ0 := powZ_nonneg hD hb
  set H := μ.dist.varOp w with hHdef
  set M := mOp R H with hM
  set g := M ^ j * h with hg
  set Z := powZ μ.p wmax b' Λ b with hZdef
  set Θ := powTheta ν wmax with hΘdef
  set c := 2 * wmax * b' with hcdef
  set κ := 16 * μ.p ^ 2 * wmax ^ 3 * b with hκdef
  have hJ1x : ∀ x : JVec μ.dist.Supp A, jPow R H (2 * j + 1) x = jPow R H 1 (M ^ j * x) :=
    fun x => jPow_two_mul_add hR0 hH j 1 x
  have hJ2 : jPow R H (2 * j + 2) h = jNormSq (M * g) := by
    rw [show 2 * j + 2 = 2 * (j + 1) + 0 by ring, jPow_two_mul_add hR0 hH, jPow_zero, pow_succ',
      Matrix.mul_assoc]
  have hid := sum_jPow_one_condDiff_eq μ.dist hw R g
  set C := ∑ i, w i * (jInner (μ.dist.condDiff i * g)
    ((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * g)).re with hC
  set SA := ∑ i, w i * jNormSq ((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * g) with hSAdef
  have hEg : energy μ.dist w g = ∑ i, w i * jNormSq (μ.dist.condDiff i * g) := rfl
  have hC1 : 2 * C ≤ R * energy μ.dist w g + R⁻¹ * SA := by
    rw [hC, hSAdef, hEg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := two_mul_re_jInner_le (μ.dist.condDiff i * g)
      ((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * g) hR0
    have := mul_le_mul_of_nonneg_left this (hw i)
    linarith
  have hC2 : 2 * (-C) ≤ R * energy μ.dist w g + R⁻¹ * SA := by
    rw [hC, hSAdef, hEg, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := two_mul_re_jInner_le (μ.dist.condDiff i * g)
      (-((H * μ.dist.condDiff i - μ.dist.condDiff i * H) * g)) hR0
    rw [re_jInner_neg_right_aux, jNormSq_neg] at this
    have := mul_le_mul_of_nonneg_left this (hw i)
    linarith
  have hSA := sum_jNormSq_comm_le hI g
  have hIg := infNormSq_mOp_pow_mul_le μ.dist hw hD.sum_weight_le hR j h
  have hEg0 := energy_nonneg μ.dist hw g
  have hJg : R⁻¹ * energy μ.dist w g ≤ jPow R H 1 g := by
    rw [jPow_one]; linarith [jNormSq_nonneg g]
  obtain ⟨hcr1, hcr2⟩ := cross_arith hR hEg0 (by positivity) (μ.dist.infNormSq_nonneg g) hC1 hC2
    hSA hIg hJg
  -- the commutators
  set e : ι → JVec μ.dist.Supp A := fun i => M ^ j * (μ.dist.condDiff i * h)
    - μ.dist.condDiff i * g with he
  set S := ∑ i, w i * jPow R H (2 * j + 1) (μ.dist.condDiff i * h) with hS
  set Se := ∑ i, w i * jPow R H 1 (e i) with hSe
  have hS' : S = ∑ i, w i * jPow R H 1 (M ^ j * (μ.dist.condDiff i * h)) := by
    rw [hS]; exact Finset.sum_congr rfl fun i _ => by rw [hJ1x]
  have hM1 : (0 : Matrix μ.dist.Supp μ.dist.Supp ℂ) ≤ M ^ 1 := mOp_pow_nonneg hR0 hH 1
  have hup : ∑ i, w i * jPow R H 1 (μ.dist.condDiff i * g) ≤ 2 * S + 2 * Se := by
    rw [hS', hSe, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := re_jInner_mul_sub_le hM1 (M ^ j * (μ.dist.condDiff i * h)) (e i)
    rw [he, sub_sub_cancel] at this
    have := mul_le_mul_of_nonneg_left this (hw i)
    simp only [jPow]
    linarith
  have hlo : S ≤ 2 * ∑ i, w i * jPow R H 1 (μ.dist.condDiff i * g) + 2 * Se := by
    rw [hS', hSe, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := re_jInner_mul_add_le hM1 (μ.dist.condDiff i * g) (e i)
    rw [he, add_sub_cancel] at this
    have := mul_le_mul_of_nonneg_left this (hw i)
    simp only [jPow]
    linarith
  set X := ∑ i, w i * jNormSq (e i) with hX
  set SI := ∑ i, w i * μ.dist.infNormSq (e i) with hSI
  have hSe' : Se ≤ ν * X + c / R * SI := by
    rw [hSe, hX, hSI, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := jPow_one_le hR0 (energy_le_of_degreeBound hD) (e i)
    have h2 : (1 + (2 * Λ + 2 * μ.p * wmax) / R) * jNormSq (e i) ≤ ν * jNormSq (e i) :=
      mul_le_mul_of_nonneg_right h1a (jNormSq_nonneg _)
    have h3 : jPow R H 1 (e i) ≤ ν * jNormSq (e i) + c / R * μ.dist.infNormSq (e i) := by
      linarith
    have := mul_le_mul_of_nonneg_left h3 (hw i)
    linarith
  have herr := odd_err_arith hR hν1 haR (jNormSq_nonneg h) (μ.dist.infNormSq_nonneg h) hZ0
    (by linarith) hνΘ hsc (sum_jNormSq_commErr_le hD hI hR hν j h)
  rw [← hX] at herr
  have hSIb := sum_infNormSq_commErr_le μ.dist hw hD.sum_weight_le hR j h
  rw [← hSI] at hSIb
  have hSI0 : 0 ≤ SI := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (μ.dist.infNormSq_nonneg _)
  have hc0 : 0 ≤ c := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hI0 := μ.dist.infNormSq_nonneg h
  -- `2 R⁻¹ Se ≤ j 2^(j+1) ‖h‖² + j² 2^(j+1) Z Θ^(j+1) ‖h‖∞² + 32 c W σʲ ‖h‖∞²`
  have hSe2 : 2 * R⁻¹ * Se ≤ j * 2 ^ (j + 1) * jNormSq h
      + (j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ (j + 1) * μ.dist.infNormSq h
      + 32 * c * wmax * (2 + 8 * wmax ^ 2) ^ j * μ.dist.infNormSq h := by
    have k1 := mul_le_mul_of_nonneg_left hSe' (by positivity : (0 : ℝ) ≤ 2 * R⁻¹)
    have k2 : 2 * R⁻¹ * (c / R * SI) ≤ 2 * c * SI := by
      have e : 2 * R⁻¹ * (c / R * SI) = R⁻¹ * R⁻¹ * (2 * c * SI) := by
        rw [div_eq_mul_inv]; ring
      rw [e]
      have : R⁻¹ * R⁻¹ ≤ 1 := by
        calc R⁻¹ * R⁻¹ ≤ 1 * 1 := mul_le_mul hr1 hr1 hr0 zero_le_one
          _ = 1 := one_mul 1
      have h0 : 0 ≤ 2 * c * SI := by positivity
      calc R⁻¹ * R⁻¹ * (2 * c * SI) ≤ 1 * (2 * c * SI) := mul_le_mul_of_nonneg_right this h0
        _ = 2 * c * SI := one_mul _
    have k3 := mul_le_mul_of_nonneg_left hSIb (by positivity : (0 : ℝ) ≤ 2 * c)
    have e2 : 2 * c * (wmax * (16 * (2 + 8 * wmax ^ 2) ^ j * μ.dist.infNormSq h))
        = 32 * c * wmax * (2 + 8 * wmax ^ 2) ^ j * μ.dist.infNormSq h := by ring
    have e3 : 2 * R⁻¹ * (ν * X + c / R * SI) = 2 * R⁻¹ * ν * X + 2 * R⁻¹ * (c / R * SI) := by
      ring
    linarith
  -- the tails
  have hZc : 32 * c * wmax + κ ≤ Z := by
    have hτc := le_degTail hD
    have hτ0 := degTail_nonneg hD
    rw [hZdef, powZ, ← hκdef]
    have : 32 * c * wmax ≤ 32 * wmax * degTail μ.p wmax b' Λ := by
      have := mul_le_mul_of_nonneg_left hτc (by positivity : (0 : ℝ) ≤ 32 * wmax)
      linarith
    have : 0 ≤ (96 * wmax + 3 * (2 * Λ + 2 * μ.p * wmax) + 1) * degTail μ.p wmax b' Λ := by
      positivity
    linarith
  have hσj : (2 + 8 * wmax ^ 2) ^ j ≤ Θ ^ j := pow_le_pow_left₀ (by positivity) hσΘ j
  have htail : (32 * c * wmax + κ) * (2 + 8 * wmax ^ 2) ^ j * μ.dist.infNormSq h
      ≤ Θ ^ j * Z * μ.dist.infNormSq h := by
    have h0 : 0 ≤ (2 + 8 * wmax ^ 2) ^ j := by positivity
    have := mul_le_mul hZc hσj h0 hZ0
    have := mul_le_mul_of_nonneg_right this hI0
    linarith
  have hκσ := mul_le_mul_of_nonneg_left hIg hκ0
  -- monotonicity
  have hNh : jNormSq h ≤ jPow R H 1 g := by
    rw [← hJ1x]; exact jNormSq_le_jPow μ.dist hw hR0 _ h
  have hJ12 : jPow R H 1 g ≤ jNormSq (M * g) := by
    rw [← hJ1x, ← hJ2]; exact jPow_le_jPow_succ μ.dist hw hR0 _ h
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (jPow_nonneg hR0 hH _ _)
  have hJg0 : 0 ≤ jPow R H 1 g := jPow_nonneg hR0 hH _ _
  have hcoef := nat_mul_two_pow_add_two_le j
  have h22 : (2 : ℝ) ^ (2 * j + 2) = 2 * 2 ^ (2 * j + 1) := by rw [pow_succ]; ring
  have h23 : (2 : ℝ) ^ (2 * j + 3) = 4 * 2 ^ (2 * j + 1) := by
    rw [show 2 * j + 3 = 2 * j + 1 + 2 by ring, pow_add]; ring
  have hjN : 0 ≤ (j : ℝ) * 2 ^ (j + 1) := by positivity
  have h2p : (1 : ℝ) ≤ 2 ^ (2 * j + 1) := one_le_pow₀ (by norm_num)
  rw [hJ1x h, ← hg, hJ2]
  have eT : ((j : ℝ) ^ 2 * 2 ^ (j + 1) * Θ ^ (j + 1) + Θ ^ j) * Z * μ.dist.infNormSq h
      = (j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ (j + 1) * μ.dist.infNormSq h
        + Θ ^ j * Z * μ.dist.infNormSq h := by ring
  rw [eT]
  constructor
  · have k1 := mul_le_mul_of_nonneg_left hup hr0
    have k2 : (j : ℝ) * 2 ^ (j + 1) * jNormSq h ≤ (j : ℝ) * 2 ^ (j + 1) * jPow R H 1 g :=
      mul_le_mul_of_nonneg_left hNh hjN
    have k3 : (87 / 50 + (j : ℝ) * 2 ^ (j + 1)) * jPow R H 1 g
        ≤ 2 ^ (2 * j + 2) * jPow R H 1 g :=
      mul_le_mul_of_nonneg_right (by linarith) hJg0
    have k4 : 2 * (R⁻¹ * S) ≤ 2 ^ (2 * j + 2) * (R⁻¹ * S) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hr0 hS0)
    have hκI : κ / 2 * ((2 + 8 * wmax ^ 2) ^ j * μ.dist.infNormSq h)
        ≤ κ * (2 + 8 * wmax ^ 2) ^ j * μ.dist.infNormSq h := by
      have : 0 ≤ κ * ((2 + 8 * wmax ^ 2) ^ j * μ.dist.infNormSq h) := by positivity
      linarith
    linarith
  · have k1 := mul_le_mul_of_nonneg_left hlo hr0
    have k2 : (j : ℝ) * 2 ^ (j + 1) * jNormSq h ≤ (j : ℝ) * 2 ^ (j + 1) * jNormSq (M * g) :=
      mul_le_mul_of_nonneg_left (hNh.trans hJ12) hjN
    have k3 : (62 / 25 + (j : ℝ) * 2 ^ (j + 1)) * jNormSq (M * g)
        ≤ 2 ^ (2 * j + 3) * jNormSq (M * g) :=
      mul_le_mul_of_nonneg_right (by linarith) (jNormSq_nonneg _)
    have k5 : 12 / 25 * jPow R H 1 g ≤ 12 / 25 * jNormSq (M * g) := by linarith
    have hκI : κ / 2 * ((2 + 8 * wmax ^ 2) ^ j * μ.dist.infNormSq h) * 2
        = κ * (2 + 8 * wmax ^ 2) ^ j * μ.dist.infNormSq h := by ring
    linarith

/-- The even tail fits under `tenTail` at `k = 2j`. -/
private lemma tail_even_le {Z Θ : ℝ} (hZ : 0 ≤ Z) (hΘ : 1 ≤ Θ) (j : ℕ) :
    (j : ℝ) ^ 2 * 2 ^ (j + 1) * Z * Θ ^ j
      ≤ (((2 * j : ℕ) : ℝ) + 1) ^ 2 * 2 ^ (2 * j + 1) * Z * Θ ^ (2 * j + 1) := by
  have h1 : (j : ℝ) ^ 2 ≤ (((2 * j : ℕ) : ℝ) + 1) ^ 2 := by
    push_cast; have : (0 : ℝ) ≤ j := by positivity
    nlinarith
  have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (2 * j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : Θ ^ j ≤ Θ ^ (2 * j + 1) := pow_le_pow_right₀ hΘ (by omega)
  have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h123 := mul_le_mul (mul_le_mul_of_nonneg_right h12 hZ) h3 (by positivity) (by positivity)
  exact h123

/-- The odd tail fits under `tenTail` at `k = 2j + 1`. -/
private lemma tail_odd_le {Z Θ : ℝ} (hZ : 0 ≤ Z) (hΘ : 1 ≤ Θ) (j : ℕ) :
    ((j : ℝ) ^ 2 * 2 ^ (j + 1) * Θ ^ (j + 1) + Θ ^ j) * Z
      ≤ (((2 * j + 1 : ℕ) : ℝ) + 1) ^ 2 * 2 ^ (2 * j + 1 + 1) * Z * Θ ^ (2 * j + 1 + 1) := by
  have hΘ0 : 0 ≤ Θ := by linarith
  have h3 : Θ ^ (j + 1) ≤ Θ ^ (2 * j + 1 + 1) := pow_le_pow_right₀ hΘ (by omega)
  have h4 : Θ ^ j ≤ Θ ^ (2 * j + 1 + 1) := pow_le_pow_right₀ hΘ (by omega)
  have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (2 * j + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h22 : (1 : ℝ) ≤ 2 ^ (2 * j + 1 + 1) := one_le_pow₀ (by norm_num)
  have hc : (j : ℝ) ^ 2 * 2 ^ (j + 1) + 1
      ≤ (((2 * j + 1 : ℕ) : ℝ) + 1) ^ 2 * 2 ^ (2 * j + 1 + 1) := by
    push_cast
    have : (0 : ℝ) ≤ j := by positivity
    have hj2 : (j : ℝ) ^ 2 * 2 ^ (j + 1) ≤ (j : ℝ) ^ 2 * 2 ^ (2 * j + 1 + 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have : (j : ℝ) ^ 2 + 1 ≤ (2 * j + 1 + 1) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ (2 * j + 1 + 1))
    nlinarith
  have k1 : ((j : ℝ) ^ 2 * 2 ^ (j + 1) * Θ ^ (j + 1) + Θ ^ j)
      ≤ ((j : ℝ) ^ 2 * 2 ^ (j + 1) + 1) * Θ ^ (2 * j + 1 + 1) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ 2 * 2 ^ (j + 1))
    nlinarith
  have k2 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ Θ ^ (2 * j + 1 + 1))
  have := mul_le_mul_of_nonneg_right (k1.trans k2) hZ
  calc _ ≤ (((2 * j + 1 : ℕ) : ℝ) + 1) ^ 2 * 2 ^ (2 * j + 1 + 1) * Θ ^ (2 * j + 1 + 1) * Z := this
    _ = _ := by ring

/-- **(10), upper half, for every `k`** (the notes' `J_{k+1} ≲ J_k + R⁻¹ ∑ᵢ aᵢ J_k(Dᵢ ·)`):
under a degree bound and an interaction bound for the same weights, `R ≥ 1`,
`ν ≥ 1 + (2Λ + 2pW + 1)/R` and the scale condition `ν^(k−1) ≤ R²`,
`J_{k+1}(h) ≤ 2^(k+1) (J_k(h) + R⁻¹ ∑ᵢ wᵢ J_k(Dᵢ h)) + tenTail k ‖h‖∞²`. -/
theorem jPow_succ_le (hD : DegreeBound μ w wmax G' b' Λ) (hI : InteractionBound μ w wmax G b d)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 1) ≤ R ^ 2) (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp w) (k + 1) h
      ≤ 2 ^ (k + 1) * (jPow R (μ.dist.varOp w) k h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h))
        + tenTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h := by
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := μ.p_pos
  have hR0 : 0 < R := by linarith
  have hν1 : 1 ≤ ν := by
    have : 0 ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by positivity
    linarith
  have hZ0 := powZ_nonneg hD hI.b_nonneg
  have hΘ1 := one_le_powTheta (wmax := wmax) hν1
  have hI0 := μ.dist.infNormSq_nonneg h
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hsc' : ν ^ (2 * j) ≤ ν * R ^ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [mul_zero, pow_zero]; nlinarith
      · rw [show 2 * j = 2 * j - 1 + 1 by omega, pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left hsc (by linarith)
    have := (ten_even hD hI hR hν j hsc' h).1
    have ht := mul_le_mul_of_nonneg_right (tail_even_le hZ0 hΘ1 j) hI0
    unfold tenTail
    linarith
  · rw [show 2 * j + 1 - 1 = 2 * j by omega] at hsc
    have := (ten_odd hD hI hR hν j hsc h).1
    have ht := mul_le_mul_of_nonneg_right (tail_odd_le hZ0 hΘ1 j) hI0
    unfold tenTail
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring] at ht ⊢
    linarith

/-- **(10), lower half, for every `k`** (the notes' `J_k + R⁻¹ ∑ᵢ aᵢ J_k(Dᵢ ·) ≲ J_{k+1}`),
under the same hypotheses:
`J_k(h) + R⁻¹ ∑ᵢ wᵢ J_k(Dᵢ h) ≤ 2^(k+2) J_{k+1}(h) + tenTail k ‖h‖∞²`. -/
theorem le_jPow_succ (hD : DegreeBound μ w wmax G' b' Λ) (hI : InteractionBound μ w wmax G b d)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 1) ≤ R ^ 2) (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp w) k h
        + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h)
      ≤ 2 ^ (k + 2) * jPow R (μ.dist.varOp w) (k + 1) h
        + tenTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h := by
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := μ.p_pos
  have hR0 : 0 < R := by linarith
  have hν1 : 1 ≤ ν := by
    have : 0 ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by positivity
    linarith
  have hZ0 := powZ_nonneg hD hI.b_nonneg
  have hΘ1 := one_le_powTheta (wmax := wmax) hν1
  have hI0 := μ.dist.infNormSq_nonneg h
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hsc' : ν ^ (2 * j) ≤ ν * R ^ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [mul_zero, pow_zero]; nlinarith
      · rw [show 2 * j = 2 * j - 1 + 1 by omega, pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left hsc (by linarith)
    have := (ten_even hD hI hR hν j hsc' h).2
    have ht := mul_le_mul_of_nonneg_right (tail_even_le hZ0 hΘ1 j) hI0
    unfold tenTail
    linarith
  · rw [show 2 * j + 1 - 1 = 2 * j by omega] at hsc
    have := (ten_odd hD hI hR hν j hsc h).2
    have ht := mul_le_mul_of_nonneg_right (tail_odd_le hZ0 hΘ1 j) hI0
    unfold tenTail
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring] at ht ⊢
    rw [show 2 * j + 1 + 2 = 2 * j + 3 by ring]
    linarith

end Ten

/-! ## (9): partial sums of stars -/

/-- Smaller nonnegative weights (a partial sum of the stars) keep a degree bound. -/
theorem DegreeBound.mono {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop}
    [DecidablePred G] {b Λ : ℝ} (h : DegreeBound μ w wmax G b Λ) {v : ι → ℝ}
    (hv : ∀ j, 0 ≤ v j) (hvw : ∀ j, v j ≤ w j) : DegreeBound μ v wmax G b Λ where
  weight_nonneg := hv
  sum_weight_le := (Finset.sum_le_sum fun j _ => hvw j).trans h.sum_weight_le
  prob_le := h.prob_le
  occ_nonneg := h.occ_nonneg
  occ_le x hx := (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hvw j)
    (by split_ifs <;> norm_num)).trans (h.occ_le x hx)

/-- **The tail of (9) at `k`**: `k³ Z Θ^(2k)`. -/
noncomputable def nineTail (p wmax b' Λ b ν : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 3 * powZ p wmax b' Λ b * powTheta ν wmax ^ (2 * k)

section Nine

variable {μ : CondBern ι} {w l : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G'] {b' Λ b d R ν : ℝ}

private lemma nine_arith {JL1 JL SL JB SB JB1 I R W Z Θ c P : ℝ} {k : ℕ}
    (hR : 1 ≤ R) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hI : 0 ≤ I) (hΘ : 1 ≤ Θ) (hWΘ : 1 + 4 * W ≤ Θ)
    (hc : 1 ≤ c) (hP : 1 ≤ P)
    (hU : JL1 ≤ P * (JL + R⁻¹ * SL) + (k + 1) ^ 2 * P * Z * Θ ^ (k + 1) * I)
    (hIH : JL ≤ c * JB + c * (k : ℝ) ^ 3 * Z * Θ ^ (2 * k) * I)
    (hSL : SL ≤ c * SB + 4 * (c * (k : ℝ) ^ 3 * Z * Θ ^ (2 * k) * I) * W)
    (hLo : JB + R⁻¹ * SB ≤ 2 * P * JB1 + (k + 1) ^ 2 * P * Z * Θ ^ (k + 1) * I) :
    JL1 ≤ 2 * c * P ^ 2 * JB1
      + 2 * c * P ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 3 * Z * Θ ^ (2 * (k + 1)) * I := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hr1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hΘ0 : 0 ≤ Θ := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hP0 : 0 ≤ P := by linarith
  set τ := c * (k : ℝ) ^ 3 * Z * Θ ^ (2 * k) * I with hτ
  set T := (k + 1) ^ 2 * P * Z * Θ ^ (k + 1) * I with hT
  have hτ0 : 0 ≤ τ := by positivity
  have hT0 : 0 ≤ T := by positivity
  -- `JL + R⁻¹ SL ≤ c (2P JB1 + T) + (1 + 4W) τ`
  have s1 : JL + R⁻¹ * SL ≤ c * (2 * P * JB1 + T) + (1 + 4 * W) * τ := by
    have k1 := mul_le_mul_of_nonneg_left hSL hr0
    have k2 : R⁻¹ * (4 * τ * W) ≤ 4 * τ * W := by
      have : 0 ≤ 4 * τ * W := by positivity
      calc R⁻¹ * (4 * τ * W) ≤ 1 * (4 * τ * W) := mul_le_mul_of_nonneg_right hr1 this
        _ = 4 * τ * W := one_mul _
    have k3 := mul_le_mul_of_nonneg_left hLo hc0
    have e : R⁻¹ * (c * SB + 4 * τ * W) = c * (R⁻¹ * SB) + R⁻¹ * (4 * τ * W) := by ring
    linarith
  have s2 := mul_le_mul_of_nonneg_left s1 hP0
  -- the tails
  set Θ' := Θ ^ (2 * (k + 1)) with hΘ'
  have p1 : Θ ^ (k + 1) ≤ Θ' := pow_le_pow_right₀ hΘ (by omega)
  have p2 : (1 + 4 * W) * Θ ^ (2 * k) ≤ Θ' := by
    have : Θ ^ (2 * k) * Θ ≤ Θ' := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hΘ (by omega)
    have := mul_le_mul_of_nonneg_left hWΘ (by positivity : (0 : ℝ) ≤ Θ ^ (2 * k))
    linarith
  have hPP : P ≤ P ^ 2 := by
    calc P = P * 1 := (mul_one P).symm
      _ ≤ P * P := mul_le_mul_of_nonneg_left hP hP0
      _ = P ^ 2 := (sq P).symm
  have q1 : P * (c * T) ≤ c * P ^ 2 * ((k : ℝ) + 1) ^ 2 * Z * Θ' * I := by
    have e : P * (c * T) = c * P ^ 2 * ((k : ℝ) + 1) ^ 2 * Z * I * Θ ^ (k + 1) := by
      rw [hT]; ring
    rw [e]
    have h0 : 0 ≤ c * P ^ 2 * ((k : ℝ) + 1) ^ 2 * Z * I := by positivity
    have := mul_le_mul_of_nonneg_left p1 h0
    linarith
  have q2 : P * ((1 + 4 * W) * τ) ≤ c * P ^ 2 * (k : ℝ) ^ 3 * Z * Θ' * I := by
    have e : P * ((1 + 4 * W) * τ)
        = P * (c * (k : ℝ) ^ 3 * Z * I) * ((1 + 4 * W) * Θ ^ (2 * k)) := by
      rw [hτ]; ring
    rw [e]
    have h0 : 0 ≤ P * (c * (k : ℝ) ^ 3 * Z * I) := by positivity
    have k1 := mul_le_mul_of_nonneg_left p2 h0
    have h1 : 0 ≤ c * (k : ℝ) ^ 3 * Z * I * Θ' := by positivity
    have k2 := mul_le_mul_of_nonneg_right hPP h1
    linarith
  have q3 : T ≤ c * P ^ 2 * ((k : ℝ) + 1) ^ 2 * Z * Θ' * I := by
    have e : T = 1 * P * (((k : ℝ) + 1) ^ 2 * Z * I) * Θ ^ (k + 1) := by rw [hT]; ring
    rw [e]
    have h0 : 0 ≤ ((k : ℝ) + 1) ^ 2 * Z * I := by positivity
    have k1 : 1 * P ≤ c * P ^ 2 := mul_le_mul hc hPP hP0 hc0
    have k2 := mul_le_mul k1 p1 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right k2 h0
    linarith
  have q4 : 2 * ((k : ℝ) + 1) ^ 2 + (k : ℝ) ^ 3 ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
    push_cast
    have : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) ^ 2 + 4 * k + 2) := by positivity
    linarith
  have q5 := mul_le_mul_of_nonneg_left q4 (by positivity : (0 : ℝ) ≤ c * P ^ 2 * Z * Θ' * I)
  have e2 : P * (c * (2 * P * JB1 + T) + (1 + 4 * W) * τ)
      = 2 * c * P ^ 2 * JB1 + P * (c * T) + P * ((1 + 4 * W) * τ) := by ring
  linarith

/-- **The forms `J_k` of a partial sum**: for weights `0 ≤ l ≤ w` (`L = ∑ᵢ lᵢ Dᵢ` a partial sum
of `B = ∑ᵢ wᵢ Dᵢ`), by induction in (10) (upper half for `L`, lower half for `B`),
`J_k(L, h) ≤ 2^(k(k+2)) (J_k(B, h) + nineTail k ‖h‖∞²)` under the scale condition
`ν^(k−2) ≤ R²`. -/
theorem jPow_partial_le (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hl : ∀ i, 0 ≤ l i) (hlw : ∀ i, l i ≤ w i)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 2) ≤ R ^ 2) (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp l) k h
      ≤ 2 ^ (k * (k + 2)) * jPow R (μ.dist.varOp w) k h
        + 2 ^ (k * (k + 2)) * nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h := by
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := μ.p_pos
  have hR0 : 0 < R := by linarith
  have hν1 : 1 ≤ ν := by
    have : 0 ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by positivity
    linarith
  have hDl := hD.mono hl hlw
  have hIl := hI.mono hl hlw
  have hZ0 := powZ_nonneg hD hI.b_nonneg
  have hΘ1 := one_le_powTheta (wmax := wmax) hν1
  have hWΘ : 1 + 4 * wmax ≤ powTheta ν wmax := by
    have : 1 + 4 * wmax ≤ 2 + 8 * wmax ^ 2 := by nlinarith [sq_nonneg (4 * wmax - 1)]
    exact this.trans (sigma_le_powTheta hν1)
  have hHw := FinDist.varOp_posSemidef (ρ := μ.dist) hD.weight_nonneg
  induction k generalizing h with
  | zero =>
    simp only [jPow_zero, zero_mul, pow_zero, one_mul, nineTail, CharP.cast_eq_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero, add_zero, le_refl]
  | succ k ih =>
    have hsck : ν ^ (k - 2) ≤ R ^ 2 :=
      le_trans (pow_le_pow_right₀ hν1 (by omega)) hsc
    have hsc10 : ν ^ (k - 1) ≤ R ^ 2 := by
      rw [show k + 1 - 2 = k - 1 by omega] at hsc; exact hsc
    have hU := jPow_succ_le hDl hIl hR hν k hsc10 h
    have hLo := le_jPow_succ hD hI hR hν k hsc10 h
    have hIH := ih hsck h
    set c := (2 : ℝ) ^ (k * (k + 2)) with hc
    set τ := c * nineTail μ.p wmax b' Λ b ν k with hτ
    have hτ0 : 0 ≤ τ := by
      rw [hτ, nineTail]; have := one_le_powTheta (wmax := wmax) hν1; positivity
    have hSL : ∑ i, l i * jPow R (μ.dist.varOp l) k (μ.dist.condDiff i * h)
        ≤ c * ∑ i, w i * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h)
          + 4 * (c * (k : ℝ) ^ 3 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ (2 * k)
            * μ.dist.infNormSq h) * wmax := by
      have e : c * (k : ℝ) ^ 3 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ (2 * k)
          = τ := by rw [hτ, nineTail]; ring
      rw [e]
      calc ∑ i, l i * jPow R (μ.dist.varOp l) k (μ.dist.condDiff i * h)
          ≤ ∑ i, l i * (c * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h)
              + τ * (4 * μ.dist.infNormSq h)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hl i)
            have h1 := ih hsck (μ.dist.condDiff i * h)
            have h2 := μ.dist.infNormSq_condDiff_mul_le i h
            have h3 := mul_le_mul_of_nonneg_left h2 hτ0
            have e2 : c * nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq (μ.dist.condDiff i * h)
                = τ * μ.dist.infNormSq (μ.dist.condDiff i * h) := by rw [hτ]
            linarith
        _ = c * ∑ i, l i * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h)
              + (∑ i, l i) * (τ * (4 * μ.dist.infNormSq h)) := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ c * ∑ i, w i * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h)
              + wmax * (τ * (4 * μ.dist.infNormSq h)) := by
            have k1 : ∑ i, l i * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h)
                ≤ ∑ i, w i * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlw i)
                (jPow_nonneg hR0 hHw _ _)
            have k2 : (∑ i, l i) * (τ * (4 * μ.dist.infNormSq h))
                ≤ wmax * (τ * (4 * μ.dist.infNormSq h)) :=
              mul_le_mul_of_nonneg_right hIl.sum_weight_le
                (by have := μ.dist.infNormSq_nonneg h; positivity)
            have := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ c)
            linarith
        _ = _ := by ring
    have hIH' : jPow R (μ.dist.varOp l) k h ≤ c * jPow R (μ.dist.varOp w) k h
        + c * (k : ℝ) ^ 3 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ (2 * k)
          * μ.dist.infNormSq h := by
      have e : c * nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h
          = c * (k : ℝ) ^ 3 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ (2 * k)
            * μ.dist.infNormSq h := by rw [nineTail]; ring
      linarith
    have hP : (2 : ℝ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    rw [hP] at hLo
    unfold tenTail at hU hLo
    have hres := nine_arith hR hW hZ0 (μ.dist.infNormSq_nonneg h) hΘ1 hWΘ
      (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ c) (one_le_pow₀ (by norm_num)) hU hIH' hSL hLo
    have e1 : (2 : ℝ) ^ ((k + 1) * (k + 1 + 2)) = 2 * c * (2 ^ (k + 1)) ^ 2 := by
      rw [hc, ← pow_mul, ← pow_succ', ← pow_add]
      congr 1
      ring
    rw [e1, nineTail]
    have e2 : 2 * c * (2 ^ (k + 1)) ^ 2
        * (((k + 1 : ℕ) : ℝ) ^ 3 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ (2 * (k + 1)))
        * μ.dist.infNormSq h
        = 2 * c * (2 ^ (k + 1)) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 3 * powZ μ.p wmax b' Λ b
          * powTheta ν wmax ^ (2 * (k + 1)) * μ.dist.infNormSq h := by ring
    rw [e2]
    exact hres

/-- **(9)** (the notes' `⟨h, F_B^k h⟩ ≲ ⟨h, F_L^k h⟩` for a partial sum `L` of `B`): for weights
`0 ≤ l ≤ w`, under a degree bound and an interaction bound for `w`, `R ≥ 1`,
`ν ≥ 1 + (2Λ + 2pW + 1)/R` and the scale condition `ν^(k−2) ≤ R²`,
`⟨h, F_B^k h⟩ ≤ 2^(k(k+2)) ⟨h, F_L^k h⟩ + nineTail k ‖h‖∞²`. With `z = F_B^k h`, the weighted
Cauchy–Schwarz inequality for the form of `F_L^k` gives
`2⟨h, z⟩ ≤ c ⟨h, F_L^k h⟩ + c⁻¹ J_k(L, z)`, and `J_k(L, z) ≤ c (J_k(B, z) + …)` with
`J_k(B, z) = ⟨h, z⟩` (gap c of the plan). -/
theorem re_jInner_resolvent_pow_le_partial (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hl : ∀ i, 0 ≤ l i) (hlw : ∀ i, l i ≤ w i)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 2) ≤ R ^ 2) (h : JVec μ.dist.Supp A) :
    (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
      ≤ 2 ^ (k * (k + 2)) * (jInner h (resolvent R (μ.dist.varOp l) ^ k * h)).re
        + nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h := by
  have hR0 : 0 < R := by linarith
  have hHw := FinDist.varOp_posSemidef (ρ := μ.dist) hD.weight_nonneg
  have hHl := FinDist.varOp_posSemidef (ρ := μ.dist) hl
  set z := resolvent R (μ.dist.varOp w) ^ k * h with hz
  set c := (2 : ℝ) ^ (k * (k + 2)) with hc
  have hc0 : 0 < c := by positivity
  have hxz : jPow R (μ.dist.varOp w) k z = (jInner h z).re := by
    rw [jPow, hz, ← Matrix.mul_assoc, mOp_pow_mul_resolvent_pow hR0 hHw, Matrix.one_mul,
      re_jInner_comm]
  have hzL : resolvent R (μ.dist.varOp l) ^ k * (mOp R (μ.dist.varOp l) ^ k * z) = z := by
    rw [← Matrix.mul_assoc, resolvent_pow_mul_mOp_pow hR0 hHl, Matrix.one_mul]
  have hY := two_mul_re_jInner_mul_le (resolvent_pow_nonneg hR0 hHl k) h
    (mOp R (μ.dist.varOp l) ^ k * z) hc0
  have hJL : (jInner (mOp R (μ.dist.varOp l) ^ k * z) z).re = jPow R (μ.dist.varOp l) k z := by
    rw [jPow, re_jInner_comm]
  rw [hzL, hJL] at hY
  have hJ := jPow_partial_le hD hI hl hlw hR hν k hsc z
  rw [hxz] at hJ
  have hIz : μ.dist.infNormSq z ≤ μ.dist.infNormSq h :=
    infNormSq_resolvent_pow_mul_le hR0 hD.weight_nonneg k h
  have hT0 : 0 ≤ nineTail μ.p wmax b' Λ b ν k := by
    have hν1 : 1 ≤ ν := by
      have := hD.occ_nonneg; have := hD.wmax_nonneg; have := μ.p_pos
      have : 0 ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by positivity
      linarith
    have := one_le_powTheta (wmax := wmax) hν1
    have := powZ_nonneg hD hI.b_nonneg
    unfold nineTail; positivity
  have k1 := mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hc0.le)
  have e : c⁻¹ * (c * (jInner h z).re + c * nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq z)
      = (jInner h z).re + nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq z := by
    field_simp
  have k2 := mul_le_mul_of_nonneg_left hIz hT0
  linarith

end Nine

/-! ## (11) under a degree bound -/

section ElevenDegree

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G'] {b' Λ b d R ν : ℝ}

/-- **(11) under a degree bound**, with the parameter `ν` of (9) and (10): for
`ν ≥ 1 + (2Λ + 2pW + 1)/R` and `ν^(k−1) ≤ R²`,
`S_{k+1}(h) ≤ (2^(⌊k/2⌋+2) − 1) R ⟨h, F^k h⟩ + 2^k (k+1) ν^k ((32 p² W³ b + 2Wb')/R²) ‖h‖∞²`
(`sPow_succ_le` at `a = 2Λ + 2pW`, `c = 2Wb'`). -/
theorem sPow_succ_le_of_degreeBound (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ) (hsc : ν ^ (k - 1) ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    sPow μ.dist R w (k + 1) h
      ≤ (2 ^ (k / 2 + 2) - 1) * R * (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
        + 2 ^ k * (k + 1) * ν ^ k
          * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2) * μ.dist.infNormSq h := by
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := μ.p_pos
  have hb := hI.b_nonneg; have hb' := hD.b_nonneg
  have hR0 : 0 < R := by linarith
  have h1a : 1 + (2 * Λ + 2 * μ.p * wmax) / R ≤ ν := by
    have : (2 * Λ + 2 * μ.p * wmax) / R ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R :=
      div_le_div_of_nonneg_right (by linarith) hR0.le
    linarith
  have h0 : 0 ≤ 1 + (2 * Λ + 2 * μ.p * wmax) / R := by positivity
  have hsc' : (1 + (2 * Λ + 2 * μ.p * wmax) / R) ^ (k - 1) ≤ R ^ 2 :=
    (pow_le_pow_left₀ h0 h1a _).trans hsc
  have hS := sPow_succ_le hI hR (by positivity) (by positivity) (energy_le_of_degreeBound hD) k
    hsc' h
  have hk : (1 + (2 * Λ + 2 * μ.p * wmax) / R) ^ k ≤ ν ^ k := pow_le_pow_left₀ h0 h1a k
  have hT : 0 ≤ 2 ^ k * ((k : ℝ) + 1)
      * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2) * μ.dist.infNormSq h := by
    have := μ.dist.infNormSq_nonneg h; positivity
  have := mul_le_mul_of_nonneg_left hk hT
  have e1 : 2 ^ k * ((k : ℝ) + 1) * (1 + (2 * Λ + 2 * μ.p * wmax) / R) ^ k
        * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2) * μ.dist.infNormSq h
      = 2 ^ k * ((k : ℝ) + 1) * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2)
        * μ.dist.infNormSq h * (1 + (2 * Λ + 2 * μ.p * wmax) / R) ^ k := by ring
  have e2 : 2 ^ k * ((k : ℝ) + 1) * ν ^ k
        * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2) * μ.dist.infNormSq h
      = 2 ^ k * ((k : ℝ) + 1) * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2)
        * μ.dist.infNormSq h * ν ^ k := by ring
  linarith

end ElevenDegree

/-! ## The law of copies -/

section Copies

variable {W V : Type} [Fintype W] [DecidableEq W] {n : ℕ} [Fintype V] [DecidableEq V]
  (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **(9) on the law of copies**: under the hypotheses of `interactionBound_vertWeight` (S2), for
sets `U' ⊆ U` of host vertices with `|U| ≤ v`, the stars of `U'` form a partial sum of the stars
of `U`, so with `D = ⌈4np⌉`, `a = 2|U|D + 2p v n`, `ν ≥ 1 + (a + 1)/R` and `ν^(k−2) ≤ R²`,
`⟨h, F_U^k h⟩ ≤ 2^(k(k+2)) ⟨h, F_{U'}^k h⟩ + nineTail k ‖h‖∞²`, the degree event of
`degreeBound_vertWeight` supplying (6). -/
theorem re_jInner_resolvent_pow_vertWeight_le {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (m : ℕ)
    (hm : ((Fintype.card V * m : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U U' : Finset W}
    (hU : U.card ≤ Fintype.card V) (hU' : U' ⊆ U) {R ν : ℝ} (hR : 1 ≤ R)
    (hν : 1 + (2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n) + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 2) ≤ R ^ 2) (h : JVec (negDist T H hE q).Supp A) :
    (jInner h (resolvent R ((negDist T H hE q).varOp (T.vertWeight U)) ^ k * h)).re
      ≤ 2 ^ (k * (k + 2))
          * (jInner h (resolvent R ((negDist T H hE q).varOp (T.vertWeight U')) ^ k * h)).re
        + nineTail q.p (Fintype.card V * n) (2 * n * Real.exp (-(cTail * n * q.p)))
            (U.card * dThr n q) (n ^ 2 / 2 ^ m + 2 * n * Real.exp (-(cTail * n * q.p))) ν k
          * (negDist T H hE q).infNormSq h :=
  re_jInner_resolvent_pow_le_partial (degreeBound_vertWeight T hE q hU)
    (interactionBound_vertWeight (T := T) hE q hθ hγ hn hc0 hc1 hp hK m hm hU)
    (T.vertWeight_nonneg U') (T.vertWeight_mono hU') hR hν k hsc h

/-- **(11) on the law of copies**: under the hypotheses of `interactionBound_vertWeight` (S2), for
a set `U` of at most `v` host vertices, with `a = 2|U|D + 2p v n`, `ν ≥ 1 + (a + 1)/R` and
`ν^(k−1) ≤ R²`,
`S_{k+1}(h) ≤ (2^(⌊k/2⌋+2) − 1) R ⟨h, F_U^k h⟩ + 2^k (k+1) ν^k ((32 p² (vn)³ δ + 2 v n δ')/R²)
‖h‖∞²` with `δ = n²/2^m + 2n e^{−c₀ np}` and `δ' = 2n e^{−c₀ np}`. -/
theorem sPow_succ_vertWeight_le {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ)
    (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (m : ℕ)
    (hm : ((Fintype.card V * m : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) {R ν : ℝ} (hR : 1 ≤ R)
    (hν : 1 + (2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n) + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 1) ≤ R ^ 2) (h : JVec (negDist T H hE q).Supp A) :
    sPow (negDist T H hE q) R (T.vertWeight U) (k + 1) h
      ≤ (2 ^ (k / 2 + 2) - 1) * R
          * (jInner h (resolvent R ((negDist T H hE q).varOp (T.vertWeight U)) ^ k * h)).re
        + 2 ^ k * (k + 1) * ν ^ k
          * ((32 * q.p ^ 2 * (Fintype.card V * n) ^ 3
              * (n ^ 2 / 2 ^ m + 2 * n * Real.exp (-(cTail * n * q.p)))
            + 2 * (Fintype.card V * n) * (2 * n * Real.exp (-(cTail * n * q.p)))) / R ^ 2)
          * (negDist T H hE q).infNormSq h :=
  sPow_succ_le_of_degreeBound (degreeBound_vertWeight T hE q hU)
    (interactionBound_vertWeight (T := T) hE q hθ hγ hn hc0 hc1 hp hK m hm hU) hR hν k hsc h

end Copies

end QuantumQueryProblems.FourCycle.Subgraph
