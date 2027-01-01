import QuantumQueryProblems.FourCycle.Subgraph.Forests
import QuantumQueryProblems.FourCycle.Subgraph.QueryError

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: differences after averaging, for degree `d`

Milestone S7 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 6, "S7. Forests and
smoothing for degree `d`"), third part: **(14)** and **(15)** of the notes
(`subgraph-interpolation.tex`, p. 7, "The smoothed vector" and "The query error"), with explicit
constants and tails, on a rooted-forest family (`Subgraph.Forests`) of the law of copies.

**Notation.** For a forest family `𝔉` with `r` slots, a vector `y_C` for each copy and a level `t`,
`famLev hE q 𝔉 y t = ∑_{(C, L) ∈ 𝔉} ∑_{J ⊑ L, |J| = t} ‖D_J y_C‖²` (`levSum`, ordered sublists of
`L`): the notes' `n^r ‖𝒟_A y‖_av²` summed over the sublists `A` of size `t`. The smoothed vector
is `h_l = F_C^l f` (`F_C = copyAvg`), the query error is `q_l = [Qₑ, F_C^l] f`
(`queryErrPow`, with `queryErrPow … 1 = queryErr` of S4). The energy coefficient of (6) is
`a = 2Λ + 2pW`; `τ = mixTail p W b' b d` is the tail of (7).

**Hypotheses.** `ForestHyp` (S4's star hypotheses and S3's degree events), `1 ≤ n ≤ W`, `R ≥ 1`,
and two size conditions on `R`: `12 r² 8^r ≤ R²` (to absorb the term `c₁ ‖D_J y‖²` of (13), gap g
of the plan, since `c₁ = (1+p)(pd)² ≤ 1`) and `mixConst a r ≤ R²` (the notes' `√D/R ≤ 1`).
Both hold for large `N` in the regime of the notes (`R = D^{(d+1)/(d+2)}`, `D → ∞`).

## Main results

* **The resolvent identity** (`ordProd_mul_resolvent_eq`): `D_J F = F D_J + R⁻¹ F [B, D_J] F`,
  from `F (I + B/R) = I`; hence, with (13) and the absorption (`jNormSq_ordProd_resolvent_mul_le`),
  `‖D_J F u‖² ≤ 4 ‖D_J u‖² + 12 t² 8ᵗ (mixConst a t / R²) properSum(J, F u)
  + 12 t² 4ᵗ (τ/R²) ‖F u‖∞²`.
* **(14), first bound** (`ForestFamily.famLev_smooth_le`): for every `l` and every level `t ≤ r`,
  `famLev(h_l, t) ≤ smoothY r^{l+t} (2^r n^{r−t} aᵗ ‖f‖² + smoothTail ‖f‖∞²)`, with
  `smoothY r = 5 + 12 r³ 16^r`. Divided by `n^r`, the coefficient of `‖f‖²` is
  `smoothY r^{l+t} 2^r (a/n)ᵗ`, which is `O(pᵗ)` when `a = O(np)`; for a unit vector `f` with the
  `‖f‖∞²` term separate this is the notes' `‖𝒟_A h_l‖_av² ≲ pᵗ`. Induction
  on `l`, then on `t`, from (12) at `l = 0` (`choose r t ≤ 2^r`); one step is
  `famLev_copyAvg_step_le`, the proper sublists of `J` are regrouped by level
  (`sum_levSum_cutSum_le`, at most `2^r` lists per sublist), and
  `p^{t−t'} n^{r−t'} a^{t'} ≤ n^{r−t} aᵗ` (`levelBound_mono`, from `pn ≤ a`).
* **(14), second bound** (`ForestFamily.sum_jNormSq_ordProd_smooth_le`): for the full list and
  `2c ≥ r`, `∑_𝔉 ‖D_L h_c‖² ≤ smoothConst ‖f‖² + smoothTailB ‖f‖∞²`, with
  `smoothConst = 2 forestConst r · R^r
  + 6 c² r² 16^r (1 + r · mixConst a r) smoothY r^{c+r} a^r/R²`:
  iterate the identity down to `F^c D_L f` (`(12)`) and pay for each `[B, D_L] h_l` by (13) and
  the first bound. Divided by `n^r`, the coefficient of `‖f‖²` is `O((R/n)^r)` when
  `mixConst a r · a^r ≲ R^{r+2}` (from `R^{d+2} = D^{d+1}` and `a = O(np)`); for a unit vector `f`
  with the `‖f‖∞²` term separate this is the notes' `‖𝒟_A h_b‖_av² ≲ (R/n)^s`. The notes state
  this bound for every `A ⊆ [r]`; it is used for the full list of a family (the local
  discrepancy takes the `s = d` selected edges as the children), and a sublist `A` is the full
  list of the family with `|A|` children obtained by fixing the other children, as the notes
  reduce (12) to `A = [r]`.
* **(15)** (`ForestFamily.famLev_queryErrPow_le`): for a family whose lists avoid `e`, every `l`
  and every level `t ≤ r`,
  `famLev(q_l, t) ≤ queryY r^{l+t} (p · 128 (r+1) 16^r smoothY r · Φ_t
  + 48 r² 8^r n^r τ ‖f‖∞²)/R²`, where `Φ_t` is the right side of the first bound of (14)
  without the power of `smoothY` and `queryY r = 16 + 24 r³ 16^r`. Divided by `n^r`, the
  coefficient of `‖f‖²` is `queryY r^{l+t} p · 128 (r+1) 16^r smoothY r · 2^r (a/n)ᵗ / R²`, which
  is `O(R⁻² p^{t+1})` when `a = O(np)`; for a unit vector `f` with the `‖f‖∞²` terms separate
  this is the notes' `‖𝒟_A q_b‖_av² ≲ R⁻² p^{s+1}`. The recursion is the notes':
  `q_{l+1} = F (q_l + (h_C(e)/R) Kₑ h_{l+1})` (`queryErrPow_succ`, S4's `copyAvg_phase_comm`),
  the second bound of (13) for `D_J Kₑ` (`jNormSq_ordProd_recordComm_le`, from S3's
  `sqrt_jNormSq_ordProd_recordComm_le_wAX`, `e ∉ J`), and the first bound of (14).

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). The level sums
of a family of states, the smoothing steps, (14), the query error `queryErrPow` and (15) are stated
in the namespace `Extra` for the law with an extra forbidden family `Fc`. The names above are the
case `Fc = ∅`, made by `empty_family` (`Subgraph.ExtraFamily`), with the statements they had before.
The constants do not depend on the law.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Quadratic (InteractionBound jNormSq_add_le_two
  jNormSq_sub_le_two)
open scoped Matrix MatrixOrder ComplexOrder

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {A : Type} [Fintype A] [DecidableEq A]

/-! ## The resolvent identity and one smoothing step -/

section Generic

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G'] {b b' d Λ R : ℝ}

private lemma jNormSq_zero_smoothD {X : Type} [Fintype X] : jNormSq (0 : JVec X A) = 0 := by
  simp [jNormSq, qNormSq_def]

/-- `c₁ = (1+p)(pd)² ≤ 1` under an interaction bound (`pd ≤ 2/5`, `p ≤ 1/2`). -/
theorem c1_le_one (hI : InteractionBound μ w wmax G b d) : (1 + μ.p) * (μ.p * d) ^ 2 ≤ 1 := by
  have hp := μ.p_pos; have hp2 := μ.p_le_half; have hd := hI.d_nonneg
  have hpd := hI.p_mul_d_le
  have hx : 0 ≤ μ.p * d := mul_nonneg hp.le hd
  have : (μ.p * d) ^ 2 ≤ 4 / 25 := by nlinarith
  nlinarith

/-- **The resolvent identity** ([notes, p. 7]): `D_J F = F D_J + R⁻¹ F [B, D_J] F`, from
`F (I + B/R) = (I + B/R) F = I`. -/
theorem ordProd_mul_resolvent_eq (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (J : List ι) :
    ordProd μ.dist.condDiff J * resolvent R (μ.dist.varOp w)
      = resolvent R (μ.dist.varOp w) * ordProd μ.dist.condDiff J
        + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * (μ.dist.varOp w * ordProd μ.dist.condDiff J
            - ordProd μ.dist.condDiff J * μ.dist.varOp w)
          * resolvent R (μ.dist.varOp w)) := by
  have hH := FinDist.varOp_posSemidef (ρ := μ.dist) hw
  set F := resolvent R (μ.dist.varOp w)
  set M := mOp R (μ.dist.varOp w)
  set DJ := ordProd μ.dist.condDiff J
  have h1 : F * M = 1 := resolvent_mul_mOp hR hH
  have h2 : M * F = 1 := mOp_mul_resolvent hR hH
  have h3 := mOp_comm R (μ.dist.varOp w) DJ
  have e : DJ * F = F * (M * DJ - DJ * M) * F + F * DJ * (M * F) := by
    have : DJ * F = F * M * DJ * F := by rw [h1, Matrix.one_mul]
    rw [this]; noncomm_ring
  rw [e, h3, h2, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, add_comm]

/-- **One smoothing step** ([notes, p. 7]): for a list `J` of `t` distinct slots with
`12 t² 8ᵗ ≤ R²`, by the resolvent identity, the first bound of (13) and the absorption of its
term `c₁ ‖D_J F u‖²` (`c₁ ≤ 1`),
`‖D_J F u‖² ≤ 4 ‖D_J u‖² + 12 t² 8ᵗ (mixConst a t / R²) properSum(J, F u)
+ 12 t² 4ᵗ (τ/R²) ‖F u‖∞²`. -/
theorem jNormSq_ordProd_resolvent_mul_le (hI : InteractionBound μ w wmax G b d)
    (hD : DegreeBound μ w wmax G' b' Λ) (hw2 : ∀ j, w j ≤ 2) (hR : 0 < R) {J : List ι}
    (hJ : J.Nodup) (hRabs : 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length ≤ R ^ 2)
    (u : JVec μ.dist.Supp A) :
    jNormSq (ordProd μ.dist.condDiff J * (resolvent R (μ.dist.varOp w) * u))
      ≤ 4 * jNormSq (ordProd μ.dist.condDiff J * u)
        + 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
          * (mixConst (2 * Λ + 2 * μ.p * wmax) J.length / R ^ 2)
          * properSum μ J (resolvent R (μ.dist.varOp w) * u)
        + 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length * (mixTail μ.p wmax b' b d / R ^ 2)
          * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * u) := by
  have hw := hI.weight_nonneg
  set F := resolvent R (μ.dist.varOp w)
  set DJ := ordProd μ.dist.condDiff J
  set Bc := μ.dist.varOp w * DJ - DJ * μ.dist.varOp w
  set t := J.length
  have e : DJ * (F * u) = F * (DJ * u) + ((R⁻¹ : ℝ) : ℂ) • (F * (Bc * (F * u))) := by
    rw [← Matrix.mul_assoc, ordProd_mul_resolvent_eq hR hw J, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  set X2 := jNormSq (DJ * (F * u))
  set U := jNormSq (DJ * u)
  set PS := properSum μ J (F * u)
  set I := μ.dist.infNormSq (F * u)
  set c1 := (1 + μ.p) * (μ.p * d) ^ 2
  set mc := mixConst (2 * Λ + 2 * μ.p * wmax) t
  set τ := mixTail μ.p wmax b' b d
  have h13 : jNormSq (Bc * (F * u)) ≤ 3 * t ^ 2 * 8 ^ t * (c1 * X2 + mc * PS)
      + 3 * t ^ 2 * 4 ^ t * τ * I :=
    jNormSq_varOp_comm_ordProd_le hI hD hw2 hJ (F * u)
  have hY1 : jNormSq (F * (DJ * u)) ≤ U := FinDist.jNormSq_resolvent_mul_le hR hw _
  have hY2 : jNormSq (((R⁻¹ : ℝ) : ℂ) • (F * (Bc * (F * u))))
      ≤ (R ^ 2)⁻¹ * jNormSq (Bc * (F * u)) := by
    rw [jNormSq_smul, Complex.normSq_ofReal, ← mul_inv, ← sq]
    exact mul_le_mul_of_nonneg_left (FinDist.jNormSq_resolvent_mul_le hR hw _)
      (inv_nonneg.mpr (sq_nonneg R))
  have hX : X2 ≤ 2 * U + 2 * ((R ^ 2)⁻¹ * jNormSq (Bc * (F * u))) := by
    have := jNormSq_add_le_two (F * (DJ * u)) (((R⁻¹ : ℝ) : ℂ) • (F * (Bc * (F * u))))
    rw [← e] at this
    linarith
  set z := (R ^ 2)⁻¹ with hz
  have hz0 : 0 ≤ z := inv_nonneg.mpr (sq_nonneg R)
  have hzR : z * R ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hc1 := c1_le_one hI
  have hc10 : 0 ≤ c1 := by have := μ.p_pos; have := hI.d_nonneg; positivity
  have hX0 : 0 ≤ X2 := jNormSq_nonneg _
  have hmc0 : 0 ≤ mc * PS := by
    have : 0 ≤ mc := by
      unfold mc mixConst
      have := hD.occ_nonneg; have := hD.wmax_nonneg; have := μ.p_pos; positivity
    exact mul_nonneg this (properSum_nonneg μ J _)
  have hτ0 : 0 ≤ τ * I := mul_nonneg (mixTail_nonneg hI hD) (μ.dist.infNormSq_nonneg _)
  -- absorption: `2 z · 3 t² 8ᵗ c₁ ≤ 1/2`
  have hab : 2 * z * (3 * t ^ 2 * 8 ^ t * c1) ≤ 1 / 2 := by
    have h1 : 3 * (t : ℝ) ^ 2 * 8 ^ t * c1 ≤ 3 * t ^ 2 * 8 ^ t := by
      have : (0 : ℝ) ≤ 3 * t ^ 2 * 8 ^ t := by positivity
      nlinarith
    have h2 : 2 * z * (3 * t ^ 2 * 8 ^ t * c1) ≤ 2 * z * (3 * t ^ 2 * 8 ^ t) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * z * (3 * (t : ℝ) ^ 2 * 8 ^ t) ≤ 2 * z * (R ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 2 * z * (R ^ 2 / 4) = 1 / 2 := by
      rw [show 2 * z * (R ^ 2 / 4) = z * R ^ 2 / 2 by ring, hzR]
    linarith
  have hX' : X2 ≤ 2 * U + 2 * z * (3 * t ^ 2 * 8 ^ t * c1) * X2
      + 2 * z * (3 * t ^ 2 * 8 ^ t * (mc * PS) + 3 * t ^ 2 * 4 ^ t * (τ * I)) := by
    have := mul_le_mul_of_nonneg_left h13 hz0
    nlinarith
  have hX'' : X2 * (1 / 2) ≤ 2 * U
      + 2 * z * (3 * t ^ 2 * 8 ^ t * (mc * PS) + 3 * t ^ 2 * 4 ^ t * (τ * I)) := by
    have : 2 * z * (3 * t ^ 2 * 8 ^ t * c1) * X2 ≤ 1 / 2 * X2 :=
      mul_le_mul_of_nonneg_right hab hX0
    linarith
  have e1 : 12 * (t : ℝ) ^ 2 * 8 ^ t * (mc / R ^ 2) * PS
      = 4 * z * (3 * t ^ 2 * 8 ^ t * (mc * PS)) := by rw [hz, div_eq_mul_inv]; ring
  have e2 : 12 * (t : ℝ) ^ 2 * 4 ^ t * (τ / R ^ 2) * I
      = 4 * z * (3 * t ^ 2 * 4 ^ t * (τ * I)) := by rw [hz, div_eq_mul_inv]; ring
  rw [e1, e2]
  linarith

/-- **Iterating the resolvent identity**:
`‖D_L F^c u − F^c D_L u‖ ≤ ∑_{j < c} R⁻¹ ‖[B, D_L] F^{j+1} u‖`. -/
theorem sqrt_jNormSq_ordProd_resolvent_pow_sub_le (hR : 0 < R) (hw : ∀ i, 0 ≤ w i)
    (L : List ι) (u : JVec μ.dist.Supp A) (c : ℕ) :
    √(jNormSq (ordProd μ.dist.condDiff L * (resolvent R (μ.dist.varOp w) ^ c * u)
        - resolvent R (μ.dist.varOp w) ^ c * (ordProd μ.dist.condDiff L * u)))
      ≤ ∑ j ∈ Finset.range c, R⁻¹ * √(jNormSq ((μ.dist.varOp w * ordProd μ.dist.condDiff L
          - ordProd μ.dist.condDiff L * μ.dist.varOp w)
          * (resolvent R (μ.dist.varOp w) ^ (j + 1) * u))) := by
  set F := resolvent R (μ.dist.varOp w)
  set DL := ordProd μ.dist.condDiff L
  set Bc := μ.dist.varOp w * DL - DL * μ.dist.varOp w
  induction c with
  | zero => simp [jNormSq_zero_smoothD]
  | succ c ih =>
    rw [Finset.sum_range_succ]
    have e : DL * (F ^ (c + 1) * u) - F ^ (c + 1) * (DL * u)
        = F * (DL * (F ^ c * u) - F ^ c * (DL * u))
          + ((R⁻¹ : ℝ) : ℂ) • (F * (Bc * (F ^ (c + 1) * u))) := by
      have h1 : DL * (F ^ (c + 1) * u) = F * (DL * (F ^ c * u))
          + ((R⁻¹ : ℝ) : ℂ) • (F * (Bc * (F ^ (c + 1) * u))) := by
        have h0 : F ^ (c + 1) * u = F * (F ^ c * u) := by rw [pow_succ', Matrix.mul_assoc]
        rw [h0, ← Matrix.mul_assoc DL F, ordProd_mul_resolvent_eq hR hw L, Matrix.add_mul,
          Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      have h2 : F ^ (c + 1) * (DL * u) = F * (F ^ c * (DL * u)) := by
        rw [pow_succ', Matrix.mul_assoc]
      rw [h1, h2, Matrix.mul_sub]
      exact add_sub_right_comm _ _ _
    rw [e]
    refine (sqrt_jNormSq_add_le _ _).trans ?_
    have k1 : √(jNormSq (F * (DL * (F ^ c * u) - F ^ c * (DL * u))))
        ≤ √(jNormSq (DL * (F ^ c * u) - F ^ c * (DL * u))) :=
      Real.sqrt_le_sqrt (FinDist.jNormSq_resolvent_mul_le hR hw _)
    have k2 : √(jNormSq (((R⁻¹ : ℝ) : ℂ) • (F * (Bc * (F ^ (c + 1) * u)))))
        ≤ R⁻¹ * √(jNormSq (Bc * (F ^ (c + 1) * u))) := by
      rw [jNormSq_smul, Complex.normSq_ofReal, Real.sqrt_mul (mul_self_nonneg _),
        Real.sqrt_mul_self (inv_nonneg.mpr hR.le)]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (FinDist.jNormSq_resolvent_mul_le hR hw _)) (inv_nonneg.mpr hR.le)
    linarith

/-- **Iterating, squared**:
`‖D_L F^c u‖² ≤ 2 ‖F^c D_L u‖² + 2c ∑_{j < c} R⁻² ‖[B, D_L] F^{j+1} u‖²`. -/
theorem jNormSq_ordProd_resolvent_pow_le (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (L : List ι)
    (u : JVec μ.dist.Supp A) (c : ℕ) :
    jNormSq (ordProd μ.dist.condDiff L * (resolvent R (μ.dist.varOp w) ^ c * u))
      ≤ 2 * jNormSq (resolvent R (μ.dist.varOp w) ^ c * (ordProd μ.dist.condDiff L * u))
        + 2 * c * ∑ j ∈ Finset.range c, (R ^ 2)⁻¹
          * jNormSq ((μ.dist.varOp w * ordProd μ.dist.condDiff L
            - ordProd μ.dist.condDiff L * μ.dist.varOp w)
            * (resolvent R (μ.dist.varOp w) ^ (j + 1) * u)) := by
  set F := resolvent R (μ.dist.varOp w)
  set DL := ordProd μ.dist.condDiff L
  set Bc := μ.dist.varOp w * DL - DL * μ.dist.varOp w
  set E := DL * (F ^ c * u) - F ^ c * (DL * u)
  have hx : DL * (F ^ c * u) = F ^ c * (DL * u) + E := by simp only [E]; abel
  have h1 : jNormSq (DL * (F ^ c * u)) ≤ 2 * jNormSq (F ^ c * (DL * u)) + 2 * jNormSq E := by
    rw [hx]; exact jNormSq_add_le_two _ _
  have h2 := sqrt_jNormSq_ordProd_resolvent_pow_sub_le hR hw L u c
  have h3 : jNormSq E ≤ (∑ j ∈ Finset.range c, R⁻¹ * √(jNormSq (Bc * (F ^ (j + 1) * u)))) ^ 2 := by
    rw [← Real.sq_sqrt (jNormSq_nonneg E)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.range c)
    (f := fun j => R⁻¹ * √(jNormSq (Bc * (F ^ (j + 1) * u))))
  rw [card_range] at h4
  have e : ∀ j, (R⁻¹ * √(jNormSq (Bc * (F ^ (j + 1) * u)))) ^ 2
      = (R ^ 2)⁻¹ * jNormSq (Bc * (F ^ (j + 1) * u)) := fun j => by
    rw [mul_pow, Real.sq_sqrt (jNormSq_nonneg _), inv_pow]
  simp_rw [e] at h4
  nlinarith

end Generic

/-! ## Regrouping the sublists of the sublists -/

section Regroup

variable (μ : CondBern ι)

/-- **The cut sublist sum**: `p^{t−|J'|} ‖D_{J'} g‖²` for `|J'| < s`, and `0` otherwise. -/
noncomputable def cutSum (s t : ℕ) (g : JVec μ.dist.Supp A) (J' : List ι) : ℝ :=
  if J'.length < s then μ.p ^ (t - J'.length) * jNormSq (ordProd μ.dist.condDiff J' * g) else 0

variable {μ}

theorem cutSum_nonneg (s t : ℕ) (g : JVec μ.dist.Supp A) (J' : List ι) : 0 ≤ cutSum μ s t g J' := by
  unfold cutSum
  split_ifs
  · exact mul_nonneg (pow_nonneg μ.p_pos.le _) (jNormSq_nonneg _)
  · exact le_rfl

/-- A level sum of nonnegative terms is at most the sum over all sublists. -/
theorem levSum_le_sum_sublists {κ : Type*} {ψ : List κ → ℝ} (hψ : ∀ J, 0 ≤ ψ J) (L : List κ)
    (t : ℕ) : levSum ψ L t ≤ (L.sublists.map ψ).sum := by
  unfold levSum
  exact List.sum_le_sum fun J _ => by split_ifs; exacts [le_rfl, hψ J]

/-- **Regrouping by level**: `∑_{J ⊑ L, |J| = t} ∑_{J' ⊑ J} cutSum s t g J'
≤ 2^{|L|} ∑_{t' < s} p^{t−t'} ∑_{J ⊑ L, |J| = t'} ‖D_J g‖²`
(`sum_sublists_sublists_le`, `sum_sublists_ite_lt_eq`). -/
theorem levSum_cutSum_le (s t : ℕ) (g : JVec μ.dist.Supp A) (L : List ι) :
    levSum (fun J => (J.sublists.map (cutSum μ s t g)).sum) L t
      ≤ 2 ^ L.length * ∑ t' ∈ Finset.range s, μ.p ^ (t - t')
        * levSum (fun J => jNormSq (ordProd μ.dist.condDiff J * g)) L t' := by
  refine (levSum_le_sum_sublists (fun J => sum_map_nonneg fun J' _ => cutSum_nonneg s t g J')
    L t).trans ?_
  refine (sum_sublists_sublists_le _ (cutSum_nonneg s t g) L).trans (le_of_eq ?_)
  congr 1
  exact sum_sublists_ite_lt_eq (fun t' => μ.p ^ (t - t'))
    (fun J => jNormSq (ordProd μ.dist.condDiff J * g)) L s

/-- The proper-sublist sum at level `t` is a cut sum. -/
theorem properSum_eq_cutSum {J : List ι} {t : ℕ} (hJ : J.length = t) (g : JVec μ.dist.Supp A) :
    properSum μ J g = (J.sublists.map (cutSum μ t t g)).sum := by
  unfold properSum cutSum
  rw [hJ]

/-- The full weighted sublist sum at level `t` is a cut sum (every sublist has length `≤ t`). -/
theorem fullSum_eq_cutSum {J : List ι} {t : ℕ} (hJ : J.length = t) (g : JVec μ.dist.Supp A) :
    (J.sublists.map fun J' => μ.p ^ (J.length - J'.length)
        * jNormSq (ordProd μ.dist.condDiff J' * g)).sum
      = (J.sublists.map (cutSum μ (t + 1) t g)).sum := by
  refine congrArg List.sum (List.map_congr_left fun J' hJ' => ?_)
  have := (List.mem_sublists.1 hJ').length_le
  unfold cutSum
  rw [ite_eq_left (by omega), hJ]

end Regroup

/-! ## Family sums -/

namespace Extra

section FamilySums

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The level sum over a forest family**:
`famLev hE q 𝔉 y t = ∑_{(C, L) ∈ 𝔉} ∑_{J ⊑ L, |J| = t} ‖D_J y_C‖²`. -/
noncomputable def famLev {r : ℕ} (F : ForestFamily T H r)
    (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) (t : ℕ) : ℝ :=
  ∑ m ∈ F.mem, levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * y m.1)) m.2 t

variable {hE Fc q}

theorem famLev_nonneg {r : ℕ} (F : ForestFamily T H r)
    (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) (t : ℕ) : 0 ≤ famLev hE Fc q F y t :=
  sum_nonneg fun _ _ => levSum_nonneg (fun _ => jNormSq_nonneg _) _ _

/-- **The cut sums over a family**: `∑_𝔉 ∑_{|J| = t} ∑_{J' ⊑ J} cutSum s t (y_C) J'
≤ 2^r ∑_{t' < s} p^{t−t'} famLev(y, t')`. -/
theorem sum_levSum_cutSum_le {r : ℕ} (F : ForestFamily T H r)
    (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) (s t : ℕ) :
    ∑ m ∈ F.mem, levSum (fun J => (J.sublists.map (cutSum (subCB T H hE Fc q) s t (y m.1))).sum)
        m.2 t
      ≤ 2 ^ r * ∑ t' ∈ Finset.range s, q.p ^ (t - t') * famLev hE Fc q F y t' := by
  have h : ∀ m ∈ F.mem, levSum (fun J => (J.sublists.map
        (cutSum (subCB T H hE Fc q) s t (y m.1))).sum) m.2 t
      ≤ 2 ^ r * ∑ t' ∈ Finset.range s, q.p ^ (t - t')
        * levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * y m.1)) m.2 t' := by
    intro m hm
    have := levSum_cutSum_le (μ := subCB T H hE Fc q) s t (y m.1) m.2
    rwa [F.length_eq hm] at this
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun t' _ => ?_
  rw [famLev, mul_sum]

end FamilySums

end Extra

empty_family famLev famLev_nonneg sum_levSum_cutSum_le

section FamilySums

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- A level sum of a constant is at most `2^r` times it. -/
theorem sum_levSum_const_le {r : ℕ} (F : ForestFamily T H r) {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    ∑ m ∈ F.mem, levSum (fun _ => c) m.2 t ≤ 2 ^ r * (n : ℝ) ^ r * c := by
  calc ∑ m ∈ F.mem, levSum (fun _ => c) m.2 t ≤ ∑ _m ∈ F.mem, 2 ^ r * c :=
        sum_le_sum fun m hm => by
          have := levSum_le_of_le (L := m.2) hc (fun _ _ => le_rfl) t
          rwa [F.length_eq hm] at this
    _ = F.mem.card * (2 ^ r * c) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ r * (2 ^ r * c) := mul_le_mul_of_nonneg_right F.card_le (by positivity)
    _ = 2 ^ r * (n : ℝ) ^ r * c := by ring

end FamilySums

/-! ## Constants -/

/-- **The growth factor of (14)**: `5 + 12 r³ 16^r`. -/
noncomputable def smoothY (r : ℕ) : ℝ := 5 + 12 * (r : ℝ) ^ 3 * 16 ^ r

/-- **The growth factor of (15)**: `16 + 24 r³ 16^r = 2 (8 + 12 r³ 16^r)`. -/
noncomputable def queryY (r : ℕ) : ℝ := 16 + 24 * (r : ℝ) ^ 3 * 16 ^ r

/-- **The tail of the first bound of (14)**: `levTail W b' n a r + 12 r² 8^r n^r τ`. -/
noncomputable def smoothTail (p wmax b' b d : ℝ) (n : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  levTail wmax b' n a r + 12 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail p wmax b' b d

theorem one_le_smoothY (r : ℕ) : 1 ≤ smoothY r := by
  unfold smoothY; have : (0 : ℝ) ≤ 12 * (r : ℝ) ^ 3 * 16 ^ r := by positivity
  linarith

/-- **The scale of a level**: `p^{t−t'} n^{r−t'} a^{t'} ≤ n^{r−t} aᵗ` for `t' ≤ t ≤ r` and
`pn ≤ a`. -/
theorem scale_le {p a : ℝ} (hp : 0 ≤ p) (hpn : p * n ≤ a) {r t t' : ℕ} (htt : t' ≤ t)
    (ht : t ≤ r) :
    p ^ (t - t') * ((n : ℝ) ^ (r - t') * a ^ t') ≤ (n : ℝ) ^ (r - t) * a ^ t := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : (n : ℝ) ^ (r - t') = (n : ℝ) ^ (r - t) * (n : ℝ) ^ (t - t') := by
    rw [← pow_add]; congr 1; omega
  have e2 : a ^ t = a ^ t' * a ^ (t - t') := by rw [← pow_add]; congr 1; omega
  rw [e1, e2]
  have h : (p * n) ^ (t - t') ≤ a ^ (t - t') := pow_le_pow_left₀ (by positivity) hpn _
  have ha : 0 ≤ a := (by positivity : (0 : ℝ) ≤ p * n).trans hpn
  calc p ^ (t - t') * ((n : ℝ) ^ (r - t) * (n : ℝ) ^ (t - t') * a ^ t')
      = (n : ℝ) ^ (r - t) * a ^ t' * (p * n) ^ (t - t') := by rw [mul_pow]; ring
    _ ≤ (n : ℝ) ^ (r - t) * a ^ t' * a ^ (t - t') :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (n : ℝ) ^ (r - t) * (a ^ t' * a ^ (t - t')) := by ring

/-- `∑_{t' < t} Y^{l+1+t'} ≤ t Y^{l+t}` for `Y ≥ 1`. -/
theorem sum_range_pow_le {Y : ℝ} (hY : 1 ≤ Y) (l t : ℕ) :
    ∑ t' ∈ Finset.range t, Y ^ (l + 1 + t') ≤ t * Y ^ (l + t) := by
  calc ∑ t' ∈ Finset.range t, Y ^ (l + 1 + t') ≤ ∑ _t' ∈ Finset.range t, Y ^ (l + t) :=
        sum_le_sum fun t' ht' => pow_le_pow_right₀ hY (by
          have := Finset.mem_range.1 ht'; omega)
    _ = t * Y ^ (l + t) := by rw [sum_const, card_range, nsmul_eq_mul]

theorem mixConst_mono (a : ℝ) {t r : ℕ} (htr : t ≤ r) : mixConst a t ≤ mixConst a r := by
  unfold mixConst
  have : (t : ℝ) ≤ r := by exact_mod_cast htr
  have : (t : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  linarith

theorem mixConst_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℕ) : 0 ≤ mixConst a t := by
  unfold mixConst; positivity

/-- **The level bound `Φ_t` of (14)**: `2^r n^{r−t} aᵗ ‖f‖² + E ‖f‖∞²`; for `t' ≤ t ≤ r`,
`p^{t−t'} Φ_{t'} ≤ Φ_t`. -/
theorem levelBound_mono {p a N X E : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hpn : p * n ≤ a)
    (hN : 0 ≤ N) (hEX : 0 ≤ E * X) {r t t' : ℕ} (htt : t' ≤ t) (ht : t ≤ r) :
    p ^ (t - t') * (2 ^ r * (n : ℝ) ^ (r - t') * a ^ t' * N + E * X)
      ≤ 2 ^ r * (n : ℝ) ^ (r - t) * a ^ t * N + E * X := by
  have h1 := scale_le hp hpn htt ht
  have h2 : p ^ (t - t') ≤ 1 := pow_le_one₀ hp hp1
  have h3 : p ^ (t - t') * (E * X) ≤ E * X := by nlinarith [pow_nonneg hp (t - t')]
  have h4 : p ^ (t - t') * (2 ^ r * (n : ℝ) ^ (r - t') * a ^ t' * N)
      ≤ 2 ^ r * (n : ℝ) ^ (r - t) * a ^ t * N := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ r * N)
    nlinarith
  nlinarith

/-- **The constant of the second bound of (14)**:
`2 forestConst r · R^r + 6 c² r² 16^r (1 + r · mixConst a r) smoothY r^{c+r} a^r / R²`. -/
noncomputable def smoothConst (a R : ℝ) (r c : ℕ) : ℝ :=
  2 * forestConst r * R ^ r
    + 6 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2 * 16 ^ r * (1 + r * mixConst a r) * smoothY r ^ (c + r)
      * (a ^ r / R ^ 2)

/-- **The tail of the second bound of (14)**: `2 forestTail + 6 c² r² ((1 + r) 8^r smoothY r^{c+r}
smoothTail + 4^r n^r τ)`. -/
noncomputable def smoothTailB (p wmax b' Λ b d ν R : ℝ) (n r c : ℕ) : ℝ :=
  2 * forestTail p wmax b' Λ b ν R n r
    + 6 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((1 + r) * 8 ^ r * smoothY r ^ (c + r)
        * smoothTail p wmax b' b d n (2 * Λ + 2 * p * wmax) r
      + 4 ^ r * (n : ℝ) ^ r * mixTail p wmax b' b d)

/-- The proper-sublist sum of a list of length `r`, grouped by level. -/
theorem properSum_eq_sum_levSum (μ : CondBern ι) {L : List ι} {r : ℕ} (hL : L.length = r)
    (g : JVec μ.dist.Supp A) :
    properSum μ L g = ∑ t' ∈ Finset.range r, μ.p ^ (r - t')
      * levSum (fun J => jNormSq (ordProd μ.dist.condDiff J * g)) L t' := by
  rw [← sum_sublists_ite_lt_eq (fun t' => μ.p ^ (r - t'))
    (fun J => jNormSq (ordProd μ.dist.condDiff J * g)) L r, properSum, hL]

/-- `‖Qₑ g‖∞² ≤ ‖g‖∞²`: the input phase is `±1` at every input. -/
theorem infNormSq_readPhase_mul_le (ρ : FinDist (ι → Bool)) (e : ι) (g : JVec ρ.Supp A) :
    ρ.infNormSq (readPhase (fun x : ρ.Supp => x.1) e * g) ≤ ρ.infNormSq g := by
  refine ρ.infNormSq_le fun x => ?_
  rw [FinDist.wvec_readPhase_mul, qNormSq_smul]
  have h1 : Complex.normSq (if x.1 e then (-1 : ℂ) else 1) = 1 := by split_ifs <;> simp
  rw [h1, one_mul]
  exact ρ.qNormSq_wvec_le_infNormSq g x

/-- `‖D_J Kₑ h‖² ≤ 4p 8ᵗ ∑_{J' ⊑ J} p^{t−|J'|} ‖D_{J'} h‖²` for `e ∉ J`, `t = |J|`: the second
bound of (13), squared, from S3's `sqrt_jNormSq_ordProd_recordComm_le_wAX`. -/
theorem jNormSq_ordProd_recordComm_le (μ : CondBern ι) {L : List ι} (hL : L.Nodup) {e : ι}
    (he : e ∉ L) (h : JVec μ.dist.Supp A) :
    jNormSq (ordProd μ.dist.condDiff L * (μ.dist.recordComm e * h))
      ≤ 4 * μ.p * 8 ^ L.length * (L.sublists.map fun J => μ.p ^ (L.length - J.length)
          * jNormSq (ordProd μ.dist.condDiff J * h)).sum := by
  have h1 := sqrt_jNormSq_ordProd_recordComm_le_wAX (μ := μ) hL he h
  have h2 := wAX_le_wA (μ := μ) hL h
  have h3 := sq_wA_le μ L h
  have hp := μ.p_pos
  have hA0 : 0 ≤ wA μ L h := wA_nonneg μ L h
  have h4 : √(jNormSq (ordProd μ.dist.condDiff L * (μ.dist.recordComm e * h)))
      ≤ 2 * √μ.p * (2 ^ L.length * wA μ L h) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  rw [Real.sq_sqrt (jNormSq_nonneg _)] at h5
  have e5 : (2 * √μ.p * (2 ^ L.length * wA μ L h)) ^ 2
      = 4 * μ.p * 4 ^ L.length * wA μ L h ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le, ← pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show L.length * 2 = 2 * L.length by ring, pow_mul]
    norm_num; ring
  rw [e5] at h5
  have e8 : (8 : ℝ) ^ L.length = 4 ^ L.length * 2 ^ L.length := by rw [← mul_pow]; norm_num
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * μ.p * 4 ^ L.length)
  rw [e8]
  nlinarith

/-- An identity in any ring: `[Q, F P] = [Q, F] P + F [Q, P]`. -/
theorem comm_mul_eq {Rg : Type} [Ring Rg] (Q F P : Rg) :
    Q * (F * P) - F * P * Q = (Q * F - F * Q) * P + F * (Q * P - P * Q) := by
  noncomm_ring

/-- `12 r² 8^r 2^r t ≤ 12 r³ 16^r` for `t ≤ r`. -/
theorem level_coef_le {r t : ℕ} (ht : t ≤ r) :
    12 * (r : ℝ) ^ 2 * 8 ^ r * 2 ^ r * t ≤ 12 * (r : ℝ) ^ 3 * 16 ^ r := by
  have : (t : ℝ) ≤ r := by exact_mod_cast ht
  have e : (16 : ℝ) ^ r = 8 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
  rw [e]
  have : (0 : ℝ) ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r * 2 ^ r := by positivity
  nlinarith

theorem smoothY_le_queryY (r : ℕ) : smoothY r ≤ queryY r := by
  unfold smoothY queryY; have : (0 : ℝ) ≤ 12 * (r : ℝ) ^ 3 * 16 ^ r := by positivity
  linarith

/-! ## One smoothing step on a family -/

namespace Extra

section Step

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G']
  {b b' d Λ R : ℝ}

/-- **One smoothing step on a member**, summed over the sublists of one level `t ≤ r`:
`∑_{|J| = t} ‖D_J F_C y‖² ≤ 4 ∑_{|J| = t} ‖D_J y‖² + 12 r² 8^r ∑_{|J| = t} properSum(J, F_C y)
+ 2^r 12 r² 4^r τ ‖F_C y‖∞²`. -/
theorem levSum_copyAvg_step_le (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    {r : ℕ} (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) (Fm : ForestFamily T H r)
    {m : T.Copy H × List ι} (hm : m ∈ Fm.mem) (y : JVec (negDist T H hE Fc q).Supp A) {t : ℕ}
    (ht : t ≤ r) :
    levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
        * (copyAvg T hE Fc q R m.1 * y))) m.2 t
      ≤ 4 * levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * y)) m.2 t
        + 12 * (r : ℝ) ^ 2 * 8 ^ r
          * levSum (fun J => properSum (subCB T H hE Fc q) J (copyAvg T hE Fc q R m.1 * y)) m.2 t
        + 2 ^ r * (12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d
          * (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1 * y)) := by
  have hR0 : 0 < R := by linarith
  have hVc := T.card_verts_le m.1.2
  have hI := hF.star _ hVc
  have hD := hF.degree _ hVc
  have hτ := mixTail_nonneg hI hD
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := q.pos
  have ha : 0 ≤ 2 * Λ + 2 * q.p * wmax := by positivity
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  set Iy := (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1 * y)
  have hIy : 0 ≤ Iy := (negDist T H hE Fc q).infNormSq_nonneg _
  have hpt : ∀ J ∈ m.2.sublists, J.length = t →
      jNormSq (ordProd (negDist T H hE Fc q).condDiff J * (copyAvg T hE Fc q R m.1 * y))
        ≤ 4 * jNormSq (ordProd (negDist T H hE Fc q).condDiff J * y)
          + 12 * (r : ℝ) ^ 2 * 8 ^ r * properSum (subCB T H hE Fc q) J (copyAvg T hE Fc q R m.1 * y)
          + 12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d * Iy := by
    intro J hJ hJt
    have hJn : J.Nodup := (Fm.nodup m hm).sublist (List.mem_sublists.1 hJ)
    have htr : (J.length : ℝ) ≤ r := by rw [hJt]; exact_mod_cast ht
    have h8 : (8 : ℝ) ^ J.length ≤ 8 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (4 : ℝ) ^ J.length ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsq : (J.length : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htr 2
    have k1 : 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r := by gcongr
    have k2 : 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length ≤ 12 * (r : ℝ) ^ 2 * 4 ^ r := by gcongr
    have hG : jNormSq (ordProd (negDist T H hE Fc q).condDiff J * (copyAvg T hE Fc q R m.1 * y))
        ≤ 4 * jNormSq (ordProd (negDist T H hE Fc q).condDiff J * y)
          + 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
            * (mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2)
            * properSum (subCB T H hE Fc q) J (copyAvg T hE Fc q R m.1 * y)
          + 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length * (mixTail q.p wmax b' b d / R ^ 2) * Iy :=
      jNormSq_ordProd_resolvent_mul_le (μ := subCB T H hE Fc q) hI hD (T.vertWeight_le_two _) hR0
        hJn (k1.trans hRabs) y
    have hmc : mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (mixConst_mono _ (by omega)).trans hmix
    have hmc0 : 0 ≤ mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2 :=
      div_nonneg (mixConst_nonneg ha _) (sq_nonneg R)
    have hτR : mixTail q.p wmax b' b d / R ^ 2 ≤ mixTail q.p wmax b' b d := div_le_self hτ hR2
    have hPS := properSum_nonneg (subCB T H hE Fc q) J (copyAvg T hE Fc q R m.1 * y)
    have j1 : 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
          * (mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2)
          * properSum (subCB T H hE Fc q) J (copyAvg T hE Fc q R m.1 * y)
        ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r * properSum (subCB T H hE Fc q) J
            (copyAvg T hE Fc q R m.1 * y) := by
      have : 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
          * (mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2) ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r := by
        have h0 : (0 : ℝ) ≤ 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length := by positivity
        calc 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
              * (mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2)
            ≤ 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length * 1 := mul_le_mul_of_nonneg_left hmc h0
          _ ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r := by rw [mul_one]; exact k1
      exact mul_le_mul_of_nonneg_right this hPS
    have j2 : 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length * (mixTail q.p wmax b' b d / R ^ 2) * Iy
        ≤ 12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d * Iy := by
      have h0 : (0 : ℝ) ≤ 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length := by positivity
      have := mul_le_mul k2 hτR (div_nonneg hτ (sq_nonneg R)) (by positivity)
      exact mul_le_mul_of_nonneg_right this hIy
    linarith
  have e : levSum (fun J => 4 * jNormSq (ordProd (negDist T H hE Fc q).condDiff J * y)
        + 12 * (r : ℝ) ^ 2 * 8 ^ r * properSum (subCB T H hE Fc q) J (copyAvg T hE Fc q R m.1 * y)
        + 12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d * Iy) m.2 t
      = 4 * levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * y)) m.2 t
        + 12 * (r : ℝ) ^ 2 * 8 ^ r
          * levSum (fun J => properSum (subCB T H hE Fc q) J (copyAvg T hE Fc q R m.1 * y)) m.2 t
        + levSum (fun _ => 12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d * Iy) m.2 t := by
    rw [levSum_add, levSum_add, levSum_const_mul, levSum_const_mul]
  have hc := levSum_le_of_le (L := m.2) (by positivity :
    (0 : ℝ) ≤ 12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d * Iy) (fun _ _ => le_rfl) t
  rw [Fm.length_eq hm] at hc
  have h1 := levSum_mono hpt
  rw [e] at h1
  linarith

/-- **One smoothing step on a family**: if `‖F_C y_C‖∞² ≤ X` for every member, then for `t ≤ r`,
`famLev(F y, t) ≤ 4 famLev(y, t) + 12 r² 8^r 2^r ∑_{t' < t} p^{t−t'} famLev(F y, t')
+ 12 r² 8^r n^r τ X`. -/
theorem famLev_copyAvg_step_le (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    {r : ℕ} (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) (Fm : ForestFamily T H r)
    (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) {X : ℝ} (hX : 0 ≤ X)
    (hy : ∀ m ∈ Fm.mem, (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1 * y m.1) ≤ X)
    {t : ℕ} (ht : t ≤ r) :
    famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C * y C) t
      ≤ 4 * famLev hE Fc q Fm y t
        + 12 * (r : ℝ) ^ 2 * 8 ^ r * (2 ^ r * ∑ t' ∈ Finset.range t, q.p ^ (t - t')
          * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C * y C) t')
        + 12 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d * X := by
  have hD0e := hF.degree ∅ (by simp)
  have hτ := mixTail_nonneg (hF.star ∅ (by simp)) hD0e
  have hstep : ∀ m ∈ Fm.mem,
      levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
        * (copyAvg T hE Fc q R m.1 * y m.1))) m.2 t
      ≤ 4 * levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * y m.1)) m.2 t
        + 12 * (r : ℝ) ^ 2 * 8 ^ r
          * levSum (fun J => properSum (subCB T H hE Fc q) J
              (copyAvg T hE Fc q R m.1 * y m.1)) m.2 t
        + 2 ^ r * (12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d
          * (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1 * y m.1)) := fun m hm =>
    levSum_copyAvg_step_le hF hR hRabs hmix Fm hm (y m.1) ht
  have hsum := sum_le_sum hstep
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  -- the proper sums
  have hPS : ∑ m ∈ Fm.mem, levSum (fun J => properSum (subCB T H hE Fc q) J
        (copyAvg T hE Fc q R m.1 * y m.1)) m.2 t
      ≤ 2 ^ r * ∑ t' ∈ Finset.range t, q.p ^ (t - t')
          * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C * y C) t' := by
    have e : ∀ m ∈ Fm.mem, levSum (fun J => properSum (subCB T H hE Fc q) J
          (copyAvg T hE Fc q R m.1 * y m.1)) m.2 t
        = levSum (fun J => (J.sublists.map (cutSum (subCB T H hE Fc q) t t
            ((fun C => copyAvg T hE Fc q R C * y C) m.1))).sum) m.2 t := by
      intro m _
      unfold levSum
      refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
      split_ifs with hJ
      · exact properSum_eq_cutSum hJ _
      · rfl
    rw [sum_congr rfl e]
    exact sum_levSum_cutSum_le Fm (fun C => copyAvg T hE Fc q R C * y C) t t
  -- the tails
  have hT : ∑ m ∈ Fm.mem, 2 ^ r * (12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d
        * (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1 * y m.1))
      ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d * X := by
    calc ∑ m ∈ Fm.mem, 2 ^ r * (12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d
          * (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1 * y m.1))
        ≤ ∑ _m ∈ Fm.mem, 2 ^ r * (12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d * X) :=
          sum_le_sum fun m hm => by
            have := hy m hm
            gcongr
      _ = Fm.mem.card * (2 ^ r * (12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d * X)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ r * (2 ^ r * (12 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d * X)) := by
          exact mul_le_mul_of_nonneg_right Fm.card_le (by positivity)
      _ = 12 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d * X := by
          rw [show (8 : ℝ) ^ r = 2 ^ r * 4 ^ r by rw [← mul_pow]; norm_num]; ring
  have k := mul_le_mul_of_nonneg_left hPS (by positivity : (0 : ℝ) ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r)
  have e1 : famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C * y C) t
      = ∑ m ∈ Fm.mem, levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
        * (copyAvg T hE Fc q R m.1 * y m.1))) m.2 t := rfl
  have e2 : famLev hE Fc q Fm y t
      = ∑ m ∈ Fm.mem, levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
        * y m.1)) m.2 t := rfl
  rw [e1, e2]
  linarith

end Step

/-! ## (14): the first bound -/

section FourteenA

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G']
  {b b' d Λ R : ℝ}

/-- `pn ≤ a = 2Λ + 2pW` for `n ≤ W`. -/
theorem p_mul_n_le (hD : DegreeBound (subCB T H hE Fc q) (T.vertWeight ∅) wmax G' b' Λ)
    (hnw : (n : ℝ) ≤ wmax) : q.p * n ≤ 2 * Λ + 2 * q.p * wmax := by
  have := hD.occ_nonneg; have hp := q.pos
  have : q.p * n ≤ q.p * wmax := mul_le_mul_of_nonneg_left hnw hp.le
  have : 0 ≤ q.p * wmax := by have := hD.wmax_nonneg; positivity
  linarith

/-- **(14), first bound** ([notes, p. 7]): for a forest family, every power `l` and every level
`t ≤ r`, `famLev(h_l, t) ≤ smoothY r^{l+t} (2^r n^{r−t} aᵗ ‖f‖² + smoothTail ‖f‖∞²)` with
`h_l = F_C^l f`. Divided by `n^r`, the coefficient of `‖f‖²` is `O(pᵗ)` when `a = O(np)`; the
`‖f‖∞²` term is separate. -/
theorem ForestFamily.famLev_smooth_le {r : ℕ} (Fm : ForestFamily T H r)
    (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) (f : JVec (negDist T H hE Fc q).Supp A)
    (l : ℕ) {t : ℕ} (ht : t ≤ r) :
    famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ l * f) t
      ≤ smoothY r ^ (l + t) * (2 ^ r * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t
          * jNormSq f
        + smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r
          * (negDist T H hE Fc q).infNormSq f) := by
  have hR0 : 0 < R := by linarith
  have hD0e := hF.degree ∅ (by simp)
  have hτ := mixTail_nonneg (hF.star ∅ (by simp)) hD0e
  have hΛ := hD0e.occ_nonneg; have hW := hD0e.wmax_nonneg; have hp := q.pos
  have hp2 := q.le_half; have hb' := hD0e.b_nonneg
  have hpn := p_mul_n_le hD0e hnw
  have ha0 : 0 ≤ 2 * Λ + 2 * q.p * wmax := by positivity
  have hN := jNormSq_nonneg f
  have hX := (negDist T H hE Fc q).infNormSq_nonneg f
  have hlev0 : 0 ≤ levTail wmax b' n (2 * Λ + 2 * q.p * wmax) r := by unfold levTail; positivity
  have hEτ : 12 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d
      ≤ smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r := by unfold smoothTail; linarith
  have hElev : levTail wmax b' n (2 * Λ + 2 * q.p * wmax) r
      ≤ smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r := by
    unfold smoothTail; have : 0 ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d
      := by positivity
    linarith
  have hE0 : 0 ≤ smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r := hlev0.trans hElev
  have hEX : 0 ≤ smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r
      * (negDist T H hE Fc q).infNormSq f := mul_nonneg hE0 hX
  have hY1 := one_le_smoothY r
  have hΦ0 : ∀ t : ℕ, 0 ≤ 2 ^ r * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t * jNormSq f
      + smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r
        * (negDist T H hE Fc q).infNormSq f := fun t => by positivity
  induction l generalizing t with
  | zero =>
    have e : famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ 0 * f) t
        = ∑ m ∈ Fm.mem, levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * f))
            m.2 t := by
      simp only [famLev, pow_zero, Matrix.one_mul]
    rw [e]
    have h12 := ForestFamily.sum_levSum_le Fm
        (fun w => hF.degree {w} (card_singleton_le hE w)) hn f t
    have hch : (r.choose t : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.choose_le_two_pow r t
    have k1 : (r.choose t : ℝ) * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t * jNormSq f
        ≤ 2 ^ r * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t * jNormSq f := by
      gcongr
    have k2 := mul_le_mul_of_nonneg_right hElev hX
    have k3 : (1 : ℝ) ≤ smoothY r ^ (0 + t) := one_le_pow₀ hY1
    have k4 := mul_le_mul_of_nonneg_right k3 (hΦ0 t)
    linarith
  | succ l ih =>
    induction t using Nat.strong_induction_on with
    | _ t iht =>
    have hy : ∀ m ∈ Fm.mem, (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1
        * (copyAvg T hE Fc q R m.1 ^ l * f)) ≤ (negDist T H hE Fc q).infNormSq f := fun m _ =>
      (infNormSq_copyAvg_mul_le hR0 m.1 _).trans
        (infNormSq_resolvent_pow_mul_le hR0 (T.vertWeight_nonneg _) l f)
    have hstep := famLev_copyAvg_step_le hF hR hRabs hmix Fm
      (fun C => copyAvg T hE Fc q R C ^ l * f) hX hy ht
    have efun : (fun C => copyAvg T hE Fc q R C * (copyAvg T hE Fc q R C ^ l * f))
        = fun C => copyAvg T hE Fc q R C ^ (l + 1) * f := by
      funext C; rw [pow_succ', Matrix.mul_assoc]
    rw [efun] at hstep
    set Φ : ℕ → ℝ := fun t => 2 ^ r * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t
      * jNormSq f + smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r
        * (negDist T H hE Fc q).infNormSq f with hΦ
    set Y := smoothY r
    have hsum : ∑ t' ∈ Finset.range t, q.p ^ (t - t')
          * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ (l + 1) * f) t'
        ≤ t * Y ^ (l + t) * Φ t := by
      calc ∑ t' ∈ Finset.range t, q.p ^ (t - t')
            * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ (l + 1) * f) t'
          ≤ ∑ t' ∈ Finset.range t, Y ^ (l + 1 + t') * Φ t := sum_le_sum fun t' ht' => by
            have ht'' := Finset.mem_range.1 ht'
            have h1 := iht t' ht'' (by omega)
            have h2 := levelBound_mono hp.le (by linarith) hpn hN hEX (r := r) ht''.le ht
            have h3 : 0 ≤ q.p ^ (t - t') := pow_nonneg hp.le _
            calc q.p ^ (t - t') * famLev hE Fc q Fm
                  (fun C => copyAvg T hE Fc q R C ^ (l + 1) * f) t'
                ≤ q.p ^ (t - t') * (Y ^ (l + 1 + t') * Φ t') := mul_le_mul_of_nonneg_left h1 h3
              _ = Y ^ (l + 1 + t') * (q.p ^ (t - t') * Φ t') := by ring
              _ ≤ Y ^ (l + 1 + t') * Φ t :=
                  mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
        _ = (∑ t' ∈ Finset.range t, Y ^ (l + 1 + t')) * Φ t := by rw [sum_mul]
        _ ≤ t * Y ^ (l + t) * Φ t :=
            mul_le_mul_of_nonneg_right (sum_range_pow_le hY1 l t) (hΦ0 t)
    have ih' := ih (t := t) ht
    have hYlt : (1 : ℝ) ≤ Y ^ (l + t) := one_le_pow₀ hY1
    have hτX : 12 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d
          * (negDist T H hE Fc q).infNormSq f ≤ Y ^ (l + t) * Φ t := by
      have h1 := mul_le_mul_of_nonneg_right hEτ hX
      have h2 : smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r
          * (negDist T H hE Fc q).infNormSq f ≤ Φ t := by
        simp only [hΦ]
        have : 0 ≤ 2 ^ r * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t * jNormSq f := by
          positivity
        linarith
      have h3 : Φ t ≤ Y ^ (l + t) * Φ t := le_mul_of_one_le_left (hΦ0 t) hYlt
      linarith
    have hcoef : 12 * (r : ℝ) ^ 2 * 8 ^ r * 2 ^ r * t ≤ 12 * (r : ℝ) ^ 3 * 16 ^ r := by
      have : (t : ℝ) ≤ r := by exact_mod_cast ht
      have e : (16 : ℝ) ^ r = 8 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
      rw [e]
      have : (0 : ℝ) ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r * 2 ^ r := by positivity
      nlinarith
    have hP0 : 0 ≤ Y ^ (l + t) * Φ t := mul_nonneg (pow_nonneg (by linarith) _) (hΦ0 t)
    have k1 := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r * 2 ^ r)
    have k2 := mul_le_mul_of_nonneg_right hcoef hP0
    have e : Y ^ (l + 1 + t) * Φ t
        = 5 * (Y ^ (l + t) * Φ t) + 12 * (r : ℝ) ^ 3 * 16 ^ r * (Y ^ (l + t) * Φ t) := by
      rw [show l + 1 + t = (l + t) + 1 by ring, pow_succ]
      simp only [Y, smoothY]; ring
    change famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ (l + 1) * f) t ≤ Y ^
        (l + 1 + t) * Φ t
    rw [e]
    have e2 : 12 * (r : ℝ) ^ 2 * 8 ^ r * 2 ^ r * (t * Y ^ (l + t) * Φ t)
        = 12 * (r : ℝ) ^ 2 * 8 ^ r * 2 ^ r * t * (Y ^ (l + t) * Φ t) := by ring
    nlinarith

end FourteenA

/-! ## (14): the second bound -/

section FourteenB

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G']
  {b b' d Λ R ν : ℝ}

/-- The level sum at the full level is the sum over the members. -/
theorem famLev_full {r : ℕ} (Fm : ForestFamily T H r)
    (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    famLev hE Fc q Fm y r
      = ∑ m ∈ Fm.mem, jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2 * y m.1) := by
  refine sum_congr rfl fun m hm => ?_
  have := levSum_length (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * y m.1)) m.2
  rwa [Fm.length_eq hm] at this

/-- **(14), second bound** ([notes, p. 7]): for a forest family with `r ≤ v`, `r ≤ 2c`, under the
hypotheses of the first bound and of the second estimate of (12),
`∑_𝔉 ‖D_L F_C^c f‖² ≤ smoothConst a R r c · ‖f‖² + smoothTailB … ‖f‖∞²`. With
`mixConst a r · a^r ≲ R^{r+2}` (the notes' `R^{d+2} = D^{d+1}`), the coefficient of `‖f‖²`
divided by `n^r` is `O((R/n)^r)`; the `‖f‖∞²` term is separate. The constant is
pattern-dependent: at `r = 2`, `c = 1` and S4's radius `R⁴ = (np)³` it is at most
`(2^25 + 6144 · 24581³ M² (259 + 4M)) R²` when `a ≤ M np` (the driver, with `M = 12v` at the
copy parameters of S2 and S3). -/
theorem ForestFamily.sum_jNormSq_ordProd_smooth_le {r : ℕ} (Fm : ForestFamily T H r)
    (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hr : r ≤ Fintype.card V)
    (hsc : ν ^ (r - 2) ≤ R ^ 2) {c : ℕ} (hc : r ≤ 2 * c) (f : JVec (negDist T H hE Fc q).Supp A) :
    ∑ m ∈ Fm.mem, jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2
        * (copyAvg T hE Fc q R m.1 ^ c * f))
      ≤ smoothConst (2 * Λ + 2 * q.p * wmax) R r c * jNormSq f
        + smoothTailB q.p wmax b' Λ b d ν R n r c * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hD0e := hF.degree ∅ (by simp)
  have hτ := mixTail_nonneg (hF.star ∅ (by simp)) hD0e
  have hΛ := hD0e.occ_nonneg; have hW := hD0e.wmax_nonneg; have hp := q.pos
  have hp2 := q.le_half
  have hpn := p_mul_n_le hD0e hnw
  have ha0 : 0 ≤ 2 * Λ + 2 * q.p * wmax := by positivity
  have hN := jNormSq_nonneg f
  have hX := (negDist T H hE Fc q).infNormSq_nonneg f
  have hY1 := one_le_smoothY r
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  set a := 2 * Λ + 2 * q.p * wmax with ha
  set N := jNormSq f
  set X := (negDist T H hE Fc q).infNormSq f
  set Y := smoothY r
  set E := smoothTail q.p wmax b' b d n a r
  set τ := mixTail q.p wmax b' b d
  set mc := mixConst a r
  have hmc0 : 0 ≤ mc := mixConst_nonneg ha0 r
  have hE0 : 0 ≤ E := by
    have : 0 ≤ levTail wmax b' n a r := by
      unfold levTail; have := hD0e.b_nonneg; positivity
    simp only [E, smoothTail]; positivity
  set Φr := 2 ^ r * a ^ r * N + E * X with hΦr
  have hΦr0 : 0 ≤ Φr := by positivity
  -- the first bound of (14) at every level, at the powers `j + 1 ≤ c`
  have h14 : ∀ j < c, ∀ t' ≤ r, q.p ^ (r - t')
      * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ (j + 1) * f) t' ≤ Y ^ (c + r) * Φr := by
    intro j hj t' ht'
    have h1 := ForestFamily.famLev_smooth_le Fm hF hn hnw hR hRabs hmix f (j + 1) ht'
    have h2 := levelBound_mono (E := E) (X := X) hp.le (by linarith) hpn hN (mul_nonneg hE0 hX)
      ht' (le_refl r)
    rw [Nat.sub_self, pow_zero, mul_one] at h2
    have h3 : Y ^ (j + 1 + t') ≤ Y ^ (c + r) := pow_le_pow_right₀ hY1 (by omega)
    have h4 : 0 ≤ q.p ^ (r - t') := pow_nonneg hp.le _
    have h5 : 0 ≤ 2 ^ r * (n : ℝ) ^ (r - t') * a ^ t' * N + E * X := by positivity
    calc q.p ^ (r - t') * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ (j + 1) * f) t'
        ≤ q.p ^ (r - t') * (Y ^ (j + 1 + t') * (2 ^ r * (n : ℝ) ^ (r - t') * a ^ t' * N
            + E * X)) := mul_le_mul_of_nonneg_left h1 h4
      _ = Y ^ (j + 1 + t') * (q.p ^ (r - t') * (2 ^ r * (n : ℝ) ^ (r - t') * a ^ t' * N
            + E * X)) := by ring
      _ ≤ Y ^ (c + r) * Φr := by
          refine mul_le_mul h3 h2 (by positivity) (pow_nonneg (by linarith) _)
  -- one member
  have hm : ∀ m ∈ Fm.mem, jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2
        * (copyAvg T hE Fc q R m.1 ^ c * f))
      ≤ 2 * jNormSq (copyAvg T hE Fc q R m.1 ^ c * (ordProd (negDist T H hE Fc q).condDiff m.2 * f))
        + 2 * c * ∑ j ∈ Finset.range c, (R ^ 2)⁻¹
          * (3 * (r : ℝ) ^ 2 * 8 ^ r * (jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2
              * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
            + mc * properSum (subCB T H hE Fc q) m.2 (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
            + 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * X) := by
    intro m hm
    have hVc := T.card_verts_le m.1.2
    have hI := hF.star _ hVc
    have hD := hF.degree _ hVc
    have hL := Fm.length_eq hm
    have hB : jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2 *
        (copyAvg T hE Fc q R m.1 ^ c * f))
        ≤ 2 * jNormSq (copyAvg T hE Fc q R m.1 ^ c *
            (ordProd (negDist T H hE Fc q).condDiff m.2 * f))
          + 2 * c * ∑ j ∈ Finset.range c, (R ^ 2)⁻¹
            * jNormSq (((negDist T H hE Fc q).varOp (T.vertWeight (T.verts m.1.1))
                * ordProd (negDist T H hE Fc q).condDiff m.2
              - ordProd (negDist T H hE Fc q).condDiff m.2
                * (negDist T H hE Fc q).varOp (T.vertWeight (T.verts m.1.1)))
              * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f)) :=
      jNormSq_ordProd_resolvent_pow_le (μ := subCB T H hE Fc q) hR0 (T.vertWeight_nonneg _) m.2 f c
    refine hB.trans ?_
    gcongr with j hj
    have h13 : jNormSq (((negDist T H hE Fc q).varOp (T.vertWeight (T.verts m.1.1))
            * ordProd (negDist T H hE Fc q).condDiff m.2
          - ordProd (negDist T H hE Fc q).condDiff m.2
            * (negDist T H hE Fc q).varOp (T.vertWeight (T.verts m.1.1)))
          * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
        ≤ 3 * (m.2.length : ℝ) ^ 2 * 8 ^ m.2.length
            * ((1 + q.p) * (q.p * d) ^ 2 * jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2
                * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
              + mixConst (2 * Λ + 2 * q.p * wmax) m.2.length
                * properSum (subCB T H hE Fc q) m.2 (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
          + 3 * (m.2.length : ℝ) ^ 2 * 4 ^ m.2.length * mixTail q.p wmax b' b d
            * (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1 ^ (j + 1) * f) :=
      jNormSq_varOp_comm_ordProd_le (μ := subCB T H hE Fc q) hI hD (T.vertWeight_le_two _)
        (Fm.nodup m hm) _
    rw [hL] at h13
    have hc1 : (1 + q.p) * (q.p * d) ^ 2 ≤ 1 := c1_le_one (μ := subCB T H hE Fc q) hI
    have hIn : (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1 ^ (j + 1) * f) ≤ X :=
      infNormSq_resolvent_pow_mul_le hR0 (T.vertWeight_nonneg _) (j + 1) f
    have hD2 := jNormSq_nonneg (ordProd (negDist T H hE Fc q).condDiff m.2
      * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
    have k1 : (1 + q.p) * (q.p * d) ^ 2 * jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2
        * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f)) ≤ jNormSq
            (ordProd (negDist T H hE Fc q).condDiff m.2
        * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f)) := by nlinarith
    have k2 := mul_le_mul_of_nonneg_left hIn
      (by positivity : (0 : ℝ) ≤ 3 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d)
    have k3 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 3 * (r : ℝ) ^ 2 * 8 ^ r)
    nlinarith
  have hsum := sum_le_sum hm
  -- the second estimate of (12)
  have h12 := ForestFamily.sum_jNormSq_copyAvg_pow_le Fm hF hR hν hn hr hsc hc f
  -- summing the inner terms over the members
  have hinner : ∀ j ∈ Finset.range c,
      ∑ m ∈ Fm.mem, (3 * (r : ℝ) ^ 2 * 8 ^ r * (jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2
          * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
        + mc * properSum (subCB T H hE Fc q) m.2 (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
        + 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * X)
      ≤ 3 * (r : ℝ) ^ 2 * 8 ^ r * (1 + r * mc) * (Y ^ (c + r) * Φr)
        + 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * (n : ℝ) ^ r * X := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hfull : ∑ m ∈ Fm.mem, jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2
        * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f)) ≤ Y ^ (c + r) * Φr := by
      rw [← famLev_full Fm (fun C => copyAvg T hE Fc q R C ^ (j + 1) * f)]
      have := h14 j hj' r le_rfl
      rwa [Nat.sub_self, pow_zero, one_mul] at this
    have hps : ∑ m ∈ Fm.mem, properSum (subCB T H hE Fc q) m.2
        (copyAvg T hE Fc q R m.1 ^ (j + 1) * f) ≤ r * (Y ^ (c + r) * Φr) := by
      have e : ∑ m ∈ Fm.mem, properSum (subCB T H hE Fc q) m.2
          (copyAvg T hE Fc q R m.1 ^ (j + 1) * f)
          = ∑ t' ∈ Finset.range r, q.p ^ (r - t')
            * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ (j + 1) * f) t' := by
        have em : ∀ m ∈ Fm.mem, properSum (subCB T H hE Fc q) m.2
              (copyAvg T hE Fc q R m.1 ^ (j + 1) * f)
            = ∑ t' ∈ Finset.range r, q.p ^ (r - t') * levSum (fun J =>
                jNormSq (ordProd (negDist T H hE Fc q).condDiff J
                  * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))) m.2 t' := fun m hm =>
          properSum_eq_sum_levSum (subCB T H hE Fc q) (Fm.length_eq hm) _
        refine (sum_congr rfl em).trans ?_
        rw [sum_comm]
        refine sum_congr rfl fun t' _ => ?_
        rw [famLev, mul_sum]
      rw [e]
      calc ∑ t' ∈ Finset.range r, q.p ^ (r - t')
            * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ (j + 1) * f) t'
          ≤ ∑ _t' ∈ Finset.range r, Y ^ (c + r) * Φr :=
            sum_le_sum fun t' ht' => h14 j hj' t' (Finset.mem_range.1 ht').le
        _ = r * (Y ^ (c + r) * Φr) := by rw [sum_const, card_range, nsmul_eq_mul]
    have hcard := Fm.card_le
    have k1 := mul_le_mul_of_nonneg_left hps hmc0
    have k2 := mul_le_mul_of_nonneg_right hcard
      (by positivity : (0 : ℝ) ≤ 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * X)
    have k3 := mul_le_mul_of_nonneg_left (add_le_add hfull k1)
      (by positivity : (0 : ℝ) ≤ 3 * (r : ℝ) ^ 2 * 8 ^ r)
    refine (add_le_add k3 k2).trans (le_of_eq ?_)
    ring
  have hJ : ∑ m ∈ Fm.mem, 2 * (c : ℝ) * ∑ j ∈ Finset.range c, (R ^ 2)⁻¹
        * (3 * (r : ℝ) ^ 2 * 8 ^ r * (jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2
            * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
          + mc * properSum (subCB T H hE Fc q) m.2 (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
          + 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * X)
      ≤ 2 * (c : ℝ) * (c * ((R ^ 2)⁻¹ * (3 * (r : ℝ) ^ 2 * 8 ^ r * (1 + r * mc)
        * (Y ^ (c + r) * Φr) + 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * (n : ℝ) ^ r * X))) := by
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ j ∈ Finset.range c, ∑ m ∈ Fm.mem, (R ^ 2)⁻¹
          * (3 * (r : ℝ) ^ 2 * 8 ^ r * (jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2
              * (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
            + mc * properSum (subCB T H hE Fc q) m.2 (copyAvg T hE Fc q R m.1 ^ (j + 1) * f))
            + 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * X)
        ≤ ∑ _j ∈ Finset.range c, (R ^ 2)⁻¹ * (3 * (r : ℝ) ^ 2 * 8 ^ r * (1 + r * mc)
            * (Y ^ (c + r) * Φr) + 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * (n : ℝ) ^ r * X) :=
          sum_le_sum fun j hj => by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (hinner j hj) (inv_nonneg.mpr (sq_nonneg R))
      _ = c * ((R ^ 2)⁻¹ * (3 * (r : ℝ) ^ 2 * 8 ^ r * (1 + r * mc) * (Y ^ (c + r) * Φr)
            + 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * (n : ℝ) ^ r * X)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
  rw [sum_add_distrib, ← mul_sum] at hsum
  -- the constants
  have hz : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR2
  have hz0 : 0 ≤ (R ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg R)
  have hzmc : (R ^ 2)⁻¹ * (1 + r * mc) ≤ 1 + r := by
    have h1 : (R ^ 2)⁻¹ * mc ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one (by positivity)]; exact hmix
    have : (R ^ 2)⁻¹ * (1 + r * mc) = (R ^ 2)⁻¹ + r * ((R ^ 2)⁻¹ * mc) := by ring
    rw [this]
    have : (r : ℝ) * ((R ^ 2)⁻¹ * mc) ≤ r * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)
    linarith
  have e16 : (16 : ℝ) ^ r = 8 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
  have hfin : 2 * (forestConst r * R ^ r * N + forestTail q.p wmax b' Λ b ν R n r * X)
        + 2 * c * (c * ((R ^ 2)⁻¹ * (3 * (r : ℝ) ^ 2 * 8 ^ r * (1 + r * mc) * (Y ^ (c + r) * Φr)
          + 3 * (r : ℝ) ^ 2 * 4 ^ r * τ * (n : ℝ) ^ r * X)))
      ≤ smoothConst a R r c * N + smoothTailB q.p wmax b' Λ b d ν R n r c * X := by
    have eΦ : Φr = 2 ^ r * a ^ r * N + E * X := rfl
    have eC : smoothConst a R r c * N = 2 * forestConst r * R ^ r * N
        + 2 * c * (c * ((R ^ 2)⁻¹ * (3 * (r : ℝ) ^ 2 * 8 ^ r * (1 + r * mc) * Y ^ (c + r)
          * (2 ^ r * a ^ r * N)))) := by
      simp only [smoothConst, mc, Y]; rw [e16, div_eq_mul_inv]; ring
    have eT : smoothTailB q.p wmax b' Λ b d ν R n r c * X
        = 2 * forestTail q.p wmax b' Λ b ν R n r * X
        + 6 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((1 + r) * 8 ^ r * Y ^ (c + r) * E * X
          + 4 ^ r * (n : ℝ) ^ r * τ * X) := by
      simp only [smoothTailB, Y, E, τ, a]; ring
    rw [eC, eT, eΦ]
    have hY0 : 0 ≤ Y ^ (c + r) := pow_nonneg (by linarith) _
    have hEX : 0 ≤ E * X := mul_nonneg hE0 hX
    have k1 : (R ^ 2)⁻¹ * (1 + r * mc) * (Y ^ (c + r) * (E * X))
        ≤ (1 + r) * (Y ^ (c + r) * (E * X)) :=
      mul_le_mul_of_nonneg_right hzmc (mul_nonneg hY0 hEX)
    have k2 : (R ^ 2)⁻¹ * (4 ^ r * (n : ℝ) ^ r * τ * X) ≤ 4 ^ r * (n : ℝ) ^ r * τ * X := by
      have : 0 ≤ 4 ^ r * (n : ℝ) ^ r * τ * X := by positivity
      exact mul_le_of_le_one_left this hz
    have k1' := mul_le_mul_of_nonneg_left k1
      (by positivity : (0 : ℝ) ≤ 6 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2 * 8 ^ r)
    have k2' := mul_le_mul_of_nonneg_left k2
      (by positivity : (0 : ℝ) ≤ 6 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2)
    linear_combination k1' + k2'
  have k12 := mul_le_mul_of_nonneg_left h12 (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end FourteenB

/-! ## (15): the query error -/

section QueryErrPow

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The query error of the `l`-th power** ([notes, p. 7]): `q_l = [Qₑ, F_C^l] f`. -/
noncomputable def queryErrPow (R : ℝ) (e : ι) (l : ℕ) (f : JVec (negDist T H hE Fc q).Supp A)
    (C : T.Copy H) : JVec (negDist T H hE Fc q).Supp A :=
  (readPhase (fun x : (negDist T H hE Fc q).Supp => x.1) e * copyAvg T hE Fc q R C ^ l
    - copyAvg T hE Fc q R C ^ l * readPhase (fun x : (negDist T H hE Fc q).Supp => x.1) e) * f

variable {T hE Fc q}

/-- `q₀ = 0`. -/
theorem queryErrPow_zero (R : ℝ) (e : ι) (f : JVec (negDist T H hE Fc q).Supp A) (C : T.Copy H) :
    queryErrPow T hE Fc q R e 0 f C = 0 := by
  simp [queryErrPow]

/-- `q₁` is S4's query error. -/
theorem queryErrPow_one (R : ℝ) (e : ι) (f : JVec (negDist T H hE Fc q).Supp A) (C : T.Copy H) :
    queryErrPow T hE Fc q R e 1 f C = queryErr T hE Fc q R e f C := by
  simp [queryErrPow, queryErr]

/-- **The recursion of the query error** ([notes, p. 7]): for `R > 0`,
`q_{l+1} = F_C (q_l + (h_C(e)/R) Kₑ h_{l+1})`, `h_{l+1} = F_C^{l+1} f`. -/
theorem queryErrPow_succ {R : ℝ} (hR : 0 < R) (e : ι) (l : ℕ)
    (f : JVec (negDist T H hE Fc q).Supp A)
    (C : T.Copy H) :
    queryErrPow T hE Fc q R e (l + 1) f C
      = copyAvg T hE Fc q R C * (queryErrPow T hE Fc q R e l f C
        + ((T.vertWeight (T.verts C.1) e / R : ℝ) : ℂ) •
          ((negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C ^ (l + 1) * f))) := by
  have hc := copyAvg_phase_comm (T := T) (hE := hE) (Fc := Fc) (q := q) hR C e
  unfold queryErrPow
  rw [pow_succ', comm_mul_eq, hc]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  exact add_comm _ _

/-- `‖q_l‖∞² ≤ 4 ‖f‖∞²`. -/
theorem infNormSq_queryErrPow_le {R : ℝ} (hR : 0 < R) (e : ι) (l : ℕ)
    (f : JVec (negDist T H hE Fc q).Supp A) (C : T.Copy H) :
    (negDist T H hE Fc q).infNormSq (queryErrPow T hE Fc q R e l f C)
      ≤ 4 * (negDist T H hE Fc q).infNormSq f := by
  unfold queryErrPow
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  refine (infNormSq_sub_le_two (negDist T H hE Fc q) _ _).trans ?_
  have h1 := infNormSq_readPhase_mul_le (negDist T H hE Fc q) e (copyAvg T hE Fc q R C ^ l * f)
  have h2 : (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R C ^ l * f)
      ≤ (negDist T H hE Fc q).infNormSq f :=
    infNormSq_resolvent_pow_mul_le hR (T.vertWeight_nonneg _) l f
  have h3 : (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R C ^ l
      * (readPhase (fun x : (negDist T H hE Fc q).Supp => x.1) e * f))
      ≤ (negDist T H hE Fc q).infNormSq (readPhase
          (fun x : (negDist T H hE Fc q).Supp => x.1) e * f) :=
    infNormSq_resolvent_pow_mul_le hR (T.vertWeight_nonneg _) l _
  have h4 := infNormSq_readPhase_mul_le (negDist T H hE Fc q) e f
  linarith

end QueryErrPow

section Fifteen

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G']
  {b b' d Λ R : ℝ}

/-- **One step of the query error on a member**, at one level `t ≤ r`, for a list avoiding `e`:
`∑_{|J| = t} ‖D_J q_{l+1}‖² ≤ 8 ∑ ‖D_J q_l‖²
+ (128 p 8^r/R²) ∑ ∑_{J' ⊑ J} p^{t−|J'|} ‖D_{J'} h_{l+1}‖²
+ 12 r² 8^r ∑ properSum(J, q_{l+1}) + 2^r (48 r² 4^r τ/R²) ‖f‖∞²`. -/
theorem levSum_queryErrPow_step_le (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    {r : ℕ} (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) (Fm : ForestFamily T H r)
    {m : T.Copy H × List ι} (hm : m ∈ Fm.mem) {e : ι} (he : e ∉ m.2)
    (f : JVec (negDist T H hE Fc q).Supp A) (l : ℕ) {t : ℕ} (ht : t ≤ r) :
    levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
        * queryErrPow T hE Fc q R e (l + 1) f m.1)) m.2 t
      ≤ 8 * levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
          * queryErrPow T hE Fc q R e l f m.1)) m.2 t
        + 128 * q.p * 8 ^ r / R ^ 2 * levSum (fun J => (J.sublists.map
            (cutSum (subCB T H hE Fc q) (t + 1) t
                (copyAvg T hE Fc q R m.1 ^ (l + 1) * f))).sum) m.2 t
        + 12 * (r : ℝ) ^ 2 * 8 ^ r * levSum (fun J => properSum (subCB T H hE Fc q) J
            (queryErrPow T hE Fc q R e (l + 1) f m.1)) m.2 t
        + 2 ^ r * (48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2
          * (negDist T H hE Fc q).infNormSq f) := by
  have hR0 : 0 < R := by linarith
  have hVc := T.card_verts_le m.1.2
  have hI := hF.star _ hVc
  have hD := hF.degree _ hVc
  have hτ := mixTail_nonneg hI hD
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hp := q.pos
  have ha : 0 ≤ 2 * Λ + 2 * q.p * wmax := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  set X := (negDist T H hE Fc q).infNormSq f
  have hX : 0 ≤ X := (negDist T H hE Fc q).infNormSq_nonneg _
  set c := T.vertWeight (T.verts m.1.1) e / R
  set h := copyAvg T hE Fc q R m.1 ^ (l + 1) * f
  set u := queryErrPow T hE Fc q R e l f m.1 + ((c : ℝ) : ℂ) •
      ((negDist T H hE Fc q).recordComm e * h)
  have hqu : queryErrPow T hE Fc q R e (l + 1) f m.1 = copyAvg T hE Fc q R m.1 * u :=
    queryErrPow_succ hR0 e l f m.1
  have hc2 : c ^ 2 ≤ 4 / R ^ 2 := sq_weight_div_le hR0 m.1 e
  have hqX : (negDist T H hE Fc q).infNormSq (queryErrPow T hE Fc q R e (l + 1) f m.1) ≤ 4 * X :=
    infNormSq_queryErrPow_le hR0 e (l + 1) f m.1
  have hpt : ∀ J ∈ m.2.sublists, J.length = t →
      jNormSq (ordProd (negDist T H hE Fc q).condDiff J * queryErrPow T hE Fc q R e (l + 1) f m.1)
        ≤ 8 * jNormSq (ordProd (negDist T H hE Fc q).condDiff J * queryErrPow T hE Fc q R e l f m.1)
          + 128 * q.p * 8 ^ r / R ^ 2 * (J.sublists.map
            (cutSum (subCB T H hE Fc q) (t + 1) t h)).sum
          + 12 * (r : ℝ) ^ 2 * 8 ^ r * properSum (subCB T H hE Fc q) J
            (queryErrPow T hE Fc q R e (l + 1) f m.1)
          + 48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2 * X := by
    intro J hJ hJt
    have hsub := List.mem_sublists.1 hJ
    have hJn : J.Nodup := (Fm.nodup m hm).sublist hsub
    have heJ : e ∉ J := fun h' => he (hsub.subset h')
    have htr : (J.length : ℝ) ≤ r := by rw [hJt]; exact_mod_cast ht
    have h8 : (8 : ℝ) ^ J.length ≤ 8 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (4 : ℝ) ^ J.length ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsq : (J.length : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htr 2
    have k1 : 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r := by gcongr
    have k2 : 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length ≤ 12 * (r : ℝ) ^ 2 * 4 ^ r := by gcongr
    have hG : jNormSq (ordProd (negDist T H hE Fc q).condDiff J * (copyAvg T hE Fc q R m.1 * u))
        ≤ 4 * jNormSq (ordProd (negDist T H hE Fc q).condDiff J * u)
          + 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
            * (mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2)
            * properSum (subCB T H hE Fc q) J (copyAvg T hE Fc q R m.1 * u)
          + 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length * (mixTail q.p wmax b' b d / R ^ 2)
            * (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R m.1 * u) :=
      jNormSq_ordProd_resolvent_mul_le (μ := subCB T H hE Fc q) hI hD (T.vertWeight_le_two _) hR0
        hJn (k1.trans hRabs) u
    rw [← hqu] at hG
    -- the difference of `u`
    have hDu : jNormSq (ordProd (negDist T H hE Fc q).condDiff J * u)
        ≤ 2 * jNormSq (ordProd (negDist T H hE Fc q).condDiff J * queryErrPow T hE Fc q R e l f m.1)
          + 2 * (c ^ 2 * jNormSq (ordProd (negDist T H hE Fc q).condDiff J
            * ((negDist T H hE Fc q).recordComm e * h))) := by
      have e1 : ordProd (negDist T H hE Fc q).condDiff J * u
          = ordProd (negDist T H hE Fc q).condDiff J * queryErrPow T hE Fc q R e l f m.1
            + ((c : ℝ) : ℂ) • (ordProd (negDist T H hE Fc q).condDiff J
              * ((negDist T H hE Fc q).recordComm e * h)) := by
        simp only [u, Matrix.mul_add, Matrix.mul_smul]
      rw [e1]
      refine (jNormSq_add_le_two _ _).trans (le_of_eq ?_)
      rw [jNormSq_smul, Complex.normSq_ofReal, ← sq]
    have hK := jNormSq_ordProd_recordComm_le (subCB T H hE Fc q) hJn heJ h
    rw [fullSum_eq_cutSum (μ := subCB T H hE Fc q) hJt h] at hK
    have hFS0 : 0 ≤ (J.sublists.map (cutSum (subCB T H hE Fc q) (t + 1) t h)).sum :=
      sum_map_nonneg fun _ _ => cutSum_nonneg _ _ _ _
    have hK2 : c ^ 2 * jNormSq (ordProd (negDist T H hE Fc q).condDiff J
          * ((negDist T H hE Fc q).recordComm e * h))
        ≤ 4 / R ^ 2 * (4 * q.p * 8 ^ r * (J.sublists.map
          (cutSum (subCB T H hE Fc q) (t + 1) t h)).sum) := by
      have hK' : jNormSq (ordProd (negDist T H hE Fc q).condDiff J
          * ((negDist T H hE Fc q).recordComm e * h))
          ≤ 4 * q.p * 8 ^ r * (J.sublists.map (cutSum (subCB T H hE Fc q) (t + 1) t h)).sum := by
        refine hK.trans ?_
        change 4 * q.p * 8 ^ J.length * _ ≤ _
        gcongr
      exact mul_le_mul hc2 hK' (jNormSq_nonneg _) (by positivity)
    -- the absorbed terms
    have hmc : mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2 ≤ 1 := by
      rw [div_le_one hR2]
      exact (mixConst_mono _ (by omega)).trans hmix
    have hmc0 : 0 ≤ mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2 :=
      div_nonneg (mixConst_nonneg ha _) hR2.le
    have hPS := properSum_nonneg (subCB T H hE Fc q) J (queryErrPow T hE Fc q R e (l + 1) f m.1)
    have j1 : 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
          * (mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2)
          * properSum (subCB T H hE Fc q) J (queryErrPow T hE Fc q R e (l + 1) f m.1)
        ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r
          * properSum (subCB T H hE Fc q) J (queryErrPow T hE Fc q R e (l + 1) f m.1) := by
      have h0 : (0 : ℝ) ≤ 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length := by positivity
      have : 12 * (J.length : ℝ) ^ 2 * 8 ^ J.length
          * (mixConst (2 * Λ + 2 * q.p * wmax) J.length / R ^ 2) ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r :=
        (mul_le_of_le_one_right h0 hmc).trans k1
      exact mul_le_mul_of_nonneg_right this hPS
    have j2 : 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length * (mixTail q.p wmax b' b d / R ^ 2)
          * (negDist T H hE Fc q).infNormSq (queryErrPow T hE Fc q R e (l + 1) f m.1)
        ≤ 48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2 * X := by
      have h0 : 0 ≤ mixTail q.p wmax b' b d / R ^ 2 := div_nonneg hτ hR2.le
      have hq0 := (negDist T H hE Fc q).infNormSq_nonneg (queryErrPow T hE Fc q R e (l + 1) f m.1)
      calc 12 * (J.length : ℝ) ^ 2 * 4 ^ J.length * (mixTail q.p wmax b' b d / R ^ 2)
            * (negDist T H hE Fc q).infNormSq (queryErrPow T hE Fc q R e (l + 1) f m.1)
          ≤ 12 * (r : ℝ) ^ 2 * 4 ^ r * (mixTail q.p wmax b' b d / R ^ 2) * (4 * X) := by
            gcongr
        _ = 48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2 * X := by ring
    have e3 : 128 * q.p * 8 ^ r / R ^ 2 * (J.sublists.map
          (cutSum (subCB T H hE Fc q) (t + 1) t h)).sum
        = 8 * (4 / R ^ 2 * (4 * q.p * 8 ^ r * (J.sublists.map
          (cutSum (subCB T H hE Fc q) (t + 1) t h)).sum)) := by ring
    rw [e3]
    linarith
  have e : levSum (fun J => 8 * jNormSq (ordProd (negDist T H hE Fc q).condDiff J
          * queryErrPow T hE Fc q R e l f m.1)
        + 128 * q.p * 8 ^ r / R ^ 2 * (J.sublists.map
          (cutSum (subCB T H hE Fc q) (t + 1) t h)).sum
        + 12 * (r : ℝ) ^ 2 * 8 ^ r * properSum (subCB T H hE Fc q) J
          (queryErrPow T hE Fc q R e (l + 1) f m.1)
        + 48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2 * X) m.2 t
      = 8 * levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
          * queryErrPow T hE Fc q R e l f m.1)) m.2 t
        + 128 * q.p * 8 ^ r / R ^ 2 * levSum (fun J => (J.sublists.map
            (cutSum (subCB T H hE Fc q) (t + 1) t h)).sum) m.2 t
        + 12 * (r : ℝ) ^ 2 * 8 ^ r * levSum (fun J => properSum (subCB T H hE Fc q) J
            (queryErrPow T hE Fc q R e (l + 1) f m.1)) m.2 t
        + levSum (fun _ => 48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2 * X)
          m.2 t := by
    rw [levSum_add, levSum_add, levSum_add, levSum_const_mul, levSum_const_mul, levSum_const_mul]
  have hc := levSum_le_of_le (L := m.2) (by positivity :
    (0 : ℝ) ≤ 48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2 * X)
    (fun _ _ => le_rfl) t
  rw [Fm.length_eq hm] at hc
  have h1 := levSum_mono hpt
  rw [e] at h1
  have e4 : 2 ^ r * (48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2 * X)
      = 2 ^ r * (48 * (r : ℝ) ^ 2 * 4 ^ r * mixTail q.p wmax b' b d / R ^ 2
        * (negDist T H hE Fc q).infNormSq f) := rfl
  linarith

/-- The proper sublists of the members, regrouped by level (no factor beyond `2^r`). -/
theorem ForestFamily.sum_levSum_properSum_le {r : ℕ} (Fm : ForestFamily T H r)
    (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) (t : ℕ) :
    ∑ m ∈ Fm.mem, levSum (fun J => properSum (subCB T H hE Fc q) J (y m.1)) m.2 t
      ≤ 2 ^ r * ∑ t' ∈ Finset.range t, q.p ^ (t - t') * famLev hE Fc q Fm y t' := by
  have e : ∀ m ∈ Fm.mem, levSum (fun J => properSum (subCB T H hE Fc q) J (y m.1)) m.2 t
      = levSum (fun J => (J.sublists.map (cutSum (subCB T H hE Fc q) t t (y m.1))).sum) m.2 t := by
    intro m _
    unfold levSum
    refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
    split_ifs with hJ
    · exact properSum_eq_cutSum hJ _
    · rfl
  rw [sum_congr rfl e]
  exact sum_levSum_cutSum_le Fm y t t

/-- **(15)** ([notes, p. 7]): for a forest family whose lists avoid `e`, every power `l` and every
level `t ≤ r`, `famLev(q_l, t) ≤ queryY r^{l+t} (p · 128 (r+1) 16^r smoothY r · Φ_t
+ 48 r² 8^r n^r τ ‖f‖∞²)/R²`, with `q_l = [Qₑ, F_C^l] f` and `Φ_t` the right side of the first
bound of (14) without its power of `smoothY`. Divided by `n^r`, the coefficient of `‖f‖²` is
`O(R⁻² p^{t+1})` when `a = O(np)`; the `‖f‖∞²` terms are separate. -/
theorem ForestFamily.famLev_queryErrPow_le {r : ℕ} (Fm : ForestFamily T H r)
    (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hRabs : 12 * (r : ℝ) ^ 2 * 8 ^ r ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) r ≤ R ^ 2) {e : ι} (he : ∀ m ∈ Fm.mem, e ∉ m.2)
    (f : JVec (negDist T H hE Fc q).Supp A) (l : ℕ) {t : ℕ} (ht : t ≤ r) :
    famLev hE Fc q Fm (fun C => queryErrPow T hE Fc q R e l f C) t
      ≤ queryY r ^ (l + t) * ((q.p * (128 * (r + 1) * 16 ^ r * smoothY r)
          * (2 ^ r * (n : ℝ) ^ (r - t) * (2 * Λ + 2 * q.p * wmax) ^ t * jNormSq f
            + smoothTail q.p wmax b' b d n (2 * Λ + 2 * q.p * wmax) r
              * (negDist T H hE Fc q).infNormSq f)
        + 48 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * mixTail q.p wmax b' b d
          * (negDist T H hE Fc q).infNormSq f) / R ^ 2) := by
  have hR0 : 0 < R := by linarith
  have hD0e := hF.degree ∅ (by simp)
  have hτ := mixTail_nonneg (hF.star ∅ (by simp)) hD0e
  have hΛ := hD0e.occ_nonneg; have hW := hD0e.wmax_nonneg; have hp := q.pos
  have hp2 := q.le_half; have hb' := hD0e.b_nonneg
  have hpn := p_mul_n_le hD0e hnw
  have ha0 : 0 ≤ 2 * Λ + 2 * q.p * wmax := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  set a := 2 * Λ + 2 * q.p * wmax with ha
  set N := jNormSq f
  set X := (negDist T H hE Fc q).infNormSq f
  have hN : 0 ≤ N := jNormSq_nonneg f
  have hX : 0 ≤ X := (negDist T H hE Fc q).infNormSq_nonneg f
  set E := smoothTail q.p wmax b' b d n a r
  set τ := mixTail q.p wmax b' b d
  have hE0 : 0 ≤ E := by
    have : 0 ≤ levTail wmax b' n a r := by unfold levTail; positivity
    simp only [E, smoothTail]; positivity
  have hEX : 0 ≤ E * X := mul_nonneg hE0 hX
  set sY := smoothY r
  set Y := queryY r
  have hsY1 : 1 ≤ sY := one_le_smoothY r
  have hsY : sY ≤ Y := smoothY_le_queryY r
  have hY1 : 1 ≤ Y := hsY1.trans hsY
  set K1 := 128 * ((r : ℝ) + 1) * 16 ^ r * sY
  set B := 48 * (r : ℝ) ^ 2 * 8 ^ r * (n : ℝ) ^ r * τ * X
  have hK1 : 0 ≤ K1 := by positivity
  have hB : 0 ≤ B := by positivity
  set Φ : ℕ → ℝ := fun t => 2 ^ r * (n : ℝ) ^ (r - t) * a ^ t * N + E * X with hΦ
  have hΦ0 : ∀ t, 0 ≤ Φ t := fun t => by simp only [hΦ]; positivity
  set Ψ : ℕ → ℝ := fun t => (q.p * K1 * Φ t + B) / R ^ 2 with hΨ
  have hΨ0 : ∀ t, 0 ≤ Ψ t := fun t => by simp only [hΨ]; have := hΦ0 t; positivity
  have hΨmono : ∀ {t t' : ℕ}, t' ≤ t → t ≤ r → q.p ^ (t - t') * Ψ t' ≤ Ψ t := by
    intro t t' htt ht
    have h1 := levelBound_mono hp.le (by linarith) hpn hN hEX (r := r) htt ht
    have h2 : q.p ^ (t - t') ≤ 1 := pow_le_one₀ hp.le (by linarith)
    have h3 : 0 ≤ q.p ^ (t - t') := pow_nonneg hp.le _
    simp only [hΨ]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hR2.le
    have k1 : q.p ^ (t - t') * (q.p * K1 * Φ t') ≤ q.p * K1 * Φ t := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ q.p * K1)
      simp only [hΦ] at this ⊢
      nlinarith
    have k2 : q.p ^ (t - t') * B ≤ B := mul_le_of_le_one_left hB h2
    nlinarith
  change famLev hE Fc q Fm (fun C => queryErrPow T hE Fc q R e l f C) t ≤ Y ^ (l + t) * Ψ t
  induction l generalizing t with
  | zero =>
    have e0 : famLev hE Fc q Fm (fun C => queryErrPow T hE Fc q R e 0 f C) t = 0 := by
      simp [famLev, levSum, queryErrPow_zero, jNormSq_zero_smoothD]
    rw [e0]
    exact mul_nonneg (pow_nonneg (by linarith) _) (hΨ0 t)
  | succ l ih =>
    induction t using Nat.strong_induction_on with
    | _ t iht =>
    have hstep : ∀ m ∈ Fm.mem,
        levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
          * queryErrPow T hE Fc q R e (l + 1) f m.1)) m.2 t
        ≤ 8 * levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
            * queryErrPow T hE Fc q R e l f m.1)) m.2 t
          + 128 * q.p * 8 ^ r / R ^ 2 * levSum (fun J => (J.sublists.map
              (cutSum (subCB T H hE Fc q) (t + 1) t
                  (copyAvg T hE Fc q R m.1 ^ (l + 1) * f))).sum) m.2 t
          + 12 * (r : ℝ) ^ 2 * 8 ^ r * levSum (fun J => properSum (subCB T H hE Fc q) J
              (queryErrPow T hE Fc q R e (l + 1) f m.1)) m.2 t
          + 2 ^ r * (48 * (r : ℝ) ^ 2 * 4 ^ r * τ / R ^ 2 * X) := fun m hm =>
      levSum_queryErrPow_step_le hF hR hRabs hmix Fm hm (he m hm) f l ht
    have hsum := sum_le_sum hstep
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum] at hsum
    -- the smoothed vector, by the first bound of (14)
    have hcut := sum_levSum_cutSum_le Fm (fun C => copyAvg T hE Fc q R C ^ (l + 1) * f) (t + 1) t
    have h14 : ∑ t' ∈ Finset.range (t + 1), q.p ^ (t - t')
          * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ (l + 1) * f) t'
        ≤ (t + 1) * (sY * Y ^ (l + t) * Φ t) := by
      calc ∑ t' ∈ Finset.range (t + 1), q.p ^ (t - t')
            * famLev hE Fc q Fm (fun C => copyAvg T hE Fc q R C ^ (l + 1) * f) t'
          ≤ ∑ _t' ∈ Finset.range (t + 1), sY * Y ^ (l + t) * Φ t := sum_le_sum fun t' ht' => by
            have ht'' := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht')
            have h1 := ForestFamily.famLev_smooth_le Fm hF hn hnw hR hRabs hmix f
                (l + 1) (ht''.trans ht)
            have h2 := levelBound_mono hp.le (by linarith) hpn hN hEX (r := r) ht'' ht
            have h3 : 0 ≤ q.p ^ (t - t') := pow_nonneg hp.le _
            have h4 : sY ^ (l + 1 + t') ≤ sY * Y ^ (l + t) := by
              calc sY ^ (l + 1 + t') ≤ sY ^ (l + 1 + t) := pow_le_pow_right₀ hsY1 (by omega)
                _ = sY * sY ^ (l + t) := by rw [show l + 1 + t = (l + t) + 1 by ring, pow_succ']
                _ ≤ sY * Y ^ (l + t) := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by linarith) hsY _) (by linarith)
            calc q.p ^ (t - t') * famLev hE Fc q Fm
                  (fun C => copyAvg T hE Fc q R C ^ (l + 1) * f) t'
                ≤ q.p ^ (t - t') * (sY ^ (l + 1 + t') * Φ t') := mul_le_mul_of_nonneg_left h1 h3
              _ = sY ^ (l + 1 + t') * (q.p ^ (t - t') * Φ t') := by ring
              _ ≤ sY * Y ^ (l + t) * Φ t :=
                  mul_le_mul h4 h2 (by positivity) (by positivity)
        _ = (t + 1) * (sY * Y ^ (l + t) * Φ t) := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    -- the proper sublists of the query error, by induction on the level
    have hps := ForestFamily.sum_levSum_properSum_le Fm
        (fun C => queryErrPow T hE Fc q R e (l + 1) f C) t
    have hq : ∑ t' ∈ Finset.range t, q.p ^ (t - t')
          * famLev hE Fc q Fm (fun C => queryErrPow T hE Fc q R e (l + 1) f C) t'
        ≤ t * Y ^ (l + t) * Ψ t := by
      calc ∑ t' ∈ Finset.range t, q.p ^ (t - t')
            * famLev hE Fc q Fm (fun C => queryErrPow T hE Fc q R e (l + 1) f C) t'
          ≤ ∑ t' ∈ Finset.range t, Y ^ (l + 1 + t') * Ψ t := sum_le_sum fun t' ht' => by
            have ht'' := Finset.mem_range.1 ht'
            have h1 := iht t' ht'' (by omega)
            have h2 := hΨmono ht''.le ht
            have h3 : 0 ≤ q.p ^ (t - t') := pow_nonneg hp.le _
            calc q.p ^ (t - t') * famLev hE Fc q Fm
                  (fun C => queryErrPow T hE Fc q R e (l + 1) f C) t'
                ≤ q.p ^ (t - t') * (Y ^ (l + 1 + t') * Ψ t') := mul_le_mul_of_nonneg_left h1 h3
              _ = Y ^ (l + 1 + t') * (q.p ^ (t - t') * Ψ t') := by ring
              _ ≤ Y ^ (l + 1 + t') * Ψ t :=
                  mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
        _ = (∑ t' ∈ Finset.range t, Y ^ (l + 1 + t')) * Ψ t := by rw [sum_mul]
        _ ≤ t * Y ^ (l + t) * Ψ t :=
            mul_le_mul_of_nonneg_right (sum_range_pow_le hY1 l t) (hΨ0 t)
    -- the tails
    have htail : ∑ m ∈ Fm.mem, 2 ^ r * (48 * (r : ℝ) ^ 2 * 4 ^ r * τ / R ^ 2 * X) ≤ B / R ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      calc (Fm.mem.card : ℝ) * (2 ^ r * (48 * (r : ℝ) ^ 2 * 4 ^ r * τ / R ^ 2 * X))
          ≤ (n : ℝ) ^ r * (2 ^ r * (48 * (r : ℝ) ^ 2 * 4 ^ r * τ / R ^ 2 * X)) :=
            mul_le_mul_of_nonneg_right Fm.card_le (by positivity)
        _ = B / R ^ 2 := by
            simp only [B]
            rw [show (8 : ℝ) ^ r = 2 ^ r * 4 ^ r by rw [← mul_pow]; norm_num]; ring
    -- assembling
    have ih' := ih (t := t) ht
    have hYlt : (1 : ℝ) ≤ Y ^ (l + t) := one_le_pow₀ hY1
    have hP0 : 0 ≤ Y ^ (l + t) * Ψ t := mul_nonneg (pow_nonneg (by linarith) _) (hΨ0 t)
    have hT2 : 128 * q.p * 8 ^ r / R ^ 2 * (2 ^ r * ((t + 1) * (sY * Y ^ (l + t) * Φ t)))
        ≤ Y ^ (l + t) * (q.p * K1 * Φ t / R ^ 2) := by
      have htr' : (t : ℝ) ≤ r := by exact_mod_cast ht
      have htr : (t : ℝ) + 1 ≤ r + 1 := by linarith
      have e16 : (16 : ℝ) ^ r = 8 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
      have hY0 : 0 ≤ Y ^ (l + t) := pow_nonneg (by linarith) _
      have hφ := hΦ0 t
      have e1 : 128 * q.p * 8 ^ r / R ^ 2 * (2 ^ r * ((t + 1) * (sY * Y ^ (l + t) * Φ t)))
          = ((t : ℝ) + 1) * (128 * q.p * 16 ^ r * sY * Y ^ (l + t) * Φ t / R ^ 2) := by
        rw [e16]; ring
      have e2 : Y ^ (l + t) * (q.p * K1 * Φ t / R ^ 2)
          = ((r : ℝ) + 1) * (128 * q.p * 16 ^ r * sY * Y ^ (l + t) * Φ t / R ^ 2) := by
        simp only [K1]; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right htr (by positivity)
    have hT4 : B / R ^ 2 ≤ Y ^ (l + t) * (B / R ^ 2) :=
      le_mul_of_one_le_left (div_nonneg hB hR2.le) hYlt
    have eΨ : Y ^ (l + t) * Ψ t = Y ^ (l + t) * (q.p * K1 * Φ t / R ^ 2)
        + Y ^ (l + t) * (B / R ^ 2) := by simp only [hΨ]; ring
    have hcoef := level_coef_le ht
    have k1 := mul_le_mul_of_nonneg_left hcut
      (by positivity : (0 : ℝ) ≤ 128 * q.p * 8 ^ r / R ^ 2)
    have k1' := mul_le_mul_of_nonneg_left h14 (by positivity : (0 : ℝ) ≤ 2 ^ r)
    have k1'' := mul_le_mul_of_nonneg_left k1'
      (by positivity : (0 : ℝ) ≤ 128 * q.p * 8 ^ r / R ^ 2)
    have k2 := mul_le_mul_of_nonneg_left hps
      (by positivity : (0 : ℝ) ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r)
    have k2' := mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ 12 * (r : ℝ) ^ 2 * 8 ^ r * 2 ^ r)
    have k3 := mul_le_mul_of_nonneg_right hcoef hP0
    have e8 : 8 * famLev hE Fc q Fm (fun C => queryErrPow T hE Fc q R e l f C) t
        ≤ 8 * (Y ^ (l + t) * Ψ t) := by linarith
    have eY : Y ^ (l + 1 + t) * Ψ t
        = 9 * (Y ^ (l + t) * Ψ t) + 12 * (r : ℝ) ^ 3 * 16 ^ r * (Y ^ (l + t) * Ψ t)
          + 7 * (Y ^ (l + t) * Ψ t) + 12 * (r : ℝ) ^ 3 * 16 ^ r * (Y ^ (l + t) * Ψ t) := by
      rw [show l + 1 + t = (l + t) + 1 by ring, pow_succ]
      simp only [Y, queryY]; ring
    have hlhs : famLev hE Fc q Fm (fun C => queryErrPow T hE Fc q R e (l + 1) f C) t
        = ∑ m ∈ Fm.mem, levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
          * queryErrPow T hE Fc q R e (l + 1) f m.1)) m.2 t := rfl
    have hl : famLev hE Fc q Fm (fun C => queryErrPow T hE Fc q R e l f C) t
        = ∑ m ∈ Fm.mem, levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J
          * queryErrPow T hE Fc q R e l f m.1)) m.2 t := rfl
    rw [hlhs, eY]
    rw [hl] at e8
    have h7 : 0 ≤ 7 * (Y ^ (l + t) * Ψ t) + 12 * (r : ℝ) ^ 3 * 16 ^ r * (Y ^ (l + t) * Ψ t) :=
      add_nonneg (mul_nonneg (by norm_num) hP0) (mul_nonneg (by positivity) hP0)
    linear_combination hsum + e8 + k1 + k1'' + hT2 + k2 + k2' + k3 + htail + hT4 - eΨ + h7

end Fifteen

end Extra

empty_family levSum_copyAvg_step_le famLev_copyAvg_step_le p_mul_n_le ForestFamily.famLev_smooth_le
  famLev_full ForestFamily.sum_jNormSq_ordProd_smooth_le queryErrPow queryErrPow_zero
  queryErrPow_one queryErrPow_succ infNormSq_queryErrPow_le levSum_queryErrPow_step_le
  ForestFamily.sum_levSum_properSum_le ForestFamily.famLev_queryErrPow_le

end QuantumQueryProblems.FourCycle.Subgraph
