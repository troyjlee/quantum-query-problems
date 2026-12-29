import QuantumQueryProblems.FourCycle.Improved.ResolventDiff
import QuantumQueryProblems.FourCycle.Improved.QueryArray
import QuantumQueryProblems.FourCycle.Improved.FamilySums
import QuantumQueryProblems.FourCycle.Improved.SecondComm

/-!
# Per-family bounds for the smoothed vectors: the first-difference bound B₁(h)

This file is the first of the per-family bound modules (RESOLVENT §3). It propagates the
moving-difference array identities of `ResolventDiff.lean` through the block resolvents and
combines them with the commutator estimates of `SecondComm.lean` (eq:single) and the family
sums of `FamilySums.lean` (eq:before1):

* `B₁(h)`: the sum of the squared first differences of the smoothed vectors `h_C`
  over an admissible family of rectangles (both slots).

The continuation modules `FamilySecond.lean` (per-block second-difference machinery),
`FamilySecondSum.lean` (the second-difference family bound `P₂(h)`) and `QueryBound.lean`
(the query-error family bounds `B₀(q)`, `B₁(q)`) import the shared helpers exported here.

The route for one block `C` with `h = F_C f` is the order-one identity
`D_i h = F_C (D_i f) + t • F_C ([H_C, D_i] h)` (with `t = 1/R`): the parallelogram
inequality, the contraction of `F_C`, and eq:single at `h` give
`‖D_i h‖² ≤ 4‖F_C D_i f‖² + 8t²p ℰ_C(h) + 4t² c_err b ‖f‖∞²`, and the factor
`4t² ≤ 1/2` (that is, `R² ≥ 8`) absorbs the reproduced `‖D_i h‖²` term. Summing over
the family, the `F_C D_i f` parts are bounded by eq:before1, the order-zero energies
`ℰ_C(h) ≤ (R/4)‖f‖²` by the library's energy bound for resolvents, and the supremum
terms by the contraction of the infinity norm.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A]

/-! ## Private scalar and norm helpers -/

/-- **Absorption at one half**: if `X ≤ A + c X` with `c ≤ 1/2`, then `X ≤ 2A`. -/
lemma absorb_half {X A c : ℝ} (hX : 0 ≤ X) (hc : c ≤ 1 / 2) (h : X ≤ A + c * X) :
    X ≤ 2 * A := by
  have h2 : X - c * X ≤ A := by linarith
  have h3 : (1 - c) * X ≤ A := by
    have hring : (1 - c) * X = X - c * X := by ring
    rw [hring]
    exact h2
  have h4 : 1 / 2 * X ≤ (1 - c) * X :=
    mul_le_mul_of_nonneg_right (by linarith) hX
  calc X = 2 * (1 / 2 * X) := by ring
    _ ≤ 2 * A := mul_le_mul_of_nonneg_left (h4.trans h3) (by norm_num)

/-- `4/R² ≤ 1/2` when `0 < R` and `8 ≤ R²`. -/
private lemma four_inv_sq_le_half {R : ℝ} (hR : 0 < R) (h8 : 8 ≤ R ^ 2) :
    4 * (R⁻¹ : ℝ) ^ 2 ≤ 1 / 2 := by
  have hx2 : 0 ≤ (R⁻¹ : ℝ) ^ 2 := pow_nonneg (inv_nonneg.mpr hR.le) 2
  have hinv : (R⁻¹ : ℝ) ^ 2 * R ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hR.ne', one_pow]
  nlinarith [h8, hx2, hinv]

/-- `‖−f‖² = ‖f‖²` (private copy). -/
lemma jNormSq_neg_eq' {ι : Type} [Fintype ι] (f : JVec ι A) :
    jNormSq (-f) = jNormSq f := by
  simp [jNormSq, qNormSq_def, Matrix.neg_apply, Complex.normSq_neg]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma qNormSq_add_le_two'' (u v : A → ℂ) :
    qNormSq (u + v) ≤ 2 * qNormSq u + 2 * qNormSq v := by
  classical
  have h := sqrt_qNormSq_add_le u v
  have hu := Real.sq_sqrt (qNormSq_nonneg u)
  have hv := Real.sq_sqrt (qNormSq_nonneg v)
  have huv := Real.sq_sqrt (qNormSq_nonneg (u + v))
  have h0 := Real.sqrt_nonneg (qNormSq (u + v))
  have h2 := mul_self_le_mul_self h0 h
  nlinarith [sq_nonneg (√(qNormSq u) - √(qNormSq v))]

/-- `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²` (private copy). -/
lemma jNormSq_add_le_two'' (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qNormSq_add_le_two'' (f x) (g x)

/-- The squared norm of a real multiple: `‖(c : ℂ) • f‖² = c² ‖f‖²`. -/
lemma jNormSq_smul_real_eq (c : ℝ) (f : JVec ι A) :
    jNormSq (((c : ℝ) : ℂ) • f) = c * c * jNormSq f := by
  rw [jNormSq_smul, Complex.normSq_ofReal]

/-- `jInner` is homogeneous in the second argument (private copy). -/
lemma jInner_smul_right'' (c : ℂ) (f g : JVec ι A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- `jInner` swaps its arguments under conjugation (private copy). -/
lemma jInner_conj_swap' (f g : JVec ι A) :
    jInner g f = Star.star (jInner f g) := by
  unfold jInner
  rw [star_sum]
  exact Finset.sum_congr rfl fun x _ => (qInner_conj (f x) (g x)).symm

/-- The real part ignores conjugation. -/
lemma re_star' (z : ℂ) : (Star.star z).re = z.re := by
  rw [Complex.star_def, Complex.conj_re]

/-- The real part of a real multiple (private copy). -/
lemma re_ofReal_mul' (r : ℝ) (z : ℂ) : (((r : ℝ) : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ## Double-sum bookkeeping -/

/-- A constant factor can be pulled out of a double sum over dependent finsets. -/
lemma sum_sum_mul_left_eq {X Y : Type} (c : ℝ) (B : Finset X) (S : X → Finset Y)
    (g : X → Y → ℝ) :
    ∑ i ∈ B, ∑ j ∈ S i, (c * g i j) = c * ∑ i ∈ B, ∑ j ∈ S i, g i j := by
  have hin : ∀ i ∈ B, ∑ j ∈ S i, (c * g i j) = c * ∑ j ∈ S i, g i j := fun i _ =>
    (Finset.mul_sum (S i) (g i) c).symm
  have houter : ∑ i ∈ B, ∑ j ∈ S i, (c * g i j)
      = ∑ i ∈ B, (c * ∑ j ∈ S i, g i j) :=
    Finset.sum_congr rfl fun i hi => hin i hi
  rw [houter, Finset.mul_sum]

/-- A constant double sum is bounded by the product of the slot counts. -/
lemma sum_sum_const_le {X Y : Type} (B : Finset X) (S : X → Finset Y) (c : ℝ)
    {nb ns : ℕ} (hB : B.card ≤ nb) (hS : ∀ i ∈ B, (S i).card ≤ ns) (hc : 0 ≤ c) :
    ∑ i ∈ B, ∑ _j ∈ S i, c ≤ (nb : ℝ) * (ns : ℝ) * c := by
  have hin : ∀ i ∈ B, ∑ _j ∈ S i, c = ((S i).card : ℝ) * c := fun i _ => by
    simp [Finset.sum_const]
  have h1 : (∑ i ∈ B, ((S i).card : ℝ)) * c ≤ ((B.card : ℝ) * (ns : ℝ)) * c := by
    refine mul_le_mul_of_nonneg_right ?_ hc
    calc ∑ i ∈ B, ((S i).card : ℝ) ≤ ∑ i ∈ B, (ns : ℝ) :=
        Finset.sum_le_sum fun i hi => by exact_mod_cast hS i hi
      _ = (B.card : ℝ) * (ns : ℝ) := by simp [Finset.sum_const]
  calc ∑ i ∈ B, ∑ j ∈ S i, c = ∑ i ∈ B, (((S i).card : ℝ) * c) :=
      Finset.sum_congr rfl fun i hi => hin i hi
    _ = (∑ i ∈ B, ((S i).card : ℝ)) * c := (Finset.sum_mul B (fun i => ((S i).card : ℝ)) c).symm
    _ ≤ ((B.card : ℝ) * (ns : ℝ)) * c := h1
    _ ≤ ((nb : ℝ) * (ns : ℝ)) * c := by
        refine mul_le_mul_of_nonneg_right ?_ hc
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)

/-! ## The order-zero energy of the smoothed vector -/

/-- **The order-zero energy bound** (RESOLVENT §3): the energy of the smoothed vector
`h_C = F_C f` in its own block operator obeys `ℰ_C(h) = ⟨h_C, H_C h_C⟩.re ≤ (R/4)‖f‖²`.
Route: moving `F_C` across the inner product (and conjugating) turns the energy into the
quadratic form of `F_C H_C F_C ⪯ (R/4) • I` (the library's `resolvent_mul_mul_resolvent_le`,
i.e. `u/(1 + u/R)² ≤ R/4` for `u ≥ 0`), and order lifting (`jInner_le_of_le`) bounds it by
`(R/4)⟨f, f⟩.re = (R/4)‖f‖²`. -/
lemma re_jInner_rectOp_rectSmooth_le {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) :
    (jInner (rectSmooth n q R C f) (rectOp n q C * rectSmooth n q R C f)).re
      ≤ R / 4 * jNormSq f := by
  have hH : (rectOp n q C).PosSemidef := FinDist.varOp_posSemidef (hC_nonneg C)
  have hFh : (rectAvg n q R C)ᴴ = rectAvg n q R C := resolvent_isHermitian hR hH
  have hHh : (rectOp n q C)ᴴ = rectOp n q C := hH.isHermitian.eq
  have e1 : jInner (rectSmooth n q R C f) (rectOp n q C * rectSmooth n q R C f)
      = Star.star (jInner f ((rectAvg n q R C * rectOp n q C * rectAvg n q R C) * f)) := by
    unfold rectSmooth
    rw [← Matrix.mul_assoc (rectOp n q C) (rectAvg n q R C) f, jInner_mul_right,
      Matrix.conjTranspose_mul, hFh, hHh, jInner_conj_swap']
    simp only [← Matrix.mul_assoc]
  have ere := congrArg Complex.re e1
  rw [re_star'] at ere
  have hord : rectAvg n q R C * rectOp n q C * rectAvg n q R C
      ≤ ((R / 4 : ℝ) : ℂ) • (1 : Matrix (negDist n q).Supp (negDist n q).Supp ℂ) :=
    resolvent_mul_mul_resolvent_le hR hH
  have hle := jInner_le_of_le hord f
  rw [ere]
  refine hle.trans ?_
  rw [Matrix.smul_mul, Matrix.one_mul, jInner_smul_right'', jInner_self,
    re_ofReal_mul', Complex.ofReal_re]

/-! ## The per-block first-difference bound -/

/-- **The per-block first-difference bound** (RESOLVENT §3, order one). For one block `C`
with smoothed vector `h = F_C f`, the first conditional difference obeys
`‖Dᵢ h‖² ≤ 4‖F_C Dᵢ f‖² + 8 t² p ℰ_C(h) + 4 t² c_err b ‖f‖∞²` with `t = 1/R`,
`ℰ_C(h) = ⟨h, H_C h⟩.re` and `c_err = 6 p w_max + 4 p² w_max²` at `w_max = 4n`.
Route: the order-one array identity `Dᵢ h = F_C (Dᵢ f) + t • F_C ([H_C, Dᵢ] h)`,
the parallelogram inequality, the contraction of `F_C`, and eq:single at `h`; the
reproduced `4 t² ‖Dᵢ h‖²` is absorbed because `4 t² ≤ 1/2` when `R² ≥ 8`. -/
lemma jNormSq_condDiff_rectSmooth_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hR2 : 8 ≤ R ^ 2)
    (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
      ≤ 4 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
        + 8 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (rectSmooth n q R C f)
            (rectOp n q C * rectSmooth n q R C f)).re
        + 4 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ht2 : 0 ≤ (R⁻¹ : ℝ) * (R⁻¹ : ℝ) :=
    mul_nonneg (inv_nonneg.mpr hR0.le) (inv_nonneg.mpr hR0.le)
  -- eq:single at the smoothed vector
  have hsingle' : jNormSq (((negDist n q).condDiff i * rectOp n q C
      - rectOp n q C * (negDist n q).condDiff i) * rectSmooth n q R C f)
      ≤ 2 * jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
        + 2 * q.p * (jInner (rectSmooth n q R C f)
          (rectOp n q C * rectSmooth n q R C f)).re
        + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (rectSmooth n q R C f) := by
    have hW : ∑ j, hC C j ≤ 4 * (n : ℝ) := le_of_eq (sum_hC C)
    have hIlam : ∀ x : (negCB n q).dist.Supp, maxDegIn x.1 ≤ dThr n q →
        ∑ j ∈ Finset.univ.erase i, hC C j
          * (if (negCB n q).Interact i j x.1 then 1 else 0)
        ≤ 6 * ((dThr n q : ℝ) ^ 2) := fun x hx => sum_hC_interact_le q hx C i
    have htpd : (negCB n q).p * (6 * ((dThr n q : ℝ) ^ 2)) ≤ 1 := by
      have hq := six_mul_p_mul_dThr_sq_le h1 h2
      change q.p * (6 * ((dThr n q : ℝ) ^ 2)) ≤ 1
      have hr : q.p * (6 * ((dThr n q : ℝ) ^ 2))
          = 6 * q.p * (dThr n q : ℝ) ^ 2 := by ring
      rw [hr]
      linarith
    exact jNormSq_comm_single_le (negCB n q) (hC C) (hC_nonneg C) hW i
      (fun x => maxDegIn x ≤ dThr n q) hbg hIlam (by positivity) htpd
      (rectSmooth n q R C f)
  -- the negation bridge for the commutator sign
  have hneg : jNormSq ((rectOp n q C * (negDist n q).condDiff i
      - (negDist n q).condDiff i * rectOp n q C) * rectSmooth n q R C f)
      = jNormSq (((negDist n q).condDiff i * rectOp n q C
        - rectOp n q C * (negDist n q).condDiff i) * rectSmooth n q R C f) := by
    have hmat : (rectOp n q C * (negDist n q).condDiff i
        - (negDist n q).condDiff i * rectOp n q C)
        = -(((negDist n q).condDiff i * rectOp n q C)
          - rectOp n q C * (negDist n q).condDiff i) := by noncomm_ring
    rw [hmat, Matrix.neg_mul]
    exact jNormSq_neg_eq' _
  -- the moving-difference identity
  have hid2 : (negDist n q).condDiff i * rectSmooth n q R C f
      = rectAvg n q R C * ((negDist n q).condDiff i * f)
        + ((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C)
            * rectSmooth n q R C f)) := by
    exact condDiff_resolvent_vec_eq (negCB n q) (hC C) (hC_nonneg C) hR0 i f
      (rectSmooth n q R C f) (by rfl)
  -- parallelogram
  have hpar : jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
      ≤ 2 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
        + 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C)
            * rectSmooth n q R C f))) := by
    rw [hid2]
    exact jNormSq_add_le_two'' _ _
  -- the commutator part: smul, contraction, sign, eq:single
  have hv : jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
      * ((rectOp n q C * (negDist n q).condDiff i
          - (negDist n q).condDiff i * rectOp n q C) * rectSmooth n q R C f)))
      ≤ (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (2 * jNormSq ((negDist n q).condDiff i
          * rectSmooth n q R C f)
        + 2 * q.p * (jInner (rectSmooth n q R C f)
            (rectOp n q C * rectSmooth n q R C f)).re
        + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (rectSmooth n q R C f)) := by
    calc jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C)
            * rectSmooth n q R C f)))
        = (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C)
            * rectSmooth n q R C f)) := jNormSq_smul_real_eq _ _
      _ ≤ (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((rectOp n q C
            * (negDist n q).condDiff i
          - (negDist n q).condDiff i * rectOp n q C) * rectSmooth n q R C f) :=
          mul_le_mul_of_nonneg_left
            (jNormSq_rectAvg_mul_le hR0 C ((rectOp n q C
              * (negDist n q).condDiff i
            - (negDist n q).condDiff i * rectOp n q C) * rectSmooth n q R C f)) ht2
      _ = (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq (((negDist n q).condDiff i * rectOp n q C
          - rectOp n q C * (negDist n q).condDiff i) * rectSmooth n q R C f) := by
          rw [hneg]
      _ ≤ (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (2 * jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R C f)
          + 2 * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (rectSmooth n q R C f)) :=
          mul_le_mul_of_nonneg_left hsingle' ht2
  -- the supremum contraction
  have hinf : (negDist n q).infNormSq (rectSmooth n q R C f)
      ≤ (negDist n q).infNormSq f := infNormSq_rectAvg_mul_le hR0 C f
  -- the absorption input
  have hchain : jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
      ≤ (2 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
          + 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f)
        + 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R C f) := by
    have hc1 : 0 ≤ 6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 := by
      have hp : 0 ≤ q.p := q.pos.le
      have hn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hn)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p))
          (sq_nonneg (4 * (n : ℝ))))
    have hcnn : 0 ≤ 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (inv_nonneg.mpr hR0.le)) (inv_nonneg.mpr hR0.le)) hc1) hb0
    have hstep : 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
        * ((rectOp n q C * (negDist n q).condDiff i
            - (negDist n q).condDiff i * rectOp n q C)
          * rectSmooth n q R C f)))
        ≤ 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R C f)
          + 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (rectSmooth n q R C f) := by
      have h2 : 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C)
            * rectSmooth n q R C f)))
          ≤ 2 * ((R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (2 * jNormSq ((negDist n q).condDiff i
              * rectSmooth n q R C f)
            + 2 * q.p * (jInner (rectSmooth n q R C f)
                (rectOp n q C * rectSmooth n q R C f)).re
            + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f))) := by
        linarith
      rw [show 2 * ((R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (2 * jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R C f)
          + 2 * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (rectSmooth n q R C f)))
          = 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
              * rectSmooth n q R C f)
            + 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p * (jInner (rectSmooth n q R C f)
                (rectOp n q C * rectSmooth n q R C f)).re
            + 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
                + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f) from by ring] at h2
      exact h2
    calc jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
        ≤ 2 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
          + 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
            * ((rectOp n q C * (negDist n q).condDiff i
                - (negDist n q).condDiff i * rectOp n q C)
              * rectSmooth n q R C f))) := hpar
      _ ≤ 2 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
          + (4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
              * rectSmooth n q R C f)
            + 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p * (jInner (rectSmooth n q R C f)
                (rectOp n q C * rectSmooth n q R C f)).re
            + 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
                + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f)) :=
          add_le_add (le_refl _) hstep
      _ ≤ (2 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
          + 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f)
        + 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R C f) := by
          have hlast : 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f)
              ≤ 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
                + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
                * (negDist n q).infNormSq f :=
            mul_le_mul_of_nonneg_left hinf hcnn
          linarith
  -- absorb the reproduced term
  have hc4 : 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) ≤ 1 / 2 := by
    rw [show 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) = 4 * (R⁻¹ : ℝ) ^ 2 from by ring]
    exact four_inv_sq_le_half hR0 hR2
  have habs := absorb_half (jNormSq_nonneg _) hc4 hchain
  rw [show 2 * (2 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
      + 4 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p * (jInner (rectSmooth n q R C f)
          (rectOp n q C * rectSmooth n q R C f)).re
      + 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
        * (negDist n q).infNormSq f)
      = 4 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
        + 8 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (rectSmooth n q R C f)
            (rectOp n q C * rectSmooth n q R C f)).re
        + 4 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f from by ring] at habs
  exact habs

/-! ## The first-difference family bound for the smoothed vectors -/

/-- **B₁(h), the first-difference family bound** (RESOLVENT §3). For an admissible family in
grouped form — first slots `B` contained in the star of `u`, second slots `S i` contained in
the star of `v i`, and every rectangle `C i j` containing both `u` and `v i` — the sum of the
squared first differences of the smoothed vectors `h_C = F_C f` obeys

`∑_{i ∈ B} ∑_{j ∈ S i} (‖Dᵢ h_{C(i,j)}‖² + ‖Dⱼ h_{C(i,j)}‖²) ≤ (56 n R + 4 p n² R⁻¹) ‖f‖²
  + (48 p² (9D² + n) n³ + 192 p n³ + 512 p² n⁴) b ‖f‖∞²`,

where `D = dThr n q`. Route: per block and slot, the order-one bound of
`jNormSq_condDiff_rectSmooth_le` (`‖D_Σ h_C‖² ≤ 4‖F_C D_Σ f‖² + 8t²p ℰ_C(h)
+ 4t² c_err b ‖f‖∞²`); the `F_C D_Σ f` parts are summed by eq:before1
(`sum_jNormSq_rectAvg_firstDiff_family_le`), the order-zero energies by
`ℰ_C(h) ≤ (R/4)‖f‖²` over at most `n²` blocks, and the error terms by `t² ≤ 1` and the same
count. -/
theorem sum_jNormSq_condDiff_rectSmooth_family_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hR2 : 8 ≤ R ^ 2) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
      + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
      ≤ (56 * (n : ℝ) * R + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) * jNormSq f
        + (48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ht2 : 0 ≤ (R⁻¹ : ℝ) ^ 2 := sq_nonneg _
  have ht2le1 : (R⁻¹ : ℝ) ^ 2 ≤ 1 := by
    have ht1 : 0 ≤ (R⁻¹ : ℝ) := inv_nonneg.2 hR0.le
    have hinv1 : (R⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ hR
    have h2 : (R⁻¹ : ℝ) * (R⁻¹ : ℝ) ≤ (R⁻¹ : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hinv1 ht1
    rw [mul_one] at h2
    rw [pow_two]
    linarith
  have hc1 : 0 ≤ 6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 := by
    have hp : 0 ≤ q.p := q.pos.le
    have hn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hn)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p)) (sq_nonneg (4 * (n : ℝ))))
  have hnn : 0 ≤ (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
      * (negDist n q).infNormSq f :=
    mul_nonneg (mul_nonneg hc1 hb0) ((negDist n q).infNormSq_nonneg f)
  have hcardB : B.card ≤ n := by
    have hc := Finset.card_le_card hB
    rwa [card_star] at hc
  have hcardS : ∀ i ∈ B, (S i).card ≤ n := by
    intro i hi
    have hc := Finset.card_le_card (hfam i hi).1
    rwa [card_star] at hc
  -- per-point bound: both slots
  have hpp : ∀ i ∈ B, ∀ j ∈ S i,
      (jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
        + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
      ≤ 4 * (jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff i * f))
          + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f)))
        + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (rectSmooth n q R (C i j) f)
            (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
        + 8 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f := by
    intro i hi j hj
    have hia := jNormSq_condDiff_rectSmooth_le hb0 hbg h1 h2 hR hR2 (C i j) i f
    have hib := jNormSq_condDiff_rectSmooth_le hb0 hbg h1 h2 hR hR2 (C i j) j f
    have hscale : 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f
        ≤ 8 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f := by
      have hn8 : 0 ≤ 8 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc1) hb0)
          ((negDist n q).infNormSq_nonneg f)
      have hrw : 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f
          = (8 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f)
            * (R⁻¹ : ℝ) ^ 2 := by
        ring
      rw [hrw]
      exact mul_le_of_le_one_right hn8 ht2le1
    have hbE : 16 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (rectSmooth n q R (C i j) f)
        (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
        = 2 * (8 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (rectSmooth n q R (C i j) f)
            (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re) := by ring
    have hbC : 8 * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f
        = 2 * (4 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f) := by ring
    linarith
  -- sum over the family and split into the three parts
  have hsum : ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
      * rectSmooth n q R (C i j) f)
      + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
      ≤ ∑ i ∈ B, ∑ j ∈ S i, (4 * (jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff i * f))
          + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f)))
        + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (rectSmooth n q R (C i j) f)
            (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
        + 8 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpp i hi j hj
  simp only [Finset.sum_add_distrib] at hsum
  have hpullF : ∑ i ∈ B, ∑ j ∈ S i, (4 * (jNormSq (rectAvg n q R (C i j)
      * ((negDist n q).condDiff i * f))
      + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f))))
      = 4 * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff i * f))
        + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f))) :=
    sum_sum_mul_left_eq 4 B S (fun i j => jNormSq (rectAvg n q R (C i j)
      * ((negDist n q).condDiff i * f))
      + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f)))
  have hpullE : ∑ i ∈ B, ∑ j ∈ S i, (16 * (R⁻¹ : ℝ) ^ 2 * q.p
      * (jInner (rectSmooth n q R (C i j) f)
        (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re)
      = 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jInner (rectSmooth n q R (C i j) f)
        (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re :=
    sum_sum_mul_left_eq (16 * (R⁻¹ : ℝ) ^ 2 * q.p) B S (fun i j =>
      (jInner (rectSmooth n q R (C i j) f)
        (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re)
  rw [hpullF, hpullE] at hsum
  -- the F_C D f part: eq:before1
  have hA := sum_jNormSq_rectAvg_firstDiff_family_le hb0 hbg h1 h2 hR hB hfam f
  have hA4 : 4 * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq (rectAvg n q R (C i j)
      * ((negDist n q).condDiff i * f))
      + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f)))
      ≤ 56 * (n : ℝ) * R * jNormSq f
        + 48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
          * (negDist n q).infNormSq f := by
    have h4n : (0 : ℝ) ≤ 4 := by norm_num
    have h4 := mul_le_mul_of_nonneg_left hA h4n
    have hrw : 4 * (14 * (n : ℝ) * R * jNormSq f + 12 * q.p ^ 2
        * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
        * (negDist n q).infNormSq f)
        = 56 * (n : ℝ) * R * jNormSq f
          + 48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
            * (negDist n q).infNormSq f := by ring
    rwa [hrw] at h4
  -- the energy part
  have hEsum : ∑ i ∈ B, ∑ j ∈ S i, (jInner (rectSmooth n q R (C i j) f)
      (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
      ≤ (n : ℝ) * (n : ℝ) * (R / 4 * jNormSq f) := by
    calc ∑ i ∈ B, ∑ j ∈ S i, (jInner (rectSmooth n q R (C i j) f)
          (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
        ≤ ∑ i ∈ B, ∑ j ∈ S i, (R / 4 * jNormSq f) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            re_jInner_rectOp_rectSmooth_le hR0 (C i j) f
      _ ≤ (n : ℝ) * (n : ℝ) * (R / 4 * jNormSq f) := by
          refine sum_sum_const_le B S (R / 4 * jNormSq f) hcardB hcardS ?_
          exact mul_nonneg (div_nonneg hR0.le (by norm_num)) (jNormSq_nonneg f)
  have hcE : 0 ≤ 16 * (R⁻¹ : ℝ) ^ 2 * q.p :=
    mul_nonneg (mul_nonneg (by norm_num) ht2) q.pos.le
  have hE4 : 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ∑ i ∈ B, ∑ j ∈ S i,
      (jInner (rectSmooth n q R (C i j) f)
        (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
      ≤ 4 * q.p * (n : ℝ) * (n : ℝ) * (R⁻¹ : ℝ) * jNormSq f := by
    have hmul := mul_le_mul_of_nonneg_left hEsum hcE
    have hrw : 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ((n : ℝ) * (n : ℝ) * (R / 4 * jNormSq f))
        = 4 * q.p * (n : ℝ) * (n : ℝ) * (R⁻¹ : ℝ) * jNormSq f := by
      have hRne : (R : ℝ) ≠ 0 := ne_of_gt hR0
      field_simp
      ring
    rwa [hrw] at hmul
  -- the error part
  have hErr : ∑ i ∈ B, ∑ j ∈ S i, (8 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f)
      ≤ 192 * q.p * (n : ℝ) ^ 3 * b * (negDist n q).infNormSq f
        + 512 * q.p ^ 2 * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by
    have hc : 0 ≤ 8 * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc1) hb0)
        ((negDist n q).infNormSq_nonneg f)
    have hcount := sum_sum_const_le B S (8 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f)
      hcardB hcardS hc
    have hrw : (n : ℝ) * (n : ℝ) * (8 * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f)
        = 192 * q.p * (n : ℝ) ^ 3 * b * (negDist n q).infNormSq f
          + 512 * q.p ^ 2 * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by ring
    rwa [hrw] at hcount
  -- combine
  simp only [Finset.sum_add_distrib]
  refine hsum.trans ?_
  have hrwG : (56 * (n : ℝ) * R + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) * jNormSq f
        + (48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
          * (negDist n q).infNormSq f
        = ((56 * (n : ℝ) * R * jNormSq f
            + 48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
              * (negDist n q).infNormSq f)
          + 4 * q.p * (n : ℝ) * (n : ℝ) * (R⁻¹ : ℝ) * jNormSq f)
        + (192 * q.p * (n : ℝ) ^ 3 * b * (negDist n q).infNormSq f
          + 512 * q.p ^ 2 * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f) := by ring
  rw [hrwG]
  exact add_le_add (add_le_add hA4 hE4) hErr

end QuantumQueryProblems.FourCycle.Improved
