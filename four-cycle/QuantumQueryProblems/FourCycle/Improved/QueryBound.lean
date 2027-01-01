import QuantumQueryProblems.FourCycle.Improved.QueryArray
import QuantumQueryProblems.FourCycle.Improved.ResolventDiff
import QuantumQueryProblems.FourCycle.Improved.FamilySecond
import QuantumQueryProblems.FourCycle.Improved.FamilySecondSum
import QuantumQueryProblems.FourCycle.Improved.QBDebug
import QuantumQueryProblems.FourCycle.Lower.StarAverages

/-!
# The query-error family bounds B₀(q), B₁(q) and P₂(q) (RESOLVENT.md §3)

The improved comparison map smooths each block with the rectangle resolvent
`F_C = (I + H_C/R)⁻¹` (`rectAvg`). This file bounds the moving differences of the
QUERY ERROR array `q_C = [Q_e, F_C] f` (`queryErr`) over families of blocks,
completing the `q`-half of RESOLVENT.md §3 (the `h`-half is `FamilyBound.lean` and
`FamilySecondSum.lean`).

The entry point is the query error identity `q_C = F_C (t • a_C)` with `t = 1/R` and
the query source `a_C` (`querySource`, `queryErr_resolvent_eq`), which makes the
moving-difference identities of `ResolventDiff.lean` (`D g = F (D b) + t • F ([H, D] g)`
for `g = F b`) applicable to `q` with source `b = t • a`:

* **B₀(q)** (`sum_jNormSq_queryErr_family_le`): the squared query errors over an
  arbitrary family of blocks are at most `16 p / R²` times the squared smoothed
  vectors, by the contraction of `F_C` ([CGZ, Lemma 4.2]) and eq:sources order zero.

* the **order-one decomposition** (`jNormSq_condDiff_queryErr_le`):
  `‖D_i q_C‖² ≤ (2/R²) ‖D_i a_C‖² + (2/R²) ‖[H_C, D_i] q_C‖²`; the source term is
  bounded at assembly time by eq:sources order one, the commutator term by eq:single
  at `q_C` with the `O(t) P₁(q)` absorption of RESOLVENT.md §3.

* the **order-two decomposition** (`jNormSq_condDiff_condDiff_queryErr_le`): the
  analogous split at order two, for `P₂(q)` (eq:sources order two, eq:second).
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset
open scoped Matrix MatrixOrder ComplexOrder

variable (n : ℕ) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-! ## Private norm helpers -/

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

private lemma jNormSq_add_le_two' {ι : Type} [Fintype ι] (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qNormSq_add_le_two' (f x) (g x)

/-! ## B₀(q): the order-zero query-error family bound -/

section PerBlock

variable {R : ℝ}

/-- Per-block step of the B₀(q) bound: `‖q_C‖² ≤ (16 p / R²) ‖h_C‖²`, by the query
error identity `q_C = F_C ((1/R) • a_C)`, Lee's contraction `jNormSq_rectAvg_mul_le`
([CGZ, Lemma 4.2]), `jNormSq (c • w) = c² ‖w‖²` for real `c`, and eq:sources order
zero (`jNormSq_smul_recordComm_le` with `c = h_C(e)`). -/
private lemma jNormSq_queryErr_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    jNormSq (queryErr n q R C e f)
      ≤ 16 * q.p / R ^ 2 * jNormSq (rectSmooth n q R C f) := by
  have hqe : queryErr n q R C e f
      = rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) :=
    queryErr_resolvent_eq hR C e f
  have hc := jNormSq_rectAvg_mul_le hR C
    (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)
  rw [hqe]
  have hsmul : jNormSq (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)
      = R⁻¹ * R⁻¹ * jNormSq (querySource n q R C e f) := by
    rw [jNormSq_smul, Complex.normSq_ofReal]
  rw [hsmul] at hc
  have hsrc : jNormSq (querySource n q R C e f)
      ≤ 16 * q.p * jNormSq (rectSmooth n q R C f) :=
    jNormSq_smul_recordComm_le (hC_nonneg C e) (hC_le_two C e) e
      (rectSmooth n q R C f)
  have hnn : 0 ≤ R⁻¹ * R⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hR.le)
  have hR2 : R⁻¹ * R⁻¹ * (16 * q.p) = 16 * q.p / R ^ 2 := by
    field_simp
  calc jNormSq (rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
      ≤ R⁻¹ * R⁻¹ * jNormSq (querySource n q R C e f) := hc
    _ ≤ R⁻¹ * R⁻¹ * (16 * q.p * jNormSq (rectSmooth n q R C f)) :=
        mul_le_mul_of_nonneg_left hsrc hnn
    _ = 16 * q.p / R ^ 2 * jNormSq (rectSmooth n q R C f) := by
        rw [← hR2]; ring

end PerBlock

section B0

variable {R : ℝ} {B : Finset (Fin n × Fin n)}
  {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
  {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}

/-- **B₀(q), family form**: the squared query errors over an arbitrary family of
blocks are at most `16 p / R²` times the squared smoothed vectors. -/
theorem sum_jNormSq_queryErr_family_le (hR : 0 < R) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq (queryErr n q R (C i j) e f)
      ≤ 16 * q.p / R ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectSmooth n q R (C i j) f) := by
  have hstep : ∀ i ∈ B, ∀ j ∈ S i,
      jNormSq (queryErr n q R (C i j) e f)
        ≤ 16 * q.p / R ^ 2 * jNormSq (rectSmooth n q R (C i j) f) :=
    fun i hi j hj => jNormSq_queryErr_le n q hR (C i j) e f
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep i hi j hj

end B0

/-! ## B₁(q): the order-one moving-difference decomposition -/

section B1

variable {R : ℝ}

set_option maxHeartbeats 8000000 in
/-- **Order-one moving-difference decomposition for `q`** (RESOLVENT.md §3, the
`D_r g = F D_r b + t F R_r(g)` identity at `r = 1`): for any slot `i`,
`‖D_i q_C‖² ≤ (2/R²) ‖D_i a_C‖² + (2/R²) ‖[H_C, D_i] q_C‖²`. The first term is bounded
at assembly time by eq:sources order one (`sum_jNormSq_condDiff_querySource_first_family_le`);
the second by the commutator machinery (`SecondComm`), with the `O(t) P₁(q)` absorption
of RESOLVENT.md §3. -/
private lemma jNormSq_condDiff_queryErr_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e i : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff i * queryErr n q R C e f)
      ≤ 2 / R ^ 2 * jNormSq ((negDist n q).condDiff i * querySource n q R C e f)
        + 2 / R ^ 2 * jNormSq ((rectOp n q C * (negDist n q).condDiff i
            - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f) := by
  have hnn : 0 ≤ R⁻¹ * R⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hR.le)
  have hqe : queryErr n q R C e f
      = rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) :=
    queryErr_resolvent_eq hR C e f
  have hid : (negDist n q).condDiff i * queryErr n q R C e f
      = rectAvg n q R C * ((negDist n q).condDiff i
          * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
        + ((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f)) := by
    exact condDiff_resolvent_vec_eq (negCB n q) (hC C) (hC_nonneg C) hR i
      (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) (queryErr n q R C e f) hqe.symm
  rw [hid]
  have hA0 := jNormSq_rectAvg_mul_le hR C ((negDist n q).condDiff i
      * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
  have hDA : (negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)
      = ((R⁻¹ : ℝ) : ℂ) • ((negDist n q).condDiff i * querySource n q R C e f) := by
    rw [Matrix.mul_smul]
  have hA2 : jNormSq ((negDist n q).condDiff i
      * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
      ≤ R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff i * querySource n q R C e f) := by
    rw [hDA, jNormSq_smul, Complex.normSq_ofReal]
  have hA := hA0.trans hA2
  have hB := jNormSq_rectAvg_mul_le hR C ((rectOp n q C * (negDist n q).condDiff i
      - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f)
  have hsB : jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f)))
      = R⁻¹ * R⁻¹ * jNormSq (rectAvg n q R C * ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f)) := by
    rw [jNormSq_smul, Complex.normSq_ofReal]
  have hB' : jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f)))
      ≤ R⁻¹ * R⁻¹ * jNormSq ((rectOp n q C * (negDist n q).condDiff i
          - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f) := by
    rw [hsB]
    exact mul_le_mul_of_nonneg_left hB hnn
  have hfin : 2 * (R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff i
          * querySource n q R C e f))
        + 2 * (R⁻¹ * R⁻¹ * jNormSq ((rectOp n q C * (negDist n q).condDiff i
            - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f))
      = 2 / R ^ 2 * jNormSq ((negDist n q).condDiff i * querySource n q R C e f)
        + 2 / R ^ 2 * jNormSq ((rectOp n q C * (negDist n q).condDiff i
            - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f) := by
    rw [div_eq_inv_mul, ← inv_pow, pow_two]
    ring
  calc jNormSq (rectAvg n q R C * ((negDist n q).condDiff i
            * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
          + ((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
              * ((rectOp n q C * (negDist n q).condDiff i
                  - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f)))
      ≤ 2 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i
              * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))
          + 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
              * ((rectOp n q C * (negDist n q).condDiff i
                  - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f))) :=
          jNormSq_add_le_two' _ _
    _ ≤ 2 * (R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff i * querySource n q R C e f))
          + 2 * (R⁻¹ * R⁻¹ * jNormSq ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f)) :=
          add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
            (mul_le_mul_of_nonneg_left hB' (by norm_num))
    _ = 2 / R ^ 2 * jNormSq ((negDist n q).condDiff i * querySource n q R C e f)
          + 2 / R ^ 2 * jNormSq ((rectOp n q C * (negDist n q).condDiff i
              - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f) := hfin

end B1

/-! ## P₂(q): the order-two moving-difference decomposition -/

section P2

variable {R : ℝ}

set_option maxHeartbeats 8000000 in
/-- **Order-two moving-difference decomposition for `q`** (RESOLVENT.md §3, the
`D_r g = F D_r b + t F R_r(g)` identity at `r = 2`): for any slots `i, j`,
`‖D_j D_i q_C‖² ≤ (2/R²) ‖D_j D_i a_C‖² + (2/R²) ‖[H_C, D_j D_i] q_C‖²`. Assembly-time
bounds: eq:sources order two and the second-order commutator machinery (`SecondComm`),
with the `O(t) P₂(q)` absorption of RESOLVENT.md §3. -/
private lemma jNormSq_condDiff_condDiff_queryErr_le (hR : 0 < R)
    (C : Rect (Fin n) (Fin n)) (e i j : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * queryErr n q R C e f))
      ≤ 2 / R ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f))
        + 2 / R ^ 2 * jNormSq ((rectOp n q C * ((negDist n q).condDiff j
              * (negDist n q).condDiff i)
            - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
            * queryErr n q R C e f) := by
  have hnn : 0 ≤ R⁻¹ * R⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hR.le)
  have hqe : queryErr n q R C e f
      = rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) :=
    queryErr_resolvent_eq hR C e f
  have hid : (negDist n q).condDiff j * ((negDist n q).condDiff i * queryErr n q R C e f)
      = rectAvg n q R C * ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))
        + ((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
              - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
            * queryErr n q R C e f)) := by
    exact condDiff_condDiff_resolvent_vec_eq (negCB n q) (hC C) (hC_nonneg C) hR i j
      (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) (queryErr n q R C e f) hqe.symm
  rw [hid]
  have hA0 := jNormSq_rectAvg_mul_le hR C ((negDist n q).condDiff j
      * ((negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))
  have hDA : (negDist n q).condDiff j
        * ((negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
      = ((R⁻¹ : ℝ) : ℂ) • ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * querySource n q R C e f)) := by
    simp only [Matrix.mul_smul]
  have hA2 : jNormSq ((negDist n q).condDiff j
      * ((negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))
      ≤ R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * querySource n q R C e f)) := by
    rw [hDA, jNormSq_smul, Complex.normSq_ofReal]
  have hA := hA0.trans hA2
  have hB := jNormSq_rectAvg_mul_le hR C ((rectOp n q C * ((negDist n q).condDiff j
      * (negDist n q).condDiff i)
      - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
      * queryErr n q R C e f)
  have hsB : jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
              - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
            * queryErr n q R C e f)))
      = R⁻¹ * R⁻¹ * jNormSq (rectAvg n q R C
          * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
              - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
            * queryErr n q R C e f)) := by
    rw [jNormSq_smul, Complex.normSq_ofReal]
  have hB' : jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
              - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
            * queryErr n q R C e f)))
      ≤ R⁻¹ * R⁻¹ * jNormSq ((rectOp n q C * ((negDist n q).condDiff j
            * (negDist n q).condDiff i)
          - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
          * queryErr n q R C e f) := by
    rw [hsB]
    exact mul_le_mul_of_nonneg_left hB hnn
  have hfin : 2 * (R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * querySource n q R C e f)))
        + 2 * (R⁻¹ * R⁻¹ * jNormSq ((rectOp n q C * ((negDist n q).condDiff j
              * (negDist n q).condDiff i)
            - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
            * queryErr n q R C e f))
      = 2 / R ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f))
        + 2 / R ^ 2 * jNormSq ((rectOp n q C * ((negDist n q).condDiff j
              * (negDist n q).condDiff i)
            - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
            * queryErr n q R C e f) := by
    rw [div_eq_inv_mul, ← inv_pow, pow_two]
    ring
  calc jNormSq (rectAvg n q R C * ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))
          + ((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
              * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
                  - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
                * queryErr n q R C e f)))
      ≤ 2 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))))
          + 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
              * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
                  - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
                * queryErr n q R C e f))) :=
          jNormSq_add_le_two' _ _
    _ ≤ 2 * (R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f)))
          + 2 * (R⁻¹ * R⁻¹ * jNormSq ((rectOp n q C * ((negDist n q).condDiff j
                * (negDist n q).condDiff i)
              - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
              * queryErr n q R C e f)) :=
          add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
            (mul_le_mul_of_nonneg_left hB' (by norm_num))
    _ = 2 / R ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f))
          + 2 / R ^ 2 * jNormSq ((rectOp n q C * ((negDist n q).condDiff j
                * (negDist n q).condDiff i)
              - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
              * queryErr n q R C e f) := hfin

end P2

/-! ## The commutator estimate at a generic vector (eq:single, block form) -/

/-- **eq:single at a generic vector, block form**: with `H_C` the block operator, the
commutator with the first difference obeys, for every joint vector `g`,
`‖[H_C, D_i] g‖² ≤ 2 ‖D_i g‖² + 2 p ℰ_C(g) + c_err b ‖g‖∞²` with
`c_err = 6p·4n + 4p²(4n)²`. Route: eq:single (`jNormSq_comm_single_le`) at `g` with the
block weights `w = h_C` (`w_max = 4n`, good event `maxDegIn ≤ dThr`, interaction bound
`6 dThr²`, `p·d ≤ 1`), and the sign bridge from the `[D_i, H_C]` spelling of eq:single. -/
lemma jNormSq_rectOp_condDiff_comm_le {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n)
    (g : JVec (negDist n q).Supp A) :
    jNormSq ((rectOp n q C * (negDist n q).condDiff i
        - (negDist n q).condDiff i * rectOp n q C) * g)
      ≤ 2 * jNormSq ((negDist n q).condDiff i * g)
        + 2 * q.p * (jInner g (rectOp n q C * g)).re
        + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq g := by
  -- eq:single at g, in the [D_i, H_C] spelling
  have hsingle : jNormSq (((negDist n q).condDiff i * rectOp n q C
      - rectOp n q C * (negDist n q).condDiff i) * g)
      ≤ 2 * jNormSq ((negDist n q).condDiff i * g)
        + 2 * q.p * (jInner g (rectOp n q C * g)).re
        + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq g := by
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
      (fun x => maxDegIn x ≤ dThr n q) hbg hIlam (by positivity) htpd g
  -- the sign bridge to the [H_C, D_i] spelling
  have hneg : jNormSq ((rectOp n q C * (negDist n q).condDiff i
      - (negDist n q).condDiff i * rectOp n q C) * g)
      = jNormSq (((negDist n q).condDiff i * rectOp n q C
        - rectOp n q C * (negDist n q).condDiff i) * g) := by
    have hmat : (rectOp n q C * (negDist n q).condDiff i
        - (negDist n q).condDiff i * rectOp n q C)
        = -(((negDist n q).condDiff i * rectOp n q C)
          - rectOp n q C * (negDist n q).condDiff i) := by noncomm_ring
    rw [hmat, Matrix.neg_mul]
    exact jNormSq_neg_eq' _
  rw [hneg]
  exact hsingle

/-! ## The query-error energy and infinity-norm estimates (RESOLVENT.md §3) -/

section QueryEst

variable {R : ℝ}

/-- Homogeneity of the squared infinity norm under real scalars. -/
private lemma infNormSq_smul_real_le {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (ρ : FinDist Ω) (c : ℝ) (f : JVec ρ.Supp A) :
    ρ.infNormSq (((c : ℝ) : ℂ) • f) ≤ c * c * ρ.infNormSq f := by
  refine ρ.infNormSq_le fun x => ?_
  rw [FinDist.wvec_smul, qNormSq_smul, Complex.normSq_ofReal]
  exact mul_le_mul_of_nonneg_left (ρ.qNormSq_wvec_le_infNormSq f x) (mul_self_nonneg c)

/-- **The query error at infinity**: `‖q_C‖∞² ≤ 16 R⁻² ‖f‖∞²`, by the query error
identity `q_C = (h_C(e)/R) • F_C (K_e h_C)` (eq:qode), homogeneity of the infinity norm,
the contraction of `F_C` ([CGZ, Lemma 4.2]), the record bound `‖K_e g‖∞² ≤ 4 ‖g‖∞²`,
and `h_C(e) ≤ 2`. -/
private lemma infNormSq_queryErr_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (negDist n q).infNormSq (queryErr n q R C e f)
      ≤ 16 * (R⁻¹ : ℝ) ^ 2 * (negDist n q).infNormSq f := by
  have hc0 : 0 ≤ hC C e / R * (hC C e / R) :=
    mul_nonneg (div_nonneg (hC_nonneg C e) hR.le) (div_nonneg (hC_nonneg C e) hR.le)
  have hc2 : hC C e * hC C e ≤ 4 := by
    have s1 : hC C e * hC C e ≤ hC C e * 2 :=
      mul_le_mul_of_nonneg_left (hC_le_two C e) (hC_nonneg C e)
    have s2 : hC C e * 2 ≤ 2 * 2 :=
      mul_le_mul_of_nonneg_right (hC_le_two C e) (by norm_num)
    linarith
  have hcoef : hC C e / R * (hC C e / R) * 4 ≤ 16 * (R⁻¹ : ℝ) ^ 2 := by
    have ht : 0 ≤ (R⁻¹ : ℝ) * (R⁻¹ : ℝ) :=
      mul_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hR.le)
    rw [div_eq_inv_mul]
    nlinarith [hc2, ht]
  rw [queryErr_eq hR C e f]
  calc (negDist n q).infNormSq (((hC C e / R : ℝ) : ℂ)
          • (rectAvg n q R C * ((negDist n q).recordComm e * rectSmooth n q R C f)))
      ≤ hC C e / R * (hC C e / R)
          * (negDist n q).infNormSq (rectAvg n q R C
              * ((negDist n q).recordComm e * rectSmooth n q R C f)) :=
        infNormSq_smul_real_le _ _ _
    _ ≤ hC C e / R * (hC C e / R)
          * (negDist n q).infNormSq ((negDist n q).recordComm e * rectSmooth n q R C f) :=
        mul_le_mul_of_nonneg_left (infNormSq_rectAvg_mul_le hR C _) hc0
    _ ≤ hC C e / R * (hC C e / R)
          * (4 * (negDist n q).infNormSq (rectSmooth n q R C f)) :=
        mul_le_mul_of_nonneg_left
          ((negCB n q).infNormSq_recordComm_mul_le e (rectSmooth n q R C f)) hc0
    _ ≤ hC C e / R * (hC C e / R) * (4 * (negDist n q).infNormSq f) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (infNormSq_rectAvg_mul_le hR C f) (by norm_num)) hc0
    _ ≤ 16 * (R⁻¹ : ℝ) ^ 2 * (negDist n q).infNormSq f := by
        nlinarith [hcoef, (negDist n q).infNormSq_nonneg f]

/-- **The energy of the query error** (RESOLVENT.md §3): `ℰ_C(q_C) ≤ 16 p R⁻¹ ‖h_C‖²`, by
the crude resolvent energy bound at `g = t • a_C` (`t = 1/R`), homogeneity of the Hilbert
norm, and eq:sources order zero at `c = h_C(e)`. -/
private lemma re_jInner_rectOp_queryErr_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (jInner (queryErr n q R C e f) (rectOp n q C * queryErr n q R C e f)).re
      ≤ 16 * q.p * (R⁻¹ : ℝ) * jNormSq (rectSmooth n q R C f) := by
  have hu : 0 ≤ R⁻¹ * R⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hR.le)
  have hqe : queryErr n q R C e f
      = rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) :=
    queryErr_resolvent_eq hR C e f
  have hcrude := re_jInner_rectOp_rectAvg_mul_le' hR C
    (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)
  have hsm : jNormSq (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)
      = R⁻¹ * R⁻¹ * jNormSq (querySource n q R C e f) := by
    rw [jNormSq_smul, Complex.normSq_ofReal]
  have hsrc : jNormSq (querySource n q R C e f)
      ≤ 16 * q.p * jNormSq (rectSmooth n q R C f) :=
    jNormSq_smul_recordComm_le (hC_nonneg C e) (hC_le_two C e) e (rectSmooth n q R C f)
  rw [hqe]
  calc (jInner (rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
          (rectOp n q C * (rectAvg n q R C
            * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))).re
      ≤ R * jNormSq (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) := hcrude
    _ = R * (R⁻¹ * R⁻¹ * jNormSq (querySource n q R C e f)) := by rw [hsm]
    _ ≤ R * (R⁻¹ * R⁻¹ * (16 * q.p * jNormSq (rectSmooth n q R C f))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsrc hu) hR.le
    _ = 16 * q.p * (R⁻¹ : ℝ) * jNormSq (rectSmooth n q R C f) := by
        have hc : R * (R⁻¹ * R⁻¹) = R⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
        calc R * (R⁻¹ * R⁻¹ * (16 * q.p * jNormSq (rectSmooth n q R C f)))
            = R * (R⁻¹ * R⁻¹) * (16 * q.p * jNormSq (rectSmooth n q R C f)) := by ring
          _ = R⁻¹ * (16 * q.p * jNormSq (rectSmooth n q R C f)) := by rw [hc]
          _ = 16 * q.p * (R⁻¹ : ℝ) * jNormSq (rectSmooth n q R C f) := by ring

/-- `4/R² ≤ 1/2` when `0 < R` and `8 ≤ R²` (private copy of FamilyBound's). -/
private lemma four_inv_sq_le_half (hR : 0 < R) (h8 : 8 ≤ R ^ 2) :
    4 * (R⁻¹ : ℝ) ^ 2 ≤ 1 / 2 := by
  have hx2 : 0 ≤ (R⁻¹ : ℝ) ^ 2 := pow_nonneg (inv_nonneg.mpr hR.le) 2
  have hinv : (R⁻¹ : ℝ) ^ 2 * R ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hR.ne', one_pow]
  nlinarith [h8, hx2, hinv]

end QueryEst

/-! ## B₁(q): the absorbed order-one family bound -/

section B1q

variable {R : ℝ}

/-- **B₁(q), per block, absorbed** (RESOLVENT.md §3): for any slot `i`,
`‖D_i q_C‖² ≤ 4 R⁻² ‖D_i a_C‖² + 8 R⁻² p ℰ_C(q_C) + 4 R⁻² c_err b ‖q_C‖∞²` with
`c_err = 6p·4n + 4p²(4n)²`. Route: the order-one decomposition
(`jNormSq_condDiff_queryErr_le`), eq:single at the query error
(`jNormSq_rectOp_condDiff_comm_le`), and absorption of the reproduced
`4 R⁻² ‖D_i q_C‖²` term via `4 R⁻² ≤ 1/2`, that is `R² ≥ 8`. -/
private lemma jNormSq_condDiff_queryErr_absorb_le {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 0 < R) (hR2 : 8 ≤ R ^ 2)
    (C : Rect (Fin n) (Fin n)) (e i : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff i * queryErr n q R C e f)
      ≤ 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
            * querySource n q R C e f)
        + 8 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 4 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
  -- the order-one decomposition, bridged to the R⁻² spelling
  have hdec := jNormSq_condDiff_queryErr_le n q hR C e i f
  rw [div_eq_inv_pow_two hR.ne' 2] at hdec
  -- eq:single at the query error
  have hsingle := jNormSq_rectOp_condDiff_comm_le n q hbg h1 h2 C i
    (queryErr n q R C e f)
  -- scale eq:single by 2 R⁻² and re-spell
  have hn2u : 0 ≤ 2 * (R⁻¹ : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hscaled : 2 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((rectOp n q C * (negDist n q).condDiff i
        - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f)
      ≤ 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i * queryErr n q R C e f)
        + 4 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
    have h0 := mul_le_mul_of_nonneg_left hsingle hn2u
    have hr : 2 * (R⁻¹ : ℝ) ^ 2 * (2 * jNormSq ((negDist n q).condDiff i
          * queryErr n q R C e f)
        + 2 * q.p * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f))
      = 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i * queryErr n q R C e f)
        + 4 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
      ring
    linarith
  -- the chain X ≤ A + 4 R⁻² X
  have hchain : jNormSq ((negDist n q).condDiff i * queryErr n q R C e f)
      ≤ (2 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
            * querySource n q R C e f)
          + 4 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
          + 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R C e f))
        + 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
            * queryErr n q R C e f) := by
    linarith
  -- absorption at one half
  have hX : 0 ≤ jNormSq ((negDist n q).condDiff i * queryErr n q R C e f) :=
    jNormSq_nonneg _
  have hc : 4 * (R⁻¹ : ℝ) ^ 2 ≤ 1 / 2 := inv_pow_two_le_half hR (by linarith)
  have habs := absorb_half hX hc hchain
  have hconv : 2 * (2 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
          * querySource n q R C e f)
        + 4 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f))
      = 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
            * querySource n q R C e f)
        + 8 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 4 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
    ring
  rw [hconv] at habs
  exact habs

/-- **B₁(q), family form** (RESOLVENT.md §3, the query-error counterpart of
`sum_jNormSq_condDiff_rectSmooth_family_le`): over a grouped admissible family of blocks
(`B ⊆ star u`, `S i ⊆ star (v i)`, `u` and `v i` vertices of `C i j`) whose slots avoid the
queried slot `e`, the first moving differences of the query-error array obey

  `∑_{i∈B} ∑_{j∈S i} (‖D_i q_{C(i,j)}‖² + ‖D_j q_{C(i,j)}‖²) ≤ K₁ ‖f‖² + K₂ b ‖f‖∞²`

with `K₁ = 256 R⁻² p (56nR + 4pn²R⁻¹) + 256 R⁻² p² n² + 256 R⁻⁴ p² n²` and
`K₂ = 256 R⁻² p (48p²(9Δ²+n)n³ + 192pn³ + 512p²n⁴) + 128 R⁻⁴ (6p·4n + 4p²(4n)²) n²`
(writing `R⁻⁴` for `R⁻² R⁻²`). Route: per block the absorbed order-one bound above; the
source terms by eq:sources order one (both slots) and `B₁(h)`; the energy terms by
`ℰ_C(q_C) ≤ 16 p R⁻¹ ‖h_C‖²` and the contraction of `F_C` over at most `n²` blocks; the
error terms by `‖q_C‖∞² ≤ 16 R⁻² ‖f‖∞²` over at most `n²` blocks. -/
theorem sum_jNormSq_condDiff_queryErr_family_le {b : ℝ} (hb0 : 0 ≤ b)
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
    (e : Fin n × Fin n) (hie : ∀ i ∈ B, i ≠ e) (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e)
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
      + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))
      ≤ (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
            + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (n : ℝ) ^ 2
            + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (n : ℝ) ^ 2) * jNormSq f
        + (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (48 * q.p ^ 2
              * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
            + 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ)) * b
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcardB : B.card ≤ n := by
    have hc := Finset.card_le_card hB
    rwa [card_star] at hc
  have hcardS : ∀ i ∈ B, (S i).card ≤ n := by
    intro i hi
    have hc := Finset.card_le_card (hfam i hi).1
    rwa [card_star] at hc
  have hp : 0 ≤ q.p := q.pos.le
  have hc1 : 0 ≤ 6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 := by
    have hn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hn)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p)) (sq_nonneg (4 * (n : ℝ))))
  -- per-point bound, both slots
  have hpp : ∀ i ∈ B, ∀ j ∈ S i,
      (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
        + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))
      ≤ 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
            * querySource n q R (C i j) e f)
        + 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * querySource n q R (C i j) e f)
        + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R (C i j) e f)
            (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
        + 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R (C i j) e f) := by
    intro i hi j hj
    have hi' := jNormSq_condDiff_queryErr_absorb_le n q hbg h1 h2 hR0 hR2 (C i j) e i f
    have hj' := jNormSq_condDiff_queryErr_absorb_le n q hbg h1 h2 hR0 hR2 (C i j) e j f
    have hadd := add_le_add hi' hj'
    have hr : (4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
            * querySource n q R (C i j) e f)
          + 8 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R (C i j) e f)
              (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
          + 4 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R (C i j) e f))
        + (4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * querySource n q R (C i j) e f)
          + 8 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R (C i j) e f)
              (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
          + 4 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R (C i j) e f))
      = 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
            * querySource n q R (C i j) e f)
        + 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * querySource n q R (C i j) e f)
        + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R (C i j) e f)
            (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
        + 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R (C i j) e f) := by
      ring
    exact hadd.trans (le_of_eq hr)
  -- sum over the family and split into the four parts
  have hsum : ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
        * queryErr n q R (C i j) e f)
      + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))
      ≤ ∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
            * querySource n q R (C i j) e f)
          + 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * querySource n q R (C i j) e f)
          + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (queryErr n q R (C i j) e f)
              (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
          + 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R (C i j) e f)) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpp i hi j hj
  simp only [Finset.sum_add_distrib] at hsum
  have hp1 : ∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff i
        * querySource n q R (C i j) e f))
      = 4 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff i
          * querySource n q R (C i j) e f) :=
    sum_sum_mul_left_eq (4 * (R⁻¹ : ℝ) ^ 2) B S (fun i j => jNormSq ((negDist n q).condDiff i
          * querySource n q R (C i j) e f))
  have hp2 : ∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
        * querySource n q R (C i j) e f))
      = 4 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
          * querySource n q R (C i j) e f) :=
    sum_sum_mul_left_eq (4 * (R⁻¹ : ℝ) ^ 2) B S (fun i j => jNormSq ((negDist n q).condDiff j
          * querySource n q R (C i j) e f))
  have hp3 : ∑ i ∈ B, ∑ j ∈ S i, (16 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner
        (queryErr n q R (C i j) e f)
        (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re)
      = 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jInner
          (queryErr n q R (C i j) e f)
          (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re :=
    sum_sum_mul_left_eq (16 * (R⁻¹ : ℝ) ^ 2 * q.p) B S (fun i j => (jInner
          (queryErr n q R (C i j) e f)
          (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re)
  have hp4 : ∑ i ∈ B, ∑ j ∈ S i, (8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
        * (negDist n q).infNormSq (queryErr n q R (C i j) e f))
      = 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
        * ∑ i ∈ B, ∑ j ∈ S i, (negDist n q).infNormSq (queryErr n q R (C i j) e f) :=
    sum_sum_mul_left_eq (8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b) B S (fun i j =>
      (negDist n q).infNormSq (queryErr n q R (C i j) e f))
  rw [hp1, hp2, hp3, hp4] at hsum
  -- the source family sums, promoted to the pair sums of h
  have hS1 : ∑ i ∈ B, ∑ j ∈ S i,
      jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
    ≤ 32 * q.p * ∑ i ∈ B, ∑ j ∈ S i,
        jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
      + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f) :=
    sum_jNormSq_condDiff_querySource_first_family_le hie f
  have hS2 : ∑ i ∈ B, ∑ j ∈ S i,
      jNormSq ((negDist n q).condDiff j * querySource n q R (C i j) e f)
    ≤ 32 * q.p * ∑ i ∈ B, ∑ j ∈ S i,
        jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
      + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f) :=
    sum_jNormSq_condDiff_querySource_second_family_le hje f
  have hFhsplit : ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
        * rectSmooth n q R (C i j) f)
      + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
      = (∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff i
          * rectSmooth n q R (C i j) f))
        + (∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
          * rectSmooth n q R (C i j) f)) := by
    simp only [Finset.sum_add_distrib]
  have hf1 : 0 ≤ ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff i
      * rectSmooth n q R (C i j) f) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => jNormSq_nonneg _
  have hf2 : 0 ≤ ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
      * rectSmooth n q R (C i j) f) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => jNormSq_nonneg _
  have h32p : 0 ≤ 32 * q.p := mul_nonneg (by norm_num) hp
  have hA : ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff i
        * querySource n q R (C i j) e f)
      ≤ 32 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R (C i j) f)
          + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
        + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) := by
    rw [hFhsplit]
    refine hS1.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hf2) h32p
  have hBsrc : ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
        * querySource n q R (C i j) e f)
      ≤ 32 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R (C i j) f)
          + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
        + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) := by
    rw [hFhsplit]
    refine hS2.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hf1) h32p
  have hS : 4 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff i
        * querySource n q R (C i j) e f)
        + 4 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
          * querySource n q R (C i j) e f)
      ≤ 256 * (R⁻¹ : ℝ) ^ 2 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R (C i j) f)
          + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
        + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) := by
    have h4u : 0 ≤ 4 * (R⁻¹ : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hAA := add_le_add (mul_le_mul_of_nonneg_left hA h4u)
      (mul_le_mul_of_nonneg_left hBsrc h4u)
    have hr : 4 * (R⁻¹ : ℝ) ^ 2 * (32 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq
          ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
          + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
          + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
              jNormSq (rectSmooth n q R (C i j) f))
        + 4 * (R⁻¹ : ℝ) ^ 2 * (32 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq
          ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
          + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
          + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
              jNormSq (rectSmooth n q R (C i j) f))
      = 256 * (R⁻¹ : ℝ) ^ 2 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R (C i j) f)
          + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
        + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) := by
      ring
    linarith
  -- the energy part
  have hEqE : ∑ i ∈ B, ∑ j ∈ S i, (jInner (queryErr n q R (C i j) e f)
      (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
      ≤ 16 * q.p * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f) := by
    calc ∑ i ∈ B, ∑ j ∈ S i, (jInner (queryErr n q R (C i j) e f)
          (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
        ≤ ∑ i ∈ B, ∑ j ∈ S i, (16 * q.p * (R⁻¹ : ℝ)
            * jNormSq (rectSmooth n q R (C i j) f)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            re_jInner_rectOp_queryErr_le n q hR0 (C i j) e f
      _ = 16 * q.p * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f) :=
          sum_sum_mul_left_eq (16 * q.p * (R⁻¹ : ℝ)) B S
            (fun i j => jNormSq (rectSmooth n q R (C i j) f))
  have hnn16up : 0 ≤ 16 * (R⁻¹ : ℝ) ^ 2 * q.p :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hp
  have hP2 : 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jInner
        (queryErr n q R (C i j) e f)
        (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
      ≤ 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f) := by
    have hmul := mul_le_mul_of_nonneg_left hEqE hnn16up
    have hr : 16 * (R⁻¹ : ℝ) ^ 2 * q.p * (16 * q.p * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f))
        = 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) := by
      ring
    rw [hr] at hmul
    exact hmul
  -- the error part
  have hEqI : ∑ i ∈ B, ∑ j ∈ S i, (negDist n q).infNormSq (queryErr n q R (C i j) e f)
      ≤ (n : ℝ) * (n : ℝ) * (16 * (R⁻¹ : ℝ) ^ 2 * (negDist n q).infNormSq f) := by
    have hle : ∑ i ∈ B, ∑ j ∈ S i, (negDist n q).infNormSq (queryErr n q R (C i j) e f)
        ≤ ∑ i ∈ B, ∑ j ∈ S i, (16 * (R⁻¹ : ℝ) ^ 2 * (negDist n q).infNormSq f) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        infNormSq_queryErr_le n q hR0 (C i j) e f
    exact hle.trans (sum_sum_const_le B S (16 * (R⁻¹ : ℝ) ^ 2
      * (negDist n q).infNormSq f) hcardB hcardS
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        ((negDist n q).infNormSq_nonneg f)))
  have hc3 : 0 ≤ 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hc1) hb0
  have hP3 : 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
      * ∑ i ∈ B, ∑ j ∈ S i, (negDist n q).infNormSq (queryErr n q R (C i j) e f)
      ≤ 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ) * b
          * (negDist n q).infNormSq f := by
    have hmul := mul_le_mul_of_nonneg_left hEqI hc3
    have hr : 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * ((n : ℝ) * (n : ℝ)
        * (16 * (R⁻¹ : ℝ) ^ 2 * (negDist n q).infNormSq f))
      = 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ) * b
          * (negDist n q).infNormSq f := by
      ring
    rw [hr] at hmul
    exact hmul
  -- the h-family bounds
  have hB1 := sum_jNormSq_condDiff_rectSmooth_family_le hb0 hbg h1 h2 hR hR2 hB hfam f
  have hFsc : 256 * (R⁻¹ : ℝ) ^ 2 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq
        ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
        + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
      ≤ 256 * (R⁻¹ : ℝ) ^ 2 * q.p * ((56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) * jNormSq f
          + (48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
            * (negDist n q).infNormSq f) :=
    mul_le_mul_of_nonneg_left hB1 (mul_nonneg (mul_nonneg (by norm_num)
      (sq_nonneg _)) hp)
  have hHh : ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectSmooth n q R (C i j) f)
      ≤ (n : ℝ) * (n : ℝ) * jNormSq f := by
    have hle : ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectSmooth n q R (C i j) f)
        ≤ ∑ i ∈ B, ∑ j ∈ S i, jNormSq f :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        jNormSq_rectAvg_mul_le hR0 (C i j) f
    exact hle.trans (sum_sum_const_le B S (jNormSq f) hcardB hcardS (jNormSq_nonneg f))
  have hH1 : 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
      jNormSq (rectSmooth n q R (C i j) f)
      ≤ 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * ((n : ℝ) * (n : ℝ) * jNormSq f) :=
    mul_le_mul_of_nonneg_left hHh
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg q.p))
  have hH2 : 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i,
      jNormSq (rectSmooth n q R (C i j) f)
      ≤ 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * ((n : ℝ) * (n : ℝ) * jNormSq f) :=
    mul_le_mul_of_nonneg_left hHh
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (sq_nonneg q.p)) (inv_nonneg.mpr hR0.le))
  -- combine
  simp only [Finset.sum_add_distrib]
  refine hsum.trans ?_
  calc 4 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff i
          * querySource n q R (C i j) e f)
        + 4 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
          * querySource n q R (C i j) e f)
        + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jInner
            (queryErr n q R (C i j) e f)
            (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
        + 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * ∑ i ∈ B, ∑ j ∈ S i, (negDist n q).infNormSq (queryErr n q R (C i j) e f)
      ≤ (256 * (R⁻¹ : ℝ) ^ 2 * q.p * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq
            ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
          + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
              jNormSq (rectSmooth n q R (C i j) f))
        + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ) * b
            * (negDist n q).infNormSq f :=
          add_le_add (add_le_add hS hP2) hP3
    _ ≤ 256 * (R⁻¹ : ℝ) ^ 2 * q.p * ((56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) * jNormSq f
          + (48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
            * (negDist n q).infNormSq f)
        + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * ((n : ℝ) * (n : ℝ) * jNormSq f)
        + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * ((n : ℝ) * (n : ℝ) * jNormSq f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ) * b
            * (negDist n q).infNormSq f :=
          add_le_add (add_le_add (add_le_add hFsc hH1) hH2) le_rfl
    _ = (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
            + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (n : ℝ) ^ 2
            + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (n : ℝ) ^ 2) * jNormSq f
        + (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (48 * q.p ^ 2
              * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
            + 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ)) * b
          * (negDist n q).infNormSq f := by
          ring

end B1q

/-! ## P₂(q): private inner-product helpers (copies of `FamilySecond`'s privates) -/

/-- `jInner` is additive in the second argument (private copy). -/
private lemma jInner_add_right' {ι : Type} [Fintype ι] [DecidableEq ι]
    (f g h : JVec ι A) :
    jInner f (g + h) = jInner f g + jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_add, Matrix.trace_add]

/-- `jInner` is subtractive in the second argument (private copy). -/
private lemma jInner_sub_right' {ι : Type} [Fintype ι] [DecidableEq ι]
    (f g h : JVec ι A) :
    jInner f (g - h) = jInner f g - jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_sub, Matrix.trace_sub]

/-- `jInner` is subtractive in the first argument (private copy). -/
private lemma jInner_sub_left' {ι : Type} [Fintype ι] [DecidableEq ι]
    (f g h : JVec ι A) :
    jInner (f - g) h = jInner f h - jInner g h := by
  simp only [jInner_eq_trace, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

/-- `jInner` is additive in the first argument (private copy). -/
private lemma jInner_add_left' {ι : Type} [Fintype ι] [DecidableEq ι]
    (f g h : JVec ι A) :
    jInner (f + g) h = jInner f h + jInner g h := by
  simp only [jInner_eq_trace, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

/-- `jInner` with a real multiple in the first argument (private copy). -/
private lemma jInner_real_smul_left' {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (f g : JVec ι A) :
    jInner (((r : ℝ) : ℂ) • f) g = ((r : ℝ) : ℂ) * jInner f g := by
  rw [jInner_conj_swap', jInner_smul_right'', star_mul,
    show (Star.star ((r : ℝ) : ℂ)) = ((r : ℝ) : ℂ) from by
      rw [Complex.star_def, Complex.conj_ofReal],
    ← jInner_conj_swap']
  ring

/-- **The form-parallelogram for a positive-semidefinite form** (private copy): for a
matrix `H` with `0 ≤ H` in the order and any joint vectors `x y`,
`⟨x + y, H (x + y)⟩.re ≤ 2⟨x, H x⟩.re + 2⟨y, H y⟩.re`. -/
private lemma re_jInner_add_le_two {X : Type} [Fintype X] [DecidableEq X]
    (H : Matrix X X ℂ) (hH : 0 ≤ H) (x y : JVec X A) :
    (jInner (x + y) (H * (x + y))).re
      ≤ 2 * (jInner x (H * x)).re + 2 * (jInner y (H * y)).re := by
  have h0 : jInner (x + y) (H * (x + y)) + jInner (x - y) (H * (x - y))
      = jInner x (H * x) + jInner x (H * x) + jInner y (H * y) + jInner y (H * y) := by
    rw [Matrix.mul_add, Matrix.mul_sub, jInner_add_right', jInner_sub_right',
      jInner_add_left', jInner_add_left', jInner_sub_left', jInner_sub_left']
    ring
  have h1 := congrArg Complex.re h0
  simp only [Complex.add_re] at h1
  have hnn : 0 ≤ (jInner (x - y) (H * (x - y))).re :=
    jInner_nonneg_of_nonneg hH (x - y)
  linarith

/-- The energy of a real multiple (private copy): `⟨t • v, H (t • v)⟩.re = t² ⟨v, H v⟩.re`. -/
private lemma re_jInner_smul_real_smul_eq {X : Type} [Fintype X] [DecidableEq X]
    (H : Matrix X X ℂ) (t : ℝ) (v : JVec X A) :
    (jInner (((t : ℝ) : ℂ) • v) (H * (((t : ℝ) : ℂ) • v))).re
      = t * t * (jInner v (H * v)).re := by
  rw [Matrix.mul_smul, jInner_real_smul_left', jInner_smul_right'', re_ofReal_mul',
    re_ofReal_mul']
  ring

/-! ## P₂(q): the energy of a conditioned query-error difference -/

section P2qEnergy

variable {R : ℝ}

/-- **The energy of a conditioned query-error difference** (RESOLVENT.md §3, the `q`
counterpart of `FamilySecond.re_jInner_rectOp_condDiff_rectSmooth_le`): for any slot `k`,
`ℰ_C(D_k q_C) ≤ 2 R⁻¹ ‖D_k a_C‖² + 4 R⁻¹ ‖D_k q_C‖² + 4 p R⁻¹ ℰ_C(q_C)
+ 2 R⁻¹ c_err b ‖q_C‖∞²` with `c_err = 6p·4n + 4p²(4n)²`. Route: the order-one
moving-difference identity at the source `b = t • a_C`, the form-parallelogram for the
positive-semidefinite `H_C`, the crude resolvent energy bound `ℰ_C(F_C g) ≤ R‖g‖²` for
both pieces, and eq:single at the query error. -/
private lemma re_jInner_rectOp_condDiff_queryErr_le {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 0 < R) (C : Rect (Fin n) (Fin n)) (e k : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    (jInner ((negDist n q).condDiff k * queryErr n q R C e f)
        (rectOp n q C * ((negDist n q).condDiff k * queryErr n q R C e f))).re
      ≤ 2 * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff k * querySource n q R C e f)
        + 4 * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff k * queryErr n q R C e f)
        + 4 * (R⁻¹ : ℝ) * q.p * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 2 * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
  have hH : (rectOp n q C).PosSemidef := FinDist.varOp_posSemidef (hC_nonneg C)
  have hnnH : 0 ≤ rectOp n q C := Matrix.nonneg_iff_posSemidef.mpr hH
  have hqe : queryErr n q R C e f
      = rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) :=
    queryErr_resolvent_eq hR C e f
  -- the order-one moving-difference identity at the query source
  have hid : (negDist n q).condDiff k * queryErr n q R C e f
      = rectAvg n q R C * ((negDist n q).condDiff k
          * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
        + ((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff k
              - (negDist n q).condDiff k * rectOp n q C) * queryErr n q R C e f)) :=
    condDiff_resolvent_vec_eq (negCB n q) (hC C) (hC_nonneg C) hR k
      (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) (queryErr n q R C e f) hqe.symm
  -- the first piece: ℰ_C(F_C (D_k (t • a))) ≤ R t² ‖D_k a‖² = R⁻¹ ‖D_k a‖²
  have hDA : (negDist n q).condDiff k * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)
      = ((R⁻¹ : ℝ) : ℂ) • ((negDist n q).condDiff k * querySource n q R C e f) := by
    rw [Matrix.mul_smul]
  have hA : (jInner (rectAvg n q R C * ((negDist n q).condDiff k
          * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))
        (rectOp n q C * (rectAvg n q R C * ((negDist n q).condDiff k
          * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))))).re
      ≤ (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff k * querySource n q R C e f) := by
    have h1 := re_jInner_rectOp_rectAvg_mul_le' hR C ((negDist n q).condDiff k
      * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
    have hsmul : jNormSq ((negDist n q).condDiff k
          * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
        = R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff k * querySource n q R C e f) := by
      rw [hDA, jNormSq_smul, Complex.normSq_ofReal]
    rw [hsmul] at h1
    have hc : R * (R⁻¹ * R⁻¹) = R⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    calc (jInner (rectAvg n q R C * ((negDist n q).condDiff k
                * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))
            (rectOp n q C * (rectAvg n q R C * ((negDist n q).condDiff k
              * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))))).re
        ≤ R * (R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff k
              * querySource n q R C e f)) := h1
      _ = R * (R⁻¹ * R⁻¹) * jNormSq ((negDist n q).condDiff k
              * querySource n q R C e f) := by ring
      _ = R⁻¹ * jNormSq ((negDist n q).condDiff k * querySource n q R C e f) := by
          rw [hc]
  -- the second piece: ℰ_C(t • F_C w) = t² ℰ_C(F_C w) ≤ R⁻¹ ‖w‖², then eq:single
  have hsmulE : (jInner (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff k
              - (negDist n q).condDiff k * rectOp n q C) * queryErr n q R C e f)))
        (rectOp n q C * (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff k
              - (negDist n q).condDiff k * rectOp n q C) * queryErr n q R C e f))))).re
      = R⁻¹ * R⁻¹ * (jInner (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff k
              - (negDist n q).condDiff k * rectOp n q C) * queryErr n q R C e f))
          (rectOp n q C * (rectAvg n q R C
            * ((rectOp n q C * (negDist n q).condDiff k
                - (negDist n q).condDiff k * rectOp n q C)
              * queryErr n q R C e f)))).re := by
    rw [re_jInner_smul_real_smul_eq]
  have hcrude := re_jInner_rectOp_rectAvg_mul_le' hR C ((rectOp n q C
      * (negDist n q).condDiff k - (negDist n q).condDiff k * rectOp n q C)
    * queryErr n q R C e f)
  have hsingle := jNormSq_rectOp_condDiff_comm_le n q hbg h1 h2 C k
    (queryErr n q R C e f)
  have hcR : R⁻¹ * R⁻¹ * R = R⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]
  have hnnR : 0 ≤ R⁻¹ * R⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hR.le)
  have hB : (jInner (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff k
              - (negDist n q).condDiff k * rectOp n q C) * queryErr n q R C e f)))
        (rectOp n q C * (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff k
              - (negDist n q).condDiff k * rectOp n q C) * queryErr n q R C e f))))).re
      ≤ 2 * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff k * queryErr n q R C e f)
        + 2 * (R⁻¹ : ℝ) * q.p * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
    rw [hsmulE]
    have hmid : R * jNormSq ((rectOp n q C * (negDist n q).condDiff k
          - (negDist n q).condDiff k * rectOp n q C) * queryErr n q R C e f)
        ≤ R * (2 * jNormSq ((negDist n q).condDiff k * queryErr n q R C e f)
          + 2 * q.p * (jInner (queryErr n q R C e f)
              (rectOp n q C * queryErr n q R C e f)).re
          + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R C e f)) :=
      mul_le_mul_of_nonneg_left hsingle hR.le
    have h0 := mul_le_mul_of_nonneg_left (hcrude.trans hmid) hnnR
    have hr : R⁻¹ * R⁻¹ * (R * (2 * jNormSq ((negDist n q).condDiff k
              * queryErr n q R C e f)
            + 2 * q.p * (jInner (queryErr n q R C e f)
                (rectOp n q C * queryErr n q R C e f)).re
            + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (queryErr n q R C e f)))
        = 2 * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff k * queryErr n q R C e f)
          + 2 * (R⁻¹ : ℝ) * q.p * (jInner (queryErr n q R C e f)
              (rectOp n q C * queryErr n q R C e f)).re
          + (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R C e f) := by
      rw [← mul_assoc, hcR]
      ring
    linarith
  -- the form-parallelogram, folded back into the conditioned spelling
  have key := re_jInner_add_le_two (rectOp n q C) hnnH
    (rectAvg n q R C * ((negDist n q).condDiff k
      * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))
    (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
      * ((rectOp n q C * (negDist n q).condDiff k
          - (negDist n q).condDiff k * rectOp n q C) * queryErr n q R C e f)))
  rw [← hid] at key
  have hAB := add_le_add hA hB
  linarith

end P2qEnergy

/-! ## P₂(q): the per-block second-difference bound -/

section P2qBlock

variable {R : ℝ}

/-- **P₂(q), per block, split form** (RESOLVENT.md §3, the `q` counterpart of
`FamilySecond.jNormSq_condDiff_condDiff_rectSmooth_le`): for distinct slots `i ≠ j`,
`‖D_j D_i q_C‖² ≤ 4 R⁻² ‖D_j D_i a_C‖² + 192 R⁻² p (‖D_i q_C‖² + ‖D_j q_C‖²)
+ 1600 R⁻² p² ‖q_C‖² + 32 R⁻² p (ℰ_C(D_i q_C) + ℰ_C(D_j q_C)) + 192 R⁻² p² ℰ_C(q_C)
+ 4 R⁻² c_err,2 b ‖q_C‖∞²` with `c_err,2 = 120 c_err + 32 p³ · 4n`,
`c_err = 6p·4n + 4p²(4n)²`. Route: the order-two decomposition, eq:second at the query
error, scaling by `2 R⁻²`, and absorption of the reproduced `48 R⁻² ‖D_j D_i q_C‖²` term
via `48 R⁻² ≤ 1/2`, that is `R² ≥ 96`. -/
private lemma jNormSq_condDiff_condDiff_queryErr_split_le {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2)
    (C : Rect (Fin n) (Fin n)) (e i j : Fin n × Fin n) (hij : i ≠ j)
    (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * queryErr n q R C e f))
      ≤ 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f))
        + 192 * (R⁻¹ : ℝ) ^ 2 * q.p * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R C e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
        + 1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * jNormSq (queryErr n q R C e f)
        + 32 * (R⁻¹ : ℝ) ^ 2 * q.p * ((jInner ((negDist n q).condDiff i
              * queryErr n q R C e f)
            (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
          + (jInner ((negDist n q).condDiff j * queryErr n q R C e f)
            (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re)
        + 192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  -- the order-two decomposition, bridged to the R⁻² spelling
  have hdec := jNormSq_condDiff_condDiff_queryErr_le n q hR0 C e i j f
  rw [div_eq_inv_pow_two hR0.ne' 2] at hdec
  -- eq:second at the query error
  have hsecond := jNormSq_rectOp_condDiff_condDiff_le' hbg h1 h2 C i j hij
    (queryErr n q R C e f)
  -- scale eq:second by 2 R⁻² and re-spell
  have hn2u : 0 ≤ 2 * (R⁻¹ : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hscaled : 2 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((rectOp n q C
        * ((negDist n q).condDiff j * (negDist n q).condDiff i)
        - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
      * queryErr n q R C e f)
      ≤ 48 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * queryErr n q R C e f))
        + 96 * (R⁻¹ : ℝ) ^ 2 * q.p * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R C e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
        + 800 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * jNormSq (queryErr n q R C e f)
        + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ((jInner ((negDist n q).condDiff i
              * queryErr n q R C e f)
            (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
          + (jInner ((negDist n q).condDiff j * queryErr n q R C e f)
            (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re)
        + 96 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 240 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f)
        + 64 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 3 * (4 * (n : ℝ)) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
    have h0 := mul_le_mul_of_nonneg_left hsecond hn2u
    have hr : 2 * (R⁻¹ : ℝ) ^ 2 * (24 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * queryErr n q R C e f))
          + 48 * (q.p * jNormSq ((negDist n q).condDiff i * queryErr n q R C e f))
          + 48 * (q.p * jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
          + 400 * (q.p ^ 2 * jNormSq (queryErr n q R C e f))
          + 8 * (q.p * (jInner ((negDist n q).condDiff i * queryErr n q R C e f)
              (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re)
            + 8 * (q.p * (jInner ((negDist n q).condDiff j * queryErr n q R C e f)
              (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re)
            + 48 * (q.p ^ 2 * (jInner (queryErr n q R C e f)
                (rectOp n q C * queryErr n q R C e f)).re)
            + 120 * ((6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
                * (negDist n q).infNormSq (queryErr n q R C e f))
            + 32 * (q.p ^ 3 * (4 * (n : ℝ)) * b
              * (negDist n q).infNormSq (queryErr n q R C e f)))
      = 48 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * queryErr n q R C e f))
        + 96 * (R⁻¹ : ℝ) ^ 2 * q.p * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R C e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
        + 800 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * jNormSq (queryErr n q R C e f)
        + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ((jInner ((negDist n q).condDiff i
              * queryErr n q R C e f)
            (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
          + (jInner ((negDist n q).condDiff j * queryErr n q R C e f)
            (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re)
        + 96 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 240 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f)
        + 64 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 3 * (4 * (n : ℝ)) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
      ring
    linarith
  -- the chain X ≤ A + 48 R⁻² X
  have hchain : jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * queryErr n q R C e f))
      ≤ (2 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f))
          + 96 * (R⁻¹ : ℝ) ^ 2 * q.p * (jNormSq ((negDist n q).condDiff i
                * queryErr n q R C e f)
              + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
          + 800 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * jNormSq (queryErr n q R C e f)
          + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ((jInner ((negDist n q).condDiff i
                * queryErr n q R C e f)
              (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
            + (jInner ((negDist n q).condDiff j * queryErr n q R C e f)
              (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re)
          + 96 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (jInner (queryErr n q R C e f)
              (rectOp n q C * queryErr n q R C e f)).re
          + 240 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R C e f)
          + 64 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 3 * (4 * (n : ℝ)) * b
            * (negDist n q).infNormSq (queryErr n q R C e f))
        + 48 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * queryErr n q R C e f)) := by
    linarith
  -- absorption at one half
  have hX : 0 ≤ jNormSq ((negDist n q).condDiff j
      * ((negDist n q).condDiff i * queryErr n q R C e f)) :=
    jNormSq_nonneg _
  have hc : 48 * (R⁻¹ : ℝ) ^ 2 ≤ 1 / 2 := inv_pow_two_le_half hR0 (by linarith)
  have habs := absorb_half hX hc hchain
  have hconv : 2 * (2 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f))
          + 96 * (R⁻¹ : ℝ) ^ 2 * q.p * (jNormSq ((negDist n q).condDiff i
                * queryErr n q R C e f)
              + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
          + 800 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * jNormSq (queryErr n q R C e f)
          + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * ((jInner ((negDist n q).condDiff i
                * queryErr n q R C e f)
              (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
            + (jInner ((negDist n q).condDiff j * queryErr n q R C e f)
              (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re)
          + 96 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (jInner (queryErr n q R C e f)
              (rectOp n q C * queryErr n q R C e f)).re
          + 240 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R C e f)
          + 64 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 3 * (4 * (n : ℝ)) * b
            * (negDist n q).infNormSq (queryErr n q R C e f))
      = 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f))
        + 192 * (R⁻¹ : ℝ) ^ 2 * q.p * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R C e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
        + 1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * jNormSq (queryErr n q R C e f)
        + 32 * (R⁻¹ : ℝ) ^ 2 * q.p * ((jInner ((negDist n q).condDiff i
              * queryErr n q R C e f)
            (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
          + (jInner ((negDist n q).condDiff j * queryErr n q R C e f)
            (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re)
        + 192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
    ring
  rw [hconv] at habs
  exact habs

end P2qBlock

/-! ## P₂(q): the per-block second-difference bound, fully substituted -/

section P2qAbsorb

variable {R : ℝ}

/-- **P₂(q), per block, fully substituted** (RESOLVENT.md §3): for distinct slots `i ≠ j`,
the second difference of the query error obeys
`‖D_j D_i q_C‖² ≤ 4 R⁻² ‖D_j D_i a_C‖² + 64 R⁻² p R⁻¹ (‖D_i a_C‖² + ‖D_j a_C‖²)
+ (192 R⁻² p + 128 R⁻² p R⁻¹)(‖D_i q_C‖² + ‖D_j q_C‖²) + 1600 R⁻² p² ‖q_C‖²
+ (192 R⁻² p² + 256 R⁻² p² R⁻¹) ℰ_C(q_C) + (4 R⁻² c_err,2 + 128 R⁻² p R⁻¹ c_err) b ‖q_C‖∞²`.
Route: the split form above with the energies of the conditioned differences bounded by
`re_jInner_rectOp_condDiff_queryErr_le` at both slots, scaled by `32 R⁻² p`. -/
private lemma jNormSq_condDiff_condDiff_queryErr_absorb_le {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2)
    (C : Rect (Fin n) (Fin n)) (e i j : Fin n × Fin n) (hij : i ≠ j)
    (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * queryErr n q R C e f))
      ≤ 4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f))
        + 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (jNormSq ((negDist n q).condDiff i
              * querySource n q R C e f)
            + jNormSq ((negDist n q).condDiff j * querySource n q R C e f))
        + 192 * (R⁻¹ : ℝ) ^ 2 * q.p * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R C e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R C e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
        + 1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * jNormSq (queryErr n q R C e f)
        + 192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
          * (negDist n q).infNormSq (queryErr n q R C e f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hmain := jNormSq_condDiff_condDiff_queryErr_split_le n q hbg h1 h2 hR hR96 C e i j
    hij f
  have hEi := re_jInner_rectOp_condDiff_queryErr_le n q hbg h1 h2 hR0 C e i f
  have hEj := re_jInner_rectOp_condDiff_queryErr_le n q hbg h1 h2 hR0 C e j f
  have hn32 : 0 ≤ 32 * (R⁻¹ : ℝ) ^ 2 * q.p :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) q.pos.le
  have hEi2 : 32 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner ((negDist n q).condDiff i
          * queryErr n q R C e f)
        (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
      ≤ 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
            * querySource n q R C e f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
            * queryErr n q R C e f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
    have h0 := mul_le_mul_of_nonneg_left hEi hn32
    have hr : 32 * (R⁻¹ : ℝ) ^ 2 * q.p * (2 * (R⁻¹ : ℝ)
            * jNormSq ((negDist n q).condDiff i * querySource n q R C e f)
          + 4 * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i * queryErr n q R C e f)
          + 4 * (R⁻¹ : ℝ) * q.p * (jInner (queryErr n q R C e f)
              (rectOp n q C * queryErr n q R C e f)).re
          + 2 * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R C e f))
      = 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
            * querySource n q R C e f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
            * queryErr n q R C e f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
      ring
    linarith
  have hEj2 : 32 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner ((negDist n q).condDiff j
          * queryErr n q R C e f)
        (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re
      ≤ 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
            * querySource n q R C e f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
            * queryErr n q R C e f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
    have h0 := mul_le_mul_of_nonneg_left hEj hn32
    have hr : 32 * (R⁻¹ : ℝ) ^ 2 * q.p * (2 * (R⁻¹ : ℝ)
            * jNormSq ((negDist n q).condDiff j * querySource n q R C e f)
          + 4 * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j * queryErr n q R C e f)
          + 4 * (R⁻¹ : ℝ) * q.p * (jInner (queryErr n q R C e f)
              (rectOp n q C * queryErr n q R C e f)).re
          + 2 * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R C e f))
      = 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
            * querySource n q R C e f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
            * queryErr n q R C e f)
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
      ring
    linarith
  have hcomb : 32 * (R⁻¹ : ℝ) ^ 2 * q.p * ((jInner ((negDist n q).condDiff i
          * queryErr n q R C e f)
        (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
      + (jInner ((negDist n q).condDiff j * queryErr n q R C e f)
        (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re)
      ≤ 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (jNormSq ((negDist n q).condDiff i
            * querySource n q R C e f)
          + jNormSq ((negDist n q).condDiff j * querySource n q R C e f))
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R C e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
        + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
    have hsplit : 32 * (R⁻¹ : ℝ) ^ 2 * q.p * ((jInner ((negDist n q).condDiff i
            * queryErr n q R C e f)
          (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
        + (jInner ((negDist n q).condDiff j * queryErr n q R C e f)
          (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re)
        = 32 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner ((negDist n q).condDiff i
            * queryErr n q R C e f)
          (rectOp n q C * ((negDist n q).condDiff i * queryErr n q R C e f))).re
          + 32 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner ((negDist n q).condDiff j
              * queryErr n q R C e f)
            (rectOp n q C * ((negDist n q).condDiff j * queryErr n q R C e f))).re := by
      ring
    rw [hsplit]
    have h := add_le_add hEi2 hEj2
    have hr : (64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
            * querySource n q R C e f)
          + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff i
              * queryErr n q R C e f)
          + 128 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R C e f)
              (rectOp n q C * queryErr n q R C e f)).re
          + 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R C e f))
        + (64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
            * querySource n q R C e f)
          + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
              * queryErr n q R C e f)
          + 128 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R C e f)
              (rectOp n q C * queryErr n q R C e f)).re
          + 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R C e f))
      = 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (jNormSq ((negDist n q).condDiff i
            * querySource n q R C e f)
          + jNormSq ((negDist n q).condDiff j * querySource n q R C e f))
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R C e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R C e f))
        + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R C e f)
            (rectOp n q C * queryErr n q R C e f)).re
        + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (queryErr n q R C e f) := by
      ring
    linarith
  linarith

end P2qAbsorb

/-! ## P₂(q): the second-difference family bound -/

section P2qFamily

variable {R : ℝ}

/-- **P₂(q), family sum, split form**: the per-block fully substituted bound
(`jNormSq_condDiff_condDiff_queryErr_absorb_le`), summed over a grouped admissible family
and split into its nine constituent double sums: the second-difference source part, the
first-difference source part, the two query-error first-difference parts, the order-zero
norm part, the two energy parts, and the two error parts. -/
private lemma p2q_family_split_le {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2)
    {B : Finset (Fin n × Fin n)}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hne : ∀ i ∈ B, ∀ j ∈ S i, i ≠ j)
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * queryErr n q R (C i j) e f))
      ≤ (∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * querySource n q R (C i j) e f))))
        + (∑ i ∈ B, ∑ j ∈ S i, (64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)
              * (jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
                + jNormSq ((negDist n q).condDiff j
                  * querySource n q R (C i j) e f))))
        + (∑ i ∈ B, ∑ j ∈ S i, (192 * (R⁻¹ : ℝ) ^ 2 * q.p
              * (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
                + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))))
        + (∑ i ∈ B, ∑ j ∈ S i, (128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)
              * (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
                + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))))
        + (∑ i ∈ B, ∑ j ∈ S i, (1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2
              * jNormSq (queryErr n q R (C i j) e f)))
        + (∑ i ∈ B, ∑ j ∈ S i, (192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2
              * (jInner (queryErr n q R (C i j) e f)
                (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re))
        + (∑ i ∈ B, ∑ j ∈ S i, (256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ)
              * (jInner (queryErr n q R (C i j) e f)
                (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re))
        + (∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
            * (negDist n q).infNormSq (queryErr n q R (C i j) e f)))
        + (∑ i ∈ B, ∑ j ∈ S i, (128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)
              * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R (C i j) e f))) := by
  have hsum : ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * queryErr n q R (C i j) e f))
      ≤ ∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * querySource n q R (C i j) e f))
          + 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (jNormSq ((negDist n q).condDiff i
                * querySource n q R (C i j) e f)
              + jNormSq ((negDist n q).condDiff j * querySource n q R (C i j) e f))
          + 192 * (R⁻¹ : ℝ) ^ 2 * q.p * (jNormSq ((negDist n q).condDiff i
                * queryErr n q R (C i j) e f)
              + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))
          + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (jNormSq ((negDist n q).condDiff i
                * queryErr n q R (C i j) e f)
              + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))
          + 1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * jNormSq (queryErr n q R (C i j) e f)
          + 192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (jInner (queryErr n q R (C i j) e f)
              (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
          + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (jInner (queryErr n q R (C i j) e f)
              (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
          + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
            * (negDist n q).infNormSq (queryErr n q R (C i j) e f)
          + 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (queryErr n q R (C i j) e f)) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      jNormSq_condDiff_condDiff_queryErr_absorb_le n q hbg h1 h2 hR hR96 (C i j) e i j
        (hne i hi j hj) f
  refine hsum.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]

/-- **The smoothed family sum**: over a grouped admissible family of blocks, the squared
smoothed vectors obey `∑ ‖h_C‖² ≤ n² ‖f‖²`, by the contraction of `F_C` ([CGZ, Lemma 4.2])
and the block count (`B` and each `S i` have at most `n` slots). -/
lemma p2q_smooth_sum_le (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectSmooth n q R (C i j) f)
      ≤ (n : ℝ) * (n : ℝ) * jNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcardB : B.card ≤ n := by
    have hc := Finset.card_le_card hB
    rwa [card_star] at hc
  have hcardS : ∀ i ∈ B, (S i).card ≤ n := by
    intro i hi
    have hc := Finset.card_le_card (hfam i hi).1
    rwa [card_star] at hc
  have hle : ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectSmooth n q R (C i j) f)
      ≤ ∑ i ∈ B, ∑ j ∈ S i, jNormSq f :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      jNormSq_rectAvg_mul_le hR0 (C i j) f
  exact hle.trans (sum_sum_const_le B S (jNormSq f) hcardB hcardS (jNormSq_nonneg f))

/-- **P₂(q), part A**: the second-difference source part of the family sum, bounded by
eq:sources order two, with the three resulting smoothed family sums bounded by `P₂(h)`,
`B₁(h)` and the contraction of `F_C` over at most `n²` blocks. -/
private lemma p2q_partA_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (hne : ∀ i ∈ B, ∀ j ∈ S i, i ≠ j)
    (e : Fin n × Fin n) (hie : ∀ i ∈ B, i ≠ e) (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e)
    (f : JVec (negDist n q).Supp A) :
    (∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R (C i j) e f))))
      ≤ (256 * q.p * (R⁻¹ : ℝ) ^ 2 * (4704 * R ^ 2 + 192 * q.p * (R⁻¹ : ℝ) ^ 2
            * (56 * (n : ℝ) * R + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
            + 1600 * q.p ^ 2 * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 + 32 * q.p * (R⁻¹ : ℝ) ^ 2
            * (28 * (n : ℝ) * R ^ 2 + 224 * (n : ℝ) + 2 * q.p * (n : ℝ) ^ 2
              + 16 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2) + 48 * q.p ^ 2 * (n : ℝ) ^ 2
            * (R⁻¹ : ℝ)) + 256 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
          + 1024 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (n : ℝ) ^ 2) * jNormSq f
        + (256 * q.p * (R⁻¹ : ℝ) ^ 2 * (4 * (57456 * R * q.p ^ 2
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
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)) * b
          * (negDist n q).infNormSq f := by
  have hR2 : 8 ≤ R ^ 2 := le_trans (by norm_num : (8 : ℝ) ≤ 96) hR96
  have hp : 0 ≤ q.p := q.pos.le
  have hSA : ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * querySource n q R (C i j) e f))
      ≤ 64 * q.p * ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))
        + 64 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
                * rectSmooth n q R (C i j) f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
        + 256 * q.p ^ 3 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) :=
    sum_jNormSq_condDiff_condDiff_querySource_family_le
      (fun i hi j hj => Ne.symm (hne i hi j hj)) hie hje f
  have hP2h := sum_jNormSq_condDiff_condDiff_rectSmooth_family_le hb0 hbg h1 h2 hR hR96
    hB hfam hne f
  have hB1h := sum_jNormSq_condDiff_rectSmooth_family_le hb0 hbg h1 h2 hR hR2 hB hfam f
  have hS0h := p2q_smooth_sum_le n q hR hB hfam f
  have hpull : (∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R (C i j) e f))))
      = 4 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * querySource n q R (C i j) e f)) :=
    sum_sum_mul_left_eq (4 * (R⁻¹ : ℝ) ^ 2) B S (fun i j => jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * querySource n q R (C i j) e f)))
  have hnn4u : 0 ≤ 4 * (R⁻¹ : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hnn1 : 0 ≤ 256 * q.p * (R⁻¹ : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hp) (sq_nonneg _)
  have hnn2 : 0 ≤ 256 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p)) (sq_nonneg _)
  have hnn3 : 0 ≤ 1024 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hp 3)) (sq_nonneg _)
  rw [hpull]
  have hstep := mul_le_mul_of_nonneg_left hSA hnn4u
  have hconv : 4 * (R⁻¹ : ℝ) ^ 2 * (64 * q.p * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))
        + 64 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R (C i j) f)
          + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
        + 256 * q.p ^ 3 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f))
      = 256 * q.p * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))
        + 256 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq
            ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
          + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
        + 1024 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) := by
    ring
  rw [hconv] at hstep
  refine hstep.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hP2h hnn1)
    (mul_le_mul_of_nonneg_left hB1h hnn2))
    (mul_le_mul_of_nonneg_left hS0h hnn3)).trans (le_of_eq ?_))
  ring

/-- **P₂(q), part B**: the first-difference source part, bounded by eq:sources order one at
both slots, with the pair of first differences of the smoothed vectors bounded by `B₁(h)`
and the order-zero smoothed sum by the contraction of `F_C`. -/
private lemma p2q_partB_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (hie : ∀ i ∈ B, i ≠ e) (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e)
    (f : JVec (negDist n q).Supp A) :
    (∑ i ∈ B, ∑ j ∈ S i, (64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)
            * (jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
              + jNormSq ((negDist n q).condDiff j
                * querySource n q R (C i j) e f))))
      ≤ (2048 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) + 4096 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2
          * (R⁻¹ : ℝ) * (n : ℝ) ^ 2) * jNormSq f
        + 2048 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (48 * q.p ^ 2
            * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
          + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hR2 : 8 ≤ R ^ 2 := le_trans (by norm_num : (8 : ℝ) ≤ 96) hR96
  have hp : 0 ≤ q.p := q.pos.le
  have hSai : ∑ i ∈ B, ∑ j ∈ S i,
      jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
    ≤ 32 * q.p * ∑ i ∈ B, ∑ j ∈ S i,
        jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
      + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f) :=
    sum_jNormSq_condDiff_querySource_first_family_le hie f
  have hSaj : ∑ i ∈ B, ∑ j ∈ S i,
      jNormSq ((negDist n q).condDiff j * querySource n q R (C i j) e f)
    ≤ 32 * q.p * ∑ i ∈ B, ∑ j ∈ S i,
        jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
      + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f) :=
    sum_jNormSq_condDiff_querySource_second_family_le hje f
  have hPhsplit : ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
          * rectSmooth n q R (C i j) f)
        + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
      = (∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff i
            * rectSmooth n q R (C i j) f))
        + (∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
            * rectSmooth n q R (C i j) f)) := by
    simp only [Finset.sum_add_distrib]
  have hB1h := sum_jNormSq_condDiff_rectSmooth_family_le hb0 hbg h1 h2 hR hR2 hB hfam f
  have hS0h := p2q_smooth_sum_le n q hR hB hfam f
  have hSab : (∑ i ∈ B, ∑ j ∈ S i,
          jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f))
        + (∑ i ∈ B, ∑ j ∈ S i,
          jNormSq ((negDist n q).condDiff j * querySource n q R (C i j) e f))
      ≤ 32 * q.p * ((56 * (n : ℝ) * R + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) * jNormSq f
          + (48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
            * (negDist n q).infNormSq f)
        + 64 * q.p ^ 2 * ((n : ℝ) * (n : ℝ) * jNormSq f) := by
    have h12 := add_le_add hSai hSaj
    have hmid : (32 * q.p * (∑ i ∈ B, ∑ j ∈ S i,
              jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))
            + 32 * q.p ^ 2 * (∑ i ∈ B, ∑ j ∈ S i,
              jNormSq (rectSmooth n q R (C i j) f)))
        + (32 * q.p * (∑ i ∈ B, ∑ j ∈ S i,
              jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
          + 32 * q.p ^ 2 * (∑ i ∈ B, ∑ j ∈ S i,
              jNormSq (rectSmooth n q R (C i j) f)))
      = 32 * q.p * (∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
              * rectSmooth n q R (C i j) f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)))
        + 64 * q.p ^ 2 * (∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f)) := by
      rw [hPhsplit]
      ring
    have h34 : 32 * q.p * (∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
              * rectSmooth n q R (C i j) f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)))
          + 64 * q.p ^ 2 * (∑ i ∈ B, ∑ j ∈ S i,
              jNormSq (rectSmooth n q R (C i j) f))
        ≤ 32 * q.p * ((56 * (n : ℝ) * R
              + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) * jNormSq f
            + (48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
              + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
            * (negDist n q).infNormSq f)
          + 64 * q.p ^ 2 * ((n : ℝ) * (n : ℝ) * jNormSq f) :=
      add_le_add (mul_le_mul_of_nonneg_left hB1h (mul_nonneg (by norm_num) hp))
        (mul_le_mul_of_nonneg_left hS0h (mul_nonneg (by norm_num) (sq_nonneg q.p)))
    exact (h12.trans (le_of_eq hmid)).trans h34
  have hpull : (∑ i ∈ B, ∑ j ∈ S i, (64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)
            * (jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
              + jNormSq ((negDist n q).condDiff j
                * querySource n q R (C i j) e f))))
      = 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (∑ i ∈ B, ∑ j ∈ S i,
          (jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
            + jNormSq ((negDist n q).condDiff j
              * querySource n q R (C i j) e f))) :=
    sum_sum_mul_left_eq (64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)) B S
      (fun i j => (jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
        + jNormSq ((negDist n q).condDiff j * querySource n q R (C i j) e f)))
  have hsplitB : (∑ i ∈ B, ∑ j ∈ S i,
          (jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
            + jNormSq ((negDist n q).condDiff j
              * querySource n q R (C i j) e f)))
      = (∑ i ∈ B, ∑ j ∈ S i,
          jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f))
        + (∑ i ∈ B, ∑ j ∈ S i,
          jNormSq ((negDist n q).condDiff j * querySource n q R (C i j) e f)) := by
    simp only [Finset.sum_add_distrib]
  have hnn : 0 ≤ 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hp)
      (inv_nonneg.mpr hR0.le)
  rw [hpull, hsplitB]
  have hmul := mul_le_mul_of_nonneg_left hSab hnn
  have hr : 64 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (32 * q.p * ((56 * (n : ℝ) * R
              + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) * jNormSq f
            + (48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
              + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
            * (negDist n q).infNormSq f)
          + 64 * q.p ^ 2 * ((n : ℝ) * (n : ℝ) * jNormSq f))
      = (2048 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) + 4096 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2
          * (R⁻¹ : ℝ) * (n : ℝ) ^ 2) * jNormSq f
        + 2048 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (48 * q.p ^ 2
            * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
          + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
          * (negDist n q).infNormSq f := by
    ring
  rwa [hr] at hmul

/-- **P₂(q), part C**: the first query-error first-difference part, bounded by `B₁(q)`. -/
private lemma p2q_partC_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 1 ≤ R) (hR2 : 8 ≤ R ^ 2) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (hie : ∀ i ∈ B, i ≠ e) (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e)
    (f : JVec (negDist n q).Supp A) :
    (∑ i ∈ B, ∑ j ∈ S i, (192 * (R⁻¹ : ℝ) ^ 2 * q.p
            * (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
              + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))))
      ≤ 192 * (R⁻¹ : ℝ) ^ 2 * q.p * ((256 * (R⁻¹ : ℝ) ^ 2 * q.p
            * (56 * (n : ℝ) * R + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
            + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (n : ℝ) ^ 2
            + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (n : ℝ) ^ 2) * jNormSq f
        + (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (48 * q.p ^ 2
              * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
            + 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ)) * b
          * (negDist n q).infNormSq f) := by
  have hB1q := sum_jNormSq_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR2 hB hfam e
    hie hje f
  have hpull : (∑ i ∈ B, ∑ j ∈ S i, (192 * (R⁻¹ : ℝ) ^ 2 * q.p
            * (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
              + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))))
      = 192 * (R⁻¹ : ℝ) ^ 2 * q.p * (∑ i ∈ B, ∑ j ∈ S i,
          (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))) :=
    sum_sum_mul_left_eq (192 * (R⁻¹ : ℝ) ^ 2 * q.p) B S
      (fun i j => (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
        + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f)))
  have hnn : 0 ≤ 192 * (R⁻¹ : ℝ) ^ 2 * q.p :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) q.pos.le
  rw [hpull]
  exact mul_le_mul_of_nonneg_left hB1q hnn

/-- **P₂(q), part D**: the second query-error first-difference part, bounded by `B₁(q)`. -/
private lemma p2q_partD_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 1 ≤ R) (hR2 : 8 ≤ R ^ 2) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (hie : ∀ i ∈ B, i ≠ e) (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e)
    (f : JVec (negDist n q).Supp A) :
    (∑ i ∈ B, ∑ j ∈ S i, (128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)
            * (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
              + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))))
      ≤ 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * ((256 * (R⁻¹ : ℝ) ^ 2 * q.p
            * (56 * (n : ℝ) * R + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ))
            + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (n : ℝ) ^ 2
            + 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (n : ℝ) ^ 2) * jNormSq f
        + (256 * (R⁻¹ : ℝ) ^ 2 * q.p * (48 * q.p ^ 2
              * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
            + 128 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) * (n : ℝ)) * b
          * (negDist n q).infNormSq f) := by
  have hB1q := sum_jNormSq_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR2 hB hfam e
    hie hje f
  have hpull : (∑ i ∈ B, ∑ j ∈ S i, (128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)
            * (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
              + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))))
      = 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (∑ i ∈ B, ∑ j ∈ S i,
          (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
            + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f))) :=
    sum_sum_mul_left_eq (128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)) B S
      (fun i j => (jNormSq ((negDist n q).condDiff i * queryErr n q R (C i j) e f)
        + jNormSq ((negDist n q).condDiff j * queryErr n q R (C i j) e f)))
  have hnn : 0 ≤ 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) q.pos.le)
      (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one hR).le)
  rw [hpull]
  exact mul_le_mul_of_nonneg_left hB1q hnn

/-- **The query-error family sum**: `∑ ‖q_C‖² ≤ (16 p R⁻²) n² ‖f‖²`, by the per-block
bound `‖q_C‖² ≤ (16 p / R²) ‖h_C‖²` and the contraction of `F_C` over at most `n²`
blocks. -/
private lemma p2q_queryErr_sum_le (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq (queryErr n q R (C i j) e f)
      ≤ 16 * q.p * (R⁻¹ : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ) * jNormSq f) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hstep : ∀ i ∈ B, ∀ j ∈ S i,
      jNormSq (queryErr n q R (C i j) e f)
        ≤ 16 * q.p * (R⁻¹ : ℝ) ^ 2 * jNormSq (rectSmooth n q R (C i j) f) := by
    intro i hi j hj
    have h := jNormSq_queryErr_le n q hR0 (C i j) e f
    have hconv : 16 * q.p / R ^ 2 = 16 * q.p * (R⁻¹ : ℝ) ^ 2 := by
      rw [inv_pow, div_eq_inv_mul]
      ring
    rwa [hconv] at h
  have hle : ∑ i ∈ B, ∑ j ∈ S i, jNormSq (queryErr n q R (C i j) e f)
      ≤ 16 * q.p * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f) := by
    calc ∑ i ∈ B, ∑ j ∈ S i, jNormSq (queryErr n q R (C i j) e f)
        ≤ ∑ i ∈ B, ∑ j ∈ S i, (16 * q.p * (R⁻¹ : ℝ) ^ 2
            * jNormSq (rectSmooth n q R (C i j) f)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep i hi j hj
      _ = 16 * q.p * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) :=
          sum_sum_mul_left_eq (16 * q.p * (R⁻¹ : ℝ) ^ 2) B S
            (fun i j => jNormSq (rectSmooth n q R (C i j) f))
  have hS0h := p2q_smooth_sum_le n q hR hB hfam f
  have hnn : 0 ≤ 16 * q.p * (R⁻¹ : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) q.pos.le) (sq_nonneg _)
  exact (hle.trans (mul_le_mul_of_nonneg_left hS0h hnn)).trans (le_of_eq (by ring))

/-- **The query-error energy family sum**: `∑ ℰ_C(q_C) ≤ (16 p R⁻¹) n² ‖f‖²`, by the
per-block energy bound `ℰ_C(q_C) ≤ 16 p R⁻¹ ‖h_C‖²` and the contraction of `F_C`. -/
private lemma p2q_energy_sum_le (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, (jInner (queryErr n q R (C i j) e f)
        (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
      ≤ 16 * q.p * (R⁻¹ : ℝ) * ((n : ℝ) * (n : ℝ) * jNormSq f) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hS0h := p2q_smooth_sum_le n q hR hB hfam f
  have hnn : 0 ≤ 16 * q.p * (R⁻¹ : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) q.pos.le) (inv_nonneg.mpr hR0.le)
  have hle : ∑ i ∈ B, ∑ j ∈ S i, (jInner (queryErr n q R (C i j) e f)
        (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
      ≤ 16 * q.p * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (rectSmooth n q R (C i j) f) := by
    calc ∑ i ∈ B, ∑ j ∈ S i, (jInner (queryErr n q R (C i j) e f)
          (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re
        ≤ ∑ i ∈ B, ∑ j ∈ S i, (16 * q.p * (R⁻¹ : ℝ)
            * jNormSq (rectSmooth n q R (C i j) f)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            re_jInner_rectOp_queryErr_le n q hR0 (C i j) e f
      _ = 16 * q.p * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) :=
          sum_sum_mul_left_eq (16 * q.p * (R⁻¹ : ℝ)) B S
            (fun i j => jNormSq (rectSmooth n q R (C i j) f))
  exact (hle.trans (mul_le_mul_of_nonneg_left hS0h hnn)).trans (le_of_eq (by ring))

/-- **The query-error infinity-norm family sum**: `∑ ‖q_C‖∞² ≤ n² · 16 R⁻² ‖f‖∞²`, by the
per-block bound `‖q_C‖∞² ≤ 16 R⁻² ‖f‖∞²` and the block count. -/
private lemma p2q_inf_sum_le (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, (negDist n q).infNormSq (queryErr n q R (C i j) e f)
      ≤ (n : ℝ) * (n : ℝ) * (16 * (R⁻¹ : ℝ) ^ 2 * (negDist n q).infNormSq f) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcardB : B.card ≤ n := by
    have hc := Finset.card_le_card hB
    rwa [card_star] at hc
  have hcardS : ∀ i ∈ B, (S i).card ≤ n := by
    intro i hi
    have hc := Finset.card_le_card (hfam i hi).1
    rwa [card_star] at hc
  have hle : ∑ i ∈ B, ∑ j ∈ S i, (negDist n q).infNormSq (queryErr n q R (C i j) e f)
      ≤ ∑ i ∈ B, ∑ j ∈ S i, (16 * (R⁻¹ : ℝ) ^ 2 * (negDist n q).infNormSq f) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      infNormSq_queryErr_le n q hR0 (C i j) e f
  exact hle.trans (sum_sum_const_le B S (16 * (R⁻¹ : ℝ) ^ 2
    * (negDist n q).infNormSq f) hcardB hcardS
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      ((negDist n q).infNormSq_nonneg f)))

/-- **P₂(q), part E**: the order-zero norm part, bounded by the query-error family sum. -/
private lemma p2q_partE_le (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (∑ i ∈ B, ∑ j ∈ S i, (1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2
            * jNormSq (queryErr n q R (C i j) e f)))
      ≤ 25600 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (n : ℝ) ^ 2 * jNormSq f := by
  have hEq := p2q_queryErr_sum_le n q hR hB hfam e f
  have hpull : (∑ i ∈ B, ∑ j ∈ S i, (1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2
            * jNormSq (queryErr n q R (C i j) e f)))
      = 1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          jNormSq (queryErr n q R (C i j) e f) :=
    sum_sum_mul_left_eq (1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2) B S
      (fun i j => jNormSq (queryErr n q R (C i j) e f))
  have hnn : 0 ≤ 1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg q.p)
  rw [hpull]
  have hmul := mul_le_mul_of_nonneg_left hEq hnn
  have hr : 1600 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (16 * q.p * (R⁻¹ : ℝ) ^ 2
        * ((n : ℝ) * (n : ℝ) * jNormSq f))
      = 25600 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (n : ℝ) ^ 2 * jNormSq f := by
    ring
  rwa [hr] at hmul

/-- **P₂(q), part F**: the first energy part, bounded by the query-error energy family
sum. -/
private lemma p2q_partF_le (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (∑ i ∈ B, ∑ j ∈ S i, (192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2
            * (jInner (queryErr n q R (C i j) e f)
              (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re))
      ≤ 3072 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (n : ℝ) ^ 2 * jNormSq f := by
  have hEq := p2q_energy_sum_le n q hR hB hfam e f
  have hpull : (∑ i ∈ B, ∑ j ∈ S i, (192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2
            * (jInner (queryErr n q R (C i j) e f)
              (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re))
      = 192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, (jInner
          (queryErr n q R (C i j) e f)
          (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re :=
    sum_sum_mul_left_eq (192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2) B S (fun i j => (jInner
          (queryErr n q R (C i j) e f)
          (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re)
  have hnn : 0 ≤ 192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg q.p)
  rw [hpull]
  have hmul := mul_le_mul_of_nonneg_left hEq hnn
  have hr : 192 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (16 * q.p * (R⁻¹ : ℝ)
        * ((n : ℝ) * (n : ℝ) * jNormSq f))
      = 3072 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (n : ℝ) ^ 2 * jNormSq f := by
    ring
  rwa [hr] at hmul

/-- **P₂(q), part G**: the second energy part, bounded by the query-error energy family
sum. -/
private lemma p2q_partG_le (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (∑ i ∈ B, ∑ j ∈ S i, (256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ)
            * (jInner (queryErr n q R (C i j) e f)
              (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re))
      ≤ 4096 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (n : ℝ) ^ 2 * jNormSq f := by
  have hEq := p2q_energy_sum_le n q hR hB hfam e f
  have hpull : (∑ i ∈ B, ∑ j ∈ S i, (256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ)
            * (jInner (queryErr n q R (C i j) e f)
              (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re))
      = 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * ∑ i ∈ B, ∑ j ∈ S i, (jInner
          (queryErr n q R (C i j) e f)
          (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re :=
    sum_sum_mul_left_eq (256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ)) B S (fun i j => (jInner
          (queryErr n q R (C i j) e f)
          (rectOp n q (C i j) * queryErr n q R (C i j) e f)).re)
  have hnn : 0 ≤ 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg q.p))
      (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one hR).le)
  rw [hpull]
  have hmul := mul_le_mul_of_nonneg_left hEq hnn
  have hr : 256 * (R⁻¹ : ℝ) ^ 2 * q.p ^ 2 * (R⁻¹ : ℝ) * (16 * q.p * (R⁻¹ : ℝ)
        * ((n : ℝ) * (n : ℝ) * jNormSq f))
      = 4096 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (n : ℝ) ^ 2 * jNormSq f := by
    ring
  rwa [hr] at hmul

/-- **P₂(q), part H**: the first error part, bounded by the query-error infinity-norm
family sum over at most `n²` blocks. -/
private lemma p2q_partH_le {b : ℝ} (hb0 : 0 ≤ b) (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
            * (negDist n q).infNormSq (queryErr n q R (C i j) e f)))
      ≤ 64 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * (n : ℝ) ^ 2
        * b * (negDist n q).infNormSq f := by
  have hp : 0 ≤ q.p := q.pos.le
  have hc1 : 0 ≤ 6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 := by
    have hn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hn)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p)) (sq_nonneg (4 * (n : ℝ))))
  have hcerr2 : 0 ≤ 120 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ)) :=
    add_nonneg (mul_nonneg (by norm_num) hc1)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hp 3)) (by positivity))
  have hEq := p2q_inf_sum_le n q hR hB hfam e f
  have hpull : (∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
            * (negDist n q).infNormSq (queryErr n q R (C i j) e f)))
      = 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
        * ∑ i ∈ B, ∑ j ∈ S i, (negDist n q).infNormSq (queryErr n q R (C i j) e f) :=
    sum_sum_mul_left_eq (4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b) B S
      (fun i j => (negDist n q).infNormSq (queryErr n q R (C i j) e f))
  have hnn : 0 ≤ 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcerr2) hb0
  rw [hpull]
  have hmul := mul_le_mul_of_nonneg_left hEq hnn
  have hr : 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
        * ((n : ℝ) * (n : ℝ) * (16 * (R⁻¹ : ℝ) ^ 2 * (negDist n q).infNormSq f))
      = 64 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * (n : ℝ) ^ 2
        * b * (negDist n q).infNormSq f := by
    ring
  rwa [hr] at hmul

/-- **P₂(q), part I**: the second error part, bounded by the query-error infinity-norm
family sum over at most `n²` blocks. -/
private lemma p2q_partI_le {b : ℝ} (hb0 : 0 ≤ b) (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (∑ i ∈ B, ∑ j ∈ S i, (128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)
              * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (queryErr n q R (C i j) e f)))
      ≤ 2048 * q.p * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ)
          * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) ^ 2
          * b * (negDist n q).infNormSq f := by
  have hp : 0 ≤ q.p := q.pos.le
  have hc1 : 0 ≤ 6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 := by
    have hn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hn)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p)) (sq_nonneg (4 * (n : ℝ))))
  have hEq := p2q_inf_sum_le n q hR hB hfam e f
  have hpull : (∑ i ∈ B, ∑ j ∈ S i, (128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ)
              * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (queryErr n q R (C i j) e f)))
      = 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
        * ∑ i ∈ B, ∑ j ∈ S i, (negDist n q).infNormSq (queryErr n q R (C i j) e f) :=
    sum_sum_mul_left_eq (128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b) B S
      (fun i j => (negDist n q).infNormSq (queryErr n q R (C i j) e f))
  have hnn : 0 ≤ 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (sq_nonneg _)) hp) (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one hR).le)) hc1) hb0
  rw [hpull]
  have hmul := mul_le_mul_of_nonneg_left hEq hnn
  have hr : 128 * (R⁻¹ : ℝ) ^ 2 * q.p * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
        * ((n : ℝ) * (n : ℝ) * (16 * (R⁻¹ : ℝ) ^ 2 * (negDist n q).infNormSq f))
      = 2048 * q.p * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ)
          * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) ^ 2
          * b * (negDist n q).infNormSq f := by
    ring
  rwa [hr] at hmul

set_option maxHeartbeats 8000000 in
/-- **P₂(q), the second-difference family bound** (RESOLVENT.md §3, the query-error
counterpart of `sum_jNormSq_condDiff_condDiff_rectSmooth_family_le`): for a grouped
admissible family of blocks whose two slots are distinct and avoid the queried slot `e`,
the second moving differences of the query-error array obey

  `∑_{i∈B} ∑_{j∈S i} ‖D_j D_i q_{C(i,j)}‖² ≤ K₁ ‖f‖² + K₂ b ‖f‖∞²`.

Route: the split form of the per-block fully substituted bound, summed over the family;
the second-difference source part by eq:sources order two with `P₂(h)`, `B₁(h)` and the
contraction of `F_C`; the first-difference source part by eq:sources order one at both
slots with `B₁(h)`; the query-error first differences by `B₁(q)`; the order-zero norms by
`B₀(q)` with the contraction of `F_C` over at most `n²` blocks; the energies by
`ℰ_C(q_C) ≤ 16 p R⁻¹ ‖h_C‖²`; the error parts by `‖q_C‖∞² ≤ 16 R⁻² ‖f‖∞²` over at most
`n²` blocks. -/
theorem sum_jNormSq_condDiff_condDiff_queryErr_family_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (hne : ∀ i ∈ B, ∀ j ∈ S i, i ≠ j)
    (e : Fin n × Fin n) (hie : ∀ i ∈ B, i ≠ e) (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e)
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * queryErr n q R (C i j) e f))
      ≤ ((256 * q.p * (R⁻¹ : ℝ) ^ 2 * (4704 * R ^ 2 + 192 * q.p * (R⁻¹ : ℝ) ^ 2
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
          + 4096 * q.p ^ 3 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (n : ℝ) ^ 2) * jNormSq f
        + ((256 * q.p * (R⁻¹ : ℝ) ^ 2 * (4 * (57456 * R * q.p ^ 2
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
            * b * (negDist n q).infNormSq f := by
  have hR2 : 8 ≤ R ^ 2 := le_trans (by norm_num : (8 : ℝ) ≤ 96) hR96
  have hsplit := p2q_family_split_le (C := C) n q hbg h1 h2 hR hR96 hne e f
  have hPA := p2q_partA_le n q hb0 hbg h1 h2 hR hR96 hB hfam hne e hie hje f
  have hPB := p2q_partB_le n q hb0 hbg h1 h2 hR hR96 hB hfam e hie hje f
  have hPC := p2q_partC_le n q hb0 hbg h1 h2 hR hR2 hB hfam e hie hje f
  have hPD := p2q_partD_le n q hb0 hbg h1 h2 hR hR2 hB hfam e hie hje f
  have hPE := p2q_partE_le n q hR hB hfam e f
  have hPF := p2q_partF_le n q hR hB hfam e f
  have hPG := p2q_partG_le n q hR hB hfam e f
  have hPH := p2q_partH_le n q hb0 hR hB hfam e f
  have hPI := p2q_partI_le n q hb0 hR hB hfam e f
  refine hsplit.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add hPA hPB) hPC) hPD) hPE) hPF) hPG) hPH) hPI).trans
    (le_of_eq ?_))
  ring

end P2qFamily

end QuantumQueryProblems.FourCycle.Improved
