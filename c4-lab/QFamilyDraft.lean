import QuantumQueryProblems.FourCycle.Improved.QueryArray
import QuantumQueryProblems.FourCycle.Improved.ResolventDiff
import QuantumQueryProblems.FourCycle.Lower.StarAverages

/-!
# Q-family bounds - supervisor draft (NOT in the build tree)

RESOLVENT.md §3 for `q`: `B_0(q)`, `B_1(q)`, `P_2(q)`, derived by applying the
moving-difference identities of `ResolventDiff.lean` to `q` with source `b = t • a_C`
(`t = 1/R`), legitimate because `queryErr_resolvent_eq` gives `q_C = F_C (t • a_C)`.

DRAFT by the supervisor (Hermes); the c4proof agent may integrate/adapt into
`Improved/QFamily.lean`. Conventions mirror `QueryArray.lean`. COMPLETE: no `sorry`.
The order-zero contraction is Lee's `jNormSq_rectAvg_mul_le` (StarAverages, [CGZ,
Lemma 4.2]). The order-one decomposition splits `‖D_i q_C‖²` into the scaled source
term (bounded by eq:sources order one at assembly time) plus the interaction term
(bounded by the CommSums/Interact machinery at assembly time).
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

/-! ## Private norm helpers (copies of QueryArray's) -/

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

/-! ## B_0(q): order-zero family bound -/

section B0

variable {R : ℝ} {B : Finset (Fin n × Fin n)}
  {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
  {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}

/-- Per-block step of the B_0(q) bound: `‖q_C‖² ≤ (16 p / R²) ‖h_C‖²`, by the query error
identity `q_C = F_C ((1/R) • a_C)`, Lee's contraction `jNormSq_rectAvg_mul_le`
([CGZ, Lemma 4.2]), `jNormSq (c • w) = c² ‖w‖²` for real `c`, and eq:sources order zero
(`jNormSq_smul_recordComm_le` with `c = h_C(e)`). -/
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
  have hR2 : R⁻¹ * R⁻¹ * (16 * q.p) = 16 * q.p / R ^ 2 := by
    field_simp
  calc jNormSq (rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
      ≤ R⁻¹ * R⁻¹ * jNormSq (querySource n q R C e f) := hc
    _ ≤ R⁻¹ * R⁻¹ * (16 * q.p * jNormSq (rectSmooth n q R C f)) :=
        mul_le_mul_of_nonneg_left hsrc (by positivity)
    _ = 16 * q.p / R ^ 2 * jNormSq (rectSmooth n q R C f) := by
        rw [← hR2]; ring

/-- **B_0(q), family form (draft)**: the squared query errors over an arbitrary family
of blocks are at most `16 p / R²` times the squared smoothed vectors. -/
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

/-! ## B_1(q): order-one decomposition -/

section B1

variable {R : ℝ}

set_option maxHeartbeats 8000000 in
/-- **Order-one moving-difference decomposition for `q`** (RESOLVENT.md §3, the
`D_r g = F D_r b + t F R_r(g)` identity at `r = 1`): for any slot `i`,
`‖D_i q_C‖² ≤ (2/R²) ‖D_i a_C‖² + (2/R²) ‖[H_C, D_i] q_C‖²`. The first term is bounded
at assembly time by eq:sources order one (`sum_jNormSq_condDiff_querySource_first_family_le`);
the second by the interaction/commutator machinery (`Interact`/`CommSums`), with the
`O(t) P_1(q)` absorption of RESOLVENT.md §3. -/
private lemma jNormSq_condDiff_queryErr_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e i : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff i * queryErr n q R C e f)
      ≤ 2 / R ^ 2 * jNormSq ((negDist n q).condDiff i * querySource n q R C e f)
        + 2 / R ^ 2 * jNormSq ((rectOp n q C * (negDist n q).condDiff i
            - (negDist n q).condDiff i * rectOp n q C) * queryErr n q R C e f) := by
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
  have hA := jNormSq_rectAvg_mul_le hR C ((negDist n q).condDiff i
      * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
  have hDA : (negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)
      = ((R⁻¹ : ℝ) : ℂ) • ((negDist n q).condDiff i * querySource n q R C e f) :=
    Matrix.mul_smul _ _ _
  rw [hDA] at hA
  have hsA : jNormSq (((R⁻¹ : ℝ) : ℂ) • ((negDist n q).condDiff i
          * querySource n q R C e f))
      = R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff i * querySource n q R C e f) := by
    rw [jNormSq_smul, Complex.normSq_ofReal]
  rw [hsA] at hA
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
    exact mul_le_mul_of_nonneg_left hB (by positivity)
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

/-! ## P_2(q): order-two decomposition + family sums -/

section P2

variable {R : ℝ} {B : Finset (Fin n × Fin n)}
  {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
  {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}

set_option maxHeartbeats 8000000 in
/-- **Order-two moving-difference decomposition for `q`** (RESOLVENT.md §3, the
`D_r g = F D_r b + t F R_r(g)` identity at `r = 2`): for any slots `i, j`,
`‖D_j D_i q_C‖² ≤ (2/R²) ‖D_j D_i a_C‖² + (2/R²) ‖[H_C, D_j D_i] q_C‖²`. Assembly-time
bounds: eq:sources order two and the second-order commutator machinery (`SecondComm`),
with the `O(t) P_2(q)` absorption of RESOLVENT.md §3. -/
private lemma jNormSq_condDiff_condDiff_queryErr_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e i j : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * queryErr n q R C e f))
      ≤ 2 / R ^ 2 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * querySource n q R C e f))
        + 2 / R ^ 2 * jNormSq ((rectOp n q C * ((negDist n q).condDiff j
              * (negDist n q).condDiff i)
            - (negDist n q).condDiff j * (negDist n q).condDiff i * rectOp n q C)
            * queryErr n q R C e f) := by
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
  have hA := jNormSq_rectAvg_mul_le hR C ((negDist n q).condDiff j
      * ((negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f)))
  have hDA : (negDist n q).condDiff j
        * ((negDist n q).condDiff i * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f))
      = ((R⁻¹ : ℝ) : ℂ) • ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * querySource n q R C e f)) := by
    simp only [Matrix.mul_smul]
  rw [hDA] at hA
  have hsA : jNormSq (((R⁻¹ : ℝ) : ℂ) • ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * querySource n q R C e f)))
      = R⁻¹ * R⁻¹ * jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * querySource n q R C e f)) := by
    rw [jNormSq_smul, Complex.normSq_ofReal]
  rw [hsA] at hA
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
    exact mul_le_mul_of_nonneg_left hB (by positivity)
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

end QuantumQueryProblems.FourCycle.Improved
