import QuantumQueryProblems.FourCycle.Improved.ResolventDiff
import QuantumQueryProblems.FourCycle.Improved.QueryComm
import QuantumQueryProblems.FourCycle.Lower.RectangleSums

/-!
# The query error and its source (manuscript §7, RESOLVENT.md §1 and §3)

The improved comparison map smooths each block with the rectangle resolvent
`F_C = (I + H_C/R)⁻¹` (`rectAvg n q R C`). This file establishes the **query error
identities** (RESOLVENT.md §1, the resolvent form of the manuscript's eq:qode) and the
**source bounds** (the manuscript's eq:sources).

For a queried slot `e` write `h_C = F_C f` (`rectSmooth`), `q_C = [Q_e, F_C] f` (`queryErr`)
and `a_C = h_C(e) • K_e h_C` (`querySource`), where `K_e = [D_e, Q_e]` is the library's
`FinDist.recordComm` and `h_C(e)` is the slot weight of `e` in `H_C` (`hC`). The identities
are, with `t = 1/R`,

  `q_C = F_C (t • a_C)`                            (`queryErr_resolvent_eq`),
  `(I + t H_C) q_C = t • a_C`                      (`one_add_smul_rectOp_mul_queryErr`),

so the array `q` is the block resolvent applied to the scaled source array `t • a` and the
moving-difference identities of `ResolventDiff.lean` apply to `q` with that source. In
particular `q_C = 0` whenever `h_C(e) = 0` (`queryErr_eq_zero_of_hC_eq_zero`), e.g. on
rectangles meeting neither endpoint of `e`.

The **source bounds** (eq:sources) are proved per block for a real scalar `0 ≤ c ≤ 2`
(in particular `c = h_C(e)`) on every finite workspace, via the exact expansions
`D_k (K_e g) = K_e (D_k g) + [D_k, K_e] g` and its second-order analogue, combined with the
three query-commutator bounds of `QueryComm.lean` (Lemma lem:K):

* `‖c • K_e g‖² ≤ 16 p ‖g‖²`                                             (order zero),
* `‖D_k (c • K_e g)‖² ≤ 32 p ‖D_k g‖² + 32 p² ‖g‖²` for `k ≠ e`          (order one),
* `‖D_j (D_i (c • K_e g))‖² ≤ 64 p ‖D_j (D_i g)‖² + 64 p² (‖D_i g‖² + ‖D_j g‖²)
  + 256 p³ ‖g‖²` for `i, j, e` pairwise distinct                          (order two).

Finally the three bounds are summed over an arbitrary family of blocks in grouped form
(`B`, `S`, `C` as in `FamilySums.lean`, with no admissibility hypotheses — the bounds are
termwise).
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

/-! ## The three arrays -/

/-- The smoothed vector `h_C = F_C f` (manuscript §7; `F_C = rectAvg n q R C`). -/
noncomputable def rectSmooth (R : ℝ) (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    JVec (negDist n q).Supp A := rectAvg n q R C * f

/-- The query error `q_C = [Q_e, F_C] f = Q_e h_C − F_C (Q_e f)` (RESOLVENT.md §1). -/
noncomputable def queryErr (R : ℝ) (C : Rect (Fin n) (Fin n)) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) : JVec (negDist n q).Supp A :=
  readPhase (fun x : (negDist n q).Supp => x.1) e * (rectAvg n q R C * f)
    - rectAvg n q R C * (readPhase (fun x : (negDist n q).Supp => x.1) e * f)

/-- The query source `a_C = h_C(e) • K_e h_C` (manuscript §7, eq:qode). -/
noncomputable def querySource (R : ℝ) (C : Rect (Fin n) (Fin n)) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) : JVec (negDist n q).Supp A :=
  ((hC C e : ℝ) : ℂ) • ((negDist n q).recordComm e * rectSmooth n q R C f)

variable {n q}

/-! ## The query error identities -/

/-- **The query error identity** (RESOLVENT.md §1): `q_C = (h_C(e)/R) • F_C K_e h_C`. This is
the library's `rectAvg_phase_comm` (Lemma 9: `[Q_e, F_C] = (h_C(e)/R) F_C K_e F_C`) applied
to `f`, rearranged. -/
theorem queryErr_eq {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n)) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    queryErr n q R C e f
      = ((hC C e / R : ℝ) : ℂ)
          • (rectAvg n q R C * ((negDist n q).recordComm e * rectSmooth n q R C f)) := by
  unfold queryErr rectSmooth
  rw [← Matrix.mul_assoc (readPhase (fun x : (negDist n q).Supp => x.1) e)
      (rectAvg n q R C) f,
    ← Matrix.mul_assoc (rectAvg n q R C) (readPhase (fun x : (negDist n q).Supp => x.1) e) f,
    ← Matrix.sub_mul, rectAvg_phase_comm hR C e, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- **The query error identity in source form** (RESOLVENT.md §1, the resolvent form of the
manuscript's eq:qode): `q_C = F_C (t • a_C)` with `t = 1/R` and `a_C` the query source. This
is the hypothesis `g = F b` required by the moving-difference identities of
`ResolventDiff.lean`, at `b = t • a_C`. -/
theorem queryErr_resolvent_eq {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    queryErr n q R C e f
      = rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) := by
  have hscal : (((R⁻¹ : ℝ) : ℂ)) • querySource n q R C e f
      = ((hC C e / R : ℝ) : ℂ) • ((negDist n q).recordComm e * rectSmooth n q R C f) := by
    rw [querySource]
    have hinv : ((R⁻¹ : ℝ) : ℂ) * ((hC C e : ℝ) : ℂ) = ((hC C e / R : ℝ) : ℂ) := by
      rw [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [smul_smul, hinv]
  rw [queryErr_eq hR C e f, hscal, Matrix.mul_smul]

/-- **The forcing equation in resolvent form** (RESOLVENT.md §1, manuscript eq:qode):
`(I + t H_C) q_C = t • a_C` with `t = 1/R`: multiplying the query error by `I + H_C/R`
recovers the scaled source. -/
theorem one_add_smul_rectOp_mul_queryErr {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (1 + ((R⁻¹ : ℝ) : ℂ) • rectOp n q C) * queryErr n q R C e f
      = ((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f := by
  have hH : (rectOp n q C).PosSemidef := FinDist.varOp_posSemidef (hC_nonneg C)
  rw [queryErr_resolvent_eq hR C e f, ← Matrix.mul_assoc, Matrix.mul_smul, rectAvg,
    one_add_smul_mul_resolvent hR hH, Matrix.one_mul]

/-- **The query error vanishes off the query**: `q_C = 0` whenever `h_C(e) = 0`, in
particular on rectangles meeting neither endpoint of `e`. -/
theorem queryErr_eq_zero_of_hC_eq_zero {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) (h0 : hC C e = 0) :
    queryErr n q R C e f = 0 := by
  rw [queryErr_eq hR C e f, h0]
  simp

/-! ## Private norm helpers -/

variable {ι : Type} [Fintype ι]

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
private lemma jNormSq_add_le_two'' (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qNormSq_add_le_two'' (f x) (g x)

/-- `‖f + g + h + k‖² ≤ 4(‖f‖² + ‖g‖² + ‖h‖² + ‖k‖²)` (two parallelogram steps). -/
private lemma jNormSq_add_four_le {X : Type} [Fintype X] (a b c d : JVec X A) :
    jNormSq (a + b + c + d) ≤ 4 * jNormSq a + 4 * jNormSq b + 4 * jNormSq c
      + 4 * jNormSq d := by
  have h1 := jNormSq_add_le_two'' (a + b) (c + d)
  rw [← add_assoc] at h1
  have h2 := jNormSq_add_le_two'' a b
  have h3 := jNormSq_add_le_two'' c d
  linarith

/-! ## The exact difference expansions -/

/-- The exact expansion of one conditional difference through a block operator:
`D (M g) = M (D g) + [D, M] g`. -/
private lemma condDiff_mul_eq {X : Type} [Fintype X] [DecidableEq X]
    (D M : Matrix X X ℂ) (g : JVec X A) :
    D * (M * g) = M * (D * g) + (D * M - M * D) * g := by
  have h : D * M = M * D + (D * M - M * D) := by noncomm_ring
  calc D * (M * g) = (D * M) * g := (Matrix.mul_assoc _ _ _).symm
    _ = (M * D + (D * M - M * D)) * g := by rw [← h]
    _ = M * (D * g) + (D * M - M * D) * g := by
        rw [Matrix.add_mul, ← Matrix.mul_assoc]

/-- **The exact second-order expansion** (manuscript §7, the display in the proof of
prop:qheat): `D_j (D_i (K_e g)) = K_e (D_j (D_i g)) + [D_j, K_e] (D_i g) + [D_i, K_e] (D_j g)
+ [D_j, [D_i, K_e]] g` on every finite workspace. -/
theorem condDiff_condDiff_recordComm_eq (i j e : Fin n × Fin n)
    (g : JVec (negDist n q).Supp A) :
    (negDist n q).condDiff j * ((negDist n q).condDiff i
        * ((negDist n q).recordComm e * g))
      = (negDist n q).recordComm e
          * ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
        + ((negDist n q).condDiff j * (negDist n q).recordComm e
            - (negDist n q).recordComm e * (negDist n q).condDiff j)
            * ((negDist n q).condDiff i * g)
        + ((negDist n q).condDiff i * (negDist n q).recordComm e
            - (negDist n q).recordComm e * (negDist n q).condDiff i)
            * ((negDist n q).condDiff j * g)
        + ((negDist n q).condDiff j * ((negDist n q).condDiff i
              * (negDist n q).recordComm e
            - (negDist n q).recordComm e * (negDist n q).condDiff i)
            - ((negDist n q).condDiff i * (negDist n q).recordComm e
                - (negDist n q).recordComm e * (negDist n q).condDiff i)
              * (negDist n q).condDiff j) * g := by
  have h1 := condDiff_mul_eq ((negDist n q).condDiff i) ((negDist n q).recordComm e) g
  have h2 := condDiff_mul_eq ((negDist n q).condDiff j) ((negDist n q).recordComm e)
      ((negDist n q).condDiff i * g)
  have h3 := condDiff_mul_eq ((negDist n q).condDiff j)
      ((negDist n q).condDiff i * (negDist n q).recordComm e
        - (negDist n q).recordComm e * (negDist n q).condDiff i) g
  calc (negDist n q).condDiff j * ((negDist n q).condDiff i
          * ((negDist n q).recordComm e * g))
      = (negDist n q).condDiff j * ((negDist n q).recordComm e
            * ((negDist n q).condDiff i * g)
          + ((negDist n q).condDiff i * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff i) * g) := by rw [h1]
    _ = (negDist n q).condDiff j * ((negDist n q).recordComm e
            * ((negDist n q).condDiff i * g))
        + (negDist n q).condDiff j * (((negDist n q).condDiff i
              * (negDist n q).recordComm e
            - (negDist n q).recordComm e * (negDist n q).condDiff i) * g) :=
          Matrix.mul_add _ _ _
    _ = ((negDist n q).recordComm e * ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * g))
          + ((negDist n q).condDiff j * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff j)
            * ((negDist n q).condDiff i * g))
        + (((negDist n q).condDiff i * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff i)
            * ((negDist n q).condDiff j * g)
          + ((negDist n q).condDiff j * ((negDist n q).condDiff i
                * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff i)
            - ((negDist n q).condDiff i * (negDist n q).recordComm e
                - (negDist n q).recordComm e * (negDist n q).condDiff i)
              * (negDist n q).condDiff j) * g) := by rw [h2, h3]
    _ = (negDist n q).recordComm e
          * ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
        + ((negDist n q).condDiff j * (negDist n q).recordComm e
            - (negDist n q).recordComm e * (negDist n q).condDiff j)
            * ((negDist n q).condDiff i * g)
        + ((negDist n q).condDiff i * (negDist n q).recordComm e
            - (negDist n q).recordComm e * (negDist n q).condDiff i)
            * ((negDist n q).condDiff j * g)
        + ((negDist n q).condDiff j * ((negDist n q).condDiff i
              * (negDist n q).recordComm e
            - (negDist n q).recordComm e * (negDist n q).condDiff i)
            - ((negDist n q).condDiff i * (negDist n q).recordComm e
                - (negDist n q).recordComm e * (negDist n q).condDiff i)
              * (negDist n q).condDiff j) * g := by abel

/-! ## The source bounds (eq:sources) -/

/-- **eq:sources, order zero**: for a real scalar `0 ≤ c ≤ 2` (in particular `c = h_C(e)`),
`‖c • K_e g‖² ≤ 16 p ‖g‖²` on every finite workspace. -/
theorem jNormSq_smul_recordComm_le {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (e : Fin n × Fin n)
    (g : JVec (negDist n q).Supp A) :
    jNormSq (((c : ℝ) : ℂ) • ((negDist n q).recordComm e * g))
      ≤ 16 * q.p * jNormSq g := by
  have h2 : jNormSq ((negDist n q).recordComm e * g) ≤ 4 * q.p * jNormSq g :=
    jNormSq_recordComm_mul_le (negCB n q) e g
  have h1 : c * c ≤ 4 := by nlinarith
  calc jNormSq (((c : ℝ) : ℂ) • ((negDist n q).recordComm e * g))
      = c * c * jNormSq ((negDist n q).recordComm e * g) := by
        rw [jNormSq_smul, Complex.normSq_ofReal]
    _ ≤ 4 * jNormSq ((negDist n q).recordComm e * g) :=
        mul_le_mul_of_nonneg_right h1 (jNormSq_nonneg _)
    _ ≤ 4 * (4 * q.p * jNormSq g) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 16 * q.p * jNormSq g := by ring

/-- **eq:sources, order one**: for a real scalar `0 ≤ c ≤ 2` and a slot `k ≠ e`,
`‖D_k (c • K_e g)‖² ≤ 32 p ‖D_k g‖² + 32 p² ‖g‖²` on every finite workspace. -/
theorem jNormSq_condDiff_smul_recordComm_le {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    {k e : Fin n × Fin n} (hke : k ≠ e) (g : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff k * (((c : ℝ) : ℂ) • ((negDist n q).recordComm e * g)))
      ≤ 32 * q.p * jNormSq ((negDist n q).condDiff k * g)
        + 32 * q.p ^ 2 * jNormSq g := by
  have hK : jNormSq ((negDist n q).recordComm e * ((negDist n q).condDiff k * g))
      ≤ 4 * q.p * jNormSq ((negDist n q).condDiff k * g) :=
    jNormSq_recordComm_mul_le (negCB n q) e ((negDist n q).condDiff k * g)
  have hC : jNormSq (((negDist n q).condDiff k * (negDist n q).recordComm e
      - (negDist n q).recordComm e * (negDist n q).condDiff k) * g)
      ≤ 4 * q.p ^ 2 * jNormSq g :=
    jNormSq_condDiff_comm_recordComm_le (negCB n q) hke g
  have h1 : c * c ≤ 4 := by nlinarith
  have hA : 0 ≤ jNormSq ((negDist n q).recordComm e * ((negDist n q).condDiff k * g)) :=
    jNormSq_nonneg _
  have hB : 0 ≤ jNormSq (((negDist n q).condDiff k * (negDist n q).recordComm e
      - (negDist n q).recordComm e * (negDist n q).condDiff k) * g) := jNormSq_nonneg _
  calc jNormSq ((negDist n q).condDiff k
          * (((c : ℝ) : ℂ) • ((negDist n q).recordComm e * g)))
      = c * c * jNormSq ((negDist n q).recordComm e * ((negDist n q).condDiff k * g)
          + (((negDist n q).condDiff k * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff k) * g)) := by
        rw [Matrix.mul_smul, jNormSq_smul, Complex.normSq_ofReal,
          condDiff_mul_eq ((negDist n q).condDiff k) ((negDist n q).recordComm e) g]
    _ ≤ c * c * (2 * jNormSq ((negDist n q).recordComm e
            * ((negDist n q).condDiff k * g))
          + 2 * jNormSq (((negDist n q).condDiff k * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff k) * g)) :=
        mul_le_mul_of_nonneg_left (jNormSq_add_le_two''
          ((negDist n q).recordComm e * ((negDist n q).condDiff k * g))
          (((negDist n q).condDiff k * (negDist n q).recordComm e
            - (negDist n q).recordComm e * (negDist n q).condDiff k) * g))
          (mul_nonneg hc0 hc0)
    _ ≤ 4 * (2 * jNormSq ((negDist n q).recordComm e
            * ((negDist n q).condDiff k * g))
          + 2 * jNormSq (((negDist n q).condDiff k * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff k) * g)) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ ≤ 4 * (2 * (4 * q.p * jNormSq ((negDist n q).condDiff k * g))
          + 2 * (4 * q.p ^ 2 * jNormSq g)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
          (mul_le_mul_of_nonneg_left hC (by norm_num))
    _ = 32 * q.p * jNormSq ((negDist n q).condDiff k * g)
        + 32 * q.p ^ 2 * jNormSq g := by ring

/-- **eq:sources, order two**: for a real scalar `0 ≤ c ≤ 2` and slots `i, j, e` pairwise
distinct, `‖D_j (D_i (c • K_e g))‖² ≤ 64 p ‖D_j (D_i g)‖² + 64 p² (‖D_i g‖² + ‖D_j g‖²)
+ 256 p³ ‖g‖²` on every finite workspace. -/
theorem jNormSq_condDiff_condDiff_smul_recordComm_le {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    {i j e : Fin n × Fin n} (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e)
    (g : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
        * (((c : ℝ) : ℂ) • ((negDist n q).recordComm e * g))))
      ≤ 64 * q.p * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
        + 64 * q.p ^ 2 * (jNormSq ((negDist n q).condDiff i * g)
            + jNormSq ((negDist n q).condDiff j * g))
        + 256 * q.p ^ 3 * jNormSq g := by
  have hK : jNormSq ((negDist n q).recordComm e
      * ((negDist n q).condDiff j * ((negDist n q).condDiff i * g)))
      ≤ 4 * q.p * jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * g)) :=
    jNormSq_recordComm_mul_le (negCB n q) e
      ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
  have hCj : jNormSq (((negDist n q).condDiff j * (negDist n q).recordComm e
      - (negDist n q).recordComm e * (negDist n q).condDiff j)
      * ((negDist n q).condDiff i * g))
      ≤ 4 * q.p ^ 2 * jNormSq ((negDist n q).condDiff i * g) :=
    jNormSq_condDiff_comm_recordComm_le (negCB n q) hje
      ((negDist n q).condDiff i * g)
  have hCi : jNormSq (((negDist n q).condDiff i * (negDist n q).recordComm e
      - (negDist n q).recordComm e * (negDist n q).condDiff i)
      * ((negDist n q).condDiff j * g))
      ≤ 4 * q.p ^ 2 * jNormSq ((negDist n q).condDiff j * g) :=
    jNormSq_condDiff_comm_recordComm_le (negCB n q) hie
      ((negDist n q).condDiff j * g)
  have hD : jNormSq (((negDist n q).condDiff j * ((negDist n q).condDiff i
      * (negDist n q).recordComm e
    - (negDist n q).recordComm e * (negDist n q).condDiff i)
    - ((negDist n q).condDiff i * (negDist n q).recordComm e
        - (negDist n q).recordComm e * (negDist n q).condDiff i)
      * (negDist n q).condDiff j) * g)
      ≤ 16 * q.p ^ 3 * jNormSq g :=
    jNormSq_condDiff_comm_recordComm_comm_le (negCB n q) hij hie hje g
  have h1 : c * c ≤ 4 := by nlinarith
  have hnn1 : 0 ≤ jNormSq ((negDist n q).recordComm e
      * ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))) := jNormSq_nonneg _
  have hnn2 : 0 ≤ jNormSq (((negDist n q).condDiff j * (negDist n q).recordComm e
      - (negDist n q).recordComm e * (negDist n q).condDiff j)
      * ((negDist n q).condDiff i * g)) := jNormSq_nonneg _
  have hnn3 : 0 ≤ jNormSq (((negDist n q).condDiff i * (negDist n q).recordComm e
      - (negDist n q).recordComm e * (negDist n q).condDiff i)
      * ((negDist n q).condDiff j * g)) := jNormSq_nonneg _
  have hnn4 : 0 ≤ jNormSq (((negDist n q).condDiff j * ((negDist n q).condDiff i
      * (negDist n q).recordComm e
    - (negDist n q).recordComm e * (negDist n q).condDiff i)
    - ((negDist n q).condDiff i * (negDist n q).recordComm e
        - (negDist n q).recordComm e * (negDist n q).condDiff i)
      * (negDist n q).condDiff j) * g) := jNormSq_nonneg _
  calc jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
          * (((c : ℝ) : ℂ) • ((negDist n q).recordComm e * g))))
      = c * c * jNormSq ((negDist n q).recordComm e
            * ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
          + (((negDist n q).condDiff j * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff j)
            * ((negDist n q).condDiff i * g))
          + (((negDist n q).condDiff i * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff i)
            * ((negDist n q).condDiff j * g))
          + (((negDist n q).condDiff j * ((negDist n q).condDiff i
                * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff i)
            - ((negDist n q).condDiff i * (negDist n q).recordComm e
                - (negDist n q).recordComm e * (negDist n q).condDiff i)
              * (negDist n q).condDiff j) * g)) := by
        rw [Matrix.mul_smul, Matrix.mul_smul, jNormSq_smul, Complex.normSq_ofReal,
          condDiff_condDiff_recordComm_eq]
    _ ≤ c * c * (4 * jNormSq ((negDist n q).recordComm e
            * ((negDist n q).condDiff j * ((negDist n q).condDiff i * g)))
          + 4 * jNormSq (((negDist n q).condDiff j * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff j)
            * ((negDist n q).condDiff i * g))
          + 4 * jNormSq (((negDist n q).condDiff i * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff i)
            * ((negDist n q).condDiff j * g))
          + 4 * jNormSq (((negDist n q).condDiff j * ((negDist n q).condDiff i
                * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff i)
            - ((negDist n q).condDiff i * (negDist n q).recordComm e
                - (negDist n q).recordComm e * (negDist n q).condDiff i)
              * (negDist n q).condDiff j) * g)) :=
        mul_le_mul_of_nonneg_left (jNormSq_add_four_le _ _ _ _)
          (mul_nonneg hc0 hc0)
    _ ≤ 4 * (4 * jNormSq ((negDist n q).recordComm e
            * ((negDist n q).condDiff j * ((negDist n q).condDiff i * g)))
          + 4 * jNormSq (((negDist n q).condDiff j * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff j)
            * ((negDist n q).condDiff i * g))
          + 4 * jNormSq (((negDist n q).condDiff i * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff i)
            * ((negDist n q).condDiff j * g))
          + 4 * jNormSq (((negDist n q).condDiff j * ((negDist n q).condDiff i
                * (negDist n q).recordComm e
              - (negDist n q).recordComm e * (negDist n q).condDiff i)
            - ((negDist n q).condDiff i * (negDist n q).recordComm e
                - (negDist n q).recordComm e * (negDist n q).condDiff i)
              * (negDist n q).condDiff j) * g)) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ ≤ 4 * (4 * (4 * q.p * jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * g)))
          + 4 * (4 * q.p ^ 2 * jNormSq ((negDist n q).condDiff i * g))
          + 4 * (4 * q.p ^ 2 * jNormSq ((negDist n q).condDiff j * g))
          + 4 * (16 * q.p ^ 3 * jNormSq g)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact mul_le_mul_of_nonneg_left hK (by norm_num)
        · exact mul_le_mul_of_nonneg_left hCj (by norm_num)
        · exact mul_le_mul_of_nonneg_left hCi (by norm_num)
        · exact mul_le_mul_of_nonneg_left hD (by norm_num)
    _ = 64 * q.p * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
        + 64 * q.p ^ 2 * (jNormSq ((negDist n q).condDiff i * g)
            + jNormSq ((negDist n q).condDiff j * g))
        + 256 * q.p ^ 3 * jNormSq g := by ring

/-! ## Family sums of the source bounds -/

section Family

variable {R : ℝ} {B : Finset (Fin n × Fin n)}
  {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
  {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}

/-- **eq:sources, order zero, family sum**: the squared norms of the query source over an
arbitrary family of blocks are at most `16 p` times the squared norms of the smoothed
vectors. -/
theorem sum_jNormSq_querySource_family_le (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq (querySource n q R (C i j) e f)
      ≤ 16 * q.p * ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectSmooth n q R (C i j) f) := by
  simp only [querySource, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    jNormSq_smul_recordComm_le (hC_nonneg (C i j) e) (hC_le_two (C i j) e) e
      (rectSmooth n q R (C i j) f)

/-- **eq:sources, order one, family sum, first slot**: if no first slot equals `e`, the
first-slot conditional differences of the query source satisfy the order-one bound. -/
theorem sum_jNormSq_condDiff_querySource_first_family_le {e : Fin n × Fin n}
    (hie : ∀ i ∈ B, i ≠ e) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i,
        jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
      ≤ 32 * q.p * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
        + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) := by
  simp only [querySource, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ =>
    jNormSq_condDiff_smul_recordComm_le (hC_nonneg (C i j) e) (hC_le_two (C i j) e) (hie i hi)
      (rectSmooth n q R (C i j) f)

/-- **eq:sources, order one, family sum, second slot**: if no second slot equals `e`, the
second-slot conditional differences of the query source satisfy the order-one bound. -/
theorem sum_jNormSq_condDiff_querySource_second_family_le {e : Fin n × Fin n}
    (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i,
        jNormSq ((negDist n q).condDiff j * querySource n q R (C i j) e f)
      ≤ 32 * q.p * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
        + 32 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) := by
  simp only [querySource, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    jNormSq_condDiff_smul_recordComm_le (hC_nonneg (C i j) e) (hC_le_two (C i j) e) (hje i hi j hj)
      (rectSmooth n q R (C i j) f)

/-- **eq:sources, order two, family sum**: if the slots `i, j` are distinct and different
from `e` throughout the family, the second-slot-outer conditional differences of the query
source satisfy the order-two bound. -/
theorem sum_jNormSq_condDiff_condDiff_querySource_family_le {e : Fin n × Fin n}
    (hij : ∀ i ∈ B, ∀ j ∈ S i, j ≠ i) (hie : ∀ i ∈ B, i ≠ e)
    (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * querySource n q R (C i j) e f))
      ≤ 64 * q.p * ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))
        + 64 * q.p ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq ((negDist n q).condDiff i
                * rectSmooth n q R (C i j) f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
        + 256 * q.p ^ 3 * ∑ i ∈ B, ∑ j ∈ S i,
            jNormSq (rectSmooth n q R (C i j) f) := by
  simp only [querySource, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    jNormSq_condDiff_condDiff_smul_recordComm_le (hC_nonneg (C i j) e) (hC_le_two (C i j) e)
      (Ne.symm (hij i hi j hj)) (hie i hi) (hje i hi j hj) (rectSmooth n q R (C i j) f)

end Family

end QuantumQueryProblems.FourCycle.Improved
