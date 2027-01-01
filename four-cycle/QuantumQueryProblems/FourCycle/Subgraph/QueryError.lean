import QuantumQueryProblems.FourCycle.Subgraph.Smoothing

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the query error

Milestone S4 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, third part: the analogue of
Proposition 17′ of the `13/12` plan (milestone Q6, `Quadratic.QueryError`) for the copies of a
pattern `H` in an abstract host `T`. The query error of a copy is
`q_C = [Qₑ, F_C] f = Qₑ F_C f − F_C Qₑ f` (`queryErr T hE q R e f C`), with `Qₑ` the phase query
at the slot `e` (`readPhase`) and `F_C = copyAvg T hE q R C`. By [CGZ, (4.15)]
(`FinDist.phaseOp_comm_resolvent`), `q_C = (h_C(e)/R) F_C Kₑ F_C f` with `Kₑ = [Dₑ, Qₑ]`
(`FinDist.recordComm`) and `h_C(e) = vertWeight V(C) e ∈ [0, 2]` (`queryErr_eq`).

**Notation and hypotheses** as in `Subgraph.Smoothing`: the family sums `P₀², P₁², P₂²`, `E₀`,
`E₁` over an admissible family `𝒥`, `N = ‖f‖²`, `I = ‖f‖∞²`, the star hypotheses
`StarHyp T hE q w G b d` with `1 ≤ n ≤ w`, and where used `R ≥ 1`, `R² ≥ 12`, `(np)² ≤ R³`.
Proposition 17′ assumes `i, j ≠ e` for every triple, which holds for the labelled families of
`Subgraph.Families` (`labFamily_ne`).

## Main results

* **The query error** `queryErr` and `queryErr_eq`; `queryErr_eq_zero_of_weight` (`q_C = 0` when
  no endpoint of `e` is a vertex of `C`).
* **The source, [Ta, (41)]** (`famNormSq_recordComm_le`, `famDiffSq_recordComm_le`,
  `famMixSq_recordComm_le`): `P₀(Kₑ y)² ≤ 4p P₀(y)²`; for `i, j ≠ e`,
  `P₁(Kₑ y)² ≤ 8p P₁(y)² + 16p² P₀(y)²` and
  `P₂(Kₑ y)² ≤ 16p P₂(y)² + 16p² P₁(y)² + 64p³ P₀(y)²`; for the smoothed source
  `k_C = Kₑ F_C f` (`famNormSq_recordComm_smoothed_le`, `famDiffSq_recordComm_smoothed_le`,
  `famMixSq_recordComm_smoothed_le`): `P₀(k)² ≤ 4pn² N`,
  `P₁(k)² ≤ (208 pnR + 16 p²n²) N + 4160 p w⁴ b I`,
  `P₂(k)² ≤ (32000 pR² + 416 p²nR + 64 p³n²) N + (1920000 p + 8320 p²) w⁴ b I`.
* **The inputs of the moving rule by contraction** (`F_C ⪯ 1`):
  `sum_re_jInner_copyAvg_le_famDiffSq` and `sum_jNormSq_copyAvg_le_famMixSq`.
* **Proposition 17′ for copies**, for an admissible family with `i, j ≠ e`:
  `famNormSq_queryErr_le` (`P₀(q)² ≤ (16 pn²/R²) N`); `famDiffSq_queryErr_le`
  (`P₁(q)² ≤ (3328 pn/R + 288 p²n²/R²) N + 42000 w⁴ b I`); `famMixSq_queryErr_le`
  (`P₂(q)² ≤ (520000 p + 160000 p²n/R + 24000 p³n²/R²) N + 2·10⁷ w⁴ b I`). These are the
  constants of Q6 with `n⁴` replaced by `w⁴`.

## Proofs

As in Q6: `q_C = (h_C(e)/R) y_C` with `y_C = F_C k_C`, so `P_r(q)² ≤ (4/R²) P_r(y)²`, and the
summed moving rule of `Subgraph.Smoothing` applies to the inputs `z_C = k_C` with `X = 4I`
(`‖Kₑ g‖∞ ≤ 2‖g‖∞`, `‖F_C f‖∞ ≤ ‖f‖∞`). The rule's inputs `B₁(k) ≤ P₁(k)²`, `B₂(k) ≤ P₂(k)²` and
`P₀(k)²` are bounded by the source bounds, which use [Ta, (20)]
(`condDiff_comm_condDiff_comm_recordComm_sq_le`) for the mixed term. The moving-rule constants
of `Subgraph.Smoothing` (`32`, `4`, `9600`) are smaller than those of Q5 (`512`, `64`, `60000`),
so the constants of Q6 hold with room to spare.

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). The query error
and its bounds are stated in the namespace `Extra` for the law with an extra forbidden family `Fc`.
The names above are the case `Fc = ∅`, made by `empty_family` (`Subgraph.ExtraFamily`), with the
statements they had before. `sq_weight_div_le` does not depend on the law.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Quadratic (energy InteractionBound jNormSq_add_le_two
  condDiff_comm_condDiff_comm_recordComm_sq_le)
open scoped Matrix MatrixOrder ComplexOrder

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {A : Type} [Fintype A] [DecidableEq A]

/-! ## The star weights -/

section Weights

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {R : ℝ}

/-- `(h_C(e)/R)² ≤ 4/R²`, as `0 ≤ h_C(e) ≤ 2`. -/
theorem sq_weight_div_le (hR : 0 < R) (C : T.Copy H) (e : ι) :
    (T.vertWeight (T.verts C.1) e / R) ^ 2 ≤ 4 / R ^ 2 := by
  have h0 := T.vertWeight_nonneg (T.verts C.1) e
  have h2 := T.vertWeight_le_two (T.verts C.1) e
  rw [div_pow]
  gcongr
  nlinarith

end Weights

/-! ## The query error -/

namespace Extra

section QueryErr

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The query error of a copy**: `q_C = [Qₑ, F_C] f = Qₑ F_C f − F_C Qₑ f`, with `Qₑ` the phase
query at the slot `e`. Applied to it, the local map gives `P_C q_C`, the second term of the
per-copy discrepancy (45). -/
noncomputable def queryErr (R : ℝ) (e : ι) (f : JVec (negDist T H hE Fc q).Supp A) (C : T.Copy H) :
    JVec (negDist T H hE Fc q).Supp A :=
  (readPhase (fun x : (negDist T H hE Fc q).Supp => x.1) e * copyAvg T hE Fc q R C
    - copyAvg T hE Fc q R C * readPhase (fun x : (negDist T H hE Fc q).Supp => x.1) e) * f

variable {T hE Fc q}

/-- **The commutator with the query** ([CGZ, (4.15)]): `[Qₑ, F_C] = (h_C(e)/R) F_C Kₑ F_C`. -/
theorem copyAvg_phase_comm {R : ℝ} (hR : 0 < R) (C : T.Copy H) (e : ι) :
    readPhase (fun x : (negDist T H hE Fc q).Supp => x.1) e * copyAvg T hE Fc q R C
        - copyAvg T hE Fc q R C * readPhase (fun x : (negDist T H hE Fc q).Supp => x.1) e
      = ((T.vertWeight (T.verts C.1) e / R : ℝ) : ℂ) •
          (copyAvg T hE Fc q R C * (negDist T H hE Fc q).recordComm e * copyAvg T hE Fc q R C) :=
  (negDist T H hE Fc q).phaseOp_comm_resolvent hR (T.vertWeight_nonneg _) e

/-- **The query error through the source**: for `R > 0`, `q_C = (h_C(e)/R) F_C Kₑ F_C f`. -/
theorem queryErr_eq {R : ℝ} (hR : 0 < R) (e : ι) (f : JVec (negDist T H hE Fc q).Supp A)
    (C : T.Copy H) :
    queryErr T hE Fc q R e f C = ((T.vertWeight (T.verts C.1) e / R : ℝ) : ℂ) •
      (copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
          (copyAvg T hE Fc q R C * f))) := by
  rw [queryErr, copyAvg_phase_comm hR C e, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **No error away from the query**: if no endpoint of `e` is a vertex of `C`, then `q_C = 0`. -/
theorem queryErr_eq_zero_of_weight {R : ℝ} (hR : 0 < R) {e : ι}
    (f : JVec (negDist T H hE Fc q).Supp A)
    {C : T.Copy H} (h : T.vertWeight (T.verts C.1) e = 0) : queryErr T hE Fc q R e f C = 0 := by
  rw [queryErr_eq hR, h, zero_div, Complex.ofReal_zero, zero_smul]

end QueryErr

/-! ## Helpers -/

section Helpers

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {R : ℝ}

/-- Scaling by real factors with `a_C² ≤ c`: `P₀(a y)² ≤ c P₀(y)²`. -/
theorem famNormSq_smul_le (J : AdmFamily T H) (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A)
    {a : T.Copy H → ℝ} {c : ℝ} (ha : ∀ C, a C ^ 2 ≤ c) :
    famNormSq hE Fc q J (fun C => ((a C : ℝ) : ℂ) • y C) ≤ c * famNormSq hE Fc q J y := by
  unfold famNormSq
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [jNormSq_smul, Complex.normSq_ofReal, ← sq]
  exact mul_le_mul_of_nonneg_right (ha t.1) (jNormSq_nonneg _)

/-- Scaling by real factors with `a_C² ≤ c`: `P₁(a y)² ≤ c P₁(y)²`. -/
theorem famDiffSq_smul_le (J : AdmFamily T H) (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A)
    {a : T.Copy H → ℝ} {c : ℝ} (ha : ∀ C, a C ^ 2 ≤ c) :
    famDiffSq hE Fc q J (fun C => ((a C : ℝ) : ℂ) • y C) ≤ c * famDiffSq hE Fc q J y := by
  unfold famDiffSq
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, jNormSq_smul, jNormSq_smul, Complex.normSq_ofReal, ← sq,
    mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (ha t.1) (jNormSq_nonneg _))
    (mul_le_mul_of_nonneg_right (ha t.1) (jNormSq_nonneg _))

/-- Scaling by real factors with `a_C² ≤ c`: `P₂(a y)² ≤ c P₂(y)²`. -/
theorem famMixSq_smul_le (J : AdmFamily T H) (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A)
    {a : T.Copy H → ℝ} {c : ℝ} (ha : ∀ C, a C ^ 2 ≤ c) :
    famMixSq hE Fc q J (fun C => ((a C : ℝ) : ℂ) • y C) ≤ c * famMixSq hE Fc q J y := by
  unfold famMixSq
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, jNormSq_smul, Complex.normSq_ofReal, ← sq]
  exact mul_le_mul_of_nonneg_right (ha t.1) (jNormSq_nonneg _)

/-- `‖(a + b) + (c + d)‖² ≤ 4(‖a‖² + ‖b‖² + ‖c‖² + ‖d‖²)`. -/
private lemma jNormSq_add_add_le_four {X : Type} [Fintype X] [DecidableEq X] (a b c d : JVec X A) :
    jNormSq ((a + b) + (c + d))
      ≤ 4 * (jNormSq a + jNormSq b + jNormSq c + jNormSq d) := by
  have h1 := jNormSq_add_le_two (a + b) (c + d)
  have h2 := jNormSq_add_le_two a b
  have h3 := jNormSq_add_le_two c d
  linarith

/-- `DᵢK g = K Dᵢ g + [Dᵢ, K] g`. -/
private lemma condDiff_mul_split {X : Type} [Fintype X] [DecidableEq X] (Di K : Matrix X X ℂ)
    (g : JVec X A) : Di * (K * g) = K * (Di * g) + (Di * K - K * Di) * g := by
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

/-- `DⱼDᵢK g = K DⱼDᵢ g + [Dⱼ, K] Dᵢ g + [Dᵢ, K] Dⱼ g + [Dⱼ, [Dᵢ, K]] g` ([Ta, p. 16]). -/
private lemma condDiff_condDiff_mul_split {X : Type} [Fintype X] [DecidableEq X]
    (Di Dj K : Matrix X X ℂ) (g : JVec X A) :
    Dj * (Di * (K * g))
      = (K * (Dj * (Di * g)) + (Dj * K - K * Dj) * (Di * g))
        + ((Di * K - K * Di) * (Dj * g)
          + (Dj * (Di * K - K * Di) - (Di * K - K * Di) * Dj) * g) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- `Re⟨g, F_C g⟩ ≤ ‖g‖²`, as `F_C ⪯ 1` (`resolvent_le_one`). -/
theorem re_jInner_copyAvg_le (hR : 0 < R) (C : T.Copy H) (g : JVec (negDist T H hE Fc q).Supp A) :
    (jInner g (copyAvg T hE Fc q R C * g)).re ≤ jNormSq g := by
  have h : (jInner g (copyAvg T hE Fc q R C * g)).re
      ≤ (jInner g ((1 : Matrix (negDist T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ) * g)).re :=
    jInner_le_of_le (resolvent_le_one hR (FinDist.varOp_posSemidef (ρ := negDist T H hE Fc q)
      (T.vertWeight_nonneg _))) g
  rwa [Matrix.one_mul, jInner_self, Complex.ofReal_re] at h

/-- `‖Kₑ F_C f‖∞² ≤ 4 ‖f‖∞²`. -/
theorem infNormSq_recordComm_copyAvg_le (hR : 0 < R) (e : ι) (f : JVec (negDist T H hE Fc q).Supp A)
    (C : T.Copy H) :
    (negDist T H hE Fc q).infNormSq ((negDist T H hE Fc q).recordComm e *
        (copyAvg T hE Fc q R C * f))
      ≤ 4 * (negDist T H hE Fc q).infNormSq f := by
  have h1 := (subCB T H hE Fc q).infNormSq_recordComm_mul_le e (copyAvg T hE Fc q R C * f)
  have h2 := infNormSq_copyAvg_mul_le hR C f
  change (negDist T H hE Fc q).infNormSq ((negDist T H hE Fc q).recordComm e *
      (copyAvg T hE Fc q R C * f))
      ≤ 4 * (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R C * f) at h1
  linarith

end Helpers

/-! ## The source ([Ta, (41)]) -/

section Source

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop}
  [DecidablePred G] {b d R : ℝ}

/-- `‖Kₑ g‖² ≤ 4p ‖g‖²` ([CGZ, (4.14)]). -/
private lemma jNormSq_recordComm_le_four (e : ι) (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq ((negDist T H hE Fc q).recordComm e * g) ≤ 4 * q.p * jNormSq g :=
  jNormSq_mul_le_smul ((subCB T H hE Fc q).recordComm_sq_le e) g

/-- `‖[Dᵢ, Kₑ] g‖² ≤ 4p² ‖g‖²` for `i ≠ e` ([CGZ, (5.33)]). -/
private lemma jNormSq_comm_recordComm_le {i e : ι} (hie : i ≠ e)
    (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (((negDist T H hE Fc q).condDiff i * (negDist T H hE Fc q).recordComm e
        - (negDist T H hE Fc q).recordComm e * (negDist T H hE Fc q).condDiff i) * g)
      ≤ 4 * q.p ^ 2 * jNormSq g :=
  jNormSq_mul_le_smul ((subCB T H hE Fc q).condDiff_comm_recordComm_sq_le hie) g

/-- `‖[Dⱼ, [Dᵢ, Kₑ]] g‖² ≤ 16p³ ‖g‖²` for pairwise distinct `e, i, j` ([Ta, (20)]). -/
private lemma jNormSq_comm_comm_recordComm_le {e i j : ι} (hie : i ≠ e) (hje : j ≠ e)
    (hji : j ≠ i) (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (((negDist T H hE Fc q).condDiff j * ((negDist T H hE Fc q).condDiff i
            * (negDist T H hE Fc q).recordComm e
          - (negDist T H hE Fc q).recordComm e * (negDist T H hE Fc q).condDiff i)
        - ((negDist T H hE Fc q).condDiff i * (negDist T H hE Fc q).recordComm e
          - (negDist T H hE Fc q).recordComm e * (negDist T H hE Fc q).condDiff i)
          * (negDist T H hE Fc q).condDiff j) * g)
      ≤ 16 * q.p ^ 3 * jNormSq g :=
  jNormSq_mul_le_smul
    (condDiff_comm_condDiff_comm_recordComm_sq_le (μ := subCB T H hE Fc q) hie hje hji) g

/-- One difference: `‖DᵢKₑ g‖² ≤ 8p ‖Dᵢg‖² + 8p² ‖g‖²` for `i ≠ e`. -/
private lemma jNormSq_condDiff_recordComm_mul_le {i e : ι} (hie : i ≠ e)
    (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq ((negDist T H hE Fc q).condDiff i * ((negDist T H hE Fc q).recordComm e * g))
      ≤ 8 * q.p * jNormSq ((negDist T H hE Fc q).condDiff i * g) + 8 * q.p ^ 2 * jNormSq g := by
  rw [condDiff_mul_split]
  have h1 := jNormSq_add_le_two ((negDist T H hE Fc q).recordComm e
    * ((negDist T H hE Fc q).condDiff i * g))
    (((negDist T H hE Fc q).condDiff i * (negDist T H hE Fc q).recordComm e
      - (negDist T H hE Fc q).recordComm e * (negDist T H hE Fc q).condDiff i) * g)
  have h2 := jNormSq_recordComm_le_four e ((negDist T H hE Fc q).condDiff i * g)
  have h3 := jNormSq_comm_recordComm_le hie g
  linarith

/-- Two differences: for pairwise distinct `e, i, j`,
`‖DⱼDᵢKₑ g‖² ≤ 16p ‖DⱼDᵢg‖² + 16p² (‖Dᵢg‖² + ‖Dⱼg‖²) + 64p³ ‖g‖²`. -/
private lemma jNormSq_condDiff_condDiff_recordComm_mul_le {e i j : ι}
    (hie : i ≠ e) (hje : j ≠ e) (hji : j ≠ i) (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq ((negDist T H hE Fc q).condDiff j
        * ((negDist T H hE Fc q).condDiff i * ((negDist T H hE Fc q).recordComm e * g)))
      ≤ 16 * q.p * jNormSq ((negDist T H hE Fc q).condDiff j *
          ((negDist T H hE Fc q).condDiff i * g))
        + 16 * q.p ^ 2 * (jNormSq ((negDist T H hE Fc q).condDiff i * g)
          + jNormSq ((negDist T H hE Fc q).condDiff j * g))
        + 64 * q.p ^ 3 * jNormSq g := by
  rw [condDiff_condDiff_mul_split]
  refine (jNormSq_add_add_le_four _ _ _ _).trans ?_
  have ha := jNormSq_recordComm_le_four e
    ((negDist T H hE Fc q).condDiff j * ((negDist T H hE Fc q).condDiff i * g))
  have hb := jNormSq_comm_recordComm_le hje ((negDist T H hE Fc q).condDiff i * g)
  have hc := jNormSq_comm_recordComm_le hie ((negDist T H hE Fc q).condDiff j * g)
  have hd := jNormSq_comm_comm_recordComm_le hie hje hji g
  linarith

/-- **[Ta, (41)], order zero**: `P₀(Kₑ y)² ≤ 4p P₀(y)²`. -/
theorem famNormSq_recordComm_le (J : AdmFamily T H) (e : ι)
    (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    famNormSq hE Fc q J (fun C => (negDist T H hE Fc q).recordComm e * y C)
      ≤ 4 * q.p * famNormSq hE Fc q J y := by
  unfold famNormSq
  rw [mul_sum]
  exact sum_le_sum fun t _ => jNormSq_recordComm_le_four e (y t.1)

/-- **[Ta, (41)], order one**: if `i, j ≠ e` for every triple,
`P₁(Kₑ y)² ≤ 8p P₁(y)² + 16p² P₀(y)²`. -/
theorem famDiffSq_recordComm_le (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
        (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    famDiffSq hE Fc q J (fun C => (negDist T H hE Fc q).recordComm e * y C)
      ≤ 8 * q.p * famDiffSq hE Fc q J y + 16 * q.p ^ 2 * famNormSq hE Fc q J y := by
  unfold famDiffSq famNormSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hi := jNormSq_condDiff_recordComm_mul_le (he t ht).1 (y t.1)
  have hj := jNormSq_condDiff_recordComm_mul_le (he t ht).2 (y t.1)
  linarith

/-- **[Ta, (41)], order two**: if `i, j ≠ e` for every triple,
`P₂(Kₑ y)² ≤ 16p P₂(y)² + 16p² P₁(y)² + 64p³ P₀(y)²`. -/
theorem famMixSq_recordComm_le (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
        (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    famMixSq hE Fc q J (fun C => (negDist T H hE Fc q).recordComm e * y C)
      ≤ 16 * q.p * famMixSq hE Fc q J y + 16 * q.p ^ 2 * famDiffSq hE Fc q J y
        + 64 * q.p ^ 3 * famNormSq hE Fc q J y := by
  unfold famMixSq famDiffSq famNormSq
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun t ht => jNormSq_condDiff_condDiff_recordComm_mul_le (he t ht).1
    (he t ht).2 (J.fst_ne_snd t ht).symm (y t.1)

/-- **The smoothed source, order zero**: `P₀(Kₑ F_C f)² ≤ 4pn² ‖f‖²`. -/
theorem famNormSq_recordComm_smoothed_le (hR : 0 < R) (J : AdmFamily T H) (e : ι)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famNormSq hE Fc q J (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
      ≤ 4 * q.p * n ^ 2 * jNormSq f := by
  have h := (famNormSq_recordComm_le J e (fun C => copyAvg T hE Fc q R C * f)).trans
    (mul_le_mul_of_nonneg_left (famNormSq_smoothed_le hR J f)
      (by have := q.pos; positivity : (0 : ℝ) ≤ 4 * q.p))
  linarith

/-- **The smoothed source, order one**: under `StarHyp` with `n ≤ w`, `R ≥ 1`, `(np)² ≤ R³` and
`i, j ≠ e` for every triple, `P₁(Kₑ F_C f)² ≤ (208 pnR + 16 p²n²) ‖f‖² + 4160 p w⁴ b ‖f‖∞²`. -/
theorem famDiffSq_recordComm_smoothed_le (hS : StarHyp T hE Fc q wmax G b d) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE Fc q).Supp A) :
    famDiffSq hE Fc q J (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
      ≤ (208 * q.p * n * R + 16 * q.p ^ 2 * n ^ 2) * jNormSq f
        + 4160 * q.p * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hk := famDiffSq_recordComm_le J he (fun C => copyAvg T hE Fc q R C * f)
  have hg1 := famDiffSq_smoothed_le hS hnw hR hnp J f
  have hg0 := famNormSq_smoothed_le hR0 J f
  have a1 := mul_le_mul_of_nonneg_left hg1 (by positivity : (0 : ℝ) ≤ 8 * q.p)
  have a2 := mul_le_mul_of_nonneg_left hg0 (by positivity : (0 : ℝ) ≤ 16 * q.p ^ 2)
  linarith

/-- **The smoothed source, order two**: under `StarHyp` with `1 ≤ n ≤ w`, `R ≥ 1`, `R² ≥ 12`,
`(np)² ≤ R³` and `i, j ≠ e` for every triple,
`P₂(Kₑ F_C f)² ≤ (32000 pR² + 416 p²nR + 64 p³n²) ‖f‖² + (1920000 p + 8320 p²) w⁴ b ‖f‖∞²`. -/
theorem famMixSq_recordComm_smoothed_le (hS : StarHyp T hE Fc q wmax G b d) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (J : AdmFamily T H) {e : ι} (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famMixSq hE Fc q J (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
      ≤ (32000 * q.p * R ^ 2 + 416 * q.p ^ 2 * n * R + 64 * q.p ^ 3 * n ^ 2) * jNormSq f
        + (1920000 * q.p + 8320 * q.p ^ 2) * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hk := famMixSq_recordComm_le J he (fun C => copyAvg T hE Fc q R C * f)
  have hg2 := famMixSq_smoothed_le hS hn hnw hR hR12 hnp J f
  have hg1 := famDiffSq_smoothed_le hS hnw hR hnp J f
  have hg0 := famNormSq_smoothed_le hR0 J f
  have a1 := mul_le_mul_of_nonneg_left hg2 (by positivity : (0 : ℝ) ≤ 16 * q.p)
  have a2 := mul_le_mul_of_nonneg_left hg1 (by positivity : (0 : ℝ) ≤ 16 * q.p ^ 2)
  have a3 := mul_le_mul_of_nonneg_left hg0 (by positivity : (0 : ℝ) ≤ 64 * q.p ^ 3)
  linarith

end Source

/-! ## The inputs of the moving rule by contraction -/

section Contraction

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {R : ℝ}

/-- **`B₁(z) ≤ P₁(z)²`** for `R > 0`, as `F_C ⪯ 1`. -/
theorem sum_re_jInner_copyAvg_le_famDiffSq (hR : 0 < R) (J : AdmFamily T H)
    (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    ∑ t ∈ J.triples, ((jInner ((negDist T H hE Fc q).condDiff t.2.1 * z t.1)
          (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.1 * z t.1))).re
        + (jInner ((negDist T H hE Fc q).condDiff t.2.2 * z t.1)
          (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.2 * z t.1))).re)
      ≤ famDiffSq hE Fc q J z :=
  sum_le_sum fun t _ => add_le_add (re_jInner_copyAvg_le hR t.1 _) (re_jInner_copyAvg_le hR t.1 _)

/-- **`B₂(z) ≤ P₂(z)²`** for `R > 0`, as `F_C` contracts. -/
theorem sum_jNormSq_copyAvg_le_famMixSq (hR : 0 < R) (J : AdmFamily T H)
    (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    ∑ t ∈ J.triples, jNormSq (copyAvg T hE Fc q R t.1
        * ((negDist T H hE Fc q).condDiff t.2.2 * ((negDist T H hE Fc q).condDiff t.2.1 * z t.1)))
      ≤ famMixSq hE Fc q J z :=
  sum_le_sum fun t _ => jNormSq_copyAvg_mul_le hR t.1 _

end Contraction

/-! ## The smoothed source, smoothed again -/

section SmoothedSource

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop}
  [DecidablePred G] {b d R : ℝ}

/-- `P₁(F_C Kₑ F_C f)²`, by the moving rule with the inputs `k_C = Kₑ F_C f` and `X = 4I`. -/
private lemma famDiffSq_y_le (hS : StarHyp T hE Fc q wmax G b d) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE Fc q).Supp A) :
    famDiffSq hE Fc q J
        (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
            (copyAvg T hE Fc q R C * f)))
      ≤ (832 * q.p * n * R + 72 * q.p ^ 2 * n ^ 2) * jNormSq f
        + (16640 * q.p + 2048) * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hK : 0 ≤ wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by positivity
  have hy := famDiffSq_copyAvg_le hS hnw hR J
    (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
    (by positivity : (0 : ℝ) ≤ 4 * (negDist T H hE Fc q).infNormSq f)
    (infNormSq_recordComm_copyAvg_le hR0 e f)
  have hB := sum_re_jInner_copyAvg_le_famDiffSq hR0 J
    (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
  beta_reduce at hy hB
  have c1 := famDiffSq_recordComm_smoothed_le hS hnw hR hnp J he f
  have c0 := famNormSq_recordComm_smoothed_le hR0 J e f
  -- `(2p/R) P₀(k)² ≤ 2p · 4pn² N`
  have a1 := mul_le_mul_of_nonneg_left c0 (by positivity : (0 : ℝ) ≤ 2 * q.p / R)
  have a2 : 2 * q.p / R * (4 * q.p * n ^ 2 * jNormSq f)
      ≤ 2 * q.p * (4 * q.p * n ^ 2 * jNormSq f) :=
    mul_le_mul_of_nonneg_right (div_le_self (by positivity) hR) (by positivity)
  have a3 : 32 * wmax ^ 4 * b * (4 * (negDist T H hE Fc q).infNormSq f)
      = 128 * (wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f) := by ring
  linarith

/-- `E₀(F_C Kₑ F_C f) ≤ pn²R ‖f‖²`. -/
private lemma famEnergy_y_le (hR : 0 < R) (J : AdmFamily T H) (e : ι)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famEnergy hE Fc q J
        (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
            (copyAvg T hE Fc q R C * f)))
      ≤ q.p * n ^ 2 * R * jNormSq f := by
  have h := famEnergy_copyAvg_le hR J
    (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
  have c0 := famNormSq_recordComm_smoothed_le hR J e f
  have a := mul_le_mul_of_nonneg_left c0 (by positivity : (0 : ℝ) ≤ R / 4)
  linarith

/-- The resolvent tail of the energy rule for `y_C = F_C k_C`:
`(1/(2R)) (P₁(y)²/4 + 2p E₀(y)) ≤ (104 pnR + 9 p²n² + p²n²R) ‖f‖² + (2080 p + 256) w⁴ b ‖f‖∞²`. -/
private lemma famDiffEnergy_y_tail_le (hS : StarHyp T hE Fc q wmax G b d) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE Fc q).Supp A) :
    1 / (2 * R) * (famDiffSq hE Fc q J
          (fun C => copyAvg T hE Fc q R C
            * ((negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))) / 4
        + 2 * q.p * famEnergy hE Fc q J
          (fun C => copyAvg T hE Fc q R C
            * ((negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))))
      ≤ (104 * q.p * n * R + 9 * q.p ^ 2 * n ^ 2 + q.p ^ 2 * n ^ 2 * R) * jNormSq f
        + (2080 * q.p + 256) * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hw0 : 0 ≤ wmax := (Nat.cast_nonneg n).trans hnw
  have hhalf : 1 / (2 * R) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hW0 : (0 : ℝ) ≤ ((832 * q.p * n * R + 72 * q.p ^ 2 * n ^ 2) * jNormSq f
          + (16640 * q.p + 2048) * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f) / 4
        + 2 * q.p * (q.p * n ^ 2 * R * jNormSq f) := by positivity
  have hu : (0 : ℝ) ≤ 1 / (2 * R) := by positivity
  have h2p : (0 : ℝ) ≤ 2 * q.p := by positivity
  have a3 := mul_le_mul_of_nonneg_right hhalf hW0
  have cP1 := famDiffSq_y_le hS hnw hR hnp J he f
  have cE0 := mul_le_mul_of_nonneg_left (famEnergy_y_le hR0 J e f) h2p
  have hW : famDiffSq hE Fc q J
        (fun C => copyAvg T hE Fc q R C
          * ((negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))) / 4
      + 2 * q.p * famEnergy hE Fc q J
        (fun C => copyAvg T hE Fc q R C
          * ((negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f)))
      ≤ ((832 * q.p * n * R + 72 * q.p ^ 2 * n ^ 2) * jNormSq f
          + (16640 * q.p + 2048) * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f) / 4
        + 2 * q.p * (q.p * n ^ 2 * R * jNormSq f) := by
    linarith
  have a2 := mul_le_mul_of_nonneg_left hW hu
  linarith

/-- `E₁(F_C Kₑ F_C f)`, by the moving rule with the inputs `k_C = Kₑ F_C f` and `X = 4I`. -/
private lemma famDiffEnergy_y_le (hS : StarHyp T hE Fc q wmax G b d) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE Fc q).Supp A) :
    famDiffEnergy hE Fc q J
        (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
            (copyAvg T hE Fc q R C * f)))
      ≤ (520 * q.p * n * R ^ 2 + 42 * q.p ^ 2 * n ^ 2 * R) * jNormSq f
        + (8320 * q.p * R + 2080 * q.p + 512) * wmax ^ 4 * b *
            (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hw0 : 0 ≤ wmax := (Nat.cast_nonneg n).trans hnw
  have hK : 0 ≤ wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by positivity
  have hRR : R ≤ R ^ 2 := le_self_pow₀ hR two_ne_zero
  have d1 := mul_le_mul_of_nonneg_left hRR (by positivity : (0 : ℝ) ≤ q.p * n * jNormSq f)
  have d2 := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ q.p ^ 2 * n ^ 2 * jNormSq f)
  have h2R : (0 : ℝ) ≤ 2 * R := by positivity
  have hE' := famDiffEnergy_copyAvg_le hS hnw hR J
    (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
    (by positivity : (0 : ℝ) ≤ 4 * (negDist T H hE Fc q).infNormSq f)
    (infNormSq_recordComm_copyAvg_le hR0 e f)
  have hB := sum_re_jInner_copyAvg_le_famDiffSq hR0 J
    (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
  beta_reduce at hE' hB
  have a1 := mul_le_mul_of_nonneg_left
    (hB.trans (famDiffSq_recordComm_smoothed_le hS hnw hR hnp J he f)) h2R
  have a2 := famDiffEnergy_y_tail_le hS hnw hR hnp J he f
  have a3 : 4 * wmax ^ 4 * b * (4 * (negDist T H hE Fc q).infNormSq f)
      = 16 * (wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f) := by ring
  linarith

/-- The remainder bracket of the mixed moving rule for `y_C = F_C k_C`:
`3p E₁(y) + 9p P₁(y)² + 36p² E₀(y) + 140p² P₀(k)²`. -/
private lemma bracket_y_le (hS : StarHyp T hE Fc q wmax G b d) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE Fc q).Supp A) :
    3 * q.p * famDiffEnergy hE Fc q J
        (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
            (copyAvg T hE Fc q R C * f)))
      + 9 * q.p * famDiffSq hE Fc q J
        (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
            (copyAvg T hE Fc q R C * f)))
      + 36 * q.p ^ 2 * famEnergy hE Fc q J
        (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
            (copyAvg T hE Fc q R C * f)))
      + 140 * q.p ^ 2 * famNormSq hE Fc q J
        (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
      ≤ (9048 * q.p ^ 2 * n * R ^ 2 + 1370 * q.p ^ 3 * n ^ 2 * R) * jNormSq f
        + (24960 * q.p ^ 2 * R + 156000 * q.p ^ 2 + 19968 * q.p) * wmax ^ 4 * b
          * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hRR : R ≤ R ^ 2 := le_self_pow₀ hR two_ne_zero
  have d1 := mul_le_mul_of_nonneg_left hRR (by positivity : (0 : ℝ) ≤ q.p ^ 2 * n * jNormSq f)
  have d2 := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ q.p ^ 3 * n ^ 2 * jNormSq f)
  have a1 := mul_le_mul_of_nonneg_left (famDiffEnergy_y_le hS hnw hR hnp J he f)
    (by positivity : (0 : ℝ) ≤ 3 * q.p)
  have a2 := mul_le_mul_of_nonneg_left (famDiffSq_y_le hS hnw hR hnp J he f)
    (by positivity : (0 : ℝ) ≤ 9 * q.p)
  have a3 := mul_le_mul_of_nonneg_left (famEnergy_y_le hR0 J e f)
    (by positivity : (0 : ℝ) ≤ 36 * q.p ^ 2)
  have a4 := mul_le_mul_of_nonneg_left (famNormSq_recordComm_smoothed_le hR0 J e f)
    (by positivity : (0 : ℝ) ≤ 140 * q.p ^ 2)
  linarith

/-- `P₂(F_C Kₑ F_C f)²`, by the mixed moving rule with the inputs `k_C = Kₑ F_C f` and
`X = 4I`. -/
private lemma famMixSq_y_le (hS : StarHyp T hE Fc q wmax G b d) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (J : AdmFamily T H) {e : ι} (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famMixSq hE Fc q J
        (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
            (copyAvg T hE Fc q R C * f)))
      ≤ (128000 * q.p * R ^ 2 + 37856 * q.p ^ 2 * n * R + 5736 * q.p ^ 3 * n ^ 2) * jNormSq f
        + (7759872 * q.p + 757120 * q.p ^ 2 + 240000) * wmax ^ 4 * b
          * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hw0 : 0 ≤ wmax := (Nat.cast_nonneg n).trans hnw
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hK : 0 ≤ wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by positivity
  have h4 : (0 : ℝ) ≤ 4 / R ^ 2 := by positivity
  have u1 := mul_le_mul_of_nonneg_right
    (div_le_self (by positivity : (0 : ℝ) ≤ q.p ^ 3 * n ^ 2) hR) hN0
  have u2 := mul_le_mul_of_nonneg_right (div_le_self (by positivity : (0 : ℝ) ≤ q.p ^ 2) hR) hK
  have u3 := mul_le_mul_of_nonneg_right (div_le_self (by positivity : (0 : ℝ) ≤ q.p ^ 2) hR2) hK
  have u4 := mul_le_mul_of_nonneg_right (div_le_self hp.le hR2) hK
  have v := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ q.p ^ 2 * n * jNormSq f)
  have hid : 4 / R ^ 2 * ((9048 * q.p ^ 2 * n * R ^ 2 + 1370 * q.p ^ 3 * n ^ 2 * R) * jNormSq f
        + (24960 * q.p ^ 2 * R + 156000 * q.p ^ 2 + 19968 * q.p) * wmax ^ 4 * b
          * (negDist T H hE Fc q).infNormSq f)
      = 36192 * q.p ^ 2 * n * jNormSq f + 5480 * (q.p ^ 3 * n ^ 2 / R * jNormSq f)
        + 99840 * (q.p ^ 2 / R * (wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f))
        + 624000 * (q.p ^ 2 / R ^ 2 * (wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f))
        + 79872 * (q.p / R ^ 2 * (wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f)) := by
    field_simp
    ring
  have hy := famMixSq_copyAvg_le hS hn hnw hR hR12 J
    (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
    (by positivity : (0 : ℝ) ≤ 4 * (negDist T H hE Fc q).infNormSq f)
    (infNormSq_recordComm_copyAvg_le hR0 e f)
  have hB := sum_jNormSq_copyAvg_le_famMixSq hR0 J
    (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
  beta_reduce at hy hB
  have c2 := famMixSq_recordComm_smoothed_le hS hn hnw hR hR12 hnp J he f
  have a1 := mul_le_mul_of_nonneg_left (bracket_y_le hS hnw hR hnp J he f) h4
  rw [hid] at a1
  have a3 : 9600 * wmax ^ 4 * b * (4 * (negDist T H hE Fc q).infNormSq f)
      = 38400 * (wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f) := by ring
  linarith

end SmoothedSource

/-! ## Proposition 17′ for copies -/

section QueryErrBounds

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop}
  [DecidablePred G] {b d R : ℝ}

/-- **Proposition 17′, order zero**: `P₀(q)² ≤ (16 pn²/R²) ‖f‖²` for `R > 0`. -/
theorem famNormSq_queryErr_le (hR : 0 < R) (J : AdmFamily T H) (e : ι)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famNormSq hE Fc q J (queryErr T hE Fc q R e f) ≤ 16 * q.p * n ^ 2 / R ^ 2 * jNormSq f := by
  rw [show queryErr T hE Fc q R e f = _ from funext (queryErr_eq hR e f)]
  have hs := famNormSq_smul_le J
    (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
        (copyAvg T hE Fc q R C * f)))
    (fun C => sq_weight_div_le hR C e)
  have hF := famNormSq_copyAvg_le hR J
    (fun C => (negDist T H hE Fc q).recordComm e * (copyAvg T hE Fc q R C * f))
  have c0 := famNormSq_recordComm_smoothed_le hR J e f
  have a := mul_le_mul_of_nonneg_left (hF.trans c0) (by positivity : (0 : ℝ) ≤ 4 / R ^ 2)
  refine hs.trans (a.trans_eq ?_)
  field_simp
  ring

/-- **Proposition 17′, order one**: under `StarHyp` with `n ≤ w`, `R ≥ 1`, `(np)² ≤ R³` and
`i, j ≠ e` for every triple, `P₁(q)² ≤ (3328 pn/R + 288 p²n²/R²) ‖f‖² + 42000 w⁴ b ‖f‖∞²`. -/
theorem famDiffSq_queryErr_le (hS : StarHyp T hE Fc q wmax G b d) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H) {e : ι}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist T H hE Fc q).Supp A) :
    famDiffSq hE Fc q J (queryErr T hE Fc q R e f)
      ≤ (3328 * q.p * n / R + 288 * q.p ^ 2 * n ^ 2 / R ^ 2) * jNormSq f
        + 42000 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hp2 := q.le_half
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hw0 : 0 ≤ wmax := (Nat.cast_nonneg n).trans hnw
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  rw [show queryErr T hE Fc q R e f = _ from funext (queryErr_eq hR0 e f)]
  have hs := famDiffSq_smul_le J
    (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
        (copyAvg T hE Fc q R C * f)))
    (fun C => sq_weight_div_le hR0 C e)
  have cP1 := famDiffSq_y_le hS hnw hR hnp J he f
  have a := mul_le_mul_of_nonneg_left cP1 (by positivity : (0 : ℝ) ≤ 4 / R ^ 2)
  refine hs.trans (a.trans ?_)
  have hid : 4 / R ^ 2 * ((832 * q.p * n * R + 72 * q.p ^ 2 * n ^ 2) * jNormSq f
        + (16640 * q.p + 2048) * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f)
      = (3328 * q.p * n / R + 288 * q.p ^ 2 * n ^ 2 / R ^ 2) * jNormSq f
        + (66560 * q.p + 8192) / R ^ 2 * (wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f) := by
    field_simp
    ring
  rw [hid]
  have hK : 0 ≤ wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by positivity
  have e1 : (66560 * q.p + 8192) / R ^ 2 ≤ 42000 :=
    (div_le_self (by positivity) hR2).trans (by linarith)
  have e2 := mul_le_mul_of_nonneg_right e1 hK
  linarith

/-- **Proposition 17′, order two**: under `StarHyp` with `1 ≤ n ≤ w`, `R ≥ 1`, `R² ≥ 12`,
`(np)² ≤ R³` and `i, j ≠ e` for every triple,
`P₂(q)² ≤ (520000 p + 160000 p²n/R + 24000 p³n²/R²) ‖f‖² + 2·10⁷ w⁴ b ‖f‖∞²`. -/
theorem famMixSq_queryErr_le (hS : StarHyp T hE Fc q wmax G b d) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (J : AdmFamily T H) {e : ι} (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famMixSq hE Fc q J (queryErr T hE Fc q R e f)
      ≤ (520000 * q.p + 160000 * q.p ^ 2 * n / R + 24000 * q.p ^ 3 * n ^ 2 / R ^ 2) * jNormSq f
        + 20000000 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by
    have := mul_le_mul hp2 hp2 hp.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [sq]
    linarith
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hw0 : 0 ≤ wmax := (Nat.cast_nonneg n).trans hnw
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hK : 0 ≤ wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by positivity
  have hcoef : 512000 * q.p + 151424 * q.p ^ 2 * n / R + 22944 * q.p ^ 3 * n ^ 2 / R ^ 2
      ≤ 520000 * q.p + 160000 * q.p ^ 2 * n / R + 24000 * q.p ^ 3 * n ^ 2 / R ^ 2 := by
    gcongr <;> norm_num
  have e1 : (31039488 * q.p + 3028480 * q.p ^ 2 + 960000) / R ^ 2 ≤ 20000000 :=
    (div_le_self (by positivity) hR2).trans (by linarith)
  have m := mul_le_mul_of_nonneg_right hcoef hN0
  have x := mul_le_mul_of_nonneg_right e1 hK
  rw [show queryErr T hE Fc q R e f = _ from funext (queryErr_eq hR0 e f)]
  have hs := famMixSq_smul_le J
    (fun C => copyAvg T hE Fc q R C * ((negDist T H hE Fc q).recordComm e *
        (copyAvg T hE Fc q R C * f)))
    (fun C => sq_weight_div_le hR0 C e)
  have a := mul_le_mul_of_nonneg_left (famMixSq_y_le hS hn hnw hR hR12 hnp J he f)
    (by positivity : (0 : ℝ) ≤ 4 / R ^ 2)
  refine hs.trans (a.trans ?_)
  have hid : 4 / R ^ 2 * ((128000 * q.p * R ^ 2 + 37856 * q.p ^ 2 * n * R
          + 5736 * q.p ^ 3 * n ^ 2) * jNormSq f
        + (7759872 * q.p + 757120 * q.p ^ 2 + 240000) * wmax ^ 4 * b
          * (negDist T H hE Fc q).infNormSq f)
      = (512000 * q.p + 151424 * q.p ^ 2 * n / R + 22944 * q.p ^ 3 * n ^ 2 / R ^ 2) * jNormSq f
        + (31039488 * q.p + 3028480 * q.p ^ 2 + 960000) / R ^ 2
          * (wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f) := by
    field_simp
    ring
  rw [hid]
  linarith

end QueryErrBounds

end Extra

empty_family queryErr copyAvg_phase_comm queryErr_eq queryErr_eq_zero_of_weight
  famNormSq_smul_le famDiffSq_smul_le famMixSq_smul_le re_jInner_copyAvg_le
  infNormSq_recordComm_copyAvg_le famNormSq_recordComm_le famDiffSq_recordComm_le
  famMixSq_recordComm_le famNormSq_recordComm_smoothed_le famDiffSq_recordComm_smoothed_le
  famMixSq_recordComm_smoothed_le sum_re_jInner_copyAvg_le_famDiffSq sum_jNormSq_copyAvg_le_famMixSq
  famNormSq_queryErr_le famDiffSq_queryErr_le famMixSq_queryErr_le

end QuantumQueryProblems.FourCycle.Subgraph
