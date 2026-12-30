import QuantumQueryProblems.FourCycle.Quadratic.Smoothing

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The query error ([Ta, Proposition 17], Route R)

[Ta] is The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle Detection*
(29 December 2026). This is milestone Q6 of `four-cycle/LOWER_BOUND_13_12_PLAN.md`. Under
Route R (Decision D1) the heat operator `S_C(T)` of [Ta] is replaced by the four-star average
`F_C = (I + H_C/R)⁻¹` (`rectAvg n q R C`), and Ta's query error `q_C(T) = [Qₑ, S_C(T)] f` of
[Ta, §7.3] by
`q_C = [Qₑ, F_C] f = Qₑ F_C f − F_C Qₑ f` (`queryErr n q R e f C`),
where `Qₑ` is the phase query at the slot `e` (`readPhase`). The interpolation map applied to
it, `T_C q_C`, is the second term of the per-rectangle discrepancy [Ta, (45)] (the same split as
`phaseComm_fiveMap_rectAvg` for the five-point map). By
[CGZ, (4.15)] (`rectAvg_phase_comm`), `q_C = (h_C(e)/R) F_C Kₑ F_C f` with `Kₑ = [Dₑ, Qₑ]`
(`FinDist.recordComm`), the resolvent form of [Ta, (39)] (`queryErr_eq`). So `q_C` is the
smoothed state `g_C = F_C f`, hit by `Kₑ`, smoothed again and scaled by `h_C(e)/R`, where
`0 ≤ h_C(e) ≤ 2`.

**Notation** as in `Quadratic.Smoothing`: `Dᵢ = (negDist n q).condDiff i`, an admissible family
`𝒥` (`AdmFamily`) with triples `(C, i, j)`, the sums `P₀(y)² = ∑_𝒥 ‖y_C‖²` (`famNormSq`),
`P₁(y)² = ∑_𝒥 (‖Dᵢ y_C‖² + ‖Dⱼ y_C‖²)` (`famDiffSq`) and `P₂(y)² = ∑_𝒥 ‖Dⱼ Dᵢ y_C‖²`
(`famMixSq`); `N = ‖f‖²`, `I = ‖f‖∞²`. Proposition 17 assumes `i, j ≠ e` for every triple.

**Hypotheses** as in `Quadratic.Smoothing`: `np ≥ 1`, `1000 n² p³ ≤ 1`, the tail `b` of
`max_w deg_x(w) > D`, and where used `1 ≤ R ≤ n`, `R² ≥ 12`, `(np)² ≤ R³`. Ta's remainders
`ξ` are explicit terms `c n⁴ b I`, and there is no normalization (28).

## Main results

* **The query error** `queryErr n q R e f C` and `queryErr_eq`.
* **The source, [Ta, (41)].** For any vectors `y_C` (`famNormSq_recordComm_le`,
  `famDiffSq_recordComm_le`, `famMixSq_recordComm_le`): `P₀(Kₑ y)² ≤ 4p P₀(y)²`; for `i, j ≠ e`,
  `P₁(Kₑ y)² ≤ 8p P₁(y)² + 16p² P₀(y)²`; for `i, j ≠ e` (and `i ≠ j`, as in every admissible
  family), `P₂(Kₑ y)² ≤ 16p P₂(y)² + 16p² P₁(y)² + 64p³ P₀(y)²`. They expand
  `DᵢKₑ = KₑDᵢ + [Dᵢ, Kₑ]` and `DⱼDᵢKₑ = KₑDⱼDᵢ + [Dⱼ, Kₑ]Dᵢ + [Dᵢ, Kₑ]Dⱼ + [Dⱼ, [Dᵢ, Kₑ]]`, with
  `‖Kₑ‖ ≤ 2√p`, `‖[Dᵢ, Kₑ]‖ ≤ 2p` (the library's `CondBern.recordComm_sq_le`,
  `CondBern.condDiff_comm_recordComm_sq_le`) and `‖[Dⱼ, [Dᵢ, Kₑ]]‖ ≤ 4p^{3/2}` ([Ta, (20)],
  `condDiff_comm_condDiff_comm_recordComm_sq_le`). This is the only use of (20), and the reason
  for the restriction `i, j ≠ e`. For the source `k_C = Kₑ F_C f` of the smoothed state, with
  Proposition 16′ (`famNormSq_recordComm_smoothed_le`, `famDiffSq_recordComm_smoothed_le`,
  `famMixSq_recordComm_smoothed_le`): `P₀(k)² ≤ 4pn² N`,
  `P₁(k)² ≤ (208 pnR + 16 p²n²) N + 4160 p n⁴ b I` and
  `P₂(k)² ≤ (32000 pR² + 416 p²nR + 64 p³n²) N + (1920000 p + 8320 p²) n⁴ b I`.
* **The inputs of the moving rule by contraction** (`F_C ⪯ 1`):
  `sum_re_jInner_rectAvg_le_famDiffSq` (`B₁(z) ≤ P₁(z)²`) and `sum_jNormSq_rectAvg_le_famMixSq`
  (`B₂(z) ≤ P₂(z)²`), for the sums `B₁`, `B₂` of the summed moving rule.
* **Proposition 17′, [Ta, (40)] at `t = T`**, for an admissible family with `i, j ≠ e`:
  `famNormSq_queryErr_le` (`R > 0`: `P₀(q)² ≤ (16 pn²/R²) N`); `famDiffSq_queryErr_le`
  (`R ≥ 1`, `(np)² ≤ R³`: `P₁(q)² ≤ (3328 pn/R + 288 p²n²/R²) N + 42000 n⁴ b I`); and
  `famMixSq_queryErr_le` (also `R ≤ n`, `R² ≥ 12`:
  `P₂(q)² ≤ (520000 p + 160000 p²n/R + 24000 p³n²/R²) N + 2·10⁷ n⁴ b I`). At `p = n^{-2/3}/100`
  (`pOf`) and `R = n^{1/4}` the main terms are `O(n^{5/6})`, `O(n^{1/6})` and `O(n^{-1/2})`
  times `N`, the powers of (40); the exceptional terms stay separate.

## Proofs

[Ta] proves (40) by differentiating `q_C(t)` in time ((39), (42)–(44), Table 1). Route R has no
time: write `q_C = (h_C(e)/R) y_C` with `y_C = F_C k_C`, so `P_r(q)² ≤ (4/R²) P_r(y)²`, and apply
the summed moving rule of `Quadratic.Smoothing` (`famDiffSq_rectAvg_le`,
`famDiffEnergy_rectAvg_le`, `famMixSq_rectAvg_le`, `famEnergy_rectAvg_le`) to the inputs
`z_C = k_C`, which depend on the rectangle, with `X = 4I` (`‖Kₑ g‖∞ ≤ 2‖g‖∞`, `‖F_C f‖∞ ≤ ‖f‖∞`).
The rule's inputs `B₁(k) ≤ P₁(k)²`, `B₂(k) ≤ P₂(k)²` and `P₀(k)²` are bounded by the source
bounds. The remainder of the mixed estimate, `(16/R⁴)(3p E₁(y) + 9p P₁(y)² + 36p² E₀(y) +
140p² P₀(k)²)`, has an `N` part of lower order (`O(p²n/R² + p³n²/R³)`, plan, Appendix B,
item 5), which is absorbed into the main monomials using `R ≥ 1` only. Its exceptional part,
`(16/R⁴)(24960p²R + 156000p² + 19968p) n⁴ b I` (from `bracket_y_le`), is not absorbed: it is
collected into the exceptional coefficient `2·10⁷`.
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A] {R b : ℝ}

/-! ## The query error -/

section QueryErr

variable (n q) in
/-- **The query error** of [Ta, §7.3] at `t = 1/R`: `q_C = [Qₑ, F_C] f = Qₑ F_C f − F_C Qₑ f`,
with `Qₑ` the phase query at the slot `e` and `F_C = rectAvg n q R C`. Applied to it, the
interpolation map gives `T_C q_C`, the second term of the per-rectangle discrepancy [Ta, (45)]
(the same split as `phaseComm_fiveMap_rectAvg` for the five-point map). -/
noncomputable def queryErr (R : ℝ) (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A)
    (C : Rect (Fin n) (Fin n)) : JVec (negDist n q).Supp A :=
  (readPhase (fun x : (negDist n q).Supp => x.1) e * rectAvg n q R C
    - rectAvg n q R C * readPhase (fun x : (negDist n q).Supp => x.1) e) * f

/-- **[Ta, (39)] for the resolvent** ([CGZ, (4.15)], `rectAvg_phase_comm`): for `R > 0`,
`q_C = (h_C(e)/R) F_C Kₑ F_C f`. -/
theorem queryErr_eq (hR : 0 < R) (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A)
    (C : Rect (Fin n) (Fin n)) :
    queryErr n q R e f C = ((hC C e / R : ℝ) : ℂ) •
      (rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f))) := by
  rw [queryErr, rectAvg_phase_comm hR C e, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]

end QueryErr

/-! ## Helpers -/

section Helpers

/-- `(h_C(e)/R)² ≤ 4/R²`, as `0 ≤ h_C(e) ≤ 2`. -/
private lemma sq_hC_div_le (hR : 0 < R) (C : Rect (Fin n) (Fin n)) (e : Fin n × Fin n) :
    (hC C e / R) ^ 2 ≤ 4 / R ^ 2 := by
  have h0 := hC_nonneg C e
  have h2 := hC_le_two C e
  rw [div_pow]
  gcongr
  nlinarith

/-- Scaling by real factors with `a_C² ≤ c`: `P₀(a y)² ≤ c P₀(y)²`. -/
private lemma famNormSq_smul_le (J : AdmFamily n)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) {a : Rect (Fin n) (Fin n) → ℝ}
    {c : ℝ} (ha : ∀ C, a C ^ 2 ≤ c) :
    famNormSq q J (fun C => ((a C : ℝ) : ℂ) • y C) ≤ c * famNormSq q J y := by
  unfold famNormSq
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [jNormSq_smul, Complex.normSq_ofReal, ← sq]
  exact mul_le_mul_of_nonneg_right (ha t.1) (jNormSq_nonneg _)

/-- Scaling by real factors with `a_C² ≤ c`: `P₁(a y)² ≤ c P₁(y)²`. -/
private lemma famDiffSq_smul_le (J : AdmFamily n)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) {a : Rect (Fin n) (Fin n) → ℝ}
    {c : ℝ} (ha : ∀ C, a C ^ 2 ≤ c) :
    famDiffSq q J (fun C => ((a C : ℝ) : ℂ) • y C) ≤ c * famDiffSq q J y := by
  unfold famDiffSq
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, jNormSq_smul, jNormSq_smul, Complex.normSq_ofReal, ← sq,
    mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (ha t.1) (jNormSq_nonneg _))
    (mul_le_mul_of_nonneg_right (ha t.1) (jNormSq_nonneg _))

/-- Scaling by real factors with `a_C² ≤ c`: `P₂(a y)² ≤ c P₂(y)²`. -/
private lemma famMixSq_smul_le (J : AdmFamily n)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) {a : Rect (Fin n) (Fin n) → ℝ}
    {c : ℝ} (ha : ∀ C, a C ^ 2 ≤ c) :
    famMixSq q J (fun C => ((a C : ℝ) : ℂ) • y C) ≤ c * famMixSq q J y := by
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
private lemma re_jInner_rectAvg_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (g : JVec (negDist n q).Supp A) : (jInner g (rectAvg n q R C * g)).re ≤ jNormSq g := by
  have h : (jInner g (rectAvg n q R C * g)).re
      ≤ (jInner g ((1 : Matrix (negDist n q).Supp (negDist n q).Supp ℂ) * g)).re :=
    jInner_le_of_le (resolvent_le_one hR (FinDist.varOp_posSemidef (ρ := negDist n q)
      (hC_nonneg C))) g
  rwa [Matrix.one_mul, jInner_self, Complex.ofReal_re] at h

/-- `‖Kₑ F_C f‖∞² ≤ 4 ‖f‖∞²`. -/
private lemma infNormSq_recordComm_rectAvg_le (hR : 0 < R) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) (C : Rect (Fin n) (Fin n)) :
    (negDist n q).infNormSq ((negDist n q).recordComm e * (rectAvg n q R C * f))
      ≤ 4 * (negDist n q).infNormSq f := by
  have h1 := (negCB n q).infNormSq_recordComm_mul_le e (rectAvg n q R C * f)
  have h2 := infNormSq_rectAvg_mul_le hR C f
  change (negDist n q).infNormSq ((negDist n q).recordComm e * (rectAvg n q R C * f))
      ≤ 4 * (negDist n q).infNormSq (rectAvg n q R C * f) at h1
  linarith

end Helpers

/-! ## The source ([Ta, (41)]) -/

section Source

/-- `‖Kₑ g‖² ≤ 4p ‖g‖²` ([CGZ, (4.14)]). -/
private lemma jNormSq_recordComm_le_four (e : Fin n × Fin n) (g : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).recordComm e * g) ≤ 4 * q.p * jNormSq g :=
  jNormSq_mul_le_smul ((negCB n q).recordComm_sq_le e) g

/-- `‖[Dᵢ, Kₑ] g‖² ≤ 4p² ‖g‖²` for `i ≠ e` ([CGZ, (5.33)]). -/
private lemma jNormSq_comm_recordComm_le {i e : Fin n × Fin n} (hie : i ≠ e)
    (g : JVec (negDist n q).Supp A) :
    jNormSq (((negDist n q).condDiff i * (negDist n q).recordComm e
        - (negDist n q).recordComm e * (negDist n q).condDiff i) * g)
      ≤ 4 * q.p ^ 2 * jNormSq g :=
  jNormSq_mul_le_smul ((negCB n q).condDiff_comm_recordComm_sq_le hie) g

/-- `‖[Dⱼ, [Dᵢ, Kₑ]] g‖² ≤ 16p³ ‖g‖²` for pairwise distinct `e, i, j` ([Ta, (20)]). -/
private lemma jNormSq_comm_comm_recordComm_le {e i j : Fin n × Fin n} (hie : i ≠ e)
    (hje : j ≠ e) (hji : j ≠ i) (g : JVec (negDist n q).Supp A) :
    jNormSq (((negDist n q).condDiff j * ((negDist n q).condDiff i * (negDist n q).recordComm e
          - (negDist n q).recordComm e * (negDist n q).condDiff i)
        - ((negDist n q).condDiff i * (negDist n q).recordComm e
          - (negDist n q).recordComm e * (negDist n q).condDiff i) * (negDist n q).condDiff j) * g)
      ≤ 16 * q.p ^ 3 * jNormSq g :=
  jNormSq_mul_le_smul (condDiff_comm_condDiff_comm_recordComm_sq_le (μ := negCB n q) hie hje hji)
    g

/-- One difference: `‖DᵢKₑ g‖² ≤ 8p ‖Dᵢg‖² + 8p² ‖g‖²` for `i ≠ e`. -/
private lemma jNormSq_condDiff_recordComm_mul_le {i e : Fin n × Fin n} (hie : i ≠ e)
    (g : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff i * ((negDist n q).recordComm e * g))
      ≤ 8 * q.p * jNormSq ((negDist n q).condDiff i * g) + 8 * q.p ^ 2 * jNormSq g := by
  rw [condDiff_mul_split]
  have h1 := jNormSq_add_le_two ((negDist n q).recordComm e * ((negDist n q).condDiff i * g))
    (((negDist n q).condDiff i * (negDist n q).recordComm e
      - (negDist n q).recordComm e * (negDist n q).condDiff i) * g)
  have h2 := jNormSq_recordComm_le_four e ((negDist n q).condDiff i * g)
  have h3 := jNormSq_comm_recordComm_le hie g
  linarith

/-- Two differences: for pairwise distinct `e, i, j`,
`‖DⱼDᵢKₑ g‖² ≤ 16p ‖DⱼDᵢg‖² + 16p² (‖Dᵢg‖² + ‖Dⱼg‖²) + 64p³ ‖g‖²`. -/
private lemma jNormSq_condDiff_condDiff_recordComm_mul_le {e i j : Fin n × Fin n}
    (hie : i ≠ e) (hje : j ≠ e) (hji : j ≠ i) (g : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * ((negDist n q).recordComm e * g)))
      ≤ 16 * q.p * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
        + 16 * q.p ^ 2 * (jNormSq ((negDist n q).condDiff i * g)
          + jNormSq ((negDist n q).condDiff j * g))
        + 64 * q.p ^ 3 * jNormSq g := by
  rw [condDiff_condDiff_mul_split]
  refine (jNormSq_add_add_le_four _ _ _ _).trans ?_
  have ha := jNormSq_recordComm_le_four e
    ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
  have hb := jNormSq_comm_recordComm_le hje ((negDist n q).condDiff i * g)
  have hc := jNormSq_comm_recordComm_le hie ((negDist n q).condDiff j * g)
  have hd := jNormSq_comm_comm_recordComm_le hie hje hji g
  linarith

/-- **[Ta, (41)], order zero**: `P₀(Kₑ y)² ≤ 4p P₀(y)²`. -/
theorem famNormSq_recordComm_le (J : AdmFamily n) (e : Fin n × Fin n)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) :
    famNormSq q J (fun C => (negDist n q).recordComm e * y C) ≤ 4 * q.p * famNormSq q J y := by
  unfold famNormSq
  rw [mul_sum]
  exact sum_le_sum fun t _ => jNormSq_recordComm_le_four e (y t.1)

/-- **[Ta, (41)], order one**: if `i, j ≠ e` for every triple,
`P₁(Kₑ y)² ≤ 8p P₁(y)² + 16p² P₀(y)²`. -/
theorem famDiffSq_recordComm_le (J : AdmFamily n) {e : Fin n × Fin n}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) :
    famDiffSq q J (fun C => (negDist n q).recordComm e * y C)
      ≤ 8 * q.p * famDiffSq q J y + 16 * q.p ^ 2 * famNormSq q J y := by
  unfold famDiffSq famNormSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hi := jNormSq_condDiff_recordComm_mul_le (he t ht).1 (y t.1)
  have hj := jNormSq_condDiff_recordComm_mul_le (he t ht).2 (y t.1)
  linarith

/-- **[Ta, (41)], order two**: if `i, j ≠ e` for every triple (and `i ≠ j`, as in every
admissible family), `P₂(Kₑ y)² ≤ 16p P₂(y)² + 16p² P₁(y)² + 64p³ P₀(y)²`. -/
theorem famMixSq_recordComm_le (J : AdmFamily n) {e : Fin n × Fin n}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) :
    famMixSq q J (fun C => (negDist n q).recordComm e * y C)
      ≤ 16 * q.p * famMixSq q J y + 16 * q.p ^ 2 * famDiffSq q J y
        + 64 * q.p ^ 3 * famNormSq q J y := by
  unfold famMixSq famDiffSq famNormSq
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun t ht => jNormSq_condDiff_condDiff_recordComm_mul_le (he t ht).1
    (he t ht).2 (J.fst_ne_snd t ht).symm (y t.1)

/-- **The source of the smoothed state, order zero**: `P₀(Kₑ F_C f)² ≤ 4pn² ‖f‖²`. -/
theorem famNormSq_recordComm_smoothed_le (hR : 0 < R) (J : AdmFamily n) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    famNormSq q J (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
      ≤ 4 * q.p * n ^ 2 * jNormSq f := by
  have h := (famNormSq_recordComm_le J e (fun C => rectAvg n q R C * f)).trans
    (mul_le_mul_of_nonneg_left (famNormSq_smoothed_le hR J f)
      (by have := q.pos; positivity : (0 : ℝ) ≤ 4 * q.p))
  linarith

/-- **The source of the smoothed state, order one**: under the density hypotheses, `R ≥ 1`,
`(np)² ≤ R³` and `i, j ≠ e` for every triple,
`P₁(Kₑ F_C f)² ≤ (208 pnR + 16 p²n²) ‖f‖² + 4160 p n⁴ b ‖f‖∞²`. -/
theorem famDiffSq_recordComm_smoothed_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n) {e : Fin n × Fin n}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist n q).Supp A) :
    famDiffSq q J (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
      ≤ (208 * q.p * n * R + 16 * q.p ^ 2 * n ^ 2) * jNormSq f
        + 4160 * q.p * n ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hk := famDiffSq_recordComm_le J he (fun C => rectAvg n q R C * f)
  have hg1 := famDiffSq_smoothed_le h1 h2 hb hR hnp J f
  have hg0 := famNormSq_smoothed_le hR0 J f
  have a1 := mul_le_mul_of_nonneg_left hg1 (by positivity : (0 : ℝ) ≤ 8 * q.p)
  have a2 := mul_le_mul_of_nonneg_left hg0 (by positivity : (0 : ℝ) ≤ 16 * q.p ^ 2)
  linarith

/-- **The source of the smoothed state, order two**: under the density hypotheses,
`1 ≤ R ≤ n`, `R² ≥ 12`, `(np)² ≤ R³` and `i, j ≠ e` for every triple,
`P₂(Kₑ F_C f)² ≤ (32000 pR² + 416 p²nR + 64 p³n²) ‖f‖² + (1920000 p + 8320 p²) n⁴ b ‖f‖∞²`. -/
theorem famMixSq_recordComm_smoothed_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n)
    {e : Fin n × Fin n} (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (f : JVec (negDist n q).Supp A) :
    famMixSq q J (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
      ≤ (32000 * q.p * R ^ 2 + 416 * q.p ^ 2 * n * R + 64 * q.p ^ 3 * n ^ 2) * jNormSq f
        + (1920000 * q.p + 8320 * q.p ^ 2) * n ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hk := famMixSq_recordComm_le J he (fun C => rectAvg n q R C * f)
  have hg2 := famMixSq_smoothed_le h1 h2 hb hR hRn hR12 hnp J f
  have hg1 := famDiffSq_smoothed_le h1 h2 hb hR hnp J f
  have hg0 := famNormSq_smoothed_le hR0 J f
  have a1 := mul_le_mul_of_nonneg_left hg2 (by positivity : (0 : ℝ) ≤ 16 * q.p)
  have a2 := mul_le_mul_of_nonneg_left hg1 (by positivity : (0 : ℝ) ≤ 16 * q.p ^ 2)
  have a3 := mul_le_mul_of_nonneg_left hg0 (by positivity : (0 : ℝ) ≤ 64 * q.p ^ 3)
  linarith

end Source

/-! ## The inputs of the moving rule by contraction -/

section Contraction

/-- **`B₁(z) ≤ P₁(z)²`**: `∑_𝒥 (Re⟨Dᵢz_C, F_C Dᵢz_C⟩ + Re⟨Dⱼz_C, F_C Dⱼz_C⟩) ≤ P₁(z)²` for
`R > 0`, as `F_C ⪯ 1`. -/
theorem sum_re_jInner_rectAvg_le_famDiffSq (hR : 0 < R) (J : AdmFamily n)
    (z : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) :
    ∑ t ∈ J.triples, ((jInner ((negDist n q).condDiff t.2.1 * z t.1)
          (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.1 * z t.1))).re
        + (jInner ((negDist n q).condDiff t.2.2 * z t.1)
          (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.2 * z t.1))).re)
      ≤ famDiffSq q J z :=
  sum_le_sum fun t _ => add_le_add (re_jInner_rectAvg_le hR t.1 _) (re_jInner_rectAvg_le hR t.1 _)

/-- **`B₂(z) ≤ P₂(z)²`**: `∑_𝒥 ‖F_C DⱼDᵢ z_C‖² ≤ P₂(z)²` for `R > 0`, as `F_C` contracts. -/
theorem sum_jNormSq_rectAvg_le_famMixSq (hR : 0 < R) (J : AdmFamily n)
    (z : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) :
    ∑ t ∈ J.triples, jNormSq (rectAvg n q R t.1
        * ((negDist n q).condDiff t.2.2 * ((negDist n q).condDiff t.2.1 * z t.1)))
      ≤ famMixSq q J z :=
  sum_le_sum fun t _ => jNormSq_rectAvg_mul_le hR t.1 _

end Contraction

/-! ## The smoothed source -/

section SmoothedSource

/-- `P₁(F_C Kₑ F_C f)²`, by the moving rule with the inputs `k_C = Kₑ F_C f` and `X = 4I`. -/
private lemma famDiffSq_y_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n) {e : Fin n × Fin n}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist n q).Supp A) :
    famDiffSq q J
        (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
      ≤ (832 * q.p * n * R + 72 * q.p ^ 2 * n ^ 2) * jNormSq f
        + (16640 * q.p + 2048) * n ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hy := famDiffSq_rectAvg_le h1 h2 hb hR J
    (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
    (infNormSq_recordComm_rectAvg_le hR0 e f)
  have hB := sum_re_jInner_rectAvg_le_famDiffSq hR0 J
    (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
  beta_reduce at hy hB
  have c1 := famDiffSq_recordComm_smoothed_le h1 h2 hb hR hnp J he f
  have c0 := famNormSq_recordComm_smoothed_le hR0 J e f
  -- `(2p/R) P₀(k)² ≤ 2p · 4pn² N`
  have a1 := mul_le_mul_of_nonneg_left c0 (by positivity : (0 : ℝ) ≤ 2 * q.p / R)
  have a2 : 2 * q.p / R * (4 * q.p * n ^ 2 * jNormSq f) ≤ 2 * q.p * (4 * q.p * n ^ 2 * jNormSq f) :=
    mul_le_mul_of_nonneg_right (div_le_self (by positivity) hR) (by positivity)
  linarith

/-- `E₀(F_C Kₑ F_C f) ≤ pn²R ‖f‖²`. -/
private lemma famEnergy_y_le (hR : 0 < R) (J : AdmFamily n) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    famEnergy q J
        (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
      ≤ q.p * n ^ 2 * R * jNormSq f := by
  have h := famEnergy_rectAvg_le hR J
    (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
  have c0 := famNormSq_recordComm_smoothed_le hR J e f
  have a := mul_le_mul_of_nonneg_left c0 (by positivity : (0 : ℝ) ≤ R / 4)
  linarith

/-- The resolvent tail of the energy rule for `y_C = F_C k_C`:
`(1/(2R)) (P₁(y)²/4 + 2p E₀(y)) ≤ (104 pnR + 9 p²n² + p²n²R) ‖f‖² + (2080 p + 256) n⁴ b ‖f‖∞²`. -/
private lemma famDiffEnergy_y_tail_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n) {e : Fin n × Fin n}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist n q).Supp A) :
    1 / (2 * R) * (famDiffSq q J
          (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f))) / 4
        + 2 * q.p * famEnergy q J
          (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f))))
      ≤ (104 * q.p * n * R + 9 * q.p ^ 2 * n ^ 2 + q.p ^ 2 * n ^ 2 * R) * jNormSq f
        + (2080 * q.p + 256) * n ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist n q).infNormSq_nonneg f
  have hhalf : 1 / (2 * R) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hW0 : (0 : ℝ) ≤ ((832 * q.p * n * R + 72 * q.p ^ 2 * n ^ 2) * jNormSq f
          + (16640 * q.p + 2048) * n ^ 4 * b * (negDist n q).infNormSq f) / 4
        + 2 * q.p * (q.p * n ^ 2 * R * jNormSq f) := by positivity
  have hu : (0 : ℝ) ≤ 1 / (2 * R) := by positivity
  have h2p : (0 : ℝ) ≤ 2 * q.p := by positivity
  have a3 := mul_le_mul_of_nonneg_right hhalf hW0
  have cP1 := famDiffSq_y_le h1 h2 hb hR hnp J he f
  have cE0 := mul_le_mul_of_nonneg_left (famEnergy_y_le hR0 J e f) h2p
  have hW : famDiffSq q J
        (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f))) / 4
      + 2 * q.p * famEnergy q J
        (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
      ≤ ((832 * q.p * n * R + 72 * q.p ^ 2 * n ^ 2) * jNormSq f
          + (16640 * q.p + 2048) * n ^ 4 * b * (negDist n q).infNormSq f) / 4
        + 2 * q.p * (q.p * n ^ 2 * R * jNormSq f) := by
    linarith
  have a2 := mul_le_mul_of_nonneg_left hW hu
  linarith

/-- `E₁(F_C Kₑ F_C f)`, by the moving rule with the inputs `k_C = Kₑ F_C f` and `X = 4I`. -/
private lemma famDiffEnergy_y_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n) {e : Fin n × Fin n}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist n q).Supp A) :
    famDiffEnergy q J
        (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
      ≤ (520 * q.p * n * R ^ 2 + 42 * q.p ^ 2 * n ^ 2 * R) * jNormSq f
        + (8320 * q.p * R + 2080 * q.p + 512) * n ^ 4 * b * (negDist n q).infNormSq f := by
  -- the scalar facts first, while the context is small
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hRR : R ≤ R ^ 2 := le_self_pow₀ hR two_ne_zero
  have d1 := mul_le_mul_of_nonneg_left hRR (by positivity : (0 : ℝ) ≤ q.p * n * jNormSq f)
  have d2 := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ q.p ^ 2 * n ^ 2 * jNormSq f)
  have h2R : (0 : ℝ) ≤ 2 * R := by positivity
  -- the moving rule: `2R B₁ ≤ 2R P₁(k)²`, and the resolvent tail
  have hE := famDiffEnergy_rectAvg_le h1 h2 hb hR J
    (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
    (infNormSq_recordComm_rectAvg_le hR0 e f)
  have hB := sum_re_jInner_rectAvg_le_famDiffSq hR0 J
    (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
  beta_reduce at hE hB
  have a1 := mul_le_mul_of_nonneg_left
    (hB.trans (famDiffSq_recordComm_smoothed_le h1 h2 hb hR hnp J he f)) h2R
  have a2 := famDiffEnergy_y_tail_le h1 h2 hb hR hnp J he f
  linarith

/-- The remainder bracket of the mixed moving rule for `y_C = F_C k_C`:
`3p E₁(y) + 9p P₁(y)² + 36p² E₀(y) + 140p² P₀(k)²`. -/
private lemma bracket_y_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n) {e : Fin n × Fin n}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist n q).Supp A) :
    3 * q.p * famDiffEnergy q J
        (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
      + 9 * q.p * famDiffSq q J
        (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
      + 36 * q.p ^ 2 * famEnergy q J
        (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
      + 140 * q.p ^ 2 * famNormSq q J
        (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
      ≤ (9048 * q.p ^ 2 * n * R ^ 2 + 1370 * q.p ^ 3 * n ^ 2 * R) * jNormSq f
        + (24960 * q.p ^ 2 * R + 156000 * q.p ^ 2 + 19968 * q.p) * n ^ 4 * b
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist n q).infNormSq_nonneg f
  have hRR : R ≤ R ^ 2 := le_self_pow₀ hR two_ne_zero
  have d1 := mul_le_mul_of_nonneg_left hRR (by positivity : (0 : ℝ) ≤ q.p ^ 2 * n * jNormSq f)
  have d2 := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ q.p ^ 3 * n ^ 2 * jNormSq f)
  have a1 := mul_le_mul_of_nonneg_left (famDiffEnergy_y_le h1 h2 hb hR hnp J he f)
    (by positivity : (0 : ℝ) ≤ 3 * q.p)
  have a2 := mul_le_mul_of_nonneg_left (famDiffSq_y_le h1 h2 hb hR hnp J he f)
    (by positivity : (0 : ℝ) ≤ 9 * q.p)
  have a3 := mul_le_mul_of_nonneg_left (famEnergy_y_le hR0 J e f)
    (by positivity : (0 : ℝ) ≤ 36 * q.p ^ 2)
  have a4 := mul_le_mul_of_nonneg_left (famNormSq_recordComm_smoothed_le hR0 J e f)
    (by positivity : (0 : ℝ) ≤ 140 * q.p ^ 2)
  linarith

/-- `P₂(F_C Kₑ F_C f)²`, by the mixed moving rule with the inputs `k_C = Kₑ F_C f` and
`X = 4I`. -/
private lemma famMixSq_y_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n)
    {e : Fin n × Fin n} (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (f : JVec (negDist n q).Supp A) :
    famMixSq q J
        (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
      ≤ (128000 * q.p * R ^ 2 + 37856 * q.p ^ 2 * n * R + 5736 * q.p ^ 3 * n ^ 2) * jNormSq f
        + (7759872 * q.p + 757120 * q.p ^ 2 + 240000) * n ^ 4 * b
          * (negDist n q).infNormSq f := by
  -- the scalar facts first, while the context is small
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist n q).infNormSq_nonneg f
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hK : 0 ≤ (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by positivity
  have h4 : (0 : ℝ) ≤ 4 / R ^ 2 := by positivity
  have u1 := mul_le_mul_of_nonneg_right
    (div_le_self (by positivity : (0 : ℝ) ≤ q.p ^ 3 * n ^ 2) hR) hN0
  have u2 := mul_le_mul_of_nonneg_right (div_le_self (by positivity : (0 : ℝ) ≤ q.p ^ 2) hR) hK
  have u3 := mul_le_mul_of_nonneg_right (div_le_self (by positivity : (0 : ℝ) ≤ q.p ^ 2) hR2) hK
  have u4 := mul_le_mul_of_nonneg_right (div_le_self hp.le hR2) hK
  have v := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ q.p ^ 2 * n * jNormSq f)
  have hid : 4 / R ^ 2 * ((9048 * q.p ^ 2 * n * R ^ 2 + 1370 * q.p ^ 3 * n ^ 2 * R) * jNormSq f
        + (24960 * q.p ^ 2 * R + 156000 * q.p ^ 2 + 19968 * q.p) * n ^ 4 * b
          * (negDist n q).infNormSq f)
      = 36192 * q.p ^ 2 * n * jNormSq f + 5480 * (q.p ^ 3 * n ^ 2 / R * jNormSq f)
        + 99840 * (q.p ^ 2 / R * (n ^ 4 * b * (negDist n q).infNormSq f))
        + 624000 * (q.p ^ 2 / R ^ 2 * (n ^ 4 * b * (negDist n q).infNormSq f))
        + 79872 * (q.p / R ^ 2 * (n ^ 4 * b * (negDist n q).infNormSq f)) := by
    field_simp
    ring
  -- the moving rule and the bounds on its inputs
  have hy := famMixSq_rectAvg_le h1 h2 hb hR hR12 J
    (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
    (infNormSq_recordComm_rectAvg_le hR0 e f)
  have hB := sum_jNormSq_rectAvg_le_famMixSq hR0 J
    (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
  beta_reduce at hy hB
  have c2 := famMixSq_recordComm_smoothed_le h1 h2 hb hR hRn hR12 hnp J he f
  have a1 := mul_le_mul_of_nonneg_left (bracket_y_le h1 h2 hb hR hnp J he f) h4
  rw [hid] at a1
  linarith

end SmoothedSource

/-! ## Proposition 17′ ([Ta, (40)]) -/

section QueryErrBounds

/-- **[Ta, (40)], order zero, at `t = T`**: `P₀(q)² ≤ (16 pn²/R²) ‖f‖²` for `R > 0`. -/
theorem famNormSq_queryErr_le (hR : 0 < R) (J : AdmFamily n) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    famNormSq q J (queryErr n q R e f) ≤ 16 * q.p * n ^ 2 / R ^ 2 * jNormSq f := by
  rw [show queryErr n q R e f = _ from funext (queryErr_eq hR e f)]
  have hs := famNormSq_smul_le J
    (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
    (fun C => sq_hC_div_le hR C e)
  have hF := famNormSq_rectAvg_le hR J
    (fun C => (negDist n q).recordComm e * (rectAvg n q R C * f))
  have c0 := famNormSq_recordComm_smoothed_le hR J e f
  have a := mul_le_mul_of_nonneg_left (hF.trans c0) (by positivity : (0 : ℝ) ≤ 4 / R ^ 2)
  refine hs.trans (a.trans_eq ?_)
  field_simp
  ring

/-- **[Ta, (40)], order one, at `t = T`**: under the density hypotheses, `R ≥ 1`, `(np)² ≤ R³`
and `i, j ≠ e` for every triple, `P₁(q)² ≤ (3328 pn/R + 288 p²n²/R²) ‖f‖² + 42000 n⁴ b ‖f‖∞²`. -/
theorem famDiffSq_queryErr_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n) {e : Fin n × Fin n}
    (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e) (f : JVec (negDist n q).Supp A) :
    famDiffSq q J (queryErr n q R e f)
      ≤ (3328 * q.p * n / R + 288 * q.p ^ 2 * n ^ 2 / R ^ 2) * jNormSq f
        + 42000 * n ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hp2 := q.le_half
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist n q).infNormSq_nonneg f
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  rw [show queryErr n q R e f = _ from funext (queryErr_eq hR0 e f)]
  have hs := famDiffSq_smul_le J
    (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
    (fun C => sq_hC_div_le hR0 C e)
  have cP1 := famDiffSq_y_le h1 h2 hb hR hnp J he f
  have a := mul_le_mul_of_nonneg_left cP1 (by positivity : (0 : ℝ) ≤ 4 / R ^ 2)
  refine hs.trans (a.trans ?_)
  have hid : 4 / R ^ 2 * ((832 * q.p * n * R + 72 * q.p ^ 2 * n ^ 2) * jNormSq f
        + (16640 * q.p + 2048) * n ^ 4 * b * (negDist n q).infNormSq f)
      = (3328 * q.p * n / R + 288 * q.p ^ 2 * n ^ 2 / R ^ 2) * jNormSq f
        + (66560 * q.p + 8192) / R ^ 2 * (n ^ 4 * b * (negDist n q).infNormSq f) := by
    field_simp
    ring
  rw [hid]
  have hK : 0 ≤ (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by positivity
  have e1 : (66560 * q.p + 8192) / R ^ 2 ≤ 42000 :=
    (div_le_self (by positivity) hR2).trans (by linarith)
  have e2 := mul_le_mul_of_nonneg_right e1 hK
  linarith

/-- **[Ta, (40)], order two, at `t = T`**: under the density hypotheses, `1 ≤ R ≤ n`,
`R² ≥ 12`, `(np)² ≤ R³` and `i, j ≠ e` for every triple,
`P₂(q)² ≤ (520000 p + 160000 p²n/R + 24000 p³n²/R²) ‖f‖² + 2·10⁷ n⁴ b ‖f‖∞²`. -/
theorem famMixSq_queryErr_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n)
    {e : Fin n × Fin n} (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (f : JVec (negDist n q).Supp A) :
    famMixSq q J (queryErr n q R e f)
      ≤ (520000 * q.p + 160000 * q.p ^ 2 * n / R + 24000 * q.p ^ 3 * n ^ 2 / R ^ 2) * jNormSq f
        + 20000000 * n ^ 4 * b * (negDist n q).infNormSq f := by
  -- the scalar facts first, while the context is small
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by
    have := mul_le_mul hp2 hp2 hp.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [sq]
    linarith
  have hN0 := jNormSq_nonneg f
  have hI0 := (negDist n q).infNormSq_nonneg f
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hK : 0 ≤ (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by positivity
  have hcoef : 512000 * q.p + 151424 * q.p ^ 2 * n / R + 22944 * q.p ^ 3 * n ^ 2 / R ^ 2
      ≤ 520000 * q.p + 160000 * q.p ^ 2 * n / R + 24000 * q.p ^ 3 * n ^ 2 / R ^ 2 := by
    gcongr <;> norm_num
  have e1 : (31039488 * q.p + 3028480 * q.p ^ 2 + 960000) / R ^ 2 ≤ 20000000 :=
    (div_le_self (by positivity) hR2).trans (by linarith)
  have m := mul_le_mul_of_nonneg_right hcoef hN0
  have x := mul_le_mul_of_nonneg_right e1 hK
  -- `P₂(q)² ≤ (4/R²) P₂(y)²`
  rw [show queryErr n q R e f = _ from funext (queryErr_eq hR0 e f)]
  have hs := famMixSq_smul_le J
    (fun C => rectAvg n q R C * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
    (fun C => sq_hC_div_le hR0 C e)
  have a := mul_le_mul_of_nonneg_left (famMixSq_y_le h1 h2 hb hR hRn hR12 hnp J he f)
    (by positivity : (0 : ℝ) ≤ 4 / R ^ 2)
  refine hs.trans (a.trans ?_)
  have hid : 4 / R ^ 2 * ((128000 * q.p * R ^ 2 + 37856 * q.p ^ 2 * n * R
          + 5736 * q.p ^ 3 * n ^ 2) * jNormSq f
        + (7759872 * q.p + 757120 * q.p ^ 2 + 240000) * n ^ 4 * b * (negDist n q).infNormSq f)
      = (512000 * q.p + 151424 * q.p ^ 2 * n / R + 22944 * q.p ^ 3 * n ^ 2 / R ^ 2) * jNormSq f
        + (31039488 * q.p + 3028480 * q.p ^ 2 + 960000) / R ^ 2
          * (n ^ 4 * b * (negDist n q).infNormSq f) := by
    field_simp
    ring
  rw [hid]
  linarith

end QueryErrBounds

end QuantumQueryProblems.FourCycle.Quadratic
