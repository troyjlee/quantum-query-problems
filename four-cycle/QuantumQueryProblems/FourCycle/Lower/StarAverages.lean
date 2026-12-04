import QuantumQueryProblems.FourCycle.Lower.Interactions
import QuantumQueryComplexity.Quantum.Records.CommonBlock
import QuantumQueryComplexity.Quantum.Records.MovingDifference

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Star averages: the estimates (block) and (move) of Lemma 19

The averaging operators of the paper's Section 5 ("Averaging over stars") for the
negative law `μ`. All conditional differences `Dⱼ` are those of `μ`
(`(negDist n q).condDiff j`).

* `L_w = ∑_{j ∈ B_w} Dⱼ` (`starOp`), the library's `CondBern.blockOp` for the star `B_w`.
* `H_C = ∑_{w ∈ V(C)} L_w = ∑ⱼ h_C(j) Dⱼ` (`rectOp`, `rectOp_eq_sum_starOp`).
* `F_w = (I + L_w/R)⁻¹` (`starAvg`) and `F_C = (I + H_C/R)⁻¹` (`rectAvg`).

`H_C ⪰ L_w` for `w ∈ V(C)`, so `F_C² ⪯ F_C ⪯ F_w` and therefore, the paper's (order),
`‖F_C Dᵢ f‖² ≤ ⟨Dᵢ f, F_w Dᵢ f⟩` (`jNormSq_rectAvg_condDiff_le`). By the library's Lemma 4.2
(`FinDist.lemma_4_2`), `F_C` fixes the distribution ket and contracts both norms
(`rectAvg_mulVec_ket`, `infNormSq_rectAvg_mul_le`, `jNormSq_rectAvg_mul_le`).

**Parameters.** With `D = ⌈4np⌉`, `np ≥ 1` and `1000 n² p³ ≤ 1` (the paper's choice
`p = n^{-2/3}/100` has `n²p³ = 10⁻⁶`), `D ≤ 5np` (`dThr_le`), `pD² ≤ 1/10`
(`p_mul_dThr_sq_le`), `6D² ≤ 4n` (`six_mul_dThr_sq_le`) and `6pD² ≤ 2/5`
(`six_mul_p_mul_dThr_sq_le`).

**The estimates.** Let `b` bound `μ(max_w deg_x(w) > D)` (for instance `2n exp(−c₀ np)`, by
`negDist_probOf_maxDegIn_gt`).
* **(block)** (`starAvg_block`): `∑_{j∈B_w} ⟨Dⱼf, F_w Dⱼf⟩ ≤ 3R‖f‖² + nb‖f‖∞²`. This is the
  library's Lemma 4.5 (`CondBern.lemma_4_5`) for the block `B_w`, with `d = D²` and the good event
  "the graph outside `B_w` has maximum degree at most `D`", which is determined by the coordinates
  outside `B_w` and fails with probability at most `b`.
* **(move)** (`rectAvg_move`): `‖Dᵢ F_C f‖² ≤ 4‖F_C Dᵢ f‖² + (p/R)‖f‖² + (64p²(4n)²b/R²)‖f‖∞²`
  for `R ≥ 1`. This is the library's Lemma 4.6 (`CondBern.lemma_4_6`) with the weights `h_C`
  (`∑ⱼ h_C(j) = 4n = wmax`), `d = 6D²`, and the maximum-degree event on the full graph. The
  exceptional coefficient `64p²(4n)²b/R²` is kept as it is.

Both hold for joint vectors on every finite workspace `A`.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity Finset
open scoped Matrix MatrixOrder ComplexOrder

variable (n : ℕ) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-! ## The averaging operators -/

/-- **The star operator** `L_w = ∑_{j ∈ B_w} Dⱼ`. -/
noncomputable def starOp (w : Vert n) : Matrix (negDist n q).Supp (negDist n q).Supp ℂ :=
  (negCB n q).blockOp (star w)

/-- **The four-star operator** `H_C = ∑ⱼ h_C(j) Dⱼ`. -/
noncomputable def rectOp (C : Rect (Fin n) (Fin n)) :
    Matrix (negDist n q).Supp (negDist n q).Supp ℂ :=
  (negDist n q).varOp (hC C)

/-- `H_C = ∑_{w ∈ V(C)} L_w`. -/
theorem rectOp_eq_sum_starOp (C : Rect (Fin n) (Fin n)) :
    rectOp n q C = ∑ w ∈ rectVerts C, starOp n q w := by
  have h : ∀ w, starOp n q w = ∑ j, if j ∈ star w then (negDist n q).condDiff j else 0 :=
    fun w => by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rfl
  simp_rw [h]
  rw [sum_comm]
  unfold rectOp FinDist.varOp
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, hC, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]

/-- **The star average** `F_w = (I + L_w/R)⁻¹`. -/
noncomputable def starAvg (R : ℝ) (w : Vert n) : Matrix (negDist n q).Supp (negDist n q).Supp ℂ :=
  resolvent R (starOp n q w)

/-- **The four-star average** `F_C = (I + H_C/R)⁻¹`. -/
noncomputable def rectAvg (R : ℝ) (C : Rect (Fin n) (Fin n)) :
    Matrix (negDist n q).Supp (negDist n q).Supp ℂ :=
  resolvent R (rectOp n q C)

/-! ## Comparison of averages -/

variable {n q} {R : ℝ}

private lemma starOp_nonneg (w : Vert n) : 0 ≤ starOp n q w :=
  (negCB n q).blockOp_nonneg (star w)

/-- `F_C ⪯ F_w` for every vertex `w` of `C`. -/
theorem rectAvg_le_starAvg (hR : 0 < R) (C : Rect (Fin n) (Fin n)) {w : Vert n}
    (hw : w ∈ rectVerts C) : rectAvg n q R C ≤ starAvg n q R w := by
  unfold rectAvg starAvg
  refine resolvent_le_resolvent hR (Matrix.nonneg_iff_posSemidef.mp (starOp_nonneg w)) ?_
  rw [rectOp_eq_sum_starOp, ← add_sum_erase _ _ hw]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => starOp_nonneg v)

/-- `F_C² ⪯ F_C`. -/
theorem rectAvg_sq_le_rectAvg (hR : 0 < R) (C : Rect (Fin n) (Fin n)) :
    rectAvg n q R C * rectAvg n q R C ≤ rectAvg n q R C :=
  resolvent_sq_le hR (FinDist.varOp_posSemidef (hC_nonneg C))

/-- The star quadratic forms are nonnegative: `⟨g, F_w g⟩ ≥ 0`. -/
theorem jInner_starAvg_nonneg (hR : 0 < R) (w : Vert n) (g : JVec (negDist n q).Supp A) :
    0 ≤ (jInner g (starAvg n q R w * g)).re :=
  jInner_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr
    (resolvent_posDef hR (Matrix.nonneg_iff_posSemidef.mp (starOp_nonneg w))).posSemidef) g

/-- **(order)**: `‖F_C Dᵢ f‖² ≤ ⟨Dᵢ f, F_w Dᵢ f⟩` for every vertex `w` of `C` and every
coordinate `i`. -/
theorem jNormSq_rectAvg_condDiff_le (hR : 0 < R) (C : Rect (Fin n) (Fin n)) {w : Vert n}
    (hw : w ∈ rectVerts C) (i : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
      ≤ (jInner ((negDist n q).condDiff i * f)
          (starAvg n q R w * ((negDist n q).condDiff i * f))).re := by
  have hH := FinDist.varOp_posSemidef (ρ := negDist n q) (hC_nonneg C)
  apply jNormSq_mul_le
  unfold rectAvg rectOp
  rw [(resolvent_isHermitian hR hH).eq]
  exact (rectAvg_sq_le_rectAvg hR C).trans (rectAvg_le_starAvg hR C hw)

/-- `F_C` fixes the distribution ket `|μ⟩` ([CGZ, Lemma 4.2], `FinDist.lemma_4_2`). -/
theorem rectAvg_mulVec_ket (hR : 0 < R) (C : Rect (Fin n) (Fin n)) :
    rectAvg n q R C *ᵥ (negDist n q).ket = (negDist n q).ket :=
  (FinDist.lemma_4_2 (ρ := negDist n q) hR (hC_nonneg C)).2.2.2.2.1

/-- `F_C` contracts the infinity norm ([CGZ, Lemma 4.2]). -/
theorem infNormSq_rectAvg_mul_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) :
    (negDist n q).infNormSq (rectAvg n q R C * f) ≤ (negDist n q).infNormSq f :=
  (FinDist.lemma_4_2 (ρ := negDist n q) hR (hC_nonneg C)).2.2.2.2.2.1 A f

/-- `F_C` contracts the Hilbert norm ([CGZ, Lemma 4.2]). -/
theorem jNormSq_rectAvg_mul_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) :
    jNormSq (rectAvg n q R C * f) ≤ jNormSq f :=
  FinDist.jNormSq_resolvent_mul_le hR (hC_nonneg C) f

/-! ## Parameters -/

/-- `D ≤ 5np` when `np ≥ 1`. -/
theorem dThr_le (h1 : 1 ≤ (n : ℝ) * q.p) : (dThr n q : ℝ) ≤ 5 * n * q.p := by
  have h0 : 0 ≤ 4 * (n : ℝ) * q.p := by
    have := q.pos
    positivity
  have := Nat.ceil_lt_add_one h0
  unfold dThr
  linarith

private lemma dThr_sq_le (h1 : 1 ≤ (n : ℝ) * q.p) :
    (dThr n q : ℝ) ^ 2 ≤ 25 * (n : ℝ) ^ 2 * q.p ^ 2 := by
  have hD := dThr_le h1
  have hD0 : (0 : ℝ) ≤ dThr n q := Nat.cast_nonneg _
  nlinarith

/-- `pD² ≤ 1/10` when `np ≥ 1` and `1000 n² p³ ≤ 1`. -/
theorem p_mul_dThr_sq_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) :
    q.p * (dThr n q : ℝ) ^ 2 ≤ 1 / 10 := by
  have := mul_le_mul_of_nonneg_left (dThr_sq_le h1) q.pos.le
  nlinarith

/-- `6D² ≤ 4n` when `np ≥ 1` and `1000 n² p³ ≤ 1`. -/
theorem six_mul_dThr_sq_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) :
    6 * (dThr n q : ℝ) ^ 2 ≤ 4 * n := by
  have hp := q.pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- `np² ≤ np² · np = n²p³ ≤ 1/1000`
  have h3 : (n : ℝ) * q.p ^ 2 ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ n * q.p ^ 2)
    nlinarith
  have := dThr_sq_le h1
  nlinarith

/-- `6pD² ≤ 2/5` when `np ≥ 1` and `1000 n² p³ ≤ 1`. -/
theorem six_mul_p_mul_dThr_sq_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) : 6 * q.p * (dThr n q : ℝ) ^ 2 ≤ 2 / 5 := by
  have := mul_le_mul_of_nonneg_left (dThr_sq_le h1) q.pos.le
  nlinarith

/-! ## The estimates (block) and (move) -/

private lemma probOf_mono {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    {s t : Ω → Prop} [DecidablePred s] [DecidablePred t] (h : ∀ ω, s ω → t ω) :
    ρ.probOf s ≤ ρ.probOf t := by
  unfold FinDist.probOf
  refine sum_le_sum fun ω _ => ?_
  by_cases hs : s ω
  · rw [ite_eq_left hs, ite_eq_left (h ω hs)]
  · rw [ite_eq_right hs]
    split_ifs
    exacts [ρ.mass_nonneg ω, le_rfl]

/-- **(block)**: the star estimate. Assume `np ≥ 1`, `1000 n² p³ ≤ 1` and
`μ(max_w deg_x(w) > D) ≤ b`. For every vertex `w`, every `R > 0` and every joint vector `f` on
a finite workspace, `∑_{j∈B_w} ⟨Dⱼf, F_w Dⱼf⟩ ≤ 3R‖f‖² + nb‖f‖∞²`. -/
theorem starAvg_block (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (w : Vert n) (hR : 0 < R)
    (f : JVec (negDist n q).Supp A) :
    ∑ j ∈ star w, (jInner ((negDist n q).condDiff j * f)
        (starAvg n q R w * ((negDist n q).condDiff j * f))).re
      ≤ 3 * R * jNormSq f + n * b * (negDist n q).infNormSq f := by
  -- the good event: the graph outside the star has maximum degree at most `D`
  have hG : ∀ x y : Fin n × Fin n → Bool, (∀ k ∉ star w, x k = y k) →
      (maxDegIn (outStar w x) ≤ dThr n q ↔ maxDegIn (outStar w y) ≤ dThr n q) := by
    intro x y hxy
    rw [outStar_congr hxy]
  have hb' : (negCB n q).dist.prob (univ.filter fun x : (negCB n q).dist.Supp =>
      ¬ maxDegIn (outStar w x.1) ≤ dThr n q) ≤ b := by
    rw [FinDist.prob_filter_eq_probOf _ (fun x => ¬ maxDegIn (outStar w x) ≤ dThr n q)]
    refine le_trans (probOf_mono _ fun x hx => ?_) hb
    exact lt_of_lt_of_le (not_le.mp hx) (maxDegIn_outStar_le w x)
  have hpd : (negCB n q).p * ((dThr n q : ℝ) ^ 2) ≤ 1 / 10 := p_mul_dThr_sq_le h1 h2
  have hN : ∀ i ∈ star w, ∀ x : (negCB n q).dist.Supp,
      maxDegIn (outStar w x.1) ≤ dThr n q →
        (negCB n q).blockInteract (star w) i x.1 ≤ (dThr n q : ℝ) ^ 2 :=
    fun i hi x hx => blockInteract_star_le q hi hx
  have key := ((negCB n q).lemma_4_5 (star w) (fun x => maxDegIn (outStar w x) ≤ dThr n q) hG
    hb' (sq_nonneg _) hpd hN (fun _ => (negCB n q).blockOp (star w)) (fun _ _ => le_rfl) hR f).2
  rw [card_star] at key
  exact key

/-- **(move)**: moving a difference through a four-star average. Under the same hypotheses, for
every rectangle `C`, coordinate `i`, `R ≥ 1` and joint vector `f` on a finite workspace,
`‖Dᵢ F_C f‖² ≤ 4‖F_C Dᵢ f‖² + (p/R)‖f‖² + (64p²(4n)²b/R²)‖f‖∞²`. -/
theorem rectAvg_move (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b)
    (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n) (hR : 1 ≤ R)
    (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
      ≤ 4 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
        + q.p / R * jNormSq f
        + 64 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b / R ^ 2 * (negDist n q).infNormSq f := by
  have hb' : (negCB n q).dist.prob (univ.filter fun x : (negCB n q).dist.Supp =>
      ¬ maxDegIn x.1 ≤ dThr n q) ≤ b := by
    rw [FinDist.prob_filter_eq_probOf _ (fun x => ¬ maxDegIn x ≤ dThr n q)]
    exact le_trans (probOf_mono _ fun x hx => not_le.mp hx) hb
  have hd : ∀ x : (negCB n q).dist.Supp, maxDegIn x.1 ≤ dThr n q →
      ∑ j ∈ univ.erase i, hC C j * (if (negCB n q).Interact i j x.1 then 1 else 0)
        ≤ 6 * (dThr n q : ℝ) ^ 2 :=
    fun x hx => sum_hC_interact_le q hx C i
  exact (negCB n q).lemma_4_6 (hC C) (hC_nonneg C) (sum_hC C).le i
    (fun x => maxDegIn x ≤ dThr n q) hb' hd (by positivity) (six_mul_dThr_sq_le h1 h2)
    (by have := six_mul_p_mul_dThr_sq_le h1 h2; change q.p * (6 * (dThr n q : ℝ) ^ 2) ≤ 2 / 5
        linarith) hR f

end QuantumQueryProblems.FourCycle
