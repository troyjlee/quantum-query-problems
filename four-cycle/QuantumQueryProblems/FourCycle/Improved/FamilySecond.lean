import QuantumQueryProblems.FourCycle.Improved.FamilyBound
import QuantumQueryProblems.FourCycle.Improved.Interact

/-!
# Per-block second-difference machinery for P₂(h)

This file reconstructs the per-block order-two machinery of RESOLVENT §3 (the parts of the
old `FamilyBound.lean` lost to the round-26 build crash). For one block `C` with smoothed
vector `h = F_C f` (so `H_C F_C f = R (f − F_C f)`), it proves:

* the reversal lemma `‖D_i D_j h‖² ≤ 2‖D_j D_i h‖² + 2p²‖h‖²` (the difference commutator
  `[D_i, D_j]` is dominated by the interaction projection, library (4.17));
* the per-block energy-of-difference lemma: `ℰ_C(D_k h) = ⟨D_k h, H_C D_k h⟩.re` splits by
  the order-one identity into `x + y` with `x = F_C (D_k f)`, and the form-parallelogram
  for positive-semidefinite `H_C` bounds it by the star-average quadratic form of `D_k f`
  (via `H_C F_C = R (I − F_C)` and `F_C ⪯ F_w`) plus resolvent-contraction terms;
* the per-block second-difference bound `jNormSq_condDiff_condDiff_rectSmooth_le`
  (six parts A–F): the order-two identity
  `D_j D_i h = F_C (D_j D_i f) + t • F_C ([H_C, D_j D_i] h)`, the parallelogram
  inequality, the contraction of `F_C`, and eq:second at `h` (with the reversed term
  `‖D_i D_j h‖²` handled by the reversal lemma) give
  `X ≤ [2‖F_C D_j D_i f‖² + 2t²·REST] + 48 t² X`, and the factor `48 t² ≤ 1/2`
  (that is, `R² ≥ 96`) absorbs the reproduced `X = ‖D_j D_i h‖²` term.

The family assembly `P₂(h)` lives in `FamilySecondSum.lean`.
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

/-! ## Private inner-product helpers -/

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

/-! ## The reversal lemma for the second difference -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The interaction projection contracts the norm: `‖Λ_{ij} h‖² ≤ ‖h‖²`. -/
private lemma jNormSq_interactOp_le (μ : CondBern ι) (i j : ι)
    (h : JVec μ.dist.Supp A) :
    jNormSq (μ.interactOp i j * h) ≤ jNormSq h := by
  rw [jNormSq_interactOp_mul μ i j h]
  unfold jNormSq
  refine Finset.sum_le_sum fun x _ => ?_
  have hnn : 0 ≤ qNormSq (h x) := qNormSq_nonneg _
  refine mul_le_of_le_one_left hnn ?_
  split_ifs <;> norm_num

/-- **(4.17) at the vector level**: `‖[D_i, D_j] h‖² ≤ p² ‖h‖²` for distinct slots, by the
operator order `[D_i, D_j]ᴴ [D_i, D_j] ⪯ p² • Λ_{ij}`, the interaction-projection identity
`⟨h, Λ h⟩.re = ‖Λ h‖²`, and the contraction of `Λ`. -/
private lemma jNormSq_diffComm_le (μ : CondBern ι) {i j : ι} (hij : i ≠ j)
    (h : JVec μ.dist.Supp A) :
    jNormSq (μ.diffComm i j * h) ≤ μ.p ^ 2 * jNormSq h := by
  have hL : (μ.interactOp i j)ᴴ = μ.interactOp i j := (μ.interactOp_isHermitian i j).eq
  have hLL : μ.interactOp i j * μ.interactOp i j = μ.interactOp i j :=
    μ.interactOp_mul_self i j
  -- the quadratic-form bridge: ‖M h‖² = ⟨h, (Mᴴ M) h⟩.re
  have hq : (jInner (μ.diffComm i j * h) (μ.diffComm i j * h)).re
      = (jInner h (((μ.diffComm i j)ᴴ * μ.diffComm i j) * h)).re := by
    rw [jInner_mul_right, ← Matrix.mul_assoc, jInner_conj_swap', re_star']
  have hform : jNormSq (μ.diffComm i j * h)
      = (jInner h (((μ.diffComm i j)ᴴ * μ.diffComm i j) * h)).re := by
    rw [← hq, jInner_self, Complex.ofReal_re]
  -- the interaction-projection identity
  have hproj : (jInner h (μ.interactOp i j * h)).re
      = jNormSq (μ.interactOp i j * h) := by
    have e1 : jInner h (μ.interactOp i j * h) = jInner (μ.interactOp i j * h) h := by
      rw [jInner_mul_right, hL]
    have e2 : jInner (μ.interactOp i j * h) (μ.interactOp i j * h)
        = jInner (μ.interactOp i j * h) h := by
      rw [jInner_mul_right, hL, ← Matrix.mul_assoc, hLL]
    rw [e1, ← e2, jInner_self, Complex.ofReal_re]
  calc jNormSq (μ.diffComm i j * h)
      = (jInner h (((μ.diffComm i j)ᴴ * μ.diffComm i j) * h)).re := hform
    _ ≤ (jInner h ((((μ.p ^ 2 : ℝ) : ℂ) • μ.interactOp i j) * h)).re :=
        jInner_le_of_le (μ.diffComm_sq_le_interactOp hij) h
    _ = μ.p ^ 2 * jNormSq (μ.interactOp i j * h) := by
        rw [Matrix.smul_mul, jInner_smul_right'', re_ofReal_mul', hproj]
    _ ≤ μ.p ^ 2 * jNormSq h :=
        mul_le_mul_of_nonneg_left (jNormSq_interactOp_le μ i j h) (sq_nonneg μ.p)

/-- **The reversal lemma**: for distinct slots, `‖D_i D_j h‖² ≤ 2‖D_j D_i h‖² + 2p²‖h‖²`,
since `D_i D_j h = D_j D_i h + [D_i, D_j] h` and the commutator term obeys (4.17). -/
private lemma jNormSq_condDiff_condDiff_reversed_le (μ : CondBern ι) {i j : ι}
    (hij : i ≠ j) (h : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.condDiff i * (μ.dist.condDiff j * h))
      ≤ 2 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * h))
        + 2 * μ.p ^ 2 * jNormSq h := by
  have hid : μ.dist.condDiff i * (μ.dist.condDiff j * h)
      = μ.dist.condDiff j * (μ.dist.condDiff i * h) + μ.diffComm i j * h := by
    rw [show μ.diffComm i j = μ.dist.condDiff i * μ.dist.condDiff j
        - μ.dist.condDiff j * μ.dist.condDiff i from rfl, Matrix.sub_mul,
      ← Matrix.mul_assoc (μ.dist.condDiff i) (μ.dist.condDiff j) h,
      ← Matrix.mul_assoc (μ.dist.condDiff j) (μ.dist.condDiff i) h]
    abel
  rw [hid]
  have hpar := jNormSq_add_le_two'' (μ.dist.condDiff j * (μ.dist.condDiff i * h))
    (μ.diffComm i j * h)
  refine hpar.trans ?_
  have hcomm := jNormSq_diffComm_le μ hij h
  linarith

/-! ## The form-parallelogram and Young's inequality -/

/-- Expansion of the squared norm of a difference (private copy). -/
private lemma jNormSq_sub_eq (f g : JVec ι A) :
    jNormSq (f - g) = jNormSq f + jNormSq g - 2 * (jInner f g).re := by
  have e : jInner (f - g) (f - g)
      = jInner f f - jInner f g - jInner g f + jInner g g := by
    rw [jInner_sub_left', jInner_sub_right', jInner_sub_right']
    ring
  have hre := congrArg Complex.re e
  rw [Complex.add_re, Complex.sub_re, Complex.sub_re, jInner_self, Complex.ofReal_re,
    jInner_self, Complex.ofReal_re, jInner_self, Complex.ofReal_re] at hre
  have hgf : (jInner g f).re = (jInner f g).re := by rw [jInner_conj_swap', re_star']
  rw [hgf] at hre
  linarith

/-- **Young's inequality (symmetric form)** for the joint inner product (private copy). -/
private lemma re_jInner_le_half (f g : JVec ι A) :
    (jInner f g).re ≤ (jNormSq f + jNormSq g) / 2 := by
  have h := jNormSq_nonneg (f - g)
  rw [jNormSq_sub_eq] at h
  linarith

/-! ## Energy helpers for the conditioned smoothed vectors -/

/-- **The form-parallelogram for a positive-semidefinite form**: for a matrix `H` with
`0 ≤ H` in the order and any joint vectors `x y`,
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

/-- The energy of a real multiple: `⟨t • v, H (t • v)⟩.re = t² ⟨v, H v⟩.re`. -/
private lemma re_jInner_smul_real_smul_eq {X : Type} [Fintype X] [DecidableEq X]
    (H : Matrix X X ℂ) (t : ℝ) (v : JVec X A) :
    (jInner (((t : ℝ) : ℂ) • v) (H * (((t : ℝ) : ℂ) • v))).re
      = t * t * (jInner v (H * v)).re := by
  rw [Matrix.mul_smul, jInner_real_smul_left', jInner_smul_right'', re_ofReal_mul',
    re_ofReal_mul']
  ring

/-! ## The energy of a smoothed vector -/

/-- **The energy of a smoothed vector**: for `x = F_C z` (with `F_C` the block resolvent and
`H_C` the block operator), `ℰ_C(x) = R (⟨z, F_C z⟩.re − ‖F_C z‖²) ≤ R ⟨z, F_C z⟩.re`: moving
`F_C` across the inner product turns the energy into the quadratic form of
`F_C H_C F_C = R (F_C − F_C²)`, and the dropped term `‖F_C z‖²` is nonnegative because
`F_C² = F_Cᴴ F_C`. -/
private lemma re_jInner_rectOp_rectAvg_mul_le {R : ℝ} (hR : 0 < R)
    (C : Rect (Fin n) (Fin n)) (z : JVec (negDist n q).Supp A) :
    (jInner (rectAvg n q R C * z) (rectOp n q C * (rectAvg n q R C * z))).re
      ≤ R * (jInner z (rectAvg n q R C * z)).re := by
  have hH : (rectOp n q C).PosSemidef := FinDist.varOp_posSemidef (hC_nonneg C)
  have hFh : (rectAvg n q R C)ᴴ = rectAvg n q R C := resolvent_isHermitian hR hH
  have hHh : (rectOp n q C)ᴴ = rectOp n q C := hH.isHermitian.eq
  -- move the left resolvent across the inner product
  have e1 : jInner (rectAvg n q R C * z) (rectOp n q C * (rectAvg n q R C * z))
      = Star.star (jInner z ((rectAvg n q R C * rectOp n q C * rectAvg n q R C) * z)) := by
    rw [← Matrix.mul_assoc (rectOp n q C) (rectAvg n q R C) z, jInner_mul_right,
      Matrix.conjTranspose_mul, hFh, hHh, jInner_conj_swap']
    simp only [← Matrix.mul_assoc]
  have ere := congrArg Complex.re e1
  rw [re_star'] at ere
  -- the product identity F H F = R • (F − F²)
  have hFH : rectAvg n q R C * rectOp n q C = rectOp n q C * rectAvg n q R C :=
    (commute_resolvent hR hH).eq.symm
  have hmR : rectOp n q C * rectAvg n q R C = ((R : ℝ) : ℂ) • (1 - rectAvg n q R C) :=
    mul_resolvent hR hH
  have hprod : (rectAvg n q R C * rectOp n q C * rectAvg n q R C) * z
      = ((R : ℝ) : ℂ) • (rectAvg n q R C * z)
        - ((R : ℝ) : ℂ) • (rectAvg n q R C * (rectAvg n q R C * z)) := by
    rw [hFH, hmR, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_mul, Matrix.mul_assoc, smul_sub]
  -- the dropped term is a squared norm
  have hnB : 0 ≤ (jInner z (rectAvg n q R C * (rectAvg n q R C * z))).re := by
    have e2 : jInner z (rectAvg n q R C * (rectAvg n q R C * z))
        = jInner (rectAvg n q R C * z) (rectAvg n q R C * z) := by
      rw [jInner_mul_right, hFh]
    rw [e2, jInner_self, Complex.ofReal_re]
    exact jNormSq_nonneg _
  rw [ere, hprod, jInner_sub_right', jInner_smul_right'', jInner_smul_right'',
    Complex.sub_re, re_ofReal_mul', re_ofReal_mul']
  have hRB : 0 ≤ R * (jInner z (rectAvg n q R C * (rectAvg n q R C * z))).re :=
    mul_nonneg hR.le hnB
  linarith

/-! ## The commutator part of the energy of a conditioned difference -/

/-- **The commutator part of the energy-of-difference**: with `h = F_C f` and the commutator
vector `u = ([H_C, D_k]) h`, the doubled energy of `t • F_C u` (the second piece of the
form-parallelogram for `ℰ_C(D_k h)`) obeys
`2 ℰ_C(t • F_C u) ≤ 16Rt²‖F_C D_k f‖² + (32Rt⁴p + 4Rt²p) ℰ_C(h)
+ (16Rt⁴ + 2Rt²) c_err b ‖f‖∞²`. Route: the smul identity, the crude resolvent energy
bound `ℰ_C(F_C g) ≤ R‖g‖²` (Young + contraction), eq:single at `h` (with the sign bridge
and the infinity-norm contraction), and the per-block first-difference bound. -/
private lemma re_jInner_two_smul_rectAvg_condDiff_comm_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hR2 : 8 ≤ R ^ 2)
    (C : Rect (Fin n) (Fin n)) (k : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    2 * (jInner (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
        * ((rectOp n q C * (negDist n q).condDiff k
            - (negDist n q).condDiff k * rectOp n q C)
          * rectSmooth n q R C f)))
      (rectOp n q C * (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
        * ((rectOp n q C * (negDist n q).condDiff k
            - (negDist n q).condDiff k * rectOp n q C)
          * rectSmooth n q R C f))))).re
      ≤ 16 * R * (R⁻¹ : ℝ) ^ 2 * jNormSq (rectAvg n q R C
          * ((negDist n q).condDiff k * f))
        + (32 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 4 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
          * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
        + (16 * R * (R⁻¹ : ℝ) ^ 4 + 2 * R * (R⁻¹ : ℝ) ^ 2)
          * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  -- eq:single at the smoothed vector
  have hsingle' : jNormSq (((negDist n q).condDiff k * rectOp n q C
      - rectOp n q C * (negDist n q).condDiff k) * rectSmooth n q R C f)
      ≤ 2 * jNormSq ((negDist n q).condDiff k * rectSmooth n q R C f)
        + 2 * q.p * (jInner (rectSmooth n q R C f)
            (rectOp n q C * rectSmooth n q R C f)).re
        + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq (rectSmooth n q R C f) := by
    have hW : ∑ j, hC C j ≤ 4 * (n : ℝ) := le_of_eq (sum_hC C)
    have hIlam : ∀ x : (negCB n q).dist.Supp, maxDegIn x.1 ≤ dThr n q →
        ∑ j ∈ Finset.univ.erase k, hC C j
          * (if (negCB n q).Interact k j x.1 then 1 else 0)
        ≤ 6 * ((dThr n q : ℝ) ^ 2) := fun x hx => sum_hC_interact_le q hx C k
    have htpd : (negCB n q).p * (6 * ((dThr n q : ℝ) ^ 2)) ≤ 1 := by
      have hq := six_mul_p_mul_dThr_sq_le h1 h2
      change q.p * (6 * ((dThr n q : ℝ) ^ 2)) ≤ 1
      have hr : q.p * (6 * ((dThr n q : ℝ) ^ 2))
          = 6 * q.p * (dThr n q : ℝ) ^ 2 := by ring
      rw [hr]
      linarith
    exact jNormSq_comm_single_le (negCB n q) (hC C) (hC_nonneg C) hW k
      (fun x => maxDegIn x ≤ dThr n q) hbg hIlam (by positivity) htpd
      (rectSmooth n q R C f)
  -- the negation bridge for the commutator sign
  have hneg : jNormSq ((rectOp n q C * (negDist n q).condDiff k
      - (negDist n q).condDiff k * rectOp n q C) * rectSmooth n q R C f)
      = jNormSq (((negDist n q).condDiff k * rectOp n q C
        - rectOp n q C * (negDist n q).condDiff k) * rectSmooth n q R C f) := by
    have hmat : (rectOp n q C * (negDist n q).condDiff k
        - (negDist n q).condDiff k * rectOp n q C)
        = -(((negDist n q).condDiff k * rectOp n q C)
          - rectOp n q C * (negDist n q).condDiff k) := by noncomm_ring
    rw [hmat, Matrix.neg_mul]
    exact jNormSq_neg_eq' _
  -- the commutator bound with the supremum contracted to f
  have hu : jNormSq ((rectOp n q C * (negDist n q).condDiff k
      - (negDist n q).condDiff k * rectOp n q C) * rectSmooth n q R C f)
      ≤ 2 * jNormSq ((negDist n q).condDiff k * rectSmooth n q R C f)
        + 2 * q.p * (jInner (rectSmooth n q R C f)
            (rectOp n q C * rectSmooth n q R C f)).re
        + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f := by
    calc jNormSq ((rectOp n q C * (negDist n q).condDiff k
          - (negDist n q).condDiff k * rectOp n q C) * rectSmooth n q R C f)
        = jNormSq (((negDist n q).condDiff k * rectOp n q C
            - rectOp n q C * (negDist n q).condDiff k) * rectSmooth n q R C f) := hneg
      _ ≤ 2 * jNormSq ((negDist n q).condDiff k * rectSmooth n q R C f)
          + 2 * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (rectSmooth n q R C f) := hsingle'
      _ ≤ 2 * jNormSq ((negDist n q).condDiff k * rectSmooth n q R C f)
          + 2 * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f := by
          have hc1 : 0 ≤ 6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 := by
            have hp : 0 ≤ q.p := q.pos.le
            have hn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
            exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hn)
              (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p))
                (sq_nonneg (4 * (n : ℝ))))
          refine add_le_add (add_le_add (le_refl _) (le_refl _)) ?_
          exact mul_le_mul_of_nonneg_left (infNormSq_rectAvg_mul_le hR0 C f)
            (mul_nonneg hc1 hb0)
  -- the smul identity, generic in the vector
  have hsmul : ∀ g : JVec (negDist n q).Supp A,
      2 * (jInner (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C * g))
        (rectOp n q C * (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C * g)))).re
        = 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ)
          * (jInner (rectAvg n q R C * g) (rectOp n q C * (rectAvg n q R C * g))).re := by
    intro g
    rw [re_jInner_smul_real_smul_eq]
    ring
  -- the crude resolvent energy bound, generic in the vector
  have hcrude : ∀ g : JVec (negDist n q).Supp A,
      (jInner (rectAvg n q R C * g) (rectOp n q C * (rectAvg n q R C * g))).re
        ≤ R * jNormSq g := by
    intro g
    refine (re_jInner_rectOp_rectAvg_mul_le hR0 C g).trans ?_
    have hy := re_jInner_le_half g (rectAvg n q R C * g)
    have hc := jNormSq_rectAvg_mul_le hR0 C g
    have hmid : (jInner g (rectAvg n q R C * g)).re ≤ jNormSq g := by linarith
    exact mul_le_mul_of_nonneg_left hmid hR0.le
  -- the chain
  have hnn2 : 0 ≤ 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hR0.le)) (inv_nonneg.mpr hR0.le)
  have hnn3 : 0 ≤ 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * R := mul_nonneg hnn2 hR0.le
  have hB1 := jNormSq_condDiff_rectSmooth_le hb0 hbg h1 h2 hR hR2 C k f
  have hbE : 16 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (rectSmooth n q R C f)
      (rectOp n q C * rectSmooth n q R C f)).re
      = 2 * (8 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (rectSmooth n q R C f)
          (rectOp n q C * rectSmooth n q R C f)).re) := by ring
  have hbC : 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f
      = 2 * (4 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f) := by ring
  rw [hsmul]
  calc 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (jInner (rectAvg n q R C * ((rectOp n q C
            * (negDist n q).condDiff k - (negDist n q).condDiff k * rectOp n q C)
          * rectSmooth n q R C f)) (rectOp n q C * (rectAvg n q R C * ((rectOp n q C
            * (negDist n q).condDiff k - (negDist n q).condDiff k * rectOp n q C)
          * rectSmooth n q R C f)))).re
      ≤ 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (R * jNormSq ((rectOp n q C
            * (negDist n q).condDiff k - (negDist n q).condDiff k * rectOp n q C)
          * rectSmooth n q R C f)) :=
          mul_le_mul_of_nonneg_left (hcrude ((rectOp n q C * (negDist n q).condDiff k
            - (negDist n q).condDiff k * rectOp n q C) * rectSmooth n q R C f)) hnn2
    _ = 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * R * jNormSq ((rectOp n q C
            * (negDist n q).condDiff k - (negDist n q).condDiff k * rectOp n q C)
          * rectSmooth n q R C f) := by ring
    _ ≤ 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * R * (2 * jNormSq ((negDist n q).condDiff k
            * rectSmooth n q R C f)
          + 2 * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f) :=
          mul_le_mul_of_nonneg_left hu hnn3
    _ ≤ 2 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * R * (8 * jNormSq (rectAvg n q R C
            * ((negDist n q).condDiff k * f))
          + 16 * (R⁻¹ : ℝ) ^ 2 * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + 8 * (R⁻¹ : ℝ) ^ 2 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f
          + 2 * q.p * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f) := by
          refine mul_le_mul_of_nonneg_left ?_ hnn3
          linarith
    _ = 16 * R * (R⁻¹ : ℝ) ^ 2 * jNormSq (rectAvg n q R C
            * ((negDist n q).condDiff k * f))
        + (32 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 4 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
          * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
        + (16 * R * (R⁻¹ : ℝ) ^ 4 + 2 * R * (R⁻¹ : ℝ) ^ 2)
          * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f := by ring

/-! ## The per-slot energy-of-difference bound -/

/-- **The per-slot energy-of-difference bound** (RESOLVENT §3): for one block `C` with
smoothed vector `h = F_C f` and any star vertex `w` of `C`, the energy of the conditioned
first difference obeys `ℰ_C(D_k h) ≤ 2R ⟨D_k f, F_w D_k f⟩.re + 16Rt²‖F_C D_k f‖²
+ (32Rt⁴p + 4Rt²p) ℰ_C(h) + (16Rt⁴ + 2Rt²) c_err b ‖f‖∞²` with `t = 1/R`. Route: the
order-one identity `D_k h = F_C (D_k f) + t • F_C ([H_C, D_k] h)`, the form-parallelogram
for the positive-semidefinite `H_C`, the energy-of-smoothing computation with `F_C ⪯ F_w`
for the first piece, and the commutator bound for the second. -/
lemma re_jInner_rectOp_condDiff_rectSmooth_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hR2 : 8 ≤ R ^ 2)
    (C : Rect (Fin n) (Fin n)) {w : Vert n} (hw : w ∈ rectVerts C)
    (k : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (jInner ((negDist n q).condDiff k * rectSmooth n q R C f)
        (rectOp n q C * ((negDist n q).condDiff k * rectSmooth n q R C f))).re
      ≤ 2 * R * (jInner ((negDist n q).condDiff k * f)
          (starAvg n q R w * ((negDist n q).condDiff k * f))).re
        + 16 * R * (R⁻¹ : ℝ) ^ 2 * jNormSq (rectAvg n q R C
            * ((negDist n q).condDiff k * f))
        + (32 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 4 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
          * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
        + (16 * R * (R⁻¹ : ℝ) ^ 4 + 2 * R * (R⁻¹ : ℝ) ^ 2)
          * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hH : (rectOp n q C).PosSemidef := FinDist.varOp_posSemidef (hC_nonneg C)
  have hnnH : 0 ≤ rectOp n q C := Matrix.nonneg_iff_posSemidef.mpr hH
  -- the moving-difference identity
  have hid : (negDist n q).condDiff k * rectSmooth n q R C f
      = rectAvg n q R C * ((negDist n q).condDiff k * f)
        + ((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * (negDist n q).condDiff k
              - (negDist n q).condDiff k * rectOp n q C)
            * rectSmooth n q R C f)) := by
    exact condDiff_resolvent_vec_eq (negCB n q) (hC C) (hC_nonneg C) hR0 k f
      (rectSmooth n q R C f) (by rfl)
  -- the F_C (D_k f) part, compared to the star average
  have hA : (jInner (rectAvg n q R C * ((negDist n q).condDiff k * f))
        (rectOp n q C * (rectAvg n q R C * ((negDist n q).condDiff k * f)))).re
      ≤ R * (jInner ((negDist n q).condDiff k * f)
          (starAvg n q R w * ((negDist n q).condDiff k * f))).re := by
    refine (re_jInner_rectOp_rectAvg_mul_le hR0 C ((negDist n q).condDiff k * f)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (jInner_le_of_le (rectAvg_le_starAvg hR0 C hw) ((negDist n q).condDiff k * f)) hR0.le
  have hA2 : 2 * (jInner (rectAvg n q R C * ((negDist n q).condDiff k * f))
        (rectOp n q C * (rectAvg n q R C * ((negDist n q).condDiff k * f)))).re
      ≤ 2 * R * (jInner ((negDist n q).condDiff k * f)
          (starAvg n q R w * ((negDist n q).condDiff k * f))).re := by
    have h : 2 * (jInner (rectAvg n q R C * ((negDist n q).condDiff k * f))
        (rectOp n q C * (rectAvg n q R C * ((negDist n q).condDiff k * f)))).re
        ≤ 2 * (R * (jInner ((negDist n q).condDiff k * f)
          (starAvg n q R w * ((negDist n q).condDiff k * f))).re) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    rw [show 2 * (R * (jInner ((negDist n q).condDiff k * f)
          (starAvg n q R w * ((negDist n q).condDiff k * f))).re)
        = 2 * R * (jInner ((negDist n q).condDiff k * f)
          (starAvg n q R w * ((negDist n q).condDiff k * f))).re from by ring] at h
    exact h
  -- the commutator part
  have hB := re_jInner_two_smul_rectAvg_condDiff_comm_le hb0 hbg h1 h2 hR hR2 C k f
  -- the form-parallelogram
  rw [hid]
  refine (re_jInner_add_le_two (rectOp n q C) hnnH
    (rectAvg n q R C * ((negDist n q).condDiff k * f))
    (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
      * ((rectOp n q C * (negDist n q).condDiff k
          - (negDist n q).condDiff k * rectOp n q C)
        * rectSmooth n q R C f)))).trans ?_
  have hAB := add_le_add hA2 hB
  linarith

/-! ## The per-block second-difference bound -/

/-- `48/R² ≤ 1/2` when `0 < R` and `96 ≤ R²`. -/
private lemma forty_eight_inv_sq_le_half {R : ℝ} (hR : 0 < R) (h96 : 96 ≤ R ^ 2) :
    48 * (R⁻¹ : ℝ) ^ 2 ≤ 1 / 2 := by
  have hx2 : 0 ≤ (R⁻¹ : ℝ) ^ 2 := pow_nonneg (inv_nonneg.mpr hR.le) 2
  have hinv : (R⁻¹ : ℝ) ^ 2 * R ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hR.ne', one_pow]
  nlinarith [h96, hx2, hinv]

/-- **The second-order commutator bound at a generic vector** (manuscript eq:second at `g`
with the block weights `w = h_C`, `w_max = 4n`, combined with the reversal of the double
difference): for distinct slots `i ≠ j`,
`‖([H_C, D_j D_i]) g‖² ≤ 24 ‖D_j D_i g‖² + 48 p (‖D_i g‖² + ‖D_j g‖²) + 400 p² ‖g‖²
+ 8 p (ℰ_C(D_i g) + ℰ_C(D_j g)) + 48 p² ℰ_C(g) + c_err,2 b ‖g‖∞²`,
where `c_err,2 = 120 c_err + 32 p³ · 4n` with `c_err = 6p · 4n + 4p² (4n)²`. The constant
`400 = 384 + 16` absorbs the reversal remainder `2p²‖g‖²` scaled by `8`. -/
private lemma jNormSq_varOp_condDiff_condDiff_le {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n) (hij : i ≠ j)
    (g : JVec (negDist n q).Supp A) :
    jNormSq ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
        - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C) * g)
      ≤ 24 * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
        + 48 * (q.p * jNormSq ((negDist n q).condDiff i * g))
        + 48 * (q.p * jNormSq ((negDist n q).condDiff j * g))
        + 400 * (q.p ^ 2 * jNormSq g)
        + 8 * (q.p * (jInner ((negDist n q).condDiff i * g)
            (rectOp n q C * ((negDist n q).condDiff i * g))).re)
        + 8 * (q.p * (jInner ((negDist n q).condDiff j * g)
            (rectOp n q C * ((negDist n q).condDiff j * g))).re)
        + 48 * (q.p ^ 2 * (jInner g (rectOp n q C * g)).re)
        + 120 * ((6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq g)
        + 32 * (q.p ^ 3 * (4 * (n : ℝ)) * b * (negDist n q).infNormSq g) := by
  -- eq:second at g with the block weights
  have hW : ∑ k, hC C k ≤ 4 * (n : ℝ) := le_of_eq (sum_hC C)
  have hdi : ∀ x : (negCB n q).dist.Supp, maxDegIn x.1 ≤ dThr n q →
      ∑ k ∈ Finset.univ.erase i, hC C k
        * (if (negCB n q).Interact i k x.1 then 1 else 0)
      ≤ 6 * ((dThr n q : ℝ) ^ 2) := fun x hx => sum_hC_interact_le q hx C i
  have hdj : ∀ x : (negCB n q).dist.Supp, maxDegIn x.1 ≤ dThr n q →
      ∑ k ∈ Finset.univ.erase j, hC C k
        * (if (negCB n q).Interact j k x.1 then 1 else 0)
      ≤ 6 * ((dThr n q : ℝ) ^ 2) := fun x hx => sum_hC_interact_le q hx C j
  have htpd : (negCB n q).p * (6 * ((dThr n q : ℝ) ^ 2)) ≤ 1 := by
    have hq := six_mul_p_mul_dThr_sq_le h1 h2
    change q.p * (6 * ((dThr n q : ℝ) ^ 2)) ≤ 1
    have hr : q.p * (6 * ((dThr n q : ℝ) ^ 2))
        = 6 * q.p * (dThr n q : ℝ) ^ 2 := by ring
    rw [hr]
    linarith
  have hsecond' : jNormSq ((rectOp n q C * ((negDist n q).condDiff j
          * (negDist n q).condDiff i)
        - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C) * g)
      ≤ 8 * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
        + 8 * jNormSq ((negDist n q).condDiff i * ((negDist n q).condDiff j * g))
        + 48 * (q.p * jNormSq ((negDist n q).condDiff i * g))
        + 48 * (q.p * jNormSq ((negDist n q).condDiff j * g))
        + 384 * (q.p ^ 2 * jNormSq g)
        + 8 * (q.p * (jInner ((negDist n q).condDiff i * g)
            (rectOp n q C * ((negDist n q).condDiff i * g))).re)
        + 8 * (q.p * (jInner ((negDist n q).condDiff j * g)
            (rectOp n q C * ((negDist n q).condDiff j * g))).re)
        + 48 * (q.p ^ 2 * (jInner g (rectOp n q C * g)).re)
        + 120 * ((6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq g)
        + 32 * (q.p ^ 3 * (4 * (n : ℝ)) * b * (negDist n q).infNormSq g) :=
    jNormSq_comm_two_le (negCB n q) (hC C) (hC_nonneg C) (hC_le_two C) hW i j hij
      (fun x => maxDegIn x ≤ dThr n q) hbg hdi hdj (by positivity) htpd g
  -- the reversal of the double difference
  have hrev : jNormSq ((negDist n q).condDiff i * ((negDist n q).condDiff j * g))
      ≤ 2 * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
        + 2 * q.p ^ 2 * jNormSq g :=
    jNormSq_condDiff_condDiff_reversed_le (negCB n q) hij g
  -- the ring bridge for the 400 = 384 + 8 · 2 split
  have hbr : 400 * (q.p ^ 2 * jNormSq g)
      = 384 * (q.p ^ 2 * jNormSq g) + 8 * (2 * q.p ^ 2 * jNormSq g) := by ring
  linarith

/-- **The per-block second-difference bound** (RESOLVENT §3): for one block `C` with smoothed
vector `h = F_C f` and distinct slots `i ≠ j`,
`‖D_j D_i h‖² ≤ 4‖F_C D_j D_i f‖² + 192 p t² (‖D_i h‖² + ‖D_j h‖²) + 1600 p² t² ‖f‖²
+ 32 p t² (ℰ_C(D_i h) + ℰ_C(D_j h)) + 192 p² t² ℰ_C(h) + 4 t² c_err,2 b ‖f‖∞²`
with `t = 1/R` and `c_err,2 = 120 c_err + 32 p³ · 4n`, `c_err = 6p · 4n + 4p² (4n)²`.
Route: the order-two identity `D_j D_i h = F_C (D_j D_i f) + t • F_C ([H_C, D_j D_i] h)`,
the parallelogram inequality, the contraction of `F_C`, and the commutator bound
`jNormSq_varOp_condDiff_condDiff_le`; the reproduced `48 t² ‖D_j D_i h‖²` is absorbed
because `48 t² ≤ 1/2` when `R² ≥ 96`. -/
lemma jNormSq_condDiff_condDiff_rectSmooth_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2)
    (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n) (hij : i ≠ j)
    (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * rectSmooth n q R C f))
      ≤ 4 * jNormSq (rectAvg n q R C
          * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
        + 192 * q.p * (R⁻¹ : ℝ) ^ 2 * (jNormSq ((negDist n q).condDiff i
              * rectSmooth n q R C f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
        + 1600 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * jNormSq f
        + 32 * q.p * (R⁻¹ : ℝ) ^ 2 * ((jInner ((negDist n q).condDiff i
              * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re
            + (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
        + 192 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (jInner (rectSmooth n q R C f)
            (rectOp n q C * rectSmooth n q R C f)).re
        + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
            * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ht2 : 0 ≤ (R⁻¹ : ℝ) * (R⁻¹ : ℝ) :=
    mul_nonneg (inv_nonneg.mpr hR0.le) (inv_nonneg.mpr hR0.le)
  -- the commutator bound at the smoothed vector
  have hcomm := jNormSq_varOp_condDiff_condDiff_le hbg h1 h2 C i j hij
    (rectSmooth n q R C f)
  -- the order-two moving-difference identity
  have hid : (negDist n q).condDiff j
      * ((negDist n q).condDiff i * rectSmooth n q R C f)
      = rectAvg n q R C * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f))
        + ((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
              - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C)
            * rectSmooth n q R C f)) := by
    exact condDiff_condDiff_resolvent_vec_eq (negCB n q) (hC C) (hC_nonneg C) hR0 i j f
      (rectSmooth n q R C f) (by rfl)
  -- parallelogram
  have hpar : jNormSq ((negDist n q).condDiff j
      * ((negDist n q).condDiff i * rectSmooth n q R C f))
      ≤ 2 * jNormSq (rectAvg n q R C
          * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
        + 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
          * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
              - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C)
            * rectSmooth n q R C f))) := by
    rw [hid]
    exact jNormSq_add_le_two'' _ _
  -- the commutator part: smul, contraction, eq:second
  have hv : jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
      * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
          - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C)
        * rectSmooth n q R C f)))
      ≤ (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (24 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R C f))
          + 48 * (q.p * jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f))
          + 48 * (q.p * jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
          + 400 * (q.p ^ 2 * jNormSq (rectSmooth n q R C f))
          + 8 * (q.p * (jInner ((negDist n q).condDiff i * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re)
          + 8 * (q.p * (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
          + 48 * (q.p ^ 2 * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re)
          + 120 * ((6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f))
          + 32 * (q.p ^ 3 * (4 * (n : ℝ)) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f))) := by
    calc jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
            * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
                - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C)
              * rectSmooth n q R C f)))
        = (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq (rectAvg n q R C
            * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
                - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C)
              * rectSmooth n q R C f)) := jNormSq_smul_real_eq _ _
      _ ≤ (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((rectOp n q C
            * ((negDist n q).condDiff j * (negDist n q).condDiff i)
            - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C)
          * rectSmooth n q R C f) :=
          mul_le_mul_of_nonneg_left
            (jNormSq_rectAvg_mul_le hR0 C ((rectOp n q C
              * ((negDist n q).condDiff j * (negDist n q).condDiff i)
              - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C)
            * rectSmooth n q R C f)) ht2
      _ ≤ (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (24 * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R C f))
          + 48 * (q.p * jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f))
          + 48 * (q.p * jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
          + 400 * (q.p ^ 2 * jNormSq (rectSmooth n q R C f))
          + 8 * (q.p * (jInner ((negDist n q).condDiff i * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re)
          + 8 * (q.p * (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
          + 48 * (q.p ^ 2 * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re)
          + 120 * ((6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f))
          + 32 * (q.p ^ 3 * (4 * (n : ℝ)) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f))) :=
          mul_le_mul_of_nonneg_left hcomm ht2
  -- the norm and supremum contractions
  have hNh : jNormSq (rectSmooth n q R C f) ≤ jNormSq f :=
    jNormSq_rectAvg_mul_le hR0 C f
  have hinf : (negDist n q).infNormSq (rectSmooth n q R C f)
      ≤ (negDist n q).infNormSq f := infNormSq_rectAvg_mul_le hR0 C f
  -- the absorption input
  have hchain : jNormSq ((negDist n q).condDiff j
      * ((negDist n q).condDiff i * rectSmooth n q R C f))
    ≤ (2 * jNormSq (rectAvg n q R C
        * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
        + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
          * (jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
        + 800 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * jNormSq f
        + 16 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
          * ((jInner ((negDist n q).condDiff i * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re
            + (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
        + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * (jInner (rectSmooth n q R C f)
            (rectOp n q C * rectSmooth n q R C f)).re
        + 240 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f
        + 64 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 3 * (4 * (n : ℝ)) * b
          * (negDist n q).infNormSq f)
      + 48 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * rectSmooth n q R C f)) := by
    have hc1 : 0 ≤ 6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 := by
      have hp : 0 ≤ q.p := q.pos.le
      have hn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hn)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p))
          (sq_nonneg (4 * (n : ℝ))))
    have hn4 : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
    have hcN : 0 ≤ 800 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (inv_nonneg.mpr hR0.le)) (inv_nonneg.mpr hR0.le)) (sq_nonneg q.p)
    have hcE : 0 ≤ 240 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (inv_nonneg.mpr hR0.le)) (inv_nonneg.mpr hR0.le)) hc1) hb0
    have hc3 : 0 ≤ 64 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 3 * (4 * (n : ℝ)) * b :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (inv_nonneg.mpr hR0.le)) (inv_nonneg.mpr hR0.le))
        (pow_nonneg (q.pos.le) 3)) hn4) hb0
    have hlastN : 800 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2
        * jNormSq (rectSmooth n q R C f)
        ≤ 800 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * jNormSq f :=
      mul_le_mul_of_nonneg_left hNh hcN
    have hlastE : 240 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
        * (negDist n q).infNormSq (rectSmooth n q R C f)
        ≤ 240 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f :=
      mul_le_mul_of_nonneg_left hinf hcE
    have hlast3 : 64 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 3 * (4 * (n : ℝ)) * b
        * (negDist n q).infNormSq (rectSmooth n q R C f)
        ≤ 64 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 3 * (4 * (n : ℝ)) * b
          * (negDist n q).infNormSq f :=
      mul_le_mul_of_nonneg_left hinf hc3
    have hstep : 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
        * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
            - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C)
          * rectSmooth n q R C f)))
        ≤ 48 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R C f))
          + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
            * (jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
              + jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
          + 800 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2
            * jNormSq (rectSmooth n q R C f)
          + 16 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
            * ((jInner ((negDist n q).condDiff i * rectSmooth n q R C f)
                (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re
              + (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
                (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
          + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + 240 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq (rectSmooth n q R C f)
          + 64 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 3 * (4 * (n : ℝ)) * b
            * (negDist n q).infNormSq (rectSmooth n q R C f) := by
      calc 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
              * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
                  - ((negDist n q).condDiff j * (negDist n q).condDiff i)
                    * rectOp n q C)
                * rectSmooth n q R C f)))
          ≤ 2 * ((R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (24 * jNormSq ((negDist n q).condDiff j
                * ((negDist n q).condDiff i * rectSmooth n q R C f))
              + 48 * (q.p * jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f))
              + 48 * (q.p * jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
              + 400 * (q.p ^ 2 * jNormSq (rectSmooth n q R C f))
              + 8 * (q.p * (jInner ((negDist n q).condDiff i * rectSmooth n q R C f)
                  (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re)
              + 8 * (q.p * (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
                  (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
              + 48 * (q.p ^ 2 * (jInner (rectSmooth n q R C f)
                  (rectOp n q C * rectSmooth n q R C f)).re)
              + 120 * ((6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
                  * (negDist n q).infNormSq (rectSmooth n q R C f))
              + 32 * (q.p ^ 3 * (4 * (n : ℝ)) * b
                  * (negDist n q).infNormSq (rectSmooth n q R C f)))) := by linarith
        _ = 48 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * rectSmooth n q R C f))
            + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
              * (jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
                + jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
            + 800 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2
              * jNormSq (rectSmooth n q R C f)
            + 16 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
              * ((jInner ((negDist n q).condDiff i * rectSmooth n q R C f)
                  (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re
                + (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
                  (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
            + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * (jInner (rectSmooth n q R C f)
                (rectOp n q C * rectSmooth n q R C f)).re
            + 240 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
                + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f)
            + 64 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 3 * (4 * (n : ℝ)) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f) := by ring
    calc jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * rectSmooth n q R C f))
        ≤ 2 * jNormSq (rectAvg n q R C
            * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
          + 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (rectAvg n q R C
            * ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
                - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C)
              * rectSmooth n q R C f))) := hpar
      _ ≤ 2 * jNormSq (rectAvg n q R C
            * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
          + (48 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * rectSmooth n q R C f))
            + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
              * (jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
                + jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
            + 800 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2
              * jNormSq (rectSmooth n q R C f)
            + 16 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
              * ((jInner ((negDist n q).condDiff i * rectSmooth n q R C f)
                  (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re
                + (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
                  (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
            + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * (jInner (rectSmooth n q R C f)
                (rectOp n q C * rectSmooth n q R C f)).re
            + 240 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
                + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f)
            + 64 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 3 * (4 * (n : ℝ)) * b
              * (negDist n q).infNormSq (rectSmooth n q R C f)) :=
          add_le_add (le_refl _) hstep
      _ ≤ (2 * jNormSq (rectAvg n q R C
            * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
          + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
            * (jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
              + jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
          + 800 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * jNormSq f
          + 16 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
            * ((jInner ((negDist n q).condDiff i * rectSmooth n q R C f)
                (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re
              + (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
                (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
          + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * (jInner (rectSmooth n q R C f)
              (rectOp n q C * rectSmooth n q R C f)).re
          + 240 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f
          + 64 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 3 * (4 * (n : ℝ)) * b
            * (negDist n q).infNormSq f)
        + 48 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * jNormSq ((negDist n q).condDiff j
            * ((negDist n q).condDiff i * rectSmooth n q R C f)) := by
          linarith
  -- absorb the reproduced term
  have hc48 : 48 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) ≤ 1 / 2 := by
    rw [show 48 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) = 48 * (R⁻¹ : ℝ) ^ 2 from by ring]
    exact forty_eight_inv_sq_le_half hR0 hR96
  have habs := absorb_half (jNormSq_nonneg _) hc48 hchain
  rw [show 2 * (2 * jNormSq (rectAvg n q R C
        * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
        + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
          * (jNormSq ((negDist n q).condDiff i * rectSmooth n q R C f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
        + 800 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * jNormSq f
        + 16 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p
          * ((jInner ((negDist n q).condDiff i * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re
            + (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
        + 96 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 2 * (jInner (rectSmooth n q R C f)
            (rectOp n q C * rectSmooth n q R C f)).re
        + 240 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f
        + 64 * (R⁻¹ : ℝ) * (R⁻¹ : ℝ) * q.p ^ 3 * (4 * (n : ℝ)) * b
          * (negDist n q).infNormSq f)
      = 4 * jNormSq (rectAvg n q R C
          * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
        + 192 * q.p * (R⁻¹ : ℝ) ^ 2 * (jNormSq ((negDist n q).condDiff i
              * rectSmooth n q R C f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R C f))
        + 1600 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * jNormSq f
        + 32 * q.p * (R⁻¹ : ℝ) ^ 2 * ((jInner ((negDist n q).condDiff i
              * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff i * rectSmooth n q R C f))).re
            + (jInner ((negDist n q).condDiff j * rectSmooth n q R C f)
              (rectOp n q C * ((negDist n q).condDiff j * rectSmooth n q R C f))).re)
        + 192 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (jInner (rectSmooth n q R C f)
            (rectOp n q C * rectSmooth n q R C f)).re
        + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
              + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
            * (negDist n q).infNormSq f from by ring] at habs
  exact habs

/-! ## The crude resolvent energy bound (public interface) -/

/-- **The crude resolvent energy bound, generic in the vector**: for any joint vector
`g`, the energy of the smoothed vector `F_C g` obeys `ℰ_C(F_C g) ≤ R ‖g‖²`. Route: the
energy-of-smoothed-vector bound `ℰ_C(F_C g) ≤ R ⟨g, F_C g⟩.re`, then Cauchy–Schwarz with
the contraction of `F_C`. Used by `QueryBound.lean` at `g = t • a_C` to bound the energy
of the query error `q_C = F_C (t • a_C)`. -/
lemma re_jInner_rectOp_rectAvg_mul_le' {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (g : JVec (negDist n q).Supp A) :
    (jInner (rectAvg n q R C * g) (rectOp n q C * (rectAvg n q R C * g))).re
      ≤ R * jNormSq g := by
  refine (re_jInner_rectOp_rectAvg_mul_le hR C g).trans ?_
  have hy := re_jInner_le_half g (rectAvg n q R C * g)
  have hc := jNormSq_rectAvg_mul_le hR C g
  have hmid : (jInner g (rectAvg n q R C * g)).re ≤ jNormSq g := by linarith
  exact mul_le_mul_of_nonneg_left hmid hR.le

/-- **The second-order commutator bound at a generic vector, public interface**: the
private `jNormSq_varOp_condDiff_condDiff_le` (manuscript eq:second at `g` with the block
weights `w = h_C`, `w_max = 4n`, combined with the reversal of the double difference)
re-exported for `QueryBound.lean`'s P₂(q) route. -/
lemma jNormSq_rectOp_condDiff_condDiff_le' {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n) (hij : i ≠ j)
    (g : JVec (negDist n q).Supp A) :
    jNormSq ((rectOp n q C * ((negDist n q).condDiff j * (negDist n q).condDiff i)
        - ((negDist n q).condDiff j * (negDist n q).condDiff i) * rectOp n q C) * g)
      ≤ 24 * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * g))
        + 48 * (q.p * jNormSq ((negDist n q).condDiff i * g))
        + 48 * (q.p * jNormSq ((negDist n q).condDiff j * g))
        + 400 * (q.p ^ 2 * jNormSq g)
        + 8 * (q.p * (jInner ((negDist n q).condDiff i * g)
            (rectOp n q C * ((negDist n q).condDiff i * g))).re)
        + 8 * (q.p * (jInner ((negDist n q).condDiff j * g)
            (rectOp n q C * ((negDist n q).condDiff j * g))).re)
        + 48 * (q.p ^ 2 * (jInner g (rectOp n q C * g)).re)
        + 120 * ((6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq g)
        + 32 * (q.p ^ 3 * (4 * (n : ℝ)) * b * (negDist n q).infNormSq g) :=
  jNormSq_varOp_condDiff_condDiff_le hbg h1 h2 C i j hij g

end QuantumQueryProblems.FourCycle.Improved
