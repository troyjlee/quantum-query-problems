import QuantumQueryProblems.FourCycle.Improved.Partial

/-!
# The two-star resolvent estimate (Milestone 4, RESOLVENT.md §2)

Let `H = varOp (λ + λ')` with complementary nonnegative weights, `L = varOp λ` a partial
sum, `F_C = (I + tH)⁻¹` and `F_L = (I + tL)⁻¹` the resolvents at scale `t = R⁻¹`.  The
quadratic-form estimate of `Partial.lean` gives, for every `u`,

`t² ‖L' (F_C u)‖² ≤ (9/2) ‖u‖² + 8 t² p λmax λ'max b ‖u‖∞²`

(Lemma `qf_resolvent_le`), provided `t p d ≤ 1`.  Combining this with the operator identity
`(I + tL) F_C = I − t L' F_C`, the self-adjoint resolution of the identity

`‖F_C v‖² = ⟨F_L v, (I + tL) F_C (F_C v)⟩.re`

and Young's inequality gives the two-star estimate (`jNormSq_resolvent_partial_le`):

`‖F_C v‖² ≤ 13 ‖F_L v‖² + 8 t² p λmax λ'max b ‖v‖∞²`.

This is the resolvent analogue of eq:heat-res in manuscript §6; no order comparison between
resolvents of partial sums is assumed.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-! ## Inner-product algebra -/

/-- `jInner` is subtractive in the second argument. -/
private lemma jInner_sub_right' (f g h : JVec ι A) :
    jInner f (g - h) = jInner f g - jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_sub, Matrix.trace_sub]

/-- `jInner` is subtractive in the first argument. -/
private lemma jInner_sub_left' (f g h : JVec ι A) :
    jInner (f - g) h = jInner f h - jInner g h := by
  simp only [jInner_eq_trace, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

/-- `jInner` swaps its arguments under conjugation. -/
private lemma jInner_conj_swap (f g : JVec ι A) : jInner g f = star (jInner f g) := by
  rw [jInner_eq_trace, jInner_eq_trace, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The real part ignores conjugation. -/
private lemma re_star (z : ℂ) : (star z).re = z.re := by
  rw [Complex.star_def, Complex.conj_re]

/-- `jInner` reverses sign in the second argument. -/
private lemma jInner_neg_right' (f g : JVec ι A) :
    jInner f (-g) = -(jInner f g) := by
  simp only [jInner_eq_trace, Matrix.mul_neg, Matrix.trace_neg]

/-- Negation preserves the squared norm. -/
private lemma jNormSq_neg (f : JVec ι A) : jNormSq (-f) = jNormSq f := by
  have h : -f = (-1 : ℂ) • f := by simp
  rw [h, jNormSq_smul]
  simp

/-- Expansion of the squared norm of a difference. -/
private lemma jNormSq_sub_eq (f g : JVec ι A) :
    jNormSq (f - g) = jNormSq f + jNormSq g - 2 * (jInner f g).re := by
  have e : jInner (f - g) (f - g)
      = jInner f f - jInner f g - jInner g f + jInner g g := by
    rw [jInner_sub_left', jInner_sub_right', jInner_sub_right']
    ring
  have hre := congrArg Complex.re e
  rw [Complex.add_re, Complex.sub_re, Complex.sub_re, jInner_self, Complex.ofReal_re,
    jInner_self, Complex.ofReal_re, jInner_self, Complex.ofReal_re] at hre
  have hgf : (jInner g f).re = (jInner f g).re := by rw [jInner_conj_swap, re_star]
  rw [hgf] at hre
  linarith

/-- Expansion of the squared norm of a sum. -/
private lemma jNormSq_add_eq (f g : JVec ι A) :
    jNormSq (f + g) = jNormSq f + jNormSq g + 2 * (jInner f g).re := by
  have h := jNormSq_sub_eq f (-g)
  rw [sub_neg_eq_add, jNormSq_neg, jInner_neg_right', Complex.neg_re] at h
  linarith

/-- **Young's inequality (symmetric form)** for the joint inner product. -/
private lemma re_jInner_le_half (f g : JVec ι A) :
    (jInner f g).re ≤ (jNormSq f + jNormSq g) / 2 := by
  have h := jNormSq_nonneg (f - g)
  rw [jNormSq_sub_eq] at h
  linarith

/-- Real rescaling of both arguments leaves `jInner` unchanged. -/
private lemma jInner_smul_smul_inv (a : ℝ) (ha : a ≠ 0) (f g : JVec ι A) :
    jInner (((a : ℝ) : ℂ) • f) (((a⁻¹ : ℝ) : ℂ) • g) = jInner f g := by
  classical
  unfold jInner
  refine Finset.sum_congr rfl fun x _ => ?_
  change qInner (((a : ℝ) : ℂ) • f x) (((a⁻¹ : ℝ) : ℂ) • g x) = qInner (f x) (g x)
  rw [qInner_smul_left, qInner_smul_right, Complex.star_def, Complex.conj_ofReal]
  have h1 : ((a : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ ha, Complex.ofReal_one]
  rw [← mul_assoc, h1, one_mul]

/-- **Young's inequality (parameterized)** for the joint inner product. -/
private lemma re_jInner_le_sq {a : ℝ} (ha : 0 < a) (f g : JVec ι A) :
    (jInner f g).re ≤ a ^ 2 / 2 * jNormSq f + 1 / (2 * a ^ 2) * jNormSq g := by
  have h1 : jInner f g = jInner (((a : ℝ) : ℂ) • f) (((a⁻¹ : ℝ) : ℂ) • g) :=
    (jInner_smul_smul_inv a ha.ne' f g).symm
  have h2 := re_jInner_le_half (((a : ℝ) : ℂ) • f) (((a⁻¹ : ℝ) : ℂ) • g)
  rw [jNormSq_smul, jNormSq_smul, Complex.normSq_ofReal, Complex.normSq_ofReal] at h2
  rw [h1]
  exact h2.trans (le_of_eq (by
    have ha' : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    field_simp))

/-- Triangle inequality in squared form: `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
private lemma jNormSq_add_le_two (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h := re_jInner_le_half f g
  rw [jNormSq_add_eq]
  linarith

/-- `jInner` reverses sign in the first argument. -/
private lemma jInner_neg_left' (f g : JVec ι A) :
    jInner (-f) g = -(jInner f g) := by
  simp only [jInner_eq_trace, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg]

/-- `jInner` is homogeneous in the second argument. -/
private lemma jInner_smul_right'' (c : ℂ) (f g : JVec ι A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The real part of a real multiple. -/
private lemma re_ofReal_mul' (r : ℝ) (z : ℂ) : (((r : ℝ) : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Young's inequality with absolute value** for the joint inner product. -/
private lemma abs_re_jInner_le_sq {a : ℝ} (ha : 0 < a) (f g : JVec ι A) :
    |(jInner f g).re| ≤ a ^ 2 / 2 * jNormSq f + 1 / (2 * a ^ 2) * jNormSq g := by
  have h1 := re_jInner_le_sq (a := a) ha f g
  have h2 := re_jInner_le_sq (a := a) ha (-f) g
  rw [jInner_neg_left', jNormSq_neg, Complex.neg_re] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **Young's inequality (parameterized by the square)** for the joint inner product. -/
private lemma re_jInner_le_mul {m : ℝ} (hm : 0 < m) (f g : JVec ι A) :
    (jInner f g).re ≤ m / 2 * jNormSq f + 1 / (2 * m) * jNormSq g := by
  have h := re_jInner_le_sq (a := Real.sqrt m) (Real.sqrt_pos.mpr hm) f g
  rw [Real.sq_sqrt hm.le] at h
  exact h

/-- **Young's inequality with absolute value (parameterized by the square)**. -/
private lemma abs_re_jInner_le_mul {m : ℝ} (hm : 0 < m) (f g : JVec ι A) :
    |(jInner f g).re| ≤ m / 2 * jNormSq f + 1 / (2 * m) * jNormSq g := by
  have h1 := re_jInner_le_mul hm f g
  have h2 := re_jInner_le_mul hm (-f) g
  rw [jInner_neg_left', jNormSq_neg, Complex.neg_re] at h2
  rw [abs_le]
  constructor <;> linarith

/-! ## Step 1: the partial sum after the full resolvent -/

/-- Triangle inequality in squared form, differences: `‖f - g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
private lemma jNormSq_sub_le_two (f g : JVec ι A) :
    jNormSq (f - g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h := jNormSq_add_le_two f (-g)
  rw [← sub_eq_add_neg, jNormSq_neg] at h
  exact h

/-- **The partial sum after the full resolvent** (RESOLVENT.md §2).  With `H = varOp (λ + λ')`,
`L' = varOp λ'` and `F_C = (I + H/R)⁻¹`, the quadratic-form estimate of `Partial.lean`
(applied with the roles of `λ` and `λ'` exchanged, at `g = F_C u`) gives, for every joint
vector `u` on every finite workspace, provided `p d ≤ R`:

`‖L' (F_C u)‖² ≤ 6 R² ‖u‖² + 8 p λmax λ'max b ‖u‖∞²`. -/
private lemma jNormSq_varOp_mul_resolvent_le (μ : CondBern ι) (lam lam' : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i) {lmax lmax' : ℝ}
    (hlmax : ∑ i, lam i ≤ lmax) (hlmax' : ∑ i, lam' i ≤ lmax')
    (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ} (hb0 : 0 ≤ b)
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hdlam : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hdlam' : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam' j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) {R : ℝ} (hR : 0 < R) (htpd : μ.p * d ≤ R)
    (u : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.varOp lam' * (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u))
      ≤ 6 * R ^ 2 * jNormSq u + 8 * μ.p * lmax * lmax' * b * μ.dist.infNormSq u := by
  have hfun : (fun j => lam' j + lam j) = (fun j => lam j + lam' j) :=
    funext fun j => add_comm _ _
  have hw : ∀ i, 0 ≤ lam i + lam' i := fun i => add_nonneg (hlam i) (hlam' i)
  have hHpsd : (μ.dist.varOp (fun j => lam j + lam' j)).PosSemidef :=
    μ.dist.varOp_posSemidef hw
  -- the quadratic-form estimate with the roles of `λ` and `λ'` exchanged, at `g = F_C u`
  have hmain := jNormSq_varOp_partial_le μ lam' lam hlam' hlam hlmax' hlmax G hb0 hb
    hdlam' hdlam hd0 (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
  rw [hfun] at hmain
  -- the resolvent identity `H F_C = R (I - F_C)`
  have e1 : μ.dist.varOp (fun j => lam j + lam' j)
        * (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
      = ((R : ℝ) : ℂ) • (u - resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u) := by
    rw [← Matrix.mul_assoc, mul_resolvent hR hHpsd, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.one_mul]
  rw [e1, jNormSq_smul, Complex.normSq_ofReal, jInner_smul_right'', re_ofReal_mul'] at hmain
  -- the two contractions of the resolvent
  have hc : jNormSq (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u) ≤ jNormSq u :=
    FinDist.jNormSq_resolvent_mul_le (ρ := μ.dist) hR hw u
  have hcinf : μ.dist.infNormSq (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
      ≤ μ.dist.infNormSq u :=
    FinDist.infNormSq_resolvent_mul_le (ρ := μ.dist) hR hw u
  -- the Hilbert-norm term: `R² ‖u - F_C u‖² ≤ 4 R² ‖u‖²`
  have hA : R * R * jNormSq (u - resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
      ≤ 4 * R ^ 2 * jNormSq u := by
    have htri := jNormSq_sub_le_two u
      (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
    have hle : jNormSq (u - resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
        ≤ 4 * jNormSq u := by linarith
    exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hR.le hR.le)).trans
      (le_of_eq (by ring))
  -- the energy term: `⟨F_C u, u - F_C u⟩.re ≤ ‖u‖²`
  have hkey : (jInner (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
        (u - resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)).re
      ≤ jNormSq u := by
    have hsub : (jInner (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
          (u - resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)).re
        = (jInner (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u) u).re
          - jNormSq (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u) := by
      rw [jInner_sub_right', jInner_self, Complex.sub_re, Complex.ofReal_re]
    have hhalf := re_jInner_le_half
      (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u) u
    have hnn := jNormSq_nonneg (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
    rw [hsub]
    linarith
  -- the cross term: `2 p d R ⟨F_C u, u - F_C u⟩.re ≤ 2 R² ‖u‖²`
  have hB : 2 * μ.p * d * (R * (jInner (resolvent R (μ.dist.varOp (fun j => lam j + lam' j))
        * u) (u - resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)).re)
      ≤ 2 * R * R * jNormSq u := by
    have hnn : 0 ≤ μ.p * d * R := mul_nonneg (mul_nonneg μ.p_pos.le hd0) hR.le
    have h2 : μ.p * d * R * (jInner (resolvent R (μ.dist.varOp (fun j => lam j + lam' j))
          * u) (u - resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)).re
        ≤ μ.p * d * R * jNormSq u := mul_le_mul_of_nonneg_left hkey hnn
    have h3 : μ.p * d * R * jNormSq u ≤ R * (R * jNormSq u) := by
      have h4 := mul_le_mul_of_nonneg_right htpd
        (mul_nonneg hR.le (jNormSq_nonneg u))
      linarith
    linarith
  -- the supremum term
  have hlmax0 : 0 ≤ lmax := (Finset.sum_nonneg fun i _ => hlam i).trans hlmax
  have hlmax0' : 0 ≤ lmax' := (Finset.sum_nonneg fun i _ => hlam' i).trans hlmax'
  have hnnC : 0 ≤ 8 * μ.p * lmax * lmax' * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) μ.p_pos.le) hlmax0)
      hlmax0') hb0
  have hC : 8 * μ.p * lmax' * lmax * b
        * μ.dist.infNormSq (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * u)
      ≤ 8 * μ.p * lmax * lmax' * b * μ.dist.infNormSq u := by
    have h := mul_le_mul_of_nonneg_left hcinf hnnC
    linarith
  -- assembly
  have hsum : 6 * R ^ 2 * jNormSq u = 4 * R ^ 2 * jNormSq u + 2 * R * R * jNormSq u := by
    ring
  linarith

/-! ## Step 2: the two-star resolvent estimate -/

/-- **The two-star algebra** (RESOLVENT.md §2).  Let `L, L'` be partial sums with total
`L + L'`, let `FC = (I + (L+L')/R)⁻¹` and `FL = (I + L/R)⁻¹` be the corresponding resolvents
(supplied abstractly, with the identities they satisfy), let `ν` be a nonnegative quantity
contracted by `FC`, and suppose the quadratic-form estimate

`‖L' (FC u)‖² ≤ 6 R² ‖u‖² + K ν u`

holds for every `u`.  Then for every joint vector `v` on every finite workspace:

`‖FC v‖² ≤ 21 ‖FL v‖² + (1/5) R⁻² K ν v`.

The proof resolves the identity as `‖FC v‖² = ⟨FL v, (I + L/R) FC (FC v)⟩.re`, expands
`(I + L/R) FC = I − R⁻¹ L' FC`, and applies Young's inequality twice (parameters `4` and
`28`) before absorbing `13/56` of the left-hand side. -/
private lemma twoStar_algebra {R : ℝ} (hR : 0 < R)
    (L L' FC FL : Matrix ι ι ℂ)
    (hFCh : FCᴴ = FC) (hFLh : FLᴴ = FL)
    (hFLinv : FL * (1 + ((R⁻¹ : ℝ) : ℂ) • L) = 1)
    (hCinv : (1 + ((R⁻¹ : ℝ) : ℂ) • (L + L')) * FC = 1)
    (ν : JVec ι A → ℝ) (hν : ∀ f, 0 ≤ ν f)
    (hcinf : ∀ u, ν (FC * u) ≤ ν u)
    (K : ℝ) (hK : 0 ≤ K)
    (hqf : ∀ u, jNormSq (L' * (FC * u)) ≤ 6 * R ^ 2 * jNormSq u + K * ν u)
    (v : JVec ι A) :
    jNormSq (FC * v) ≤ 21 * jNormSq (FL * v) + (1 / 5) * (R⁻¹) ^ 2 * K * ν v := by
  -- the split identity `(I + L/R) FC = I − R⁻¹ L' FC`
  have hsplit : (1 + ((R⁻¹ : ℝ) : ℂ) • L) * FC
      = 1 - ((R⁻¹ : ℝ) : ℂ) • (L' * FC) := by
    have hC1 : (1 + ((R⁻¹ : ℝ) : ℂ) • L) * FC + ((R⁻¹ : ℝ) : ℂ) • (L' * FC)
        = (1 + ((R⁻¹ : ℝ) : ℂ) • (L + L')) * FC := by
      have eL : (1 + ((R⁻¹ : ℝ) : ℂ) • L) * FC
          = FC + ((R⁻¹ : ℝ) : ℂ) • (L * FC) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
      have eR : (1 + ((R⁻¹ : ℝ) : ℂ) • (L + L')) * FC
          = FC + (((R⁻¹ : ℝ) : ℂ) • (L * FC) + ((R⁻¹ : ℝ) : ℂ) • (L' * FC)) := by
        rw [smul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.smul_mul]
      rw [eL, eR]
      abel
    exact eq_sub_of_add_eq (hC1.trans hCinv)
  -- the pairing identity `‖FC v‖² = ⟨FL v, (I + L/R) FC (FC v)⟩.re`
  have hpair : (jInner (FL * v)
        ((1 + ((R⁻¹ : ℝ) : ℂ) • L) * (FC * (FC * v)))).re
      = jNormSq (FC * v) := by
    have e1 : jInner (FL * v) ((1 + ((R⁻¹ : ℝ) : ℂ) • L) * (FC * (FC * v)))
        = jInner v (FL * ((1 + ((R⁻¹ : ℝ) : ℂ) • L) * (FC * (FC * v)))) := by
      rw [jInner_mul_right FL v ((1 + ((R⁻¹ : ℝ) : ℂ) • L) * (FC * (FC * v))), hFLh]
    rw [e1, ← Matrix.mul_assoc FL (1 + ((R⁻¹ : ℝ) : ℂ) • L) (FC * (FC * v)), hFLinv,
      Matrix.one_mul, jInner_mul_right, hFCh, jInner_self, Complex.ofReal_re]
  -- the expansion `(I + L/R) FC (FC v) = FC v − R⁻¹ • (L' (FC (FC v)))`
  have hexp : (1 + ((R⁻¹ : ℝ) : ℂ) • L) * (FC * (FC * v))
      = FC * v - ((R⁻¹ : ℝ) : ℂ) • (L' * (FC * (FC * v))) := by
    rw [← Matrix.mul_assoc (1 + ((R⁻¹ : ℝ) : ℂ) • L) FC (FC * v), hsplit, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc L' FC (FC * v)]
  -- the resolution of the identity, split at the subtraction
  have hle : jNormSq (FC * v)
      ≤ |(jInner (FL * v) (FC * v)).re|
        + |(jInner (FL * v) (((R⁻¹ : ℝ) : ℂ) • (L' * (FC * (FC * v))))).re| := by
    have hX : jNormSq (FC * v)
        = (jInner (FL * v) (FC * v)).re
          - (jInner (FL * v) (((R⁻¹ : ℝ) : ℂ) • (L' * (FC * (FC * v))))).re := by
      rw [← hpair, hexp, jInner_sub_right', Complex.sub_re]
    rw [hX]
    have h1 := le_abs_self ((jInner (FL * v) (FC * v)).re)
    have h2 : -((jInner (FL * v) (((R⁻¹ : ℝ) : ℂ) • (L' * (FC * (FC * v))))).re)
        ≤ |(jInner (FL * v) (((R⁻¹ : ℝ) : ℂ) • (L' * (FC * (FC * v))))).re| := by
      rw [← abs_neg]
      exact le_abs_self _
    linarith
  -- Young with parameter 4 and parameter 28
  have hA := abs_re_jInner_le_mul (m := 4) (by norm_num) (FL * v) (FC * v)
  have hB := abs_re_jInner_le_mul (m := 28) (by norm_num) (FL * v)
    (((R⁻¹ : ℝ) : ℂ) • (L' * (FC * (FC * v))))
  -- the scaled quadratic-form bound
  have hjnw : jNormSq (((R⁻¹ : ℝ) : ℂ) • (L' * (FC * (FC * v))))
      = (R⁻¹) ^ 2 * jNormSq (L' * (FC * (FC * v))) := by
    rw [jNormSq_smul, Complex.normSq_ofReal]
    ring
  have ht2R2 : (R⁻¹) ^ 2 * R ^ 2 = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hR.ne')]
  have hscale : (R⁻¹) ^ 2 * (6 * R ^ 2 * jNormSq (FC * v) + K * ν (FC * v))
      = 6 * jNormSq (FC * v) + (R⁻¹) ^ 2 * K * ν (FC * v) := by
    have e : (R⁻¹) ^ 2 * (6 * R ^ 2 * jNormSq (FC * v) + K * ν (FC * v))
        = ((R⁻¹) ^ 2 * R ^ 2) * (6 * jNormSq (FC * v))
          + (R⁻¹) ^ 2 * (K * ν (FC * v)) := by ring
    rw [e, ht2R2, one_mul]
    ring
  have hq := hqf (FC * v)
  have ht2nn : 0 ≤ (R⁻¹) ^ 2 := sq_nonneg _
  have hq2 : (R⁻¹) ^ 2 * jNormSq (L' * (FC * (FC * v)))
      ≤ 6 * jNormSq (FC * v) + (R⁻¹) ^ 2 * K * ν (FC * v) :=
    (mul_le_mul_of_nonneg_left hq ht2nn).trans_eq hscale
  have hKt2 : 0 ≤ K * (R⁻¹) ^ 2 := mul_nonneg hK ht2nn
  have hq3 : 6 * jNormSq (FC * v) + (R⁻¹) ^ 2 * K * ν (FC * v)
      ≤ 6 * jNormSq (FC * v) + (R⁻¹) ^ 2 * K * ν v := by
    have s2 := mul_le_mul_of_nonneg_left (hcinf v) hKt2
    linarith
  -- assembly
  have hYnn : 0 ≤ jNormSq (FL * v) := jNormSq_nonneg _
  have hZnn : 0 ≤ (R⁻¹) ^ 2 * K * ν v := mul_nonneg (mul_nonneg ht2nn hK) (hν v)
  linarith

/-- **The two-star resolvent estimate** (RESOLVENT.md §2, resolvent analogue of the
eq:heat-res step in manuscript §6).  Let `H = varOp (λ + λ')` be the full star operator with
complementary nonnegative weights `λ, λ'` (`∑λ ≤ λmax`, `∑λ' ≤ λ'max`), `L = varOp λ` a partial
sum, `F_C = (I + H/R)⁻¹` and `F_L = (I + L/R)⁻¹` the resolvents at scale `R`.  If, on a good
event `G` failing with `μ`-probability at most `b`, the weighted interactions of each weight
system with the other coordinates are at most `d`, and `p d ≤ R`, then for every joint vector
`v` on every finite workspace:

`‖F_C v‖² ≤ 21 ‖F_L v‖² + 2 p λmax λ'max b R⁻² ‖v‖∞²`.

No order comparison between the resolvents of partial sums is assumed. -/
theorem jNormSq_resolvent_partial_le (μ : CondBern ι) (lam lam' : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i) {lmax lmax' : ℝ}
    (hlmax : ∑ i, lam i ≤ lmax) (hlmax' : ∑ i, lam' i ≤ lmax')
    (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ} (hb0 : 0 ≤ b)
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hdlam : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hdlam' : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam' j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) {R : ℝ} (hR : 0 < R) (htpd : μ.p * d ≤ R)
    (v : JVec μ.dist.Supp A) :
    jNormSq (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) * v)
      ≤ 21 * jNormSq (resolvent R (μ.dist.varOp lam) * v)
        + 2 * μ.p * lmax * lmax' * b * (R⁻¹) ^ 2 * μ.dist.infNormSq v := by
  have hw : ∀ i, 0 ≤ lam i + lam' i := fun i => add_nonneg (hlam i) (hlam' i)
  have hLpsd : (μ.dist.varOp lam).PosSemidef := μ.dist.varOp_posSemidef hlam
  have hHpsd : (μ.dist.varOp (fun j => lam j + lam' j)).PosSemidef :=
    μ.dist.varOp_posSemidef hw
  -- the identities for the two resolvents
  have hFLh : (resolvent R (μ.dist.varOp lam))ᴴ = resolvent R (μ.dist.varOp lam) :=
    (resolvent_isHermitian hR hLpsd).eq
  have hFCh : (resolvent R (μ.dist.varOp (fun j => lam j + lam' j)))ᴴ
      = resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) :=
    (resolvent_isHermitian hR hHpsd).eq
  have hFLinv : resolvent R (μ.dist.varOp lam)
      * (1 + ((R⁻¹ : ℝ) : ℂ) • μ.dist.varOp lam) = 1 :=
    resolvent_mul_one_add_smul hR hLpsd
  have hCinv : (1 + ((R⁻¹ : ℝ) : ℂ) • (μ.dist.varOp lam + μ.dist.varOp lam'))
      * resolvent R (μ.dist.varOp (fun j => lam j + lam' j)) = 1 := by
    rw [← varOp_add]
    exact one_add_smul_mul_resolvent hR hHpsd
  -- the abstract two-star algebra
  have hgen := twoStar_algebra (ι := μ.dist.Supp) hR (μ.dist.varOp lam) (μ.dist.varOp lam')
    (resolvent R (μ.dist.varOp (fun j => lam j + lam' j))) (resolvent R (μ.dist.varOp lam))
    hFCh hFLh hFLinv hCinv μ.dist.infNormSq (fun f => μ.dist.infNormSq_nonneg f)
    (fun u => FinDist.infNormSq_resolvent_mul_le (ρ := μ.dist) hR hw u)
    (8 * μ.p * lmax * lmax' * b)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) μ.p_pos.le)
        ((Finset.sum_nonneg fun i _ => hlam i).trans hlmax))
        ((Finset.sum_nonneg fun i _ => hlam' i).trans hlmax')) hb0)
    (fun u => jNormSq_varOp_mul_resolvent_le μ lam lam' hlam hlam' hlmax hlmax' G hb0 hb
      hdlam hdlam' hd0 hR htpd u)
    v
  -- the constant `(1/5) · 8 ≤ 2`
  have hnn : 0 ≤ μ.p * lmax * lmax' * b * (R⁻¹) ^ 2 * μ.dist.infNormSq v :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg μ.p_pos.le
        ((Finset.sum_nonneg fun i _ => hlam i).trans hlmax))
        ((Finset.sum_nonneg fun i _ => hlam' i).trans hlmax')) hb0)
      (sq_nonneg (R⁻¹)))
    (μ.dist.infNormSq_nonneg v)
  linarith

end QuantumQueryProblems.FourCycle.Improved
