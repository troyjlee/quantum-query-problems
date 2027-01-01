import QuantumQueryProblems.FourCycle.Improved.CommSums
import QuantumQueryComplexity.Quantum.Records.Resampling

/-!
# First and second resolvent sums (Milestone 5, part 2)

The improved lower bound needs the two resolvent sums of the manuscript's Section 6
(Lemma lem:resolvent, equations eq:res1/eq:res2). Let `H = ∑_i w_i D_i` with nonnegative
weights of total mass at most `w_max`, let `F = (I + H/R)⁻¹` be the resolvent at scale
`R ≥ 1`, and let `G` be a good event failing with `μ`-probability at most `b` on which the
weighted interaction of every coordinate is at most `d`, with `p d ≤ 1`. Then for every
joint vector `g` on every finite workspace,

* first resolvent sum (eq:res1):
  `∑_i w_i ‖F D_i g‖² ≤ 8 ℰ_H(F g) + 8 p² (3d + w_max) w_max² b ‖g‖∞²`,

* second resolvent sum (eq:res2):
  `∑_i w_i ⟨D_i g, F D_i g⟩.re ≤ 7 R ‖g‖² + 6 p² (3d + w_max) w_max² b ‖g‖∞²`,

where `ℰ_H(f) = ⟨f, H f⟩.re` is the energy.  (For unit weights over a block, the library's
`CondBern.lemma_4_5` gives the sharper constant `3R`; the constants here are uniform.)

The proof of both starts from the commutator identity `F D_i = D_i F + R⁻¹ F A_i F`
(with `A_i = [D_i, H]`, the convention of `CommSums.lean`), which follows from the
library's `commutator_resolvent`. The first sum expands `F D_i g` by the triangle
inequality and applies the summed commutator estimate `sum_jNormSq_comm_varOp_le` at
`F g`, using the contractions `‖F u‖ ≤ ‖u‖` and `‖F u‖∞ ≤ ‖u‖∞`. The second sum splits
`⟨D_i g, F D_i g⟩ = ⟨D_i g, D_i (F g)⟩ + R⁻¹ ⟨D_i g, F A_i (F g)⟩`; the first term
telescopes to `⟨g, H F g⟩.re = R (‖g‖² − ⟨g, F g⟩.re) ≤ R ‖g‖²` using that `D_i` is a
self-adjoint idempotent and `H F = R (I − F)`, and the second is bounded by Young's
inequality after moving `F` across the inner product, using the first resolvent sum, the
summed commutator estimate at `F g`, and the energy bound `ℰ_H(F g) ≤ R ‖g‖²`.

Everything is stated for a general conditional-Bernoulli structure `μ : CondBern ι` on an
arbitrary finite coordinate set `ι` and an arbitrary finite workspace `A`.

## Main results

* `sum_jNormSq_resolvent_condDiff_le` — the first resolvent sum (eq:res1).
* `sum_re_jInner_condDiff_resolvent_le` — the second resolvent sum (eq:res2).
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

/-! ## Linearity helpers for `jInner`

These reprove (privately) lemmas that `Partial.lean` and `TwoStar.lean` keep private. -/

/-- `jInner` is additive in the second argument. -/
private lemma jInner_add_right' (f g h : JVec ι A) :
    jInner f (g + h) = jInner f g + jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_add, Matrix.trace_add]

/-- `jInner` is subtractive in the second argument. -/
private lemma jInner_sub_right' (f g h : JVec ι A) :
    jInner f (g - h) = jInner f g - jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_sub, Matrix.trace_sub]

/-- `jInner` is homogeneous in the second argument. -/
private lemma jInner_smul_right' (c : ℂ) (f g : JVec ι A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- `jInner` commutes with sums in the second argument. -/
private lemma jInner_sum_right' {X κ : Type} [Fintype X] [DecidableEq X] [Fintype κ]
    (f : JVec X A) (h : κ → JVec X A) :
    jInner f (∑ i, h i) = ∑ i, jInner f (h i) := by
  simp only [jInner_eq_trace, Matrix.mul_sum, Matrix.trace_sum]

/-- The real part of a real multiple. -/
private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Left multiplication by `varOp w` expands into a weighted sum. -/
private lemma varOp_mul_vec (ρ : FinDist (ι → Bool)) (w : ι → ℝ) (f : JVec ρ.Supp A) :
    ρ.varOp w * f = ∑ i, ((w i : ℝ) : ℂ) • (ρ.condDiff i * f) := by
  unfold FinDist.varOp
  rw [Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Matrix.smul_mul _ _ _

/-- The quadratic form of a `varOp` against a joint vector expands into a weighted sum. -/
private lemma re_jInner_varOp_mul (ρ : FinDist (ι → Bool)) (lam : ι → ℝ) (f g : JVec ρ.Supp A) :
    (jInner f (ρ.varOp lam * g)).re = ∑ i, lam i * (jInner f (ρ.condDiff i * g)).re := by
  rw [varOp_mul_vec, jInner_sum_right']
  simp only [jInner_smul_right']
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => re_ofReal_mul _ _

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

/-- **Young's inequality (symmetric form)** for the joint inner product. -/
private lemma re_jInner_le_half (f g : JVec ι A) :
    (jInner f g).re ≤ (jNormSq f + jNormSq g) / 2 := by
  have h := jNormSq_nonneg (f - g)
  rw [jNormSq_sub_eq] at h
  linarith

/-- Triangle inequality in squared form: `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
private lemma jNormSq_add_le_two (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h := re_jInner_le_half f g
  have e : jNormSq (f + g) = jNormSq f + jNormSq g + 2 * (jInner f g).re := by
    have h2 := jNormSq_sub_eq f (-g)
    rw [sub_neg_eq_add, jNormSq_neg, jInner_neg_right', Complex.neg_re] at h2
    linarith
  linarith

/-! ## The commutator identity for the resolvent -/

/-- **The commutator identity** `F D_i = D_i F + R⁻¹ • (F [D_i, H] F)`, with the convention
`A_i = D_i H − H D_i` of `CommSums.lean`. This is the library's `commutator_resolvent` (4.9)
with `B := D_i`, rearranged. -/
private lemma resolvent_condDiff_add (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {R : ℝ} (hR : 0 < R) (i : ι) :
    resolvent R (μ.dist.varOp w) * μ.dist.condDiff i
      = μ.dist.condDiff i * resolvent R (μ.dist.varOp w)
        + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
          * resolvent R (μ.dist.varOp w)) := by
  have hH : (μ.dist.varOp w).PosSemidef := μ.dist.varOp_posSemidef hw
  have h := commutator_resolvent hR hH (μ.dist.condDiff i)
  have e : ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
        * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
        * resolvent R (μ.dist.varOp w))
      = -(((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
          * resolvent R (μ.dist.varOp w))) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, smul_sub,
      neg_sub]
  rw [e, ← sub_eq_add_neg, ← h, sub_sub_cancel]

/-- The applied form of the commutator identity: `F (D_i g) = D_i (F g) + R⁻¹ • (F (A_i (F g)))`
with `A_i = D_i H − H D_i`. -/
private lemma resolvent_condDiff_mul_eq (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {R : ℝ} (hR : 0 < R) (i : ι) (g : JVec μ.dist.Supp A) :
    resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g)
      = μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g)
        + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            * (resolvent R (μ.dist.varOp w) * g))) := by
  have hop := resolvent_condDiff_add μ w hw hR i
  calc resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g)
      = (resolvent R (μ.dist.varOp w) * μ.dist.condDiff i) * g := (Matrix.mul_assoc _ _ _).symm
    _ = (μ.dist.condDiff i * resolvent R (μ.dist.varOp w)
          + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
            * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            * resolvent R (μ.dist.varOp w))) * g := by rw [hop]
    _ = μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g)
          + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
            * ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
              * (resolvent R (μ.dist.varOp w) * g))) := by
        rw [Matrix.add_mul, Matrix.mul_assoc (μ.dist.condDiff i) _ g, Matrix.smul_mul,
          Matrix.mul_assoc _ _ g,
          Matrix.mul_assoc (resolvent R (μ.dist.varOp w)) _ (resolvent R (μ.dist.varOp w) * g)]

/-- Moving a self-adjoint idempotent `Dᵢ` across the inner product: `⟨Dᵢ g, Dᵢ u⟩ = ⟨g, Dᵢ u⟩`. -/
private lemma jInner_condDiff_mul' (ρ : FinDist (ι → Bool)) (i : ι) (g u : JVec ρ.Supp A) :
    jInner (ρ.condDiff i * g) (ρ.condDiff i * u) = jInner g (ρ.condDiff i * u) := by
  rw [jInner_eq_trace, jInner_eq_trace, Matrix.conjTranspose_mul,
    (ρ.condDiff_isHermitian i).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ρ.condDiff i) (ρ.condDiff i) u, ρ.condDiff_mul_self i]

/-! ## The first resolvent sum -/

/-- **First resolvent sum** (manuscript §6, eq:res1). Let `H = ∑_i w_i D_i` with `w_i ≥ 0` and
`∑_i w_i ≤ w_max`, and let `F = (I + H/R)⁻¹` be the resolvent at scale `R ≥ 1`. If, on a good
event `G` failing with `μ`-probability at most `b`, the weighted interaction of every
coordinate is at most `d`, and `p d ≤ 1`, then for every joint vector `g` on every finite
workspace,

`∑_i w_i ‖F D_i g‖² ≤ 8 ℰ_H(F g) + 8 p² (3 d + w_max) w_max² b ‖g‖∞²`,

where `ℰ_H(F g) = ⟨F g, H (F g)⟩.re` is the energy. The proof expands `F D_i g` by the
commutator identity, applies the triangle inequality, contracts `F` in both norms, and invokes
the summed commutator estimate `sum_jNormSq_comm_varOp_le` at `F g`. -/
theorem sum_jNormSq_resolvent_condDiff_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {wmax : ℝ} (hW : ∑ j, w j ≤ wmax) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) {R : ℝ} (hR1 : 1 ≤ R) (htpd : μ.p * d ≤ 1)
    (g : JVec μ.dist.Supp A) :
    ∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
      ≤ 8 * (jInner (resolvent R (μ.dist.varOp w) * g)
            (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
        + 8 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  -- the per-coordinate triangle bound
  have hper : ∀ i, jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
      ≤ 2 * jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g))
        + 2 * (R⁻¹) ^ 2 * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i)
          * (resolvent R (μ.dist.varOp w) * g)) := by
    intro i
    calc jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
        ≤ 2 * jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g))
          + 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
            * ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
              * (resolvent R (μ.dist.varOp w) * g)))) := by
              rw [resolvent_condDiff_mul_eq μ w hw hR i g]
              exact jNormSq_add_le_two _ _
      _ ≤ 2 * jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g))
          + 2 * (R⁻¹) ^ 2 * jNormSq (resolvent R (μ.dist.varOp w)
            * ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
              * (resolvent R (μ.dist.varOp w) * g))) := by
              have h2 : 2 * jNormSq (((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
                  * ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
                    * (resolvent R (μ.dist.varOp w) * g))))
                  = 2 * (R⁻¹) ^ 2 * jNormSq (resolvent R (μ.dist.varOp w)
                    * ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
                      * (resolvent R (μ.dist.varOp w) * g))) := by
                rw [jNormSq_smul, Complex.normSq_ofReal]
                ring
              rw [h2]
      _ ≤ 2 * jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g))
          + 2 * (R⁻¹) ^ 2 * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i)
            * (resolvent R (μ.dist.varOp w) * g)) := by
              have h3 := FinDist.jNormSq_resolvent_mul_le (ρ := μ.dist) hR hw
                ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
                  * (resolvent R (μ.dist.varOp w) * g))
              have hnn : 0 ≤ 2 * (R⁻¹) ^ 2 := by
                have h5 : 0 ≤ (R⁻¹ : ℝ) ^ 2 := sq_nonneg _
                linarith
              have h4 := mul_le_mul_of_nonneg_left h3 hnn
              linarith
  -- summing the per-coordinate bounds with the weights
  have hsumw : ∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
      ≤ 2 * (∑ i, w i * jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g)))
        + 2 * (R⁻¹) ^ 2 * (∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i)
          * (resolvent R (μ.dist.varOp w) * g))) := by
    have e : ∀ i : ι, w i * (2 * jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g))
          + 2 * (R⁻¹) ^ 2 * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i)
            * (resolvent R (μ.dist.varOp w) * g)))
        = 2 * (w i * jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g)))
          + 2 * (R⁻¹) ^ 2 * (w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i)
            * (resolvent R (μ.dist.varOp w) * g))) := fun i => by ring
    have h2 := Finset.sum_le_sum (s := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hper i) (hw i))
    refine h2.trans_eq ?_
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  -- the energy identity and the summed commutator estimate at `F g`
  have hEid : (∑ i, w i * jNormSq (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g)))
      = (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re :=
    (μ.dist.jInner_varOp_mul w (resolvent R (μ.dist.varOp w) * g)).symm
  have hcomm := sum_jNormSq_comm_varOp_le μ w hw hW G hb hd hd0
    (resolvent R (μ.dist.varOp w) * g)
  have hinf := FinDist.infNormSq_resolvent_mul_le (ρ := μ.dist) hR hw g
  -- nonnegativity and constant bounds
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun x _ => μ.dist.mass_nonneg x : 0 ≤ μ.dist.prob _).trans hb
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun j _ => hw j).trans hW
  have hE0 : 0 ≤ (jInner (resolvent R (μ.dist.varOp w) * g)
      (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re := by
    rw [← hEid]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (jNormSq_nonneg _)
  have hC1 : 0 ≤ μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)) hb0
  have hRinv : R⁻¹ ≤ 1 := by
    have h1 : R⁻¹ * 1 ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hR1 (inv_pos.mpr hR).le
    rwa [mul_one, inv_mul_cancel₀ hR.ne'] at h1
  have hc1 : (R⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (inv_pos.mpr hR).le hRinv
  have hpd1 : (μ.p * d) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg μ.p_pos.le hd0) htpd
  have hq : (R⁻¹) ^ 2 * (μ.p * d) ^ 2 ≤ 1 := by
    have hBn : 0 ≤ (μ.p * d) ^ 2 := sq_nonneg _
    exact (mul_le_of_le_one_left hBn hc1).trans hpd1
  -- the commutator-sum product bound
  have hB : 2 * (R⁻¹) ^ 2 * (∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
          - μ.dist.varOp w * μ.dist.condDiff i)
        * (resolvent R (μ.dist.varOp w) * g)))
      ≤ 6 * (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
        + 8 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g := by
    have hnn : 0 ≤ 2 * (R⁻¹) ^ 2 := by positivity
    have h1 : 2 * (R⁻¹) ^ 2 * (∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i)
          * (resolvent R (μ.dist.varOp w) * g)))
        ≤ 2 * (R⁻¹) ^ 2 * (3 * (μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
              (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re)
          + 2 * (R⁻¹) ^ 2 * (4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
            * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g)) := by
      calc 2 * (R⁻¹) ^ 2 * (∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i)
            * (resolvent R (μ.dist.varOp w) * g)))
          ≤ 2 * (R⁻¹) ^ 2 * (3 * (μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
                (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
            + 4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
              * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g)) :=
              mul_le_mul_of_nonneg_left hcomm hnn
        _ = 2 * (R⁻¹) ^ 2 * (3 * (μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
              (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re)
            + 2 * (R⁻¹) ^ 2 * (4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
              * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g)) := by ring
    have hE1 : 2 * (R⁻¹) ^ 2 * (3 * (μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
            (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re)
        ≤ 6 * (jInner (resolvent R (μ.dist.varOp w) * g)
            (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re := by
      have ha : 6 * ((R⁻¹) ^ 2 * (μ.p * d) ^ 2) ≤ 6 * 1 :=
        mul_le_mul_of_nonneg_left hq (by norm_num)
      calc 2 * (R⁻¹) ^ 2 * (3 * (μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
              (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re)
          = (6 * ((R⁻¹) ^ 2 * (μ.p * d) ^ 2)) * (jInner (resolvent R (μ.dist.varOp w) * g)
              (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re := by ring
        _ ≤ (6 * 1) * (jInner (resolvent R (μ.dist.varOp w) * g)
              (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re :=
              mul_le_mul_of_nonneg_right ha hE0
        _ = 6 * (jInner (resolvent R (μ.dist.varOp w) * g)
              (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re := by ring
    have hY : 0 ≤ μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
        * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g) :=
      mul_nonneg hC1 (μ.dist.infNormSq_nonneg (resolvent R (μ.dist.varOp w) * g))
    have hK1 : 2 * (R⁻¹) ^ 2 * (4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
          * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g))
        ≤ 8 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g := by
      calc 2 * (R⁻¹) ^ 2 * (4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
            * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g))
          = 8 * ((R⁻¹) ^ 2 * (μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
              * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g))) := by ring
        _ ≤ 8 * (1 * (μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
              * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 hY) (by norm_num)
        _ = 8 * (μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
              * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g)) := by ring
        _ ≤ 8 * (μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinf hC1) (by norm_num)
        _ = 8 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g := by ring
    linarith
  linarith

/-! ## The second resolvent sum -/

/-- **Second resolvent sum** (manuscript §6, eq:res2). Under the hypotheses of
`sum_jNormSq_resolvent_condDiff_le` — weights `w ≥ 0` with `∑ w ≤ wmax`, a good event `G`
failing with `μ`-probability at most `b` on which every coordinate's weighted interaction is
at most `d`, with `d ≥ 0` and `p d ≤ 1` — for every scale `R ≥ 1` and every joint vector `g`
on every finite workspace,

`∑ᵢ wᵢ ⟨Dᵢ g, F Dᵢ g⟩.re ≤ 7 R ‖g‖² + 6 p² (3 d + w_max) w_max² b ‖g‖∞²`,

where `F = (I + H/R)⁻¹` and `H = ∑ᵢ wᵢ Dᵢ`. The proof splits `F Dᵢ g = Dᵢ F g + R⁻¹ F Aᵢ F g`
by the commutator identity; the first part telescopes, via `Dᵢ² = Dᵢ = Dᵢᴴ`, to
`⟨g, H F g⟩.re = R (‖g‖² − ⟨g, F g⟩.re) ≤ R ‖g‖²` (the resolvent is positive semidefinite),
and the second is bounded by Young's inequality after moving `F` across the inner product,
using the first resolvent sum, the summed commutator estimate `sum_jNormSq_comm_varOp_le` at
`F g`, and the energy bound `ℰ_H(F g) ≤ R ‖g‖²`. -/
theorem sum_re_jInner_condDiff_resolvent_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {wmax : ℝ} (hW : ∑ j, w j ≤ wmax) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) {R : ℝ} (hR1 : 1 ≤ R) (htpd : μ.p * d ≤ 1)
    (g : JVec μ.dist.Supp A) :
    ∑ i, w i * (jInner (μ.dist.condDiff i * g)
        (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))).re
      ≤ 7 * R * jNormSq g
        + 6 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g := by
  -- setup
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hHpsd : (μ.dist.varOp w).PosSemidef := μ.dist.varOp_posSemidef hw
  have hFh : (resolvent R (μ.dist.varOp w))ᴴ = resolvent R (μ.dist.varOp w) :=
    (resolvent_isHermitian hR hHpsd).eq
  have hposF : 0 ≤ resolvent R (μ.dist.varOp w) :=
    Matrix.nonneg_iff_posSemidef.mpr (resolvent_posDef hR hHpsd).posSemidef
  have hRinv0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  have hRinv1 : R⁻¹ ≤ 1 := by
    have h1 : R⁻¹ * 1 ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hR1 (inv_pos.mpr hR).le
    rwa [mul_one, inv_mul_cancel₀ hR.ne'] at h1
  have hpd1 : (μ.p * d) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg μ.p_pos.le hd0) htpd
  -- nonnegativity facts
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun x _ => μ.dist.mass_nonneg x : 0 ≤ μ.dist.prob _).trans hb
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun j _ => hw j).trans hW
  have hI := μ.dist.infNormSq_nonneg g
  have hC1 : 0 ≤ μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)) hb0
  have hCI : 0 ≤ μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g :=
    mul_nonneg hC1 hI
  have hC4 : 0 ≤ 4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (by linarith)) (sq_nonneg _)) hb0
  -- the summed inputs
  have hres1 := sum_jNormSq_resolvent_condDiff_le μ w hw hW G hb hd hd0 hR1 htpd g
  have hcomm := sum_jNormSq_comm_varOp_le μ w hw hW G hb hd hd0
    (resolvent R (μ.dist.varOp w) * g)
  have hinf := FinDist.infNormSq_resolvent_mul_le (ρ := μ.dist) hR hw g
  have hc := FinDist.jNormSq_resolvent_mul_le (ρ := μ.dist) hR hw g
  -- the energy `ℰ_H(F g)` and its bound
  have hE : 0 ≤ (jInner (resolvent R (μ.dist.varOp w) * g)
      (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re := by
    rw [μ.dist.jInner_varOp_mul w (resolvent R (μ.dist.varOp w) * g)]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (jNormSq_nonneg _)
  have hHFs : μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g)
      = ((R : ℝ) : ℂ) • (g - resolvent R (μ.dist.varOp w) * g) := by
    rw [← Matrix.mul_assoc, mul_resolvent hR hHpsd, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.one_mul]
  have hEle : (jInner (resolvent R (μ.dist.varOp w) * g)
      (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re ≤ R * jNormSq g := by
    rw [hHFs, jInner_smul_right', re_ofReal_mul, jInner_sub_right', Complex.sub_re,
      jInner_self, Complex.ofReal_re]
    have hsymm : (jInner (resolvent R (μ.dist.varOp w) * g) g).re
        = (jInner g (resolvent R (μ.dist.varOp w) * g)).re := by
      rw [jInner_conj_swap, re_star]
    have hy := re_jInner_le_half g (resolvent R (μ.dist.varOp w) * g)
    have hN := jNormSq_nonneg (resolvent R (μ.dist.varOp w) * g)
    have hG := jNormSq_nonneg g
    have hkey : (jInner (resolvent R (μ.dist.varOp w) * g) g).re
        - jNormSq (resolvent R (μ.dist.varOp w) * g) ≤ jNormSq g := by linarith
    exact mul_le_mul_of_nonneg_left hkey hR.le
  have hRE : R⁻¹ * (jInner (resolvent R (μ.dist.varOp w) * g)
      (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re ≤ jNormSq g := by
    have h1 : R⁻¹ * (jInner (resolvent R (μ.dist.varOp w) * g)
        (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
        ≤ R⁻¹ * (R * jNormSq g) := mul_le_mul_of_nonneg_left hEle hRinv0
    rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul] at h1
    exact h1
  -- the per-coordinate split `F Dᵢ g = Dᵢ F g + R⁻¹ • (F (Aᵢ (F g)))`
  have hsplit : ∀ i : ι, (jInner (μ.dist.condDiff i * g)
        (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))).re
      = (jInner g (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g))).re
        + R⁻¹ * (jInner (μ.dist.condDiff i * g)
            (resolvent R (μ.dist.varOp w) * ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i)
              * (resolvent R (μ.dist.varOp w) * g)))).re := by
    intro i
    rw [resolvent_condDiff_mul_eq μ w hw hR i g, jInner_add_right', jInner_smul_right',
      Complex.add_re, re_ofReal_mul, jInner_condDiff_mul']
  -- the first (telescoping) term
  have hT1 : (∑ i, w i * (jInner g (μ.dist.condDiff i
        * (resolvent R (μ.dist.varOp w) * g))).re)
      = (jInner g (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re :=
    (re_jInner_varOp_mul μ.dist w g (resolvent R (μ.dist.varOp w) * g)).symm
  have hT1le : (jInner g (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
      ≤ R * jNormSq g := by
    rw [hHFs, jInner_smul_right', re_ofReal_mul, jInner_sub_right', Complex.sub_re,
      jInner_self, Complex.ofReal_re]
    have hpos : 0 ≤ (jInner g (resolvent R (μ.dist.varOp w) * g)).re :=
      jInner_nonneg_of_nonneg hposF g
    have hkey : jNormSq g - (jInner g (resolvent R (μ.dist.varOp w) * g)).re ≤ jNormSq g := by
      linarith
    exact mul_le_mul_of_nonneg_left hkey hR.le
  -- the second (commutator) term: per-coordinate Young bound after moving `F` across
  have hper : ∀ i : ι, (jInner (μ.dist.condDiff i * g)
        (resolvent R (μ.dist.varOp w) * ((μ.dist.condDiff i * μ.dist.varOp w
          - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g)))).re
      ≤ (jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
          + jNormSq ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            * (resolvent R (μ.dist.varOp w) * g))) / 2 := by
    intro i
    have hmove : jInner (μ.dist.condDiff i * g)
        (resolvent R (μ.dist.varOp w) * ((μ.dist.condDiff i * μ.dist.varOp w
          - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g)))
        = jInner (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
          ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            * (resolvent R (μ.dist.varOp w) * g)) := by
      rw [jInner_mul_right, hFh]
    rw [hmove]
    exact re_jInner_le_half _ _
  -- summing Young with the weights
  have hT2a : (∑ i, R⁻¹ * (w i * (jInner (μ.dist.condDiff i * g)
          (resolvent R (μ.dist.varOp w) * ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g)))).re))
      ≤ R⁻¹ / 2 * ((∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w)
            * (μ.dist.condDiff i * g)))
          + (∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i)
            * (resolvent R (μ.dist.varOp w) * g)))) := by
    have hperW : ∀ i : ι, R⁻¹ * (w i * (jInner (μ.dist.condDiff i * g)
          (resolvent R (μ.dist.varOp w) * ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g)))).re)
        ≤ R⁻¹ / 2 * (w i * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
          + w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g))) := by
      intro i
      have h1 : R⁻¹ * (w i * (jInner (μ.dist.condDiff i * g)
            (resolvent R (μ.dist.varOp w) * ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g)))).re)
          ≤ R⁻¹ * (w i * ((jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
              + jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
                - μ.dist.varOp w * μ.dist.condDiff i)
                * (resolvent R (μ.dist.varOp w) * g))) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hper i) (hw i)) hRinv0
      have h2 : R⁻¹ * (w i * ((jNormSq (resolvent R (μ.dist.varOp w)
              * (μ.dist.condDiff i * g))
              + jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
                - μ.dist.varOp w * μ.dist.condDiff i)
                * (resolvent R (μ.dist.varOp w) * g))) / 2))
          = R⁻¹ / 2 * (w i * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))
          + w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g))) :=
        by ring
      exact h1.trans_eq h2
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => hperW i)
    refine hsum.trans_eq ?_
    have hS : R⁻¹ / 2 * ((∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w)
            * (μ.dist.condDiff i * g)))
          + (∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g))))
        = R⁻¹ / 2 * (∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w)
            * (μ.dist.condDiff i * g)))
          + R⁻¹ / 2 * (∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g))) :=
      by ring
    rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the numeric bound on the two sums
  have hb2 : 3 * (μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
      (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
      ≤ 3 * (jInner (resolvent R (μ.dist.varOp w) * g)
        (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re := by
    have h1 : (μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
        (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
        ≤ (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re :=
      mul_le_of_le_one_left hE hpd1
    have h2 : 3 * ((μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re)
        ≤ 3 * (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    calc 3 * (μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
        = 3 * ((μ.p * d) ^ 2 * (jInner (resolvent R (μ.dist.varOp w) * g)
            (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re) :=
          by ring
      _ ≤ 3 * (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re := h2
  have hb3 : 4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
      * μ.dist.infNormSq (resolvent R (μ.dist.varOp w) * g)
      ≤ 4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g :=
    mul_le_mul_of_nonneg_left hinf hC4
  have hAB : (∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g)))
      + (∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
          - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g)))
    ≤ 11 * (jInner (resolvent R (μ.dist.varOp w) * g)
        (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
      + 12 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g := by
    linarith
  -- the second-term bound
  have hT2le : (∑ i, R⁻¹ * (w i * (jInner (μ.dist.condDiff i * g)
          (resolvent R (μ.dist.varOp w) * ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g)))).re))
    ≤ 11 / 2 * jNormSq g
      + 6 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g := by
    have hhalf : 0 ≤ R⁻¹ / 2 := div_nonneg hRinv0 (by norm_num)
    have h1 : R⁻¹ / 2 * ((∑ i, w i * jNormSq (resolvent R (μ.dist.varOp w)
            * (μ.dist.condDiff i * g)))
          + (∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i) * (resolvent R (μ.dist.varOp w) * g))))
      ≤ R⁻¹ / 2 * (11 * (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
        + 12 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g) :=
      mul_le_mul_of_nonneg_left hAB hhalf
    have h2 : R⁻¹ / 2 * (11 * (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re
        + 12 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g)
      = 11 / 2 * (R⁻¹ * (jInner (resolvent R (μ.dist.varOp w) * g)
          (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re)
        + 6 * (R⁻¹ * (μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
          * μ.dist.infNormSq g)) := by ring
    have h3 : 11 / 2 * (R⁻¹ * (jInner (resolvent R (μ.dist.varOp w) * g)
        (μ.dist.varOp w * (resolvent R (μ.dist.varOp w) * g))).re) ≤ 11 / 2 * jNormSq g :=
      mul_le_mul_of_nonneg_left hRE (by norm_num)
    have h4 : 6 * (R⁻¹ * (μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
          * μ.dist.infNormSq g))
      ≤ 6 * (μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g) := by
      have h5 : R⁻¹ * (μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b
          * μ.dist.infNormSq g)
          ≤ μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g :=
        mul_le_of_le_one_left hCI hRinv1
      exact mul_le_mul_of_nonneg_left h5 (by norm_num)
    linarith
  -- split the goal sum and combine
  have hsplitW : (∑ i, w i * (jInner (μ.dist.condDiff i * g)
        (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))).re)
      = (∑ i, w i * (jInner g (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g))).re)
        + (∑ i, R⁻¹ * (w i * (jInner (μ.dist.condDiff i * g)
            (resolvent R (μ.dist.varOp w) * ((μ.dist.condDiff i * μ.dist.varOp w
              - μ.dist.varOp w * μ.dist.condDiff i)
              * (resolvent R (μ.dist.varOp w) * g)))).re)) := by
    have e : ∀ i : ι, w i * (jInner (μ.dist.condDiff i * g)
          (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g))).re
        = w i * (jInner g (μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g))).re
          + R⁻¹ * (w i * (jInner (μ.dist.condDiff i * g)
              (resolvent R (μ.dist.varOp w) * ((μ.dist.condDiff i * μ.dist.varOp w
                - μ.dist.varOp w * μ.dist.condDiff i)
                * (resolvent R (μ.dist.varOp w) * g)))).re) := by
      intro i
      rw [hsplit i]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]
  rw [hsplitW]
  have hbr : jNormSq g ≤ R * jNormSq g := by
    have h1 : 1 * jNormSq g ≤ R * jNormSq g :=
      mul_le_mul hR1 (le_refl (jNormSq g)) (jNormSq_nonneg g) hR.le
    rwa [one_mul] at h1
  linarith

/-! ## Energy calculus -/

/-- **Energy calculus** (manuscript eq:rescalculus, first half). If `H'' ⪯ H` are positive
semidefinite, `F = (I + H/R)⁻¹` and `F'' = (I + H''/R)⁻¹`, then the energy of the averaged
vector obeys `ℰ_H(F g) = ⟨F g, H F g⟩.re ≤ R ⟨g, F'' g⟩.re`. Indeed `H F = R (I − F)` gives
`ℰ_H(F g) = R (⟨F g, g⟩.re − ‖F g‖²)`, the norm term is nonnegative, and inversion reverses
order (`F ⪯ F''` since `H'' ⪯ H`), so `⟨g, F g⟩.re ≤ ⟨g, F'' g⟩.re`. -/
theorem re_jInner_resolvent_energy_le {R : ℝ} (hR : 0 < R) {H H'' : Matrix ι ι ℂ}
    (hH : H.PosSemidef) (hH'' : H''.PosSemidef) (hle : H'' ≤ H) (g : JVec ι A) :
    (jInner (resolvent R H * g) (H * (resolvent R H * g))).re
      ≤ R * (jInner g (resolvent R H'' * g)).re := by
  -- the resolvent identity `H F = R (I − F)`
  have hHF : H * (resolvent R H * g) = ((R : ℝ) : ℂ) • (g - resolvent R H * g) := by
    rw [← Matrix.mul_assoc, mul_resolvent hR hH, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.one_mul]
  rw [hHF, jInner_smul_right', re_ofReal_mul, jInner_sub_right', Complex.sub_re, jInner_self]
  -- conjugation symmetry and order reversal
  have h2 : (jInner (resolvent R H * g) g).re = (jInner g (resolvent R H * g)).re := by
    rw [jInner_conj_swap, re_star]
  have h3 : (jInner g (resolvent R H * g)).re ≤ (jInner g (resolvent R H'' * g)).re :=
    jInner_le_of_le (resolvent_le_resolvent hR hH'' hle) g
  have h4 : 0 ≤ jNormSq (resolvent R H * g) := jNormSq_nonneg _
  have hkey : (jInner (resolvent R H * g) g).re - jNormSq (resolvent R H * g)
      ≤ (jInner g (resolvent R H'' * g)).re := by linarith
  exact mul_le_mul_of_nonneg_left hkey hR.le

end QuantumQueryProblems.FourCycle.Improved
