import QuantumQueryProblems.FourCycle.Improved.Interact
import QuantumQueryComplexity.Quantum.Records.Interaction

/-!
# Quadratic-form estimate for partial sums (Milestone 4)

The improved lower bound needs a quadratic-form estimate for a *partial* sum `L = ∑ⱼ λⱼ Dⱼ`
of the star operator `H = ∑ⱼ wⱼ Dⱼ` with `w = λ + λ'` (RESOLVENT.md §2, manuscript §6
eq:partialgraph): if the weighted interactions of both weight systems are at most `d` on a good
event failing with probability at most `b`, then for every joint vector `g` on every finite
workspace,

`‖L g‖² ≤ ‖H g‖² + p d ⟨g, H g⟩ + 8 p λmax λ'max b ‖g‖∞²`.

The proof expands `H² = L² + (L L' + L' L) + L'²`, drops the positive term `⟨g, L'² g⟩ = ‖L' g‖²`,
bounds the same-index part of `L L' + L' L` below by `2 λⱼ λ'ⱼ ‖Dⱼ g‖² ≥ 0`, and bounds the
off-index part below by `-p ∑_{i≠j} λᵢ λ'ⱼ (‖Λ_{ij} Dᵢ g‖² + ‖Λ_{ij} Dⱼ g‖²)` using the library's
`(4.19)` (`CondBern.anticomm_ge`) and the interaction-projection identity
`re_jInner_interactOp_condDiff_mul`. The resulting interaction sums are localized with
`sum_jNormSq_interactOp_le` (with `h = Dᵢ g`, using `‖Dᵢ g‖∞² ≤ 4 ‖g‖∞²`).

## Main results

* `varOp_add` — `varOp (λ + λ') = varOp λ + varOp λ'`.
* `re_jInner_sq_mul_self` — for self-adjoint `B`, `⟨g, B² g⟩.re = ‖B g‖²`.
* `jNormSq_varOp_partial_le` — the quadratic-form estimate above.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity
open scoped Matrix

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-! ## Linearity helpers for `jInner`

These reprove (privately) lemmas that `CommonBlock.lean` keeps private. -/

/-- `jInner` is additive in the second argument. -/
private lemma jInner_add_right' (f g h : JVec ι A) :
    jInner f (g + h) = jInner f g + jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_add, Matrix.trace_add]

/-- `jInner` commutes with sums in the second argument. -/
private lemma jInner_sum_right' {X κ : Type} [Fintype X] [DecidableEq X] [Fintype κ]
    (f : JVec X A) (h : κ → JVec X A) :
    jInner f (∑ i, h i) = ∑ i, jInner f (h i) := by
  simp only [jInner_eq_trace, Matrix.mul_sum, Matrix.trace_sum]

/-- `jInner` is homogeneous in the second argument. -/
private lemma jInner_smul_right' (c : ℂ) (f g : JVec ι A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- `jInner` is compatible with negation in the second argument. -/
private lemma jInner_neg_right' (f g : JVec ι A) :
    jInner f (-g) = -(jInner f g) := by
  rw [jInner_eq_trace, Matrix.mul_neg, Matrix.trace_neg, ← jInner_eq_trace]

/-- The real part of a real multiple. -/
private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- For self-adjoint `B`, the real part of the `B²`-quadratic form is `‖B g‖²`. -/
theorem re_jInner_sq_mul_self {B : Matrix ι ι ℂ} (hB : Bᴴ = B) (g : JVec ι A) :
    (jInner g (B * B * g)).re = jNormSq (B * g) := by
  have e : jInner g (B * B * g) = jInner (B * g) (B * g) := by
    rw [Matrix.mul_assoc, jInner_mul_right, hB]
  rw [e, jInner_self, Complex.ofReal_re]

/-! ## Expanding `varOp` quadratic forms -/

/-- Left multiplication by `varOp w` expands into a weighted sum. -/
private lemma varOp_mul_vec (ρ : FinDist (ι → Bool)) (w : ι → ℝ) (f : JVec ρ.Supp A) :
    ρ.varOp w * f = ∑ i, ((w i : ℝ) : ℂ) • (ρ.condDiff i * f) := by
  unfold FinDist.varOp
  rw [Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Matrix.smul_mul _ _ _

/-- `varOp w` is self-adjoint. -/
private lemma varOp_conjTranspose (ρ : FinDist (ι → Bool)) (w : ι → ℝ) :
    (ρ.varOp w)ᴴ = ρ.varOp w := by
  unfold FinDist.varOp
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, (ρ.condDiff_isHermitian i).eq, Complex.star_def,
    Complex.conj_ofReal]

/-- The quadratic form of a `varOp` against a joint vector expands into a weighted sum. -/
private lemma re_jInner_varOp_mul (ρ : FinDist (ι → Bool)) (lam : ι → ℝ) (f g : JVec ρ.Supp A) :
    (jInner f (ρ.varOp lam * g)).re = ∑ i, lam i * (jInner f (ρ.condDiff i * g)).re := by
  rw [varOp_mul_vec, jInner_sum_right']
  simp only [jInner_smul_right']
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => re_ofReal_mul _ _

/-- Expansion of a `varOp`-against-`varOp` quadratic form into a double sum. -/
private lemma re_jInner_varOp_mul_varOp_mul (ρ : FinDist (ι → Bool)) (lam lam' : ι → ℝ)
    (g : JVec ρ.Supp A) :
    (jInner g (ρ.varOp lam * (ρ.varOp lam' * g))).re
      = ∑ i, ∑ j, lam i * lam' j * (jInner g (ρ.condDiff i * (ρ.condDiff j * g))).re := by
  rw [re_jInner_varOp_mul (g := ρ.varOp lam' * g)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ρ.condDiff i * (ρ.varOp lam' * g)
      = ∑ j, ((lam' j : ℝ) : ℂ) • (ρ.condDiff i * (ρ.condDiff j * g)) := by
    rw [varOp_mul_vec, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Matrix.mul_smul _ _ _
  rw [e, jInner_sum_right']
  simp only [jInner_smul_right']
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- `varOp` is additive in the weight system. -/
theorem varOp_add (ρ : FinDist (ι → Bool)) (lam lam' : ι → ℝ) :
    ρ.varOp (fun j => lam j + lam' j) = ρ.varOp lam + ρ.varOp lam' := by
  unfold FinDist.varOp
  have key : ∀ i : ι, ((lam i + lam' i : ℝ) : ℂ) • ρ.condDiff i
      = ((lam i : ℝ) : ℂ) • ρ.condDiff i + ((lam' i : ℝ) : ℂ) • ρ.condDiff i := fun i => by
    rw [← add_smul, ← Complex.ofReal_add]
  calc ∑ i, ((lam i + lam' i : ℝ) : ℂ) • ρ.condDiff i
      = ∑ i, (((lam i : ℝ) : ℂ) • ρ.condDiff i
          + ((lam' i : ℝ) : ℂ) • ρ.condDiff i) :=
        Finset.sum_congr rfl fun i _ => key i
    _ = ∑ i, ((lam i : ℝ) : ℂ) • ρ.condDiff i
          + ∑ i, ((lam' i : ℝ) : ℂ) • ρ.condDiff i := Finset.sum_add_distrib

/-! ## Rearranging double sums -/

/-- Swapping the roles of `i` and `j` in a sum over ordered pairs of distinct elements. -/
private lemma sum_sum_erase_swap {κ M : Type} [DecidableEq κ] [AddCommGroup M] (s : Finset κ)
    (g : κ → κ → M) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, g i j = ∑ i ∈ s, ∑ j ∈ s.erase i, g j i := by
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_erase_eq_sub (f := g i) hi,
    Finset.sum_congr rfl fun i hi => Finset.sum_erase_eq_sub (f := fun j => g j i) hi,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]

/-- Splitting a row sum into the diagonal entry and the off-diagonal part. -/
private lemma sum_diag_off {κ M : Type} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]
    (F : κ → κ → M) :
    ∑ i, ∑ j, F i j = ∑ i, F i i + ∑ i, ∑ j ∈ Finset.univ.erase i, F i j := by
  have e2 : ∑ i, ∑ j, F i j = ∑ i, (F i i + ∑ j ∈ Finset.univ.erase i, F i j) :=
    Finset.sum_congr rfl fun i _ =>
      (Finset.add_sum_erase Finset.univ (F i) (Finset.mem_univ i)).symm
  rw [e2, Finset.sum_add_distrib]

/-- Rearranging the sum of a double sum and its transpose into diagonal and off-diagonal
parts. -/
private lemma sum_pair_split {κ : Type} [Fintype κ] [DecidableEq κ] (lam lam' : κ → ℝ)
    (U : κ → κ → ℝ) :
    (∑ i, ∑ j, lam i * lam' j * U i j) + (∑ i, ∑ j, lam' i * lam j * U i j)
      = ∑ i, lam i * lam' i * (U i i + U i i)
        + ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j * (U i j + U j i) := by
  have hA : (∑ i, ∑ j, lam i * lam' j * U i j)
      = ∑ i, lam i * lam' i * U i i
        + ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j * U i j :=
    sum_diag_off fun i j => lam i * lam' j * U i j
  have hB : (∑ i, ∑ j, lam' i * lam j * U i j)
      = ∑ i, lam' i * lam i * U i i
        + ∑ i, ∑ j ∈ Finset.univ.erase i, lam' i * lam j * U i j :=
    sum_diag_off fun i j => lam' i * lam j * U i j
  have hBswap : ∑ i, ∑ j ∈ Finset.univ.erase i, lam' i * lam j * U i j
      = ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j * U j i := by
    rw [sum_sum_erase_swap Finset.univ fun i j => lam' i * lam j * U i j]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hD : (∑ i, lam i * lam' i * U i i) + (∑ i, lam' i * lam i * U i i)
      = ∑ i, lam i * lam' i * (U i i + U i i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hO : (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j * U i j)
      + (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j * U j i)
      = ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j * (U i j + U j i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- The cross-term quadratic form of two partial sums, decomposed into its diagonal part and
its ordered-pair part. -/
private lemma re_jInner_cross_eq (ρ : FinDist (ι → Bool)) (lam lam' : ι → ℝ)
    (g : JVec ρ.Supp A) :
    (jInner g ((ρ.varOp lam * ρ.varOp lam' + ρ.varOp lam' * ρ.varOp lam) * g)).re
      = ∑ i, lam i * lam' i * (2 * jNormSq (ρ.condDiff i * g))
        + ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
            * (jInner g ((ρ.condDiff i * ρ.condDiff j
                + ρ.condDiff j * ρ.condDiff i) * g)).re := by
  have hcross : (jInner g ((ρ.varOp lam * ρ.varOp lam' + ρ.varOp lam' * ρ.varOp lam) * g)).re
      = (jInner g (ρ.varOp lam * (ρ.varOp lam' * g))).re
        + (jInner g (ρ.varOp lam' * (ρ.varOp lam * g))).re := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, jInner_add_right',
      Complex.add_re]
  rw [hcross, re_jInner_varOp_mul_varOp_mul ρ lam lam' g,
    re_jInner_varOp_mul_varOp_mul ρ lam' lam g]
  have hUii : ∀ i, (jInner g (ρ.condDiff i * (ρ.condDiff i * g))).re
      = jNormSq (ρ.condDiff i * g) := fun i => by
    have e : jInner g (ρ.condDiff i * (ρ.condDiff i * g))
        = jInner (ρ.condDiff i * g) (ρ.condDiff i * g) := by
      rw [jInner_mul_right, (ρ.condDiff_isHermitian i).eq]
    rw [e, jInner_self, Complex.ofReal_re]
  have hpair : ∀ i j, (jInner g (ρ.condDiff i * (ρ.condDiff j * g))).re
        + (jInner g (ρ.condDiff j * (ρ.condDiff i * g))).re
      = (jInner g ((ρ.condDiff i * ρ.condDiff j + ρ.condDiff j * ρ.condDiff i) * g)).re := by
    intro i j
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, jInner_add_right',
      Complex.add_re]
  have hsplit := sum_pair_split lam lam' fun i j =>
    (jInner g (ρ.condDiff i * (ρ.condDiff j * g))).re
  rw [hsplit]
  have e1 : ∑ i, lam i * lam' i
        * ((jInner g (ρ.condDiff i * (ρ.condDiff i * g))).re
          + (jInner g (ρ.condDiff i * (ρ.condDiff i * g))).re)
      = ∑ i, lam i * lam' i * (2 * jNormSq (ρ.condDiff i * g)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hUii i]
    ring
  have e2 : ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * ((jInner g (ρ.condDiff i * (ρ.condDiff j * g))).re
          + (jInner g (ρ.condDiff j * (ρ.condDiff i * g))).re)
      = ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
          * (jInner g ((ρ.condDiff i * ρ.condDiff j
              + ρ.condDiff j * ρ.condDiff i) * g)).re := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hpair i j]
  linarith

/-! ## The pair bound -/

/-- The interaction projection is symmetric in `i` and `j`. -/
private lemma interactOp_symm' (μ : CondBern ι) (i j : ι) :
    μ.interactOp i j = μ.interactOp j i := by
  unfold CondBern.interactOp
  congr 1
  funext x
  exact if_congr (μ.interact_comm i j x.1) rfl rfl

/-- The anticommutator lower bound on a pair of distinct coordinates: from the library's
`(4.19)` (`anticomm_ge`) and the interaction-projection identity, `⟨g, (DᵢDⱼ + DⱼDᵢ) g⟩.re` is
at least `-p (‖Λ_{ij} Dᵢ g‖² + ‖Λ_{ij} Dⱼ g‖²)`. -/
private lemma re_jInner_pair_ge (μ : CondBern ι) {i j : ι} (hij : i ≠ j)
    (g : JVec μ.dist.Supp A) :
    -μ.p * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))
      ≤ (jInner g ((μ.dist.condDiff i * μ.dist.condDiff j
          + μ.dist.condDiff j * μ.dist.condDiff i) * g)).re := by
  have h1 := jInner_le_of_le (μ.anticomm_ge hij) g
  have hjv : (jInner g (μ.interactOp i j * (μ.dist.condDiff j * g))).re
      = jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)) := by
    rw [← interactOp_symm' μ j i]
    exact re_jInner_interactOp_condDiff_mul μ j i g
  have e : (jInner g ((-(((μ.p : ℝ) : ℂ) • (μ.interactOp i j
          * (μ.dist.condDiff i + μ.dist.condDiff j)))) * g)).re
      = -μ.p * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
    have eM : (-(((μ.p : ℝ) : ℂ) • (μ.interactOp i j
            * (μ.dist.condDiff i + μ.dist.condDiff j)))) * g
        = -(((μ.p : ℝ) : ℂ) • ((μ.interactOp i j
            * (μ.dist.condDiff i + μ.dist.condDiff j)) * g)) := by
      rw [Matrix.neg_mul, Matrix.smul_mul]
    rw [eM, jInner_neg_right', jInner_smul_right', Complex.neg_re, re_ofReal_mul,
      Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, jInner_add_right', Complex.add_re,
      re_jInner_interactOp_condDiff_mul, hjv]
    ring
  rw [e] at h1
  exact h1

/-! ## Localizing the interaction sums -/

/-- A weighted sum of per-coordinate bounds `d ‖Dᵢ g‖² + c b ‖Dᵢ g‖∞²` is at most
`d ∑ᵢ wᵢ ‖Dᵢ g‖² + 4 w_max c b ‖g‖∞²`, using `‖Dᵢ g‖∞² ≤ 4 ‖g‖∞²`. -/
private lemma sum_weight_aux_le (ρ : FinDist (ι → Bool)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {wmax c b : ℝ} (hwmax : ∑ i, w i ≤ wmax) (hc : 0 ≤ c) (hb0 : 0 ≤ b) {d : ℝ}
    (g : JVec ρ.Supp A) :
    ∑ i, w i * (d * jNormSq (ρ.condDiff i * g) + c * b * ρ.infNormSq (ρ.condDiff i * g))
      ≤ d * (∑ i, w i * jNormSq (ρ.condDiff i * g)) + 4 * wmax * c * b * ρ.infNormSq g := by
  have hsplit : ∑ i, w i * (d * jNormSq (ρ.condDiff i * g)
          + c * b * ρ.infNormSq (ρ.condDiff i * g))
      = (∑ i, w i * (d * jNormSq (ρ.condDiff i * g)))
        + (∑ i, w i * (c * b * ρ.infNormSq (ρ.condDiff i * g))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  have hpull : ∑ i, w i * (d * jNormSq (ρ.condDiff i * g))
      = d * (∑ i, w i * jNormSq (ρ.condDiff i * g)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hpull]
  have hcb : 0 ≤ c * b := mul_nonneg hc hb0
  have hle : ∀ i, w i * (c * b * ρ.infNormSq (ρ.condDiff i * g))
      ≤ w i * (c * b * (4 * ρ.infNormSq g)) := fun i =>
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ρ.infNormSq_condDiff_mul_le i g) hcb) (hw i)
  have hsumle := Finset.sum_le_sum (s := Finset.univ) fun i _ => hle i
  have hconst : ∑ i, w i * (c * b * (4 * ρ.infNormSq g))
      = c * b * (4 * ρ.infNormSq g) * (∑ i, w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hinf : 0 ≤ ρ.infNormSq g := ρ.infNormSq_nonneg g
  have hc4 : 0 ≤ c * b * (4 * ρ.infNormSq g) :=
    mul_nonneg hcb (mul_nonneg (by norm_num) hinf)
  have hfin : c * b * (4 * ρ.infNormSq g) * (∑ i, w i)
      ≤ 4 * wmax * c * b * ρ.infNormSq g := by
    have h1 := mul_le_mul_of_nonneg_left hwmax hc4
    have h2 : c * b * (4 * ρ.infNormSq g) * wmax = 4 * wmax * c * b * ρ.infNormSq g := by
      ring
    linarith
  linarith

/-- The ordered-pair part of the cross term is at least `-p V`, where `V` is the weighted
interaction sum of the `Dᵢ g` and `Dⱼ g` components. -/
private lemma offdiag_ge (μ : CondBern ι) (lam lam' : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i) (g : JVec μ.dist.Supp A) :
    -μ.p * (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))))
      ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * (jInner g ((μ.dist.condDiff i * μ.dist.condDiff j
            + μ.dist.condDiff j * μ.dist.condDiff i) * g)).re := by
  have key : ∀ i, ∀ j ∈ Finset.univ.erase i,
      -(μ.p * (lam i * lam' j * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))))
        ≤ lam i * lam' j * (jInner g ((μ.dist.condDiff i * μ.dist.condDiff j
            + μ.dist.condDiff j * μ.dist.condDiff i) * g)).re := by
    intro i j hj
    have hp := re_jInner_pair_ge μ (Finset.ne_of_mem_erase hj).symm g
    have hc : 0 ≤ lam i * lam' j := mul_nonneg (hlam i) (hlam' j)
    have hpc := mul_le_mul_of_nonneg_right hp hc
    have e1 : (-μ.p * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))) * (lam i * lam' j)
        = -(μ.p * (lam i * lam' j * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))))) := by ring
    have e2 : (jInner g ((μ.dist.condDiff i * μ.dist.condDiff j
          + μ.dist.condDiff j * μ.dist.condDiff i) * g)).re * (lam i * lam' j)
        = lam i * lam' j * (jInner g ((μ.dist.condDiff i * μ.dist.condDiff j
          + μ.dist.condDiff j * μ.dist.condDiff i) * g)).re := by ring
    rw [e1, e2] at hpc
    exact hpc
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (key i)
  have hVeq : -μ.p * (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))))
      = ∑ i, ∑ j ∈ Finset.univ.erase i, -(μ.p * (lam i * lam' j
          * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
            + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hVeq]
  exact hsum

/-- The `Dᵢ g`-part of the interaction sum, localized: `V₁ ≤ d ∑ᵢ λᵢ ‖Dᵢ g‖² +
4 λmax λ'max b ‖g‖∞²`. -/
private lemma interactV1_le (μ : CondBern ι) (lam lam' : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i) {lmax lmax' : ℝ}
    (hlmax : ∑ i, lam i ≤ lmax) (hlmax' : ∑ i, lam' i ≤ lmax')
    (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ} (hb0 : 0 ≤ b)
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hdlam' : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam' j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
      ≤ d * (∑ i, lam i * jNormSq (μ.dist.condDiff i * g))
        + 4 * lmax * lmax' * b * μ.dist.infNormSq g := by
  have key : ∀ i, (∑ j ∈ Finset.univ.erase i,
        lam' j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)))
      ≤ d * jNormSq (μ.dist.condDiff i * g)
        + lmax' * b * μ.dist.infNormSq (μ.dist.condDiff i * g) :=
    fun i => sum_jNormSq_interactOp_le μ lam' hlam' hlmax' i G hb
      (fun x hx => hdlam' x hx i) hd0 (μ.dist.condDiff i * g)
  have hfac : ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
      = ∑ i, lam i * (∑ j ∈ Finset.univ.erase i,
          lam' j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfac]
  have hmul := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (key i) (hlam i)
  have hl' : 0 ≤ lmax' := (Finset.sum_nonneg fun i _ => hlam' i).trans hlmax'
  have haux := sum_weight_aux_le (d := d) μ.dist lam hlam hlmax hl' hb0 g
  linarith

/-- The `Dⱼ g`-part of the interaction sum, localized (after swapping the summation order and
using the symmetry of the interaction projections). -/
private lemma interactV2_le (μ : CondBern ι) (lam lam' : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i) {lmax lmax' : ℝ}
    (hlmax : ∑ i, lam i ≤ lmax) (hlmax' : ∑ i, lam' i ≤ lmax')
    (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ} (hb0 : 0 ≤ b)
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hdlam : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))
      ≤ d * (∑ i, lam' i * jNormSq (μ.dist.condDiff i * g))
        + 4 * lmax * lmax' * b * μ.dist.infNormSq g := by
  have hswap : (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))
      = ∑ i, ∑ j ∈ Finset.univ.erase i, lam j * lam' i
          * jNormSq (μ.interactOp j i * (μ.dist.condDiff i * g)) :=
    (sum_sum_erase_swap Finset.univ fun i j => lam j * lam' i
      * jNormSq (μ.interactOp j i * (μ.dist.condDiff i * g))).symm
  have hsymm : ∀ i, (∑ j ∈ Finset.univ.erase i, lam j * lam' i
        * jNormSq (μ.interactOp j i * (μ.dist.condDiff i * g)))
      = lam' i * (∑ j ∈ Finset.univ.erase i,
          lam j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [interactOp_symm' μ j i]
    ring
  have heq : (∑ i, ∑ j ∈ Finset.univ.erase i, lam j * lam' i
        * jNormSq (μ.interactOp j i * (μ.dist.condDiff i * g)))
      = ∑ i, lam' i * (∑ j ∈ Finset.univ.erase i,
          lam j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))) :=
    Finset.sum_congr rfl fun i _ => hsymm i
  rw [hswap, heq]
  have key : ∀ i, (∑ j ∈ Finset.univ.erase i,
        lam j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)))
      ≤ d * jNormSq (μ.dist.condDiff i * g)
        + lmax * b * μ.dist.infNormSq (μ.dist.condDiff i * g) :=
    fun i => sum_jNormSq_interactOp_le μ lam hlam hlmax i G hb
      (fun x hx => hdlam x hx i) hd0 (μ.dist.condDiff i * g)
  have hmul := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (key i) (hlam' i)
  have hl : 0 ≤ lmax := (Finset.sum_nonneg fun i _ => hlam i).trans hlmax
  have haux := sum_weight_aux_le (d := d) μ.dist lam' hlam' hlmax' hl hb0 g
  have hring : d * (∑ i, lam' i * jNormSq (μ.dist.condDiff i * g))
      + 4 * lmax' * lmax * b * μ.dist.infNormSq g
      = d * (∑ i, lam' i * jNormSq (μ.dist.condDiff i * g))
        + 4 * lmax * lmax' * b * μ.dist.infNormSq g := by ring
  linarith

/-! ## The quadratic-form estimate -/

/-- **Quadratic-form estimate for partial sums** (RESOLVENT.md §2, manuscript eq:partialgraph).
Let `H = varOp (λ + λ')` with `λ, λ' ≥ 0`, `∑ λ ≤ λmax`, `∑ λ' ≤ λ'max`. If, on a good event `G`
failing with `μ`-probability at most `b`, the weighted interactions of each weight system with
the other coordinates are at most `d`, then for every joint vector `g` on every finite workspace,
`‖varOp λ · g‖² ≤ ‖H g‖² + 2 p d ⟨g, H g⟩ + 8 p λmax λ'max b ‖g‖∞²`. -/
theorem jNormSq_varOp_partial_le (μ : CondBern ι) (lam lam' : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i) {lmax lmax' : ℝ}
    (hlmax : ∑ i, lam i ≤ lmax) (hlmax' : ∑ i, lam' i ≤ lmax')
    (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ} (hb0 : 0 ≤ b)
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hdlam : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hdlam' : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam' j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.varOp lam * g)
      ≤ jNormSq (μ.dist.varOp (fun j => lam j + lam' j) * g)
        + 2 * μ.p * d * (jInner g (μ.dist.varOp (fun j => lam j + lam' j) * g)).re
        + 8 * μ.p * lmax * lmax' * b * μ.dist.infNormSq g := by
  -- the square expansion `H² = L² + (L L' + L' L) + L'²`
  have hHH : μ.dist.varOp (fun j => lam j + lam' j) * μ.dist.varOp (fun j => lam j + lam' j)
      = μ.dist.varOp lam * μ.dist.varOp lam
        + (μ.dist.varOp lam * μ.dist.varOp lam' + μ.dist.varOp lam' * μ.dist.varOp lam)
        + μ.dist.varOp lam' * μ.dist.varOp lam' := by
    rw [varOp_add μ.dist lam lam']
    noncomm_ring
  have hprod : μ.dist.varOp (fun j => lam j + lam' j) * μ.dist.varOp (fun j => lam j + lam' j) * g
      = μ.dist.varOp lam * μ.dist.varOp lam * g
        + (μ.dist.varOp lam * μ.dist.varOp lam' + μ.dist.varOp lam' * μ.dist.varOp lam) * g
        + μ.dist.varOp lam' * μ.dist.varOp lam' * g := by
    rw [hHH, Matrix.add_mul, Matrix.add_mul]
  have hmain : (jInner g (μ.dist.varOp (fun j => lam j + lam' j)
        * μ.dist.varOp (fun j => lam j + lam' j) * g)).re
      = (jInner g (μ.dist.varOp lam * μ.dist.varOp lam * g)).re
        + (jInner g ((μ.dist.varOp lam * μ.dist.varOp lam'
          + μ.dist.varOp lam' * μ.dist.varOp lam) * g)).re
        + (jInner g (μ.dist.varOp lam' * μ.dist.varOp lam' * g)).re := by
    rw [hprod, jInner_add_right', jInner_add_right', Complex.add_re, Complex.add_re]
  have eH := re_jInner_sq_mul_self (varOp_conjTranspose μ.dist (fun j => lam j + lam' j)) g
  have eL := re_jInner_sq_mul_self (varOp_conjTranspose μ.dist lam) g
  have eL' := re_jInner_sq_mul_self (varOp_conjTranspose μ.dist lam') g
  -- the cross term
  have hcrosseq := re_jInner_cross_eq μ.dist lam lam' g
  have hdiag : (0:ℝ) ≤ ∑ i, lam i * lam' i * (2 * jNormSq (μ.dist.condDiff i * g)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hlam i) (hlam' i))
      (mul_nonneg zero_le_two (jNormSq_nonneg _))
  have hoff := offdiag_ge μ lam lam' hlam hlam' g
  have hV1 := interactV1_le μ lam lam' hlam hlam' hlmax hlmax' G hb0 hb hdlam' hd0 g
  have hV2 := interactV2_le μ lam lam' hlam hlam' hlmax hlmax' G hb0 hb hdlam hd0 g
  have hVspliteq : (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))))
      = (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)))
        + (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the energy identity
  have hE : (∑ i, lam i * jNormSq (μ.dist.condDiff i * g))
      + (∑ i, lam' i * jNormSq (μ.dist.condDiff i * g))
      = (jInner g (μ.dist.varOp (fun j => lam j + lam' j) * g)).re := by
    rw [FinDist.jInner_varOp_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hL'g : (0:ℝ) ≤ jNormSq (μ.dist.varOp lam' * g) := jNormSq_nonneg _
  have hp : (0:ℝ) ≤ μ.p := μ.p_pos.le
  have hEre : (0:ℝ) ≤ (jInner g (μ.dist.varOp (fun j => lam j + lam' j) * g)).re := by
    rw [FinDist.jInner_varOp_mul]
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (add_nonneg (hlam i) (hlam' i)) (jNormSq_nonneg _)
  -- multiply the interaction bounds by `p`
  have hpV1 : μ.p * (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)))
      ≤ μ.p * d * (∑ i, lam i * jNormSq (μ.dist.condDiff i * g))
        + 4 * μ.p * lmax * lmax' * b * μ.dist.infNormSq g := by
    have h1 := mul_le_mul_of_nonneg_left hV1 hp
    have h2 : μ.p * (d * (∑ i, lam i * jNormSq (μ.dist.condDiff i * g))
        + 4 * lmax * lmax' * b * μ.dist.infNormSq g)
        = μ.p * d * (∑ i, lam i * jNormSq (μ.dist.condDiff i * g))
          + 4 * μ.p * lmax * lmax' * b * μ.dist.infNormSq g := by ring
    linarith
  have hpV2 : μ.p * (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))
      ≤ μ.p * d * (∑ i, lam' i * jNormSq (μ.dist.condDiff i * g))
        + 4 * μ.p * lmax * lmax' * b * μ.dist.infNormSq g := by
    have h1 := mul_le_mul_of_nonneg_left hV2 hp
    have h2 : μ.p * (d * (∑ i, lam' i * jNormSq (μ.dist.condDiff i * g))
        + 4 * lmax * lmax' * b * μ.dist.infNormSq g)
        = μ.p * d * (∑ i, lam' i * jNormSq (μ.dist.condDiff i * g))
          + 4 * μ.p * lmax * lmax' * b * μ.dist.infNormSq g := by ring
    linarith
  have hpVeq : μ.p * (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))))
      = μ.p * (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)))
        + μ.p * (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
    rw [hVspliteq]
    ring
  have hoffbr : -μ.p * (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
        * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))))
      = -(μ.p * (∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam' j
          * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
            + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))))) := by ring
  rw [hoffbr] at hoff
  -- the energy terms
  have hEd : μ.p * d * (∑ i, lam i * jNormSq (μ.dist.condDiff i * g))
      + μ.p * d * (∑ i, lam' i * jNormSq (μ.dist.condDiff i * g))
      = μ.p * d * (jInner g (μ.dist.varOp (fun j => lam j + lam' j) * g)).re := by
    rw [← hE]
    ring
  have hgoal2 : 2 * μ.p * d * (jInner g (μ.dist.varOp (fun j => lam j + lam' j) * g)).re
      = μ.p * d * (jInner g (μ.dist.varOp (fun j => lam j + lam' j) * g)).re
        + μ.p * d * (jInner g (μ.dist.varOp (fun j => lam j + lam' j) * g)).re := by ring
  have hgoal8 : 8 * μ.p * lmax * lmax' * b * μ.dist.infNormSq g
      = 4 * μ.p * lmax * lmax' * b * μ.dist.infNormSq g
        + 4 * μ.p * lmax * lmax' * b * μ.dist.infNormSq g := by ring
  have hpde : (0:ℝ) ≤ μ.p * d * (jInner g (μ.dist.varOp (fun j => lam j + lam' j) * g)).re :=
    mul_nonneg (mul_nonneg hp hd0) hEre
  linarith

end QuantumQueryProblems.FourCycle.Improved
