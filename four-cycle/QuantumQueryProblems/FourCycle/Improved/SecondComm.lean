import QuantumQueryProblems.FourCycle.Improved.CommTwo

/-!
# Single and double commutator estimates (Milestone 6, part 3)

The improved lower bound moves one and two conditional differences through the weighted sum
`H = ∑_k w_k D_k`. This file proves the manuscript's Section 5 estimates

* **eq:single** (`jNormSq_comm_single_le`): for `A_i = [D_i, H]`,
  `‖A_i h‖² ≤ 2‖D_i h‖² + 2p ℰ_H(h) + (6p w_max + 4p² w_max²) b ‖h‖∞²`,
  where `G` is a good event failing with `μ`-probability at most `b` on which the weighted
  interaction of `i` is at most `d`, and `p d ≤ 1`.

* **eq:second** (`jNormSq_comm_two_le`): for distinct `i ≠ j` and weights bounded by `2`,
  `‖[H, D_j D_i] g‖²` is bounded by the second-difference norms, `p` times the two
  first-difference norms and energies, `p²` times `‖g‖²` and `ℰ_H(g)`, and an explicit
  error coefficient times `b ‖g‖∞²`.

* an improved eq:Zenergy (`re_jInner_varOp_zOp_le'`) with the pointwise weight bound
  `w_k ≤ 2`: the `‖g‖²` coefficient is `16p + 2p²d` instead of `8p w_max + 2p²d`; this is
  what keeps the `‖g‖²` coefficient of eq:second independent of `w_max`.

Everything is stated for a general conditional-Bernoulli structure `μ : CondBern ι` on an
arbitrary finite coordinate set `ι` and an arbitrary finite workspace `A`.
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

/-! ## Norm helpers

Private copies of lemmas that earlier files keep private. -/

/-- The pointwise parallelogram bound. -/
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

/-- `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
private lemma jNormSq_add_le_two'' (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qNormSq_add_le_two'' (f x) (g x)

/-- Negation preserves the squared norm. -/
private lemma jNormSq_neg_eq' (f : JVec ι A) : jNormSq (-f) = jNormSq f := by
  unfold jNormSq
  exact Finset.sum_congr rfl fun x _ => by
    simp [qNormSq, Complex.normSq_neg]

/-- `‖f − g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
private lemma jNormSq_sub_le_two'' (f g : JVec ι A) :
    jNormSq (f - g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h1 := jNormSq_add_le_two'' f (-g)
  rw [jNormSq_neg_eq'] at h1
  rwa [sub_eq_add_neg]

/-- Three-term parallelogram bound: `‖f + g + h‖² ≤ 4(‖f‖² + ‖g‖² + ‖h‖²)`. -/
private lemma jNormSq_add_three_le (f g h : JVec ι A) :
    jNormSq (f + g + h) ≤ 4 * (jNormSq f + jNormSq g + jNormSq h) := by
  have hrg : jNormSq (f + g + h) = jNormSq (f + (g + h)) := by rw [← add_assoc]
  rw [hrg]
  have h1 := jNormSq_add_le_two'' f (g + h)
  have h2 := jNormSq_add_le_two'' g h
  have hn1 := jNormSq_nonneg f
  have hn2 := jNormSq_nonneg g
  have hn3 := jNormSq_nonneg h
  linarith

/-- Four-term parallelogram bound: `‖f + g + h + k‖² ≤ 4(‖f‖² + ‖g‖² + ‖h‖² + ‖k‖²)`. -/
private lemma jNormSq_add_four_le (f g h k : JVec ι A) :
    jNormSq (f + g + h + k) ≤ 4 * (jNormSq f + jNormSq g + jNormSq h + jNormSq k) := by
  have hrg : jNormSq (f + g + h + k) = jNormSq ((f + g) + (h + k)) := by
    rw [add_assoc]
  rw [hrg]
  have h1 := jNormSq_add_le_two'' (f + g) (h + k)
  have h2 := jNormSq_add_le_two'' f g
  have h3 := jNormSq_add_le_two'' h k
  have hn1 := jNormSq_nonneg f
  have hn2 := jNormSq_nonneg g
  have hn3 := jNormSq_nonneg h
  have hn4 := jNormSq_nonneg k
  linarith

/-- `jInner` is homogeneous in the second argument. -/
private lemma jInner_smul_right'' (c : ℂ) (f g : JVec ι A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The real part of a real multiple. -/
private lemma re_ofReal_mul' (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ## The interaction projection as a contraction -/

/-- **The interaction projection is a contraction**: `‖Λ_{ij} h‖² ≤ ‖h‖²`, because `Λ_{ij}` is
a diagonal `0/1` matrix. -/
theorem jNormSq_interactOp_mul_le (μ : CondBern ι) (i j : ι) (h : JVec μ.dist.Supp A) :
    jNormSq (μ.interactOp i j * h) ≤ jNormSq h := by
  have hsm : (μ.interactOp i j)ᴴ * μ.interactOp i j ≤ ((1 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
    rw [(μ.interactOp_isHermitian i j).eq, μ.interactOp_mul_self i j, Complex.ofReal_one,
      one_smul]
    exact μ.interactOp_le_one i j
  simpa using jNormSq_mul_le_smul hsm h

/-! ## The commutator `[Dᵢ, H]` (copies of `CommSums.lean` privates, reproved) -/

/-- A row of a joint vector has squared norm `ρ(x)` times that of its workspace vector. -/
private lemma qNormSq_row_eq' {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (f : JVec ρ.Supp A) (x : ρ.Supp) : qNormSq (f x) = ρ.mass x * qNormSq (ρ.wvec f x) := by
  classical
  conv_lhs => rw [← ρ.ofWvec_wvec f]
  rw [FinDist.ofWvec, qNormSq_smul, Complex.normSq_ofReal, Real.mul_self_sqrt (ρ.mass_nonneg x)]

/-- The triangle inequality under a finite sum, in square-root form. -/
private lemma sqrt_qNormSq_sum_le'' {β : Type*} (s : Finset β) (v : β → A → ℂ) :
    √(qNormSq (∑ j ∈ s, v j)) ≤ ∑ j ∈ s, √(qNormSq (v j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact (sqrt_qNormSq_add_le _ _).trans (by linarith)

/-- **Weighted Cauchy–Schwarz**: `‖∑ⱼ cⱼ uⱼ‖² ≤ (∑ⱼ cⱼ)(∑ⱼ cⱼ ‖uⱼ‖²)` for `cⱼ ≥ 0`. -/
private lemma qNormSq_sum_smul_le' {β : Type*} (s : Finset β) (c : β → ℝ)
    (hc : ∀ j ∈ s, 0 ≤ c j) (u : β → A → ℂ) :
    qNormSq (∑ j ∈ s, ((c j : ℝ) : ℂ) • u j)
      ≤ (∑ j ∈ s, c j) * ∑ j ∈ s, c j * qNormSq (u j) := by
  classical
  have h1 : √(qNormSq (∑ j ∈ s, ((c j : ℝ) : ℂ) • u j))
      ≤ ∑ j ∈ s, c j * √(qNormSq (u j)) := by
    refine (sqrt_qNormSq_sum_le'' s _).trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
    rw [qNormSq_smul, Complex.normSq_ofReal, Real.sqrt_mul (mul_self_nonneg _),
      Real.sqrt_mul_self (hc j hj)]
  have h2 : (∑ j ∈ s, c j * √(qNormSq (u j))) ^ 2
      ≤ (∑ j ∈ s, c j) * ∑ j ∈ s, c j * qNormSq (u j) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hc
      (fun j hj => mul_nonneg (hc j hj) (qNormSq_nonneg _)) fun j hj => le_of_eq ?_
    rw [mul_pow, Real.sq_sqrt (qNormSq_nonneg _)]
    ring
  have h0 := Real.sqrt_nonneg (qNormSq (∑ j ∈ s, ((c j : ℝ) : ℂ) • u j))
  calc qNormSq (∑ j ∈ s, ((c j : ℝ) : ℂ) • u j)
      = (√(qNormSq (∑ j ∈ s, ((c j : ℝ) : ℂ) • u j))) ^ 2 :=
        (Real.sq_sqrt (qNormSq_nonneg _)).symm
    _ ≤ (∑ j ∈ s, c j * √(qNormSq (u j))) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

namespace CondBern

variable (μ : CondBern ι)

/-- `[Dᵢ, H] = ∑_{j ≠ i} wⱼ [Dᵢ, Dⱼ]`. -/
private lemma condDiff_comm_varOp'' (w : ι → ℝ) (i : ι) :
    μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i
      = ∑ j ∈ Finset.univ.erase i, ((w j : ℝ) : ℂ) • μ.diffComm i j := by
  rw [Finset.sum_erase _ (by simp [CondBern.diffComm])]
  simp only [FinDist.varOp, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    CondBern.diffComm, smul_sub, ← Finset.sum_sub_distrib]

private lemma condDiff_comm_varOp_mul_apply'' (w : ι → ℝ) (i : ι) (g : JVec μ.dist.Supp A)
    (x : μ.dist.Supp) :
    ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g) x
      = ∑ j ∈ Finset.univ.erase i, ((w j : ℝ) : ℂ) • (μ.diffComm i j * g) x := by
  rw [condDiff_comm_varOp'' μ w i, Matrix.sum_mul]
  funext a
  simp [Matrix.sum_apply, Matrix.smul_mul]

/-- (4.18) in norm form: `‖[Dᵢ, Dⱼ] g‖² ≤ p²(1+p)(‖ΛᵢⱼDᵢ g‖² + ‖ΛᵢⱼDⱼ g‖²)`. -/
private lemma jNormSq_diffComm_le'' {i j : ι} (hij : i ≠ j) (g : JVec μ.dist.Supp A) :
    jNormSq (μ.diffComm i j * g) ≤ μ.p ^ 2 * (1 + μ.p) *
      (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
  have h := jNormSq_mul_le (μ.diffComm_sq_le_interact_condDiff hij) g
  refine h.trans (le_of_eq ?_)
  set P := μ.interactOp i j * μ.dist.condDiff i with hP
  set Q := μ.interactOp i j * μ.dist.condDiff j with hQ
  have hP' : jInner g (Pᴴ * P * g) = (jNormSq (P * g) : ℂ) := by
    rw [Matrix.mul_assoc, jInner_mul_right, Matrix.conjTranspose_conjTranspose, jInner_self]
  have hQ' : jInner g (Qᴴ * Q * g) = (jNormSq (Q * g) : ℂ) := by
    rw [Matrix.mul_assoc, jInner_mul_right, Matrix.conjTranspose_conjTranspose, jInner_self]
  have e : jInner g ((((μ.p ^ 2 * (1 + μ.p) : ℝ)) : ℂ) • (Pᴴ * P + Qᴴ * Q) * g)
      = (((μ.p ^ 2 * (1 + μ.p) : ℝ)) : ℂ) * (jInner g (Pᴴ * P * g) + jInner g (Qᴴ * Q * g)) := by
    rw [jInner_eq_trace, jInner_eq_trace, jInner_eq_trace, Matrix.smul_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  rw [e, hP', hQ', Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The pointwise form of the commutator bound: weighted Cauchy–Schwarz with the good-event
interaction bound, and the crude bound off `G`. -/
private lemma qNormSq_comm_row_le'' (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ}
    (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G] {d : ℝ}
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) (x : μ.dist.Supp) :
    qNormSq (((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g) x)
      ≤ d * ∑ j ∈ Finset.univ.erase i, w j * qNormSq ((μ.diffComm i j * g) x)
        + (if G x.1 then 0
          else 4 * μ.p ^ 2 * wmax ^ 2 * μ.dist.infNormSq g * μ.dist.mass x) := by
  classical
  rw [condDiff_comm_varOp_mul_apply'' μ w i g x]
  set u : ι → A → ℂ := fun j => (μ.diffComm i j * g) x with hu
  set K := 4 * μ.p ^ 2 * μ.dist.infNormSq g * μ.dist.mass x with hK
  have hI := μ.dist.infNormSq_nonneg g
  have hm := μ.dist.mass_nonneg x
  have hK0 : 0 ≤ K := by positivity
  have h420 : ∀ j ∈ Finset.univ.erase i,
      qNormSq (u j) ≤ (if μ.Interact i j x.1 then 1 else 0) * K := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h := μ.qNormSq_wvec_diffComm_le hij g x
    simp only [hu]
    rw [qNormSq_row_eq']
    calc μ.dist.mass x * qNormSq (μ.dist.wvec (μ.diffComm i j * g) x)
        ≤ μ.dist.mass x * (4 * μ.p ^ 2 * (if μ.Interact i j x.1 then 1 else 0)
          * μ.dist.infNormSq g) := mul_le_mul_of_nonneg_left h hm
      _ = _ := by rw [hK]; ring
  have hS0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, w j * qNormSq (u j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (qNormSq_nonneg _)
  have hW' : ∑ j ∈ Finset.univ.erase i, w j ≤ wmax :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hw j).trans hW
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun j _ => hw j).trans hW
  by_cases hG : G x.1
  · simp only [hG, ↓reduceIte, add_zero]
    set c : ι → ℝ := fun j => w j * (if μ.Interact i j x.1 then 1 else 0) with hc_def
    have hc : ∀ j ∈ Finset.univ.erase i, 0 ≤ c j := fun j _ =>
      mul_nonneg (hw j) (by split_ifs <;> norm_num)
    have heq : ∑ j ∈ Finset.univ.erase i, ((w j : ℝ) : ℂ) • u j
        = ∑ j ∈ Finset.univ.erase i, ((c j : ℝ) : ℂ) • u j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hA : μ.Interact i j x.1
      · simp [c, hA]
      · have h0 : qNormSq (u j) ≤ 0 := by simpa [hA] using h420 j hj
        have hu0 : u j = 0 := qNormSq_eq_zero_iff.mp (le_antisymm h0 (qNormSq_nonneg _))
        simp [hu0]
    rw [heq]
    refine (qNormSq_sum_smul_le' _ c hc u).trans ?_
    have hcd : ∑ j ∈ Finset.univ.erase i, c j ≤ d := hd x hG
    have hcq : ∑ j ∈ Finset.univ.erase i, c j * qNormSq (u j)
        ≤ ∑ j ∈ Finset.univ.erase i, w j * qNormSq (u j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (by simp only [c]; split_ifs <;> simp [hw j]) (qNormSq_nonneg _)
    have hcq0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, c j * qNormSq (u j) :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hc j hj) (qNormSq_nonneg _)
    calc _ ≤ d * ∑ j ∈ Finset.univ.erase i, c j * qNormSq (u j) :=
          mul_le_mul_of_nonneg_right hcd hcq0
      _ ≤ _ := mul_le_mul_of_nonneg_left hcq hd0
  · simp only [hG, ↓reduceIte]
    refine (qNormSq_sum_smul_le' _ w (fun j _ => hw j) u).trans ?_
    have h1 : ∑ j ∈ Finset.univ.erase i, w j * qNormSq (u j) ≤ wmax * K := by
      calc _ ≤ ∑ j ∈ Finset.univ.erase i, w j * K :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ((h420 j hj).trans
              (by split_ifs <;> simp [hK0])) (hw j)
        _ = (∑ j ∈ Finset.univ.erase i, w j) * K := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hW' hK0
    have h2 : (∑ j ∈ Finset.univ.erase i, w j) * ∑ j ∈ Finset.univ.erase i, w j * qNormSq (u j)
        ≤ wmax * (wmax * K) := mul_le_mul hW' h1 hS0 hwmax
    have h3 : wmax * (wmax * K)
        = 4 * μ.p ^ 2 * wmax ^ 2 * μ.dist.infNormSq g * μ.dist.mass x := by rw [hK]; ring
    nlinarith [mul_nonneg hd0 hS0]

/-- Summing the pointwise bound: `‖[Dᵢ, H] g‖² ≤ d ∑_{j≠i} wⱼ ‖[Dᵢ, Dⱼ] g‖² + 4p²wmax²b ‖g‖∞²`. -/
private lemma jNormSq_comm_le_sum'' (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ}
    (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g)
      ≤ d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
        + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g := by
  set K := 4 * μ.p ^ 2 * wmax ^ 2 * μ.dist.infNormSq g with hK
  have hK0 : 0 ≤ K := by have := μ.dist.infNormSq_nonneg g; positivity
  have e1 : ∑ x : μ.dist.Supp, d * ∑ j ∈ Finset.univ.erase i, w j * qNormSq ((μ.diffComm i j * g) x)
      = d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [jNormSq, Finset.mul_sum]
  have e2 : ∑ x : μ.dist.Supp, (if G x.1 then 0 else K * μ.dist.mass x)
      = K * μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) := by
    rw [FinDist.prob, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  calc jNormSq ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g)
      ≤ ∑ x : μ.dist.Supp, (d * ∑ j ∈ Finset.univ.erase i, w j * qNormSq ((μ.diffComm i j * g) x)
          + (if G x.1 then 0 else K * μ.dist.mass x)) :=
        Finset.sum_le_sum fun x _ => qNormSq_comm_row_le'' μ w hw hW i G hd hd0 g x
    _ = d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
          + K * μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) := by
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hb hK0
        rw [hK] at this ⊢
        linarith

end CondBern

/-! ## Localization of the pair-commutator sum -/

/-- **Per-coordinate commutator localization**: `∑_{j ≠ i} w_j ‖[Dᵢ, Dⱼ] h‖²` is at most
`p²(1+p)` times the sum of the first-slot and second-slot interaction sums. -/
private lemma inner_comm_local_le' (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (i : ι) (h : JVec μ.dist.Supp A) :
    ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * h)
      ≤ μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * h))
        + μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h)) := by
  have h1 : ∀ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * h)
      ≤ μ.p ^ 2 * (1 + μ.p) * (w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * h))
        + w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h))) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hc := CondBern.jNormSq_diffComm_le'' μ hij h
    have h2 : w j * jNormSq (μ.diffComm i j * h)
        ≤ w j * (μ.p ^ 2 * (1 + μ.p) * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * h))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h)))) :=
      mul_le_mul_of_nonneg_left hc (hw j)
    exact h2.trans_eq (by ring)
  have e : ∑ j ∈ Finset.univ.erase i, μ.p ^ 2 * (1 + μ.p)
        * (w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * h))
          + w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h)))
      = μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * h))
        + μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  calc ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * h)
      ≤ ∑ j ∈ Finset.univ.erase i, μ.p ^ 2 * (1 + μ.p)
          * (w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * h))
            + w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h))) :=
        Finset.sum_le_sum fun j hj => h1 j hj
    _ = _ := e

/-- **First-slot interaction sum, per coordinate**: `∑_{j ≠ i} w_j ‖Λ_{ij} D_i h‖²` is at most
`d ‖D_i h‖² + 4 w_max b ‖h‖∞²`, by the localized interaction bound and `‖D_i h‖∞² ≤ 4‖h‖∞²`. -/
private lemma sum_interact_first_per_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {wmax : ℝ} (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G]
    {b d : ℝ} (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (h : JVec μ.dist.Supp A) :
    ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * h))
      ≤ d * jNormSq (μ.dist.condDiff i * h) + 4 * wmax * b * μ.dist.infNormSq h := by
  have h1 := sum_jNormSq_interactOp_le μ w hw hW i G hb hd hd0 (μ.dist.condDiff i * h)
  have h2 : μ.dist.infNormSq (μ.dist.condDiff i * h) ≤ 4 * μ.dist.infNormSq h :=
    μ.dist.infNormSq_condDiff_mul_le i h
  have hI := μ.dist.infNormSq_nonneg h
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun x _ => μ.dist.mass_nonneg x : 0 ≤ μ.dist.prob _).trans hb
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun j _ => hw j).trans hW
  have hnn : 0 ≤ wmax * b := mul_nonneg hwmax hb0
  have h3 := mul_le_mul_of_nonneg_left h2 hnn
  linarith

/-- **Second-slot interaction sum**: `∑_{j ≠ i} w_j ‖Λ_{ij} D_j h‖²` is at most the energy
`ℰ_H(h) = ∑_j w_j ‖D_j h‖²`, by the contraction `‖Λ_{ij} u‖² ≤ ‖u‖²`. -/
private lemma sum_interact_second_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (i : ι) (h : JVec μ.dist.Supp A) :
    ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h))
      ≤ (jInner h (μ.dist.varOp w * h)).re := by
  calc ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h))
      ≤ ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.dist.condDiff j * h) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (jNormSq_interactOp_mul_le μ i j _) (hw j)
    _ ≤ ∑ j, w j * jNormSq (μ.dist.condDiff j * h) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun j _ _ => mul_nonneg (hw j) (jNormSq_nonneg _)
    _ = (jInner h (μ.dist.varOp w * h)).re := (μ.dist.jInner_varOp_mul w h).symm

/-! ## The single commutator estimate (eq:single) -/

/-- **The single commutator estimate** (manuscript §5, Lemma lem:firstcomm, equation eq:single).
Let `H = ∑_k w_k D_k` with `w_k ≥ 0` and `∑_k w_k ≤ w_max`, and `A_i = [D_i, H]`. If, on a good
event `G` failing with `μ`-probability at most `b`, the weighted interaction of `i` is at most
`d`, where `d ≥ 0` and `p d ≤ 1`, then for every joint vector `h` on every finite workspace,

`‖A_i h‖² ≤ 2 ‖D_i h‖² + 2 p ℰ_H(h) + (6 p w_max + 4 p² w_max²) b ‖h‖∞²`,

where `ℰ_H(h) = ⟨h, H h⟩.re`. The coefficients use `p d ≤ 1` and `p ≤ 1/2`:
`d² p² (1 + p) ≤ (p d)² · 3/2 ≤ 2` and `d p² (1 + p) ≤ p (p d) 3/2 ≤ 2 p`. -/
theorem jNormSq_comm_single_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {wmax : ℝ} (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G]
    {b d : ℝ} (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (htpd : μ.p * d ≤ 1) (h : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * h)
      ≤ 2 * jNormSq (μ.dist.condDiff i * h)
        + 2 * μ.p * (jInner h (μ.dist.varOp w * h)).re
        + (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq h := by
  -- the three inputs
  have h1 := CondBern.jNormSq_comm_le_sum'' μ w hw hW i G hb hd hd0 h
  have h2 := inner_comm_local_le' μ w hw i h
  have h3 := sum_interact_first_per_le μ w hw hW i G hb hd hd0 h
  have h4 := sum_interact_second_le μ w hw i h
  -- nonnegativity
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun x _ => μ.dist.mass_nonneg x : 0 ≤ μ.dist.prob _).trans hb
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun j _ => hw j).trans hW
  have hI := μ.dist.infNormSq_nonneg h
  have hNi := jNormSq_nonneg (μ.dist.condDiff i * h)
  have hEh : 0 ≤ (jInner h (μ.dist.varOp w * h)).re := by
    rw [μ.dist.jInner_varOp_mul w h]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (jNormSq_nonneg _)
  have hp := μ.p_pos.le
  have hp12 : μ.p ≤ 1 / 2 := μ.p_le_half
  -- the combined intermediate bound
  have hX : jNormSq ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
          * h)
      ≤ d * (μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)
            + (jInner h (μ.dist.varOp w * h)).re)
          + μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h))
        + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq h := by
    have hS : ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * h)
        ≤ μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)
            + (jInner h (μ.dist.varOp w * h)).re)
          + μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h) := by
      have h23 : μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
            * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * h))
          + μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
            * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h))
          ≤ μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)
              + (jInner h (μ.dist.varOp w * h)).re)
            + μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h) := by
        have hnn : 0 ≤ μ.p ^ 2 * (1 + μ.p) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        have hadd : ∑ j ∈ Finset.univ.erase i, w j
              * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * h))
            + ∑ j ∈ Finset.univ.erase i, w j
              * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h))
            ≤ d * jNormSq (μ.dist.condDiff i * h)
              + (jInner h (μ.dist.varOp w * h)).re
              + 4 * wmax * b * μ.dist.infNormSq h := by linarith
        have h4 := mul_le_mul_of_nonneg_left hadd hnn
        have h5 : μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)
              + (jInner h (μ.dist.varOp w * h)).re
              + 4 * wmax * b * μ.dist.infNormSq h)
            = μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)
                + (jInner h (μ.dist.varOp w * h)).re)
              + μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h) := by ring
        linarith
      exact h2.trans h23
    have hnn : 0 ≤ d := hd0
    have hprod := mul_le_mul_of_nonneg_left hS hnn
    have hring : d * (μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)
            + (jInner h (μ.dist.varOp w * h)).re)
          + μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h))
        = d * (μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)
              + (jInner h (μ.dist.varOp w * h)).re))
          + d * (μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h)) := by ring
    linarith
  -- the three coefficient bounds
  have hpd : 0 ≤ μ.p * d := by positivity
  have key1 : d * (μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)))
      ≤ 2 * jNormSq (μ.dist.condDiff i * h) := by
    have hrw : d * (μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)))
        = ((μ.p * d) * (μ.p * d)) * (1 + μ.p) * jNormSq (μ.dist.condDiff i * h) := by ring
    have h1 : (μ.p * d) * (μ.p * d) ≤ (1 : ℝ) := by
      have := mul_self_le_mul_self hpd htpd
      simpa using this
    have hs1 : ((μ.p * d) * (μ.p * d)) * (1 + μ.p) ≤ (1 : ℝ) * (1 + μ.p) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h2 : 1 + μ.p ≤ 3 / 2 := by linarith
    have hs2 : (1 : ℝ) * (1 + μ.p) ≤ (1 : ℝ) * (3 / 2) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    rw [hrw]
    calc ((μ.p * d) * (μ.p * d)) * (1 + μ.p) * jNormSq (μ.dist.condDiff i * h)
        ≤ ((1 : ℝ) * (1 + μ.p)) * jNormSq (μ.dist.condDiff i * h) :=
          mul_le_mul_of_nonneg_right hs1 hNi
      _ ≤ ((1 : ℝ) * (3 / 2)) * jNormSq (μ.dist.condDiff i * h) :=
          mul_le_mul_of_nonneg_right hs2 hNi
      _ ≤ 2 * jNormSq (μ.dist.condDiff i * h) := by linarith
  have key2 : d * (μ.p ^ 2 * (1 + μ.p) * (jInner h (μ.dist.varOp w * h)).re)
      ≤ 2 * μ.p * (jInner h (μ.dist.varOp w * h)).re := by
    have hrw : d * (μ.p ^ 2 * (1 + μ.p) * (jInner h (μ.dist.varOp w * h)).re)
        = (μ.p * d) * (μ.p * (1 + μ.p)) * (jInner h (μ.dist.varOp w * h)).re := by ring
    have hle1 : (μ.p * d) * (μ.p * (1 + μ.p))
        ≤ 1 * (μ.p * (1 + μ.p)) := mul_le_mul_of_nonneg_right htpd (by positivity)
    have hcert : 0 ≤ μ.p * (1 - μ.p) := mul_nonneg hp (by linarith)
    have hle2 : 1 * (μ.p * (1 + μ.p)) ≤ 2 * μ.p := by nlinarith [hcert]
    calc d * (μ.p ^ 2 * (1 + μ.p) * (jInner h (μ.dist.varOp w * h)).re)
        = (μ.p * d) * (μ.p * (1 + μ.p)) * (jInner h (μ.dist.varOp w * h)).re := hrw
      _ ≤ (1 * (μ.p * (1 + μ.p))) * (jInner h (μ.dist.varOp w * h)).re :=
          mul_le_mul_of_nonneg_right hle1 hEh
      _ ≤ 2 * μ.p * (jInner h (μ.dist.varOp w * h)).re :=
          mul_le_mul_of_nonneg_right hle2 hEh
  have hbi : 0 ≤ b * μ.dist.infNormSq h := mul_nonneg hb0 hI
  have key3 : d * (μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h))
      ≤ 6 * μ.p * wmax * b * μ.dist.infNormSq h := by
    have hrw : d * (μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h))
        = (4 * wmax * ((μ.p * d) * (μ.p * (1 + μ.p)))) * (b * μ.dist.infNormSq h) := by ring
    have hle1 : (μ.p * d) * (μ.p * (1 + μ.p))
        ≤ 1 * (μ.p * (1 + μ.p)) := mul_le_mul_of_nonneg_right htpd (by positivity)
    have hcert : 0 ≤ (1 / 2 - μ.p) * μ.p := mul_nonneg (by linarith) hp
    have hle2 : 1 * (μ.p * (1 + μ.p)) ≤ 3 / 2 * μ.p := by nlinarith [hcert]
    have hw4 : 0 ≤ 4 * wmax := mul_nonneg (by norm_num) hwmax
    have hmid := mul_le_mul_of_nonneg_left (hle1.trans hle2) hw4
    have hfin := mul_le_mul_of_nonneg_right hmid hbi
    rw [hrw]
    calc (4 * wmax * ((μ.p * d) * (μ.p * (1 + μ.p)))) * (b * μ.dist.infNormSq h)
        ≤ (4 * wmax * (3 / 2 * μ.p)) * (b * μ.dist.infNormSq h) := hfin
      _ = 6 * μ.p * wmax * b * μ.dist.infNormSq h := by ring
  -- final assembly
  have hfin : d * (μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)
          + (jInner h (μ.dist.varOp w * h)).re)
        + μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h))
      + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq h
      ≤ 2 * jNormSq (μ.dist.condDiff i * h)
        + 2 * μ.p * (jInner h (μ.dist.varOp w * h)).re
        + (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq h := by
    have hsplit : d * (μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)
            + (jInner h (μ.dist.varOp w * h)).re)
          + μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h))
        = d * (μ.p ^ 2 * (1 + μ.p) * (d * jNormSq (μ.dist.condDiff i * h)))
          + d * (μ.p ^ 2 * (1 + μ.p) * (jInner h (μ.dist.varOp w * h)).re)
          + d * (μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h)) := by ring
    rw [hsplit]
    have hlast : d * (μ.p ^ 2 * (1 + μ.p) * (4 * wmax * b * μ.dist.infNormSq h))
        + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq h
        ≤ (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq h := by
      have hring : (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq h
          = 6 * μ.p * wmax * b * μ.dist.infNormSq h
            + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq h := by ring
      rw [hring]
      linarith
    linarith
  exact hX.trans hfin

/-! ## The bit-multiplication part of the double commutator -/

/-- **`[X_j, H] = w_j [X_j, D_j]`**: the bit multiplication at `j` commutes with every
conditional difference `D_k` with `k ≠ j`, so only the `k = j` term of `H = ∑_k w_k D_k`
survives the commutator. -/
private lemma bitMul_comm_varOp (μ : CondBern ι) (w : ι → ℝ) (j : ι) :
    bitMul μ j * μ.dist.varOp w - μ.dist.varOp w * bitMul μ j
      = ((w j : ℝ) : ℂ)
          • (bitMul μ j * μ.dist.condDiff j - μ.dist.condDiff j * bitMul μ j) := by
  classical
  have hexpand : bitMul μ j * μ.dist.varOp w - μ.dist.varOp w * bitMul μ j
      = ∑ k, ((w k : ℝ) : ℂ)
          • (bitMul μ j * μ.dist.condDiff k - μ.dist.condDiff k * bitMul μ j) := by
    rw [FinDist.varOp, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
  have hrest : ∀ k ∈ Finset.univ.erase j, ((w k : ℝ) : ℂ)
      • (bitMul μ j * μ.dist.condDiff k - μ.dist.condDiff k * bitMul μ j) = 0 := by
    intro k hk
    rw [condDiff_bitMul_comm μ (Finset.ne_of_mem_erase hk), sub_self, smul_zero]
  have hzero : ∑ k ∈ Finset.univ.erase j, ((w k : ℝ) : ℂ)
      • (bitMul μ j * μ.dist.condDiff k - μ.dist.condDiff k * bitMul μ j) = 0 :=
    Finset.sum_eq_zero fun k hk => hrest k hk
  rw [hexpand, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hzero, add_zero]

/-- **`[X_j, A_i] = D_i [X_j, H] − [X_j, H] D_i`** for `i ≠ j`, where `A_i = [D_i, H]`: since
`X_j` commutes with `D_i`, it moves through the single commutator, leaving `D_i` and `[X_j, H]`
in the first order. A ring identity, given the commutation `D_i X_j = X_j D_i`. -/
private lemma bitMul_comm_singleComm (μ : CondBern ι) {i j : ι} (hij : i ≠ j) (w : ι → ℝ) :
    bitMul μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
      - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * bitMul μ j
    = μ.dist.condDiff i * (bitMul μ j * μ.dist.varOp w - μ.dist.varOp w * bitMul μ j)
      - (bitMul μ j * μ.dist.varOp w - μ.dist.varOp w * bitMul μ j) * μ.dist.condDiff i := by
  have h := condDiff_bitMul_comm μ hij
  have hr :
      bitMul μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
      - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * bitMul μ j
    = μ.dist.condDiff i * (bitMul μ j * μ.dist.varOp w - μ.dist.varOp w * bitMul μ j)
      - (bitMul μ j * μ.dist.varOp w - μ.dist.varOp w * bitMul μ j) * μ.dist.condDiff i
      + (bitMul μ j * μ.dist.condDiff i - μ.dist.condDiff i * bitMul μ j) * μ.dist.varOp w
      + μ.dist.varOp w * (μ.dist.condDiff i * bitMul μ j - bitMul μ j * μ.dist.condDiff i) := by
    noncomm_ring
  rw [hr, ← h]
  simp

/-- **`[X_j, [D_i, D_j]] = D_i [X_j, D_j] − [X_j, D_j] D_i`** for `i ≠ j`: since `X_j` commutes
with `D_i`, it moves through the difference commutator. A ring identity, given
`D_i X_j = X_j D_i`. -/
private lemma bitMul_comm_diffComm (μ : CondBern ι) {i j : ι} (hij : i ≠ j) :
    bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j
      = μ.dist.condDiff i * (bitMul μ j * μ.dist.condDiff j - μ.dist.condDiff j * bitMul μ j)
        - (bitMul μ j * μ.dist.condDiff j - μ.dist.condDiff j * bitMul μ j)
            * μ.dist.condDiff i := by
  have h := condDiff_bitMul_comm μ hij
  have hr :
      bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j
      = μ.dist.condDiff i * (bitMul μ j * μ.dist.condDiff j - μ.dist.condDiff j * bitMul μ j)
        - (bitMul μ j * μ.dist.condDiff j - μ.dist.condDiff j * bitMul μ j)
            * μ.dist.condDiff i
        + (bitMul μ j * μ.dist.condDiff i - μ.dist.condDiff i * bitMul μ j)
            * μ.dist.condDiff j
        + μ.dist.condDiff j * (μ.dist.condDiff i * bitMul μ j
          - bitMul μ j * μ.dist.condDiff i) := by
    unfold CondBern.diffComm
    noncomm_ring
  rw [hr, ← h]
  simp

/-- **The difference commutator is a contraction of order `p`**: `‖[D_i, D_j] h‖² ≤ p² ‖h‖²`,
combining the localization `[D_i,D_j]†[D_i,D_j] ≤ p² Λ_{ij}` with `Λ_{ij} ≤ I`. -/
private lemma jNormSq_diffComm_mul_le (μ : CondBern ι) {i j : ι} (hij : i ≠ j)
    (h : JVec μ.dist.Supp A) :
    jNormSq (μ.diffComm i j * h) ≤ μ.p ^ 2 * jNormSq h := by
  have hΛ : μ.interactOp i j ≤ (1 : Matrix μ.dist.Supp μ.dist.Supp ℂ) := μ.interactOp_le_one i j
  have h0 : ((1 : Matrix μ.dist.Supp μ.dist.Supp ℂ) - μ.interactOp i j).PosSemidef :=
    Matrix.le_iff.mp hΛ
  have hp : (0 : ℂ) ≤ ((μ.p ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (sq_nonneg μ.p)
  have h1 : (((μ.p ^ 2 : ℝ) : ℂ) • (1 : Matrix μ.dist.Supp μ.dist.Supp ℂ)
      - ((μ.p ^ 2 : ℝ) : ℂ) • μ.interactOp i j).PosSemidef := by
    have h2 := h0.smul hp
    simpa [smul_sub] using h2
  have h2 : (μ.diffComm i j)ᴴ * μ.diffComm i j
      ≤ ((μ.p ^ 2 : ℝ) : ℂ) • (1 : Matrix μ.dist.Supp μ.dist.Supp ℂ) :=
    (CondBern.diffComm_sq_le_interactOp μ hij).trans (Matrix.le_iff.mpr h1)
  exact jNormSq_mul_le_smul h2 h

/-- **The bit part of the double commutator**: `‖[X_j, [D_i, D_j]] g‖² ≤ 4 p² ‖g‖²`, by the
parallelogram identity and the contractions `‖X_j u‖² ≤ ‖u‖²`, `‖[D_i,D_j] u‖² ≤ p²‖u‖²`. -/
private lemma jNormSq_bitMul_comm_diffComm_le (μ : CondBern ι) {i j : ι} (hij : i ≠ j)
    (g : JVec μ.dist.Supp A) :
    jNormSq ((bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) * g)
      ≤ 4 * μ.p ^ 2 * jNormSq g := by
  have e : (bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) * g
      = bitMul μ j * (μ.diffComm i j * g) - μ.diffComm i j * (bitMul μ j * g) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have a1 : jNormSq (bitMul μ j * (μ.diffComm i j * g)) ≤ μ.p ^ 2 * jNormSq g :=
    (jNormSq_bitMul_mul_le μ j (μ.diffComm i j * g)).trans (jNormSq_diffComm_mul_le μ hij g)
  have a2 : jNormSq (μ.diffComm i j * (bitMul μ j * g)) ≤ μ.p ^ 2 * jNormSq g :=
    (jNormSq_diffComm_mul_le μ hij (bitMul μ j * g)).trans
      (mul_le_mul_of_nonneg_left (jNormSq_bitMul_mul_le μ j g) (sq_nonneg μ.p))
  rw [e]
  calc jNormSq (bitMul μ j * (μ.diffComm i j * g) - μ.diffComm i j * (bitMul μ j * g))
      ≤ 2 * jNormSq (bitMul μ j * (μ.diffComm i j * g))
          + 2 * jNormSq (μ.diffComm i j * (bitMul μ j * g)) := jNormSq_sub_le_two'' _ _
    _ ≤ 2 * (μ.p ^ 2 * jNormSq g) + 2 * (μ.p ^ 2 * jNormSq g) :=
        add_le_add (mul_le_mul_of_nonneg_left a1 (by norm_num))
          (mul_le_mul_of_nonneg_left a2 (by norm_num))
    _ = 4 * μ.p ^ 2 * jNormSq g := by ring

/-- **The `X_j` part of the double commutator**: for `i ≠ j` and `A_i = [D_i, H]`,
`‖[X_j, A_i] g‖² ≤ 4 p² w_max² ‖g‖²`. The commutator equals `w_j [X_j, [D_i, D_j]]` (the
weights at `k ≠ j` commute through), and the inner bracket has norm at most `2p`. -/
private lemma jNormSq_bitMul_part_le (μ : CondBern ι) {i j : ι} (hij : i ≠ j) (w : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) {wmax : ℝ} (hW : ∑ k, w k ≤ wmax) (g : JVec μ.dist.Supp A) :
    jNormSq ((bitMul μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
          - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            * bitMul μ j) * g)
      ≤ 4 * μ.p ^ 2 * wmax ^ 2 * jNormSq g := by
  have e1 := bitMul_comm_singleComm μ hij w
  have e2 := bitMul_comm_varOp μ w j
  have e3 := bitMul_comm_diffComm μ hij
  have esmul :
      bitMul μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
      - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * bitMul μ j
      = ((w j : ℝ) : ℂ)
          • (bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) := by
    rw [e1, e2, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← e3]
  have hwj : w j ≤ wmax :=
    (Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)).trans hW
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun k _ => hw k).trans hW
  have hwj0 : 0 ≤ w j := hw j
  have hX := jNormSq_nonneg ((bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) * g)
  have h6 := jNormSq_bitMul_comm_diffComm_le μ hij g
  rw [esmul, Matrix.smul_mul, jNormSq_smul, Complex.normSq_ofReal]
  calc (w j) * (w j) * jNormSq ((bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) * g)
      ≤ wmax * wmax
          * jNormSq ((bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) * g) :=
        mul_le_mul_of_nonneg_right (mul_self_le_mul_self hwj0 hwj) hX
    _ ≤ wmax * wmax * (4 * μ.p ^ 2 * jNormSq g) :=
        mul_le_mul_of_nonneg_left h6 (mul_self_nonneg wmax)
    _ = 4 * μ.p ^ 2 * wmax ^ 2 * jNormSq g := by ring

/-- **The `X_j` part of the double commutator, pointwise weights**: for `i ≠ j` and
`A_i = [D_i, H]`, `‖[X_j, A_i] g‖² ≤ 16 p² ‖g‖²` whenever `w_j ≤ 2`. The commutator equals
`w_j [X_j, [D_i, D_j]]`, and the inner bracket has norm at most `2p`. -/
private lemma jNormSq_bitMul_part_le' (μ : CondBern ι) {i j : ι} (hij : i ≠ j) (w : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hwj : w j ≤ 2) (g : JVec μ.dist.Supp A) :
    jNormSq ((bitMul μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
          - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            * bitMul μ j) * g)
      ≤ 16 * μ.p ^ 2 * jNormSq g := by
  have e1 := bitMul_comm_singleComm μ hij w
  have e2 := bitMul_comm_varOp μ w j
  have e3 := bitMul_comm_diffComm μ hij
  have esmul :
      bitMul μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
      - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * bitMul μ j
      = ((w j : ℝ) : ℂ)
          • (bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) := by
    rw [e1, e2, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← e3]
  have hwj0 : 0 ≤ w j := hw j
  have hX := jNormSq_nonneg ((bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) * g)
  have h6 := jNormSq_bitMul_comm_diffComm_le μ hij g
  have hw4 : (w j) * (w j) ≤ 2 * 2 := mul_self_le_mul_self hwj0 hwj
  rw [esmul, Matrix.smul_mul, jNormSq_smul, Complex.normSq_ofReal]
  calc (w j) * (w j) * jNormSq ((bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) * g)
      ≤ 2 * 2
          * jNormSq ((bitMul μ j * μ.diffComm i j - μ.diffComm i j * bitMul μ j) * g) :=
        mul_le_mul_of_nonneg_right hw4 hX
    _ ≤ 2 * 2 * (4 * μ.p ^ 2 * jNormSq g) :=
        mul_le_mul_of_nonneg_left h6 (mul_nonneg (by norm_num) (by norm_num))
    _ = 16 * μ.p ^ 2 * jNormSq g := by ring

/-! ## The improved energy estimate for the corrected difference -/

/-- The interaction projection is symmetric in `i` and `j`. (Copy of `CommSums.lean`'s private
lemma.) -/
private lemma interactOp_symm'' (μ : CondBern ι) (i j : ι) :
    μ.interactOp i j = μ.interactOp j i := by
  unfold CondBern.interactOp
  congr 1
  funext x
  exact if_congr (μ.interact_comm i j x.1) rfl rfl

/-- Copy of `CommTwo.lean`'s private ring identity
`D_ℓ (Z_j g) = Z_j (D_ℓ g) + [D_ℓ, Z_j] g`. -/
private lemma condDiff_mul_zOp'' (μ : CondBern ι) (j ℓ : ι) (g : JVec μ.dist.Supp A) :
    μ.dist.condDiff ℓ * (zOp μ j * g)
      = zOp μ j * (μ.dist.condDiff ℓ * g)
        + (μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g := by
  calc μ.dist.condDiff ℓ * (zOp μ j * g)
      = (μ.dist.condDiff ℓ * zOp μ j) * g := (Matrix.mul_assoc _ _ _).symm
    _ = ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ)
          + zOp μ j * μ.dist.condDiff ℓ) * g := by rw [sub_add_cancel]
    _ = (μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g
          + (zOp μ j * μ.dist.condDiff ℓ) * g := Matrix.add_mul _ _ _
    _ = zOp μ j * (μ.dist.condDiff ℓ * g)
          + (μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g := by
        rw [Matrix.mul_assoc, add_comm]

/-- Summing the parallelogram identity over the weight vector gives the energy of `Z_j g` in
terms of the energy of `g` and the commutator sum. (Copy of `CommTwo.lean`'s private lemma.) -/
private lemma sum_jNormSq_condDiff_zOp_le' (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j : ι) (g : JVec μ.dist.Supp A) :
    ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
      ≤ 2 * μ.p * ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g)
        + 2 * ∑ ℓ, w ℓ * jNormSq
            ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g) := by
  have hℓ : ∀ ℓ : ι, w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
      ≤ 2 * μ.p * (w ℓ * jNormSq (μ.dist.condDiff ℓ * g))
        + 2 * (w ℓ * jNormSq
            ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)) := by
    intro ℓ
    have h1 : jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
        ≤ 2 * (μ.p * jNormSq (μ.dist.condDiff ℓ * g))
          + 2 * jNormSq
            ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g) := by
      have hpar := jNormSq_add_le_two'' (zOp μ j * (μ.dist.condDiff ℓ * g))
        ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      have hz := jNormSq_zOp_mul_le μ j (μ.dist.condDiff ℓ * g)
      rw [condDiff_mul_zOp'' μ j ℓ g]
      exact hpar.trans (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num)) le_rfl)
    calc w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
        ≤ w ℓ * (2 * (μ.p * jNormSq (μ.dist.condDiff ℓ * g))
          + 2 * jNormSq ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)) :=
          mul_le_mul_of_nonneg_left h1 (hw ℓ)
      _ = 2 * μ.p * (w ℓ * jNormSq (μ.dist.condDiff ℓ * g))
          + 2 * (w ℓ * jNormSq
              ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)) := by
          ring
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun ℓ _ => hℓ ℓ
  simp only [Finset.sum_add_distrib] at h1
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
  exact h1

/-- The off-diagonal part of the commutator sum is localized by the interaction projections
and bounded by the good-event estimate. (Copy of `CommTwo.lean`'s private lemma.) -/
private lemma sum_erase_jNormSq_condDiff_sub_zOp_le' (μ : CondBern ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {wmax : ℝ} (hW : ∑ i, w i ≤ wmax) (j : ι) (G : (ι → Bool) → Prop)
    [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ k ∈ Finset.univ.erase j, w k * (if μ.Interact j k x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
        ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      ≤ μ.p ^ 2 * (d * jNormSq g + wmax * b * μ.dist.infNormSq g) := by
  have hℓ : ∀ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
      ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      ≤ μ.p ^ 2 * (w ℓ * jNormSq (μ.interactOp j ℓ * g)) := by
    intro ℓ hℓj
    calc w ℓ * jNormSq
          ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
        ≤ w ℓ * (μ.p ^ 2 * jNormSq (μ.interactOp ℓ j * g)) :=
          mul_le_mul_of_nonneg_left
            (jNormSq_condDiff_sub_zOp_le μ (Finset.ne_of_mem_erase hℓj) g) (hw ℓ)
      _ = μ.p ^ 2 * (w ℓ * jNormSq (μ.interactOp j ℓ * g)) := by
          rw [interactOp_symm'' μ ℓ j]; ring
  have h2 := sum_jNormSq_interactOp_le μ w hw hW j G hb hd hd0 g
  calc ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
        ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      ≤ ∑ ℓ ∈ Finset.univ.erase j, μ.p ^ 2 * (w ℓ * jNormSq (μ.interactOp j ℓ * g)) :=
        Finset.sum_le_sum hℓ
    _ = μ.p ^ 2 * ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq (μ.interactOp j ℓ * g) := by
        rw [Finset.mul_sum]
    _ ≤ μ.p ^ 2 * (d * jNormSq g + wmax * b * μ.dist.infNormSq g) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg μ.p)

/-! ## The `Z_j` part of the double commutator -/

/-- **One difference through the corrected difference**: for `i ≠ j`,
`‖D_i (Z_j g)‖² ≤ 2p‖D_i g‖² + 2p²‖g‖²`, since `D_i Z_j = Z_j D_i + [D_i, D_j]` with
`‖[D_i,D_j] u‖² ≤ p²‖u‖²` and `‖Z_j u‖² ≤ p‖u‖²`. -/
private lemma jNormSq_condDiff_zOp_le (μ : CondBern ι) {i j : ι} (hij : i ≠ j)
    (g : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.condDiff i * (zOp μ j * g))
      ≤ 2 * (μ.p * jNormSq (μ.dist.condDiff i * g)) + 2 * (μ.p ^ 2 * jNormSq g) := by
  rw [condDiff_mul_zOp'' μ j i g]
  have h1 : jNormSq (zOp μ j * (μ.dist.condDiff i * g))
      ≤ μ.p * jNormSq (μ.dist.condDiff i * g) :=
    jNormSq_zOp_mul_le μ j _
  have h2 : jNormSq ((μ.dist.condDiff i * zOp μ j - zOp μ j * μ.dist.condDiff i) * g)
      ≤ μ.p ^ 2 * jNormSq (μ.interactOp i j * g) :=
    jNormSq_condDiff_sub_zOp_le μ hij g
  have h3 : jNormSq (μ.interactOp i j * g) ≤ jNormSq g := jNormSq_interactOp_mul_le μ i j g
  have h4 : μ.p ^ 2 * jNormSq (μ.interactOp i j * g) ≤ μ.p ^ 2 * jNormSq g :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg μ.p)
  calc jNormSq (zOp μ j * (μ.dist.condDiff i * g)
        + (μ.dist.condDiff i * zOp μ j - zOp μ j * μ.dist.condDiff i) * g)
      ≤ 2 * jNormSq (zOp μ j * (μ.dist.condDiff i * g))
          + 2 * jNormSq ((μ.dist.condDiff i * zOp μ j - zOp μ j * μ.dist.condDiff i) * g) :=
        jNormSq_add_le_two'' _ _
    _ ≤ 2 * (μ.p * jNormSq (μ.dist.condDiff i * g)) + 2 * (μ.p ^ 2 * jNormSq g) := by
        refine add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) ?_
        have h5 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
        have h6 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 2)
        exact h5.trans h6
    _ = 2 * (μ.p * jNormSq (μ.dist.condDiff i * g)) + 2 * (μ.p ^ 2 * jNormSq g) := by ring

/-- **The `Z_j` part of the double commutator**: for `A_i = [D_i, H]`,
`‖[Z_j, A_i] g‖² ≤ 2p ‖A_i g‖² + 2 ‖A_i (Z_j g)‖²`, by the parallelogram identity and the
quasi-contraction `‖Z_j u‖² ≤ p‖u‖²`. -/
private lemma jNormSq_zOp_part_le (μ : CondBern ι) (w : ι → ℝ) (i j : ι)
    (g : JVec μ.dist.Supp A) :
    jNormSq ((zOp μ j * (μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i)
          - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            * zOp μ j) * g)
      ≤ 2 * μ.p * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i) * g)
        + 2 * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
            - μ.dist.varOp w * μ.dist.condDiff i) * (zOp μ j * g)) := by
  set Ai := μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i with hAi
  have e : (zOp μ j * Ai - Ai * zOp μ j) * g
      = zOp μ j * (Ai * g) - Ai * (zOp μ j * g) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have h1 := jNormSq_zOp_mul_le μ j (Ai * g)
  rw [e]
  calc jNormSq (zOp μ j * (Ai * g) - Ai * (zOp μ j * g))
      ≤ 2 * jNormSq (zOp μ j * (Ai * g)) + 2 * jNormSq (Ai * (zOp μ j * g)) :=
        jNormSq_sub_le_two'' _ _
    _ ≤ 2 * (μ.p * jNormSq (Ai * g)) + 2 * jNormSq (Ai * (zOp μ j * g)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) le_rfl
    _ = 2 * μ.p * jNormSq (Ai * g) + 2 * jNormSq (Ai * (zOp μ j * g)) := by ring

/-- **The improved energy estimate for the corrected difference** (manuscript eq:Zenergy, with
the pointwise weight bound `w_k ≤ 2`): under the same hypotheses as `re_jInner_varOp_zOp_le`,
but with every weight bounded by `2`, the `‖g‖²` coefficient is `16p + 2p²d`, independent of
`w_max`; only the rare-event error keeps the factor `w_max`:

`⟨Z_j g, H Z_j g⟩ ≤ 2p⟨g, Hg⟩ + (16p + 2p²d)‖g‖² + 2p²·w_max·b·‖g‖∞²`. -/
theorem re_jInner_varOp_zOp_le' (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw2 : ∀ k, w k ≤ 2) {wmax : ℝ} (hW : ∑ i, w i ≤ wmax) (j : ι)
    (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ k ∈ Finset.univ.erase j, w k * (if μ.Interact j k x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    (jInner (zOp μ j * g) (μ.dist.varOp w * (zOp μ j * g))).re
      ≤ 2 * μ.p * (jInner g (μ.dist.varOp w * g)).re
        + (16 * μ.p + 2 * μ.p ^ 2 * d) * jNormSq g
        + 2 * μ.p ^ 2 * wmax * b * μ.dist.infNormSq g := by
  -- the two energy expansions
  have hEZ : (jInner (zOp μ j * g) (μ.dist.varOp w * (zOp μ j * g))).re
      = ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g)) :=
    FinDist.jInner_varOp_mul μ.dist w (zOp μ j * g)
  have hE : (jInner g (μ.dist.varOp w * g)).re
      = ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g) :=
    FinDist.jInner_varOp_mul μ.dist w g
  -- split the commutator sum into the self and off-diagonal parts
  have hsplit : ∑ ℓ, w ℓ * jNormSq
      ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      = w j * jNormSq ((μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g)
        + ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
            ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
  -- the self term, using the pointwise bound w j ≤ 2
  have hself : w j * jNormSq ((μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g)
      ≤ 8 * μ.p * jNormSq g := by
    have h1 := jNormSq_condDiff_sub_zOp_self_le μ j g
    have h2 : w j * (4 * μ.p * jNormSq g) ≤ 2 * (4 * μ.p * jNormSq g) :=
      mul_le_mul_of_nonneg_right (hw2 j)
        (mul_nonneg (mul_nonneg (by norm_num) μ.p_pos.le) (jNormSq_nonneg g))
    calc w j * jNormSq ((μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g)
        ≤ w j * (4 * μ.p * jNormSq g) := mul_le_mul_of_nonneg_left h1 (hw j)
      _ ≤ 2 * (4 * μ.p * jNormSq g) := h2
      _ = 8 * μ.p * jNormSq g := by ring
  -- the off-diagonal term
  have hoff := sum_erase_jNormSq_condDiff_sub_zOp_le' μ w hw hW j G hb hd hd0 g
  -- the summed parallelogram bound
  have hsum := sum_jNormSq_condDiff_zOp_le' μ w hw j g
  rw [hEZ]
  calc ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
      ≤ 2 * μ.p * ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g)
          + 2 * ∑ ℓ, w ℓ * jNormSq
              ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g) := hsum
    _ = 2 * μ.p * ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g)
          + 2 * (w j * jNormSq ((μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g)
            + ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
                ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)) := by
        rw [hsplit]
    _ ≤ 2 * μ.p * ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g)
          + 2 * (8 * μ.p * jNormSq g
            + μ.p ^ 2 * (d * jNormSq g + wmax * b * μ.dist.infNormSq g)) := by
        refine add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (add_le_add hself hoff) (by norm_num))
    _ = 2 * μ.p * (jInner g (μ.dist.varOp w * g)).re
          + (16 * μ.p + 2 * μ.p ^ 2 * d) * jNormSq g
          + 2 * μ.p ^ 2 * wmax * b * μ.dist.infNormSq g := by
        rw [← hE]; ring

/-! ## The double commutator estimate (eq:second) -/

/-- **The split of the double commutator** (manuscript eq:splitcomm, file convention
`S_k = [D_k, H]`): for `H = ∑ w_k D_k` and `i ≠ j`,
`[H, D_j D_i] g = −(S_j (D_i g) + S_i (D_j g) + [Z_j, S_i] g + [X_j, S_i] g)`, using
`D_j = Z_j + X_j`. A pure ring identity. -/
private lemma comm_two_apply (μ : CondBern ι) (w : ι → ℝ) (i j : ι)
    (g : JVec μ.dist.Supp A) :
    (μ.dist.varOp w * (μ.dist.condDiff j * μ.dist.condDiff i)
        - (μ.dist.condDiff j * μ.dist.condDiff i) * μ.dist.varOp w) * g
      = -((μ.dist.condDiff j * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff j)
            * (μ.dist.condDiff i * g)
          + (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            * (μ.dist.condDiff j * g)
          + (zOp μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
              * zOp μ j) * g
          + (bitMul μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
              * bitMul μ j) * g) := by
  have hmat : μ.dist.varOp w * (μ.dist.condDiff j * μ.dist.condDiff i)
      - (μ.dist.condDiff j * μ.dist.condDiff i) * μ.dist.varOp w
      = -((μ.dist.condDiff j * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff j)
            * μ.dist.condDiff i
          + (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            * μ.dist.condDiff j
          + (zOp μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
              * zOp μ j)
          + (bitMul μ j * (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
            - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
              * bitMul μ j)) := by
    unfold zOp
    noncomm_ring
  rw [hmat, Matrix.neg_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

/-- **The double commutator estimate** (manuscript §5, Lemma lem:secondcomm, equation
eq:second, squared form). Let `H = ∑_k w_k D_k` with `0 ≤ w_k ≤ 2` and `∑_k w_k ≤ w_max`,
and let `i ≠ j`. If, on a good event `G` failing with `μ`-probability at most `b`, the
weighted interactions of both `i` and `j` are at most `d`, where `d ≥ 0` and `p d ≤ 1`, then
for every joint vector `g` on every finite workspace,

`‖[H, D_j D_i] g‖² ≤ 8‖D_j D_i g‖² + 8‖D_i D_j g‖² + 48p(‖D_i g‖² + ‖D_j g‖²)`
`  + 384p²‖g‖² + 8p(ℰ_H(D_i g) + ℰ_H(D_j g)) + 48p²ℰ_H(g) + 120·cerr·b‖g‖∞²`
`  + 32p³·w_max·b‖g‖∞²`,

where `cerr = 6p·w_max + 4p²·w_max²` and `ℰ_H(h) = ⟨h, H h⟩.re`. The route is the split
`[H, D_jD_i] = −(S_jD_i + S_iD_j + [Z_j,S_i] + [X_j,S_i])` (eq:splitcomm with `D_j = Z_j+X_j`),
eq:single applied to `D_i g`, `D_j g`, `g` and `Z_j g`, the improved eq:Zenergy
`re_jInner_varOp_zOp_le'`, `‖D_i Z_j g‖² ≤ 2p‖D_i g‖² + 2p²‖g‖²` and
`‖[X_j, S_i] g‖² ≤ 16p²‖g‖²`. -/
theorem jNormSq_comm_two_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hw2 : ∀ k, w k ≤ 2) {wmax : ℝ} (hW : ∑ k, w k ≤ wmax) (i j : ι) (hij : i ≠ j)
    (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hdi : ∀ x : μ.dist.Supp, G x.1 →
      ∑ k ∈ Finset.univ.erase i, w k * (if μ.Interact i k x.1 then 1 else 0) ≤ d)
    (hdj : ∀ x : μ.dist.Supp, G x.1 →
      ∑ k ∈ Finset.univ.erase j, w k * (if μ.Interact j k x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (htpd : μ.p * d ≤ 1) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * (μ.dist.condDiff j * μ.dist.condDiff i)
        - (μ.dist.condDiff j * μ.dist.condDiff i) * μ.dist.varOp w) * g)
      ≤ 8 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * g))
        + 8 * jNormSq (μ.dist.condDiff i * (μ.dist.condDiff j * g))
        + 48 * (μ.p * jNormSq (μ.dist.condDiff i * g))
        + 48 * (μ.p * jNormSq (μ.dist.condDiff j * g))
        + 384 * (μ.p ^ 2 * jNormSq g)
        + 8 * (μ.p * (jInner (μ.dist.condDiff i * g)
            (μ.dist.varOp w * (μ.dist.condDiff i * g))).re)
        + 8 * (μ.p * (jInner (μ.dist.condDiff j * g)
            (μ.dist.varOp w * (μ.dist.condDiff j * g))).re)
        + 48 * (μ.p ^ 2 * (jInner g (μ.dist.varOp w * g)).re)
        + 120 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g)
        + 32 * (μ.p ^ 3 * wmax * b * μ.dist.infNormSq g) := by
  classical
  -- nonnegativity facts
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun x _ => μ.dist.mass_nonneg x : 0 ≤ μ.dist.prob _).trans hb
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun k _ => hw k).trans hW
  have hp := μ.p_pos.le
  have hp1 : μ.p ≤ 1 := le_trans μ.p_le_half (by norm_num)
  have hI := μ.dist.infNormSq_nonneg g
  have hcerrnn : 0 ≤ 6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2 := by
    have h6 : 0 ≤ 6 * μ.p * wmax := mul_nonneg (mul_nonneg (by norm_num) hp) hwmax
    have h4 : 0 ≤ 4 * μ.p ^ 2 * wmax ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg μ.p)) (sq_nonneg wmax)
    exact add_nonneg h6 h4
  have hU9nn : 0 ≤ (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g :=
    mul_nonneg (mul_nonneg hcerrnn hb0) hI
  -- the single-commutator pieces at `D_i g` (slot `j`) and `D_j g` (slot `i`), scaled by `4`
  have hA := jNormSq_comm_single_le μ w hw hW j G hb hdj hd0 htpd (μ.dist.condDiff i * g)
  have hAinf := μ.dist.infNormSq_condDiff_mul_le i g
  have hA4 : 4 * jNormSq ((μ.dist.condDiff j * μ.dist.varOp w - μ.dist.varOp w
        * μ.dist.condDiff j) * (μ.dist.condDiff i * g))
      ≤ 8 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * g))
        + 8 * (μ.p * (jInner (μ.dist.condDiff i * g)
            (μ.dist.varOp w * (μ.dist.condDiff i * g))).re)
        + 16 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
    have h4 : (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
          * μ.dist.infNormSq (μ.dist.condDiff i * g)
        ≤ 4 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
      refine (mul_le_mul_of_nonneg_left hAinf (mul_nonneg hcerrnn hb0)).trans_eq (by ring)
    calc 4 * jNormSq ((μ.dist.condDiff j * μ.dist.varOp w - μ.dist.varOp w
          * μ.dist.condDiff j) * (μ.dist.condDiff i * g))
        ≤ 4 * (2 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * g))
          + 2 * μ.p * (jInner (μ.dist.condDiff i * g)
            (μ.dist.varOp w * (μ.dist.condDiff i * g))).re
          + (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
            * μ.dist.infNormSq (μ.dist.condDiff i * g)) :=
          mul_le_mul_of_nonneg_left hA (by norm_num)
      _ ≤ 8 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * g))
          + 8 * (μ.p * (jInner (μ.dist.condDiff i * g)
            (μ.dist.varOp w * (μ.dist.condDiff i * g))).re)
          + 4 * (4 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
            * μ.dist.infNormSq g)) := by
          have hring : 4 * (2 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * g))
              + 2 * μ.p * (jInner (μ.dist.condDiff i * g)
                (μ.dist.varOp w * (μ.dist.condDiff i * g))).re
              + (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
                * μ.dist.infNormSq (μ.dist.condDiff i * g))
            = 8 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * g))
              + 8 * (μ.p * (jInner (μ.dist.condDiff i * g)
                (μ.dist.varOp w * (μ.dist.condDiff i * g))).re)
              + 4 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
                * μ.dist.infNormSq (μ.dist.condDiff i * g)) := by ring
          rw [hring]
          exact add_le_add (add_le_add le_rfl le_rfl)
            (mul_le_mul_of_nonneg_left h4 (by norm_num))
      _ = 8 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * g))
          + 8 * (μ.p * (jInner (μ.dist.condDiff i * g)
            (μ.dist.varOp w * (μ.dist.condDiff i * g))).re)
          + 16 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
          ring
  have hB := jNormSq_comm_single_le μ w hw hW i G hb hdi hd0 htpd (μ.dist.condDiff j * g)
  have hBinf := μ.dist.infNormSq_condDiff_mul_le j g
  have hB4 : 4 * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w
        * μ.dist.condDiff i) * (μ.dist.condDiff j * g))
      ≤ 8 * jNormSq (μ.dist.condDiff i * (μ.dist.condDiff j * g))
        + 8 * (μ.p * (jInner (μ.dist.condDiff j * g)
            (μ.dist.varOp w * (μ.dist.condDiff j * g))).re)
        + 16 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
    have h4 : (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
          * μ.dist.infNormSq (μ.dist.condDiff j * g)
        ≤ 4 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
      refine (mul_le_mul_of_nonneg_left hBinf (mul_nonneg hcerrnn hb0)).trans_eq (by ring)
    calc 4 * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w
          * μ.dist.condDiff i) * (μ.dist.condDiff j * g))
        ≤ 4 * (2 * jNormSq (μ.dist.condDiff i * (μ.dist.condDiff j * g))
          + 2 * μ.p * (jInner (μ.dist.condDiff j * g)
            (μ.dist.varOp w * (μ.dist.condDiff j * g))).re
          + (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
            * μ.dist.infNormSq (μ.dist.condDiff j * g)) :=
          mul_le_mul_of_nonneg_left hB (by norm_num)
      _ ≤ 8 * jNormSq (μ.dist.condDiff i * (μ.dist.condDiff j * g))
          + 8 * (μ.p * (jInner (μ.dist.condDiff j * g)
            (μ.dist.varOp w * (μ.dist.condDiff j * g))).re)
          + 4 * (4 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
            * μ.dist.infNormSq g)) := by
          have hring : 4 * (2 * jNormSq (μ.dist.condDiff i * (μ.dist.condDiff j * g))
              + 2 * μ.p * (jInner (μ.dist.condDiff j * g)
                (μ.dist.varOp w * (μ.dist.condDiff j * g))).re
              + (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
                * μ.dist.infNormSq (μ.dist.condDiff j * g))
            = 8 * jNormSq (μ.dist.condDiff i * (μ.dist.condDiff j * g))
              + 8 * (μ.p * (jInner (μ.dist.condDiff j * g)
                (μ.dist.varOp w * (μ.dist.condDiff j * g))).re)
              + 4 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
                * μ.dist.infNormSq (μ.dist.condDiff j * g)) := by ring
          rw [hring]
          exact add_le_add (add_le_add le_rfl le_rfl)
            (mul_le_mul_of_nonneg_left h4 (by norm_num))
      _ = 8 * jNormSq (μ.dist.condDiff i * (μ.dist.condDiff j * g))
          + 8 * (μ.p * (jInner (μ.dist.condDiff j * g)
            (μ.dist.varOp w * (μ.dist.condDiff j * g))).re)
          + 16 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
          ring
  -- the `X_j` part, scaled by `4`
  have hX := jNormSq_bitMul_part_le' μ hij w hw (hw2 j) g
  have hX4 : 4 * jNormSq ((bitMul μ j * (μ.dist.condDiff i * μ.dist.varOp w
        - μ.dist.varOp w * μ.dist.condDiff i)
        - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
          * bitMul μ j) * g)
      ≤ 64 * (μ.p ^ 2 * jNormSq g) := by
    refine (mul_le_mul_of_nonneg_left hX (by norm_num)).trans_eq (by ring)
  -- the `Z_j` part, scaled by `4`, and the single commutator at `g` and at `Z_j g`
  have hZ := jNormSq_zOp_part_le μ w i j g
  have hZ4 : 4 * jNormSq ((zOp μ j * (μ.dist.condDiff i * μ.dist.varOp w
        - μ.dist.varOp w * μ.dist.condDiff i)
        - (μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i)
          * zOp μ j) * g)
      ≤ (8 * μ.p) * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
          - μ.dist.varOp w * μ.dist.condDiff i) * g)
        + 8 * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
          - μ.dist.varOp w * μ.dist.condDiff i) * (zOp μ j * g)) := by
    refine (mul_le_mul_of_nonneg_left hZ (by norm_num)).trans_eq (by ring)
  have hSg := jNormSq_comm_single_le μ w hw hW i G hb hdi hd0 htpd g
  have hSg8 : (8 * μ.p) * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
        - μ.dist.varOp w * μ.dist.condDiff i) * g)
      ≤ 16 * (μ.p * jNormSq (μ.dist.condDiff i * g))
        + 16 * (μ.p ^ 2 * (jInner g (μ.dist.varOp w * g)).re)
        + 8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
    have h8p : 0 ≤ 8 * μ.p := mul_nonneg (by norm_num) hp
    have h1 := mul_le_mul_of_nonneg_left hSg h8p
    have hring : (8 * μ.p) * (2 * jNormSq (μ.dist.condDiff i * g)
        + 2 * μ.p * (jInner g (μ.dist.varOp w * g)).re
        + (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g)
      = 16 * (μ.p * jNormSq (μ.dist.condDiff i * g))
        + 16 * (μ.p ^ 2 * (jInner g (μ.dist.varOp w * g)).re)
        + (8 * μ.p) * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
          * μ.dist.infNormSq g) := by ring
    have h2 := h1.trans (le_of_eq hring)
    have h3 : (8 * μ.p) * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
          * μ.dist.infNormSq g)
        ≤ 8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
      calc (8 * μ.p) * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
            * μ.dist.infNormSq g)
          = μ.p * (8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
            * μ.dist.infNormSq g)) := by ring
        _ ≤ 1 * (8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
            * μ.dist.infNormSq g)) :=
          mul_le_mul_of_nonneg_right hp1
            (mul_nonneg (by norm_num) hU9nn)
        _ = 8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
          ring
    linarith
  have hSZ := jNormSq_comm_single_le μ w hw hW i G hb hdi hd0 htpd (zOp μ j * g)
  have hDZ := jNormSq_condDiff_zOp_le μ hij g
  have hEZ := re_jInner_varOp_zOp_le' μ w hw hw2 hW j G hb hdj hd0 g
  have hInfZ := infNormSq_zOp_mul_le μ j g
  have hSZ8 : 8 * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
        - μ.dist.varOp w * μ.dist.condDiff i) * (zOp μ j * g))
      ≤ 32 * (μ.p * jNormSq (μ.dist.condDiff i * g))
        + 320 * (μ.p ^ 2 * jNormSq g)
        + 32 * (μ.p ^ 2 * (jInner g (μ.dist.varOp w * g)).re)
        + 32 * (μ.p ^ 3 * wmax * b * μ.dist.infNormSq g)
        + 80 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
    have hnX : 0 ≤ jNormSq g := jNormSq_nonneg g
    have h1 := mul_le_mul_of_nonneg_left hSZ (by norm_num : (0 : ℝ) ≤ 8)
    have hring : 8 * (2 * jNormSq (μ.dist.condDiff i * (zOp μ j * g))
        + 2 * μ.p * (jInner (zOp μ j * g) (μ.dist.varOp w * (zOp μ j * g))).re
        + (6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
          * μ.dist.infNormSq (zOp μ j * g))
      = 16 * jNormSq (μ.dist.condDiff i * (zOp μ j * g))
        + (16 * μ.p) * (jInner (zOp μ j * g) (μ.dist.varOp w * (zOp μ j * g))).re
        + 8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
          * μ.dist.infNormSq (zOp μ j * g)) := by ring
    have h2 := h1.trans (le_of_eq hring)
    have p1 : 16 * jNormSq (μ.dist.condDiff i * (zOp μ j * g))
        ≤ 32 * (μ.p * jNormSq (μ.dist.condDiff i * g))
          + 32 * (μ.p ^ 2 * jNormSq g) :=
      (mul_le_mul_of_nonneg_left hDZ (by norm_num)).trans_eq (by ring)
    have p2 : (16 * μ.p) * (jInner (zOp μ j * g) (μ.dist.varOp w * (zOp μ j * g))).re
        ≤ 32 * (μ.p ^ 2 * (jInner g (μ.dist.varOp w * g)).re)
          + 288 * (μ.p ^ 2 * jNormSq g)
          + 32 * (μ.p ^ 3 * wmax * b * μ.dist.infNormSq g) := by
      have h16p : 0 ≤ 16 * μ.p := mul_nonneg (by norm_num) hp
      have h3 : (16 * μ.p) * (jInner (zOp μ j * g) (μ.dist.varOp w * (zOp μ j * g))).re
          ≤ 32 * (μ.p ^ 2 * (jInner g (μ.dist.varOp w * g)).re)
            + (16 * μ.p) * ((16 * μ.p + 2 * μ.p ^ 2 * d) * jNormSq g)
            + 32 * (μ.p ^ 3 * wmax * b * μ.dist.infNormSq g) := by
        calc (16 * μ.p) * (jInner (zOp μ j * g) (μ.dist.varOp w * (zOp μ j * g))).re
            ≤ (16 * μ.p) * (2 * μ.p * (jInner g (μ.dist.varOp w * g)).re
              + (16 * μ.p + 2 * μ.p ^ 2 * d) * jNormSq g
              + 2 * μ.p ^ 2 * wmax * b * μ.dist.infNormSq g) :=
              mul_le_mul_of_nonneg_left hEZ h16p
          _ = 32 * (μ.p ^ 2 * (jInner g (μ.dist.varOp w * g)).re)
              + (16 * μ.p) * ((16 * μ.p + 2 * μ.p ^ 2 * d) * jNormSq g)
              + 32 * (μ.p ^ 3 * wmax * b * μ.dist.infNormSq g) := by ring
      have hinner : 16 * μ.p + 2 * μ.p ^ 2 * d ≤ 18 * μ.p := by
        have h2pd : 2 * μ.p ^ 2 * d ≤ 2 * μ.p := by
          calc 2 * μ.p ^ 2 * d = 2 * μ.p * (μ.p * d) := by ring
            _ ≤ 2 * μ.p * 1 := mul_le_mul_of_nonneg_left htpd (mul_nonneg (by norm_num) hp)
            _ = 2 * μ.p := by ring
        linarith
      have hmid : (16 * μ.p) * ((16 * μ.p + 2 * μ.p ^ 2 * d) * jNormSq g)
          ≤ 288 * (μ.p ^ 2 * jNormSq g) := by
        calc (16 * μ.p) * ((16 * μ.p + 2 * μ.p ^ 2 * d) * jNormSq g)
            = ((16 * μ.p) * (16 * μ.p + 2 * μ.p ^ 2 * d)) * jNormSq g := by ring
          _ ≤ ((16 * μ.p) * (18 * μ.p)) * jNormSq g :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner h16p) hnX
          _ = 288 * (μ.p ^ 2 * jNormSq g) := by ring
      linarith
    have p3 : 8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
          * μ.dist.infNormSq (zOp μ j * g))
        ≤ 80 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
      have hc : 0 ≤ 8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b) :=
        mul_nonneg (by norm_num) (mul_nonneg hcerrnn hb0)
      have key := mul_le_mul_of_nonneg_left hInfZ hc
      calc 8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b
            * μ.dist.infNormSq (zOp μ j * g))
          = (8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b))
            * μ.dist.infNormSq (zOp μ j * g) := by ring
        _ ≤ (8 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b))
            * (10 * μ.dist.infNormSq g) := key
        _ = 80 * ((6 * μ.p * wmax + 4 * μ.p ^ 2 * wmax ^ 2) * b * μ.dist.infNormSq g) := by
            ring
    linarith
  -- final assembly: split the double commutator, drop the sign, four-term parallelogram
  have hNDj : 0 ≤ 48 * (μ.p * jNormSq (μ.dist.condDiff j * g)) :=
    mul_nonneg (by norm_num) (mul_nonneg hp (jNormSq_nonneg _))
  rw [comm_two_apply μ w i j g, jNormSq_neg_eq']
  refine (jNormSq_add_four_le _ _ _ _).trans ?_
  linarith

end QuantumQueryProblems.FourCycle.Improved
