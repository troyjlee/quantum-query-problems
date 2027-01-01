import QuantumQueryProblems.FourCycle.Improved.Interact
import QuantumQueryComplexity.Quantum.Records.MovingDifference

/-!
# Summed commutator estimates (Milestone 5, part 1)

The improved lower bound needs the **summed** commutator estimate of the manuscript's Section 5
(equation (5.summed)): for `H = ∑_k w_k D_k` with nonnegative weights of total mass at most
`w_max`, and `A_i = [D_i, H]`,

`∑_i w_i ‖A_i g‖² ≤ C (p d)² ℰ_H(g) + C' p² (d + w_max) w_max² b ‖g‖∞²`,

where `ℰ_H(g) = ⟨g, H g⟩.re = ∑_k w_k ‖D_k g‖²` is the energy, `G` is a good event failing with
`μ`-probability at most `b` on which the weighted interaction `∑_{j ≠ i} w_j Λ_{ij}` of every
coordinate is at most `d`, and `p d` is bounded. Unlike the library's private
`MovingDifference.jNormSq_comm_le` (the asymmetric single-coordinate version, CGZ (4.29)), the
summed version retains both interaction indicators so that the two double sums agree after
swapping the indices; this is what makes the energy coefficient `O((p d)²)` instead of
`O(p² d w_max)`.

The proof follows the library's private route: the commutator identity
`A_i = ∑_{j ≠ i} w_j [D_i, D_j]`, the pointwise weighted Cauchy–Schwarz with the good/bad event
split (`qNormSq_comm_row_le`), the fiber-local commutator bound (4.18)
`‖[D_i, D_j] g‖² ≤ p²(1+p)(‖Λ_{ij} D_i g‖² + ‖Λ_{ij} D_j g‖²)`, and the localized interaction
bound `sum_jNormSq_interactOp_le` of `Interact.lean` applied to both orders.

Everything is stated for a general conditional-Bernoulli structure `μ : CondBern ι` on an
arbitrary finite coordinate set `ι` and an arbitrary finite workspace `A`.

## Main results

* `sum_jNormSq_comm_varOp_le` — the summed commutator estimate above, the manuscript's
  equation (5.summed), with explicit constants.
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

/-! ## Norm helpers (the library's `MovingDifference` privates, reproved) -/

/-- A row of a joint vector has squared norm `ρ(x)` times that of its workspace vector. -/
private lemma qNormSq_row_eq {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (f : JVec ρ.Supp A) (x : ρ.Supp) : qNormSq (f x) = ρ.mass x * qNormSq (ρ.wvec f x) := by
  classical
  conv_lhs => rw [← ρ.ofWvec_wvec f]
  rw [FinDist.ofWvec, qNormSq_smul, Complex.normSq_ofReal, Real.mul_self_sqrt (ρ.mass_nonneg x)]

/-- The triangle inequality under a finite sum, in square-root form. -/
private lemma sqrt_qNormSq_sum_le' {β : Type*} (s : Finset β) (v : β → A → ℂ) :
    √(qNormSq (∑ j ∈ s, v j)) ≤ ∑ j ∈ s, √(qNormSq (v j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact (sqrt_qNormSq_add_le _ _).trans (by linarith)

/-- **Weighted Cauchy–Schwarz**: `‖∑ⱼ cⱼ uⱼ‖² ≤ (∑ⱼ cⱼ)(∑ⱼ cⱼ ‖uⱼ‖²)` for `cⱼ ≥ 0`. -/
private lemma qNormSq_sum_smul_le {β : Type*} (s : Finset β) (c : β → ℝ)
    (hc : ∀ j ∈ s, 0 ≤ c j) (u : β → A → ℂ) :
    qNormSq (∑ j ∈ s, ((c j : ℝ) : ℂ) • u j)
      ≤ (∑ j ∈ s, c j) * ∑ j ∈ s, c j * qNormSq (u j) := by
  classical
  have h1 : √(qNormSq (∑ j ∈ s, ((c j : ℝ) : ℂ) • u j))
      ≤ ∑ j ∈ s, c j * √(qNormSq (u j)) := by
    refine (sqrt_qNormSq_sum_le' s _).trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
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

/-! ## The commutator `[Dᵢ, H]` -/

namespace CondBern

variable (μ : CondBern ι)

/-- `[Dᵢ, H] = ∑_{j ≠ i} wⱼ [Dᵢ, Dⱼ]`. (The library's private
`MovingDifference.condDiff_comm_varOp`, reproved.) -/
private lemma condDiff_comm_varOp' (w : ι → ℝ) (i : ι) :
    μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i
      = ∑ j ∈ Finset.univ.erase i, ((w j : ℝ) : ℂ) • μ.diffComm i j := by
  rw [Finset.sum_erase _ (by simp [CondBern.diffComm])]
  simp only [FinDist.varOp, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    CondBern.diffComm, smul_sub, ← Finset.sum_sub_distrib]

private lemma condDiff_comm_varOp_mul_apply' (w : ι → ℝ) (i : ι) (g : JVec μ.dist.Supp A)
    (x : μ.dist.Supp) :
    ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g) x
      = ∑ j ∈ Finset.univ.erase i, ((w j : ℝ) : ℂ) • (μ.diffComm i j * g) x := by
  rw [condDiff_comm_varOp' μ w i, Matrix.sum_mul]
  funext a
  simp [Matrix.sum_apply, Matrix.smul_mul]

/-- (4.18) in norm form: `‖[Dᵢ, Dⱼ] g‖² ≤ p²(1+p)(‖AᵢⱼDᵢ g‖² + ‖AᵢⱼDⱼ g‖²)`. (The library's
private `MovingDifference.jNormSq_diffComm_le`, reproved.) -/
private lemma jNormSq_diffComm_le' {i j : ι} (hij : i ≠ j) (g : JVec μ.dist.Supp A) :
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

end CondBern

namespace CondBern

variable (μ : CondBern ι)

/-- The pointwise form of the commutator bound: weighted Cauchy–Schwarz with the good-event
interaction bound, and the crude bound `‖([Dᵢ, H] g)ˣ‖ ≤ 2p w_max ‖g‖∞` off `G`. (The library's
private `MovingDifference.qNormSq_comm_row_le`, reproved.) -/
private lemma qNormSq_comm_row_le' (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ}
    (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G] {d : ℝ}
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) (x : μ.dist.Supp) :
    qNormSq (((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g) x)
      ≤ d * ∑ j ∈ Finset.univ.erase i, w j * qNormSq ((μ.diffComm i j * g) x)
        + (if G x.1 then 0
          else 4 * μ.p ^ 2 * wmax ^ 2 * μ.dist.infNormSq g * μ.dist.mass x) := by
  classical
  rw [condDiff_comm_varOp_mul_apply' μ w i g x]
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
    rw [qNormSq_row_eq]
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
    refine (qNormSq_sum_smul_le _ c hc u).trans ?_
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
    refine (qNormSq_sum_smul_le _ w (fun j _ => hw j) u).trans ?_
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

/-- Summing the pointwise bound: `‖[Dᵢ, H] g‖² ≤ d ∑_{j≠i} wⱼ ‖[Dᵢ, Dⱼ] g‖² + 4p²wmax²b ‖g‖∞²`.
(The library's private `MovingDifference.jNormSq_comm_le_sum`, reproved.) -/
private lemma jNormSq_comm_le_sum' (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ}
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
        Finset.sum_le_sum fun x _ => qNormSq_comm_row_le' μ w hw hW i G hd hd0 g x
    _ = d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
          + K * μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) := by
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hb hK0
        rw [hK] at this ⊢
        linarith

end CondBern

/-! ## The summed commutator estimate -/

/-- Swapping the roles of `i` and `j` in a sum over ordered pairs of distinct elements.
(Copy of `Partial.lean`'s private lemma, needed independently here.) -/
private lemma sum_sum_erase_swap' {κ M : Type} [DecidableEq κ] [AddCommGroup M] (s : Finset κ)
    (g : κ → κ → M) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, g i j = ∑ i ∈ s, ∑ j ∈ s.erase i, g j i := by
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_erase_eq_sub (f := g i) hi,
    Finset.sum_congr rfl fun i hi => Finset.sum_erase_eq_sub (f := fun j => g j i) hi,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]

/-- The interaction projection is symmetric in `i` and `j`. (Copy of `Partial.lean`'s private
lemma.) -/
private lemma interactOp_symm'' (μ : CondBern ι) (i j : ι) :
    μ.interactOp i j = μ.interactOp j i := by
  unfold CondBern.interactOp
  congr 1
  funext x
  exact if_congr (μ.interact_comm i j x.1) rfl rfl

/-- **Per-coordinate commutator localization** (first half of the manuscript's proof of the
summed commutator estimate): the pair commutators of `A_i = [D_i, H]` are localized by (4.18) to
the two interaction projections, `∑_{j ≠ i} w_j ‖[D_i, D_j] g‖² ≤ p²(1+p) (∑_{j ≠ i} w_j
‖Λ_{ij} D_i g‖² + ∑_{j ≠ i} w_j ‖Λ_{ij} D_j g‖²)`. -/
private lemma inner_comm_local_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (i : ι) (g : JVec μ.dist.Supp A) :
    ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
      ≤ μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        + μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)) := by
  have h1 : ∀ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
      ≤ μ.p ^ 2 * (1 + μ.p) * (w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        + w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h := CondBern.jNormSq_diffComm_le' μ hij g
    have h2 : w j * jNormSq (μ.diffComm i j * g)
        ≤ w j * (μ.p ^ 2 * (1 + μ.p) * (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))) :=
      mul_le_mul_of_nonneg_left h (hw j)
    exact h2.trans_eq (by ring)
  have e : ∑ j ∈ Finset.univ.erase i, μ.p ^ 2 * (1 + μ.p)
        * (w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))
      = μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        + μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  calc ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
      ≤ ∑ j ∈ Finset.univ.erase i, μ.p ^ 2 * (1 + μ.p)
          * (w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
            + w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) :=
        Finset.sum_le_sum fun j hj => h1 j hj
    _ = _ := e

/-- **First-slot interaction sum**: `∑_i w_i ∑_{j ≠ i} w_j ‖Λ_{ij} D_i g‖²` is at most
`d ℰ_H(g) + 4 w_max² b ‖g‖∞²`, by the localized interaction bound applied to `h = D_i g` and
`‖D_i g‖∞² ≤ 4 ‖g‖∞²`. -/
private lemma sum_w_interact_first_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {wmax : ℝ} (hW : ∑ j, w j ≤ wmax) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
      ≤ d * (jInner g (μ.dist.varOp w * g)).re + 4 * wmax ^ 2 * b * μ.dist.infNormSq g := by
  have hI := μ.dist.infNormSq_nonneg g
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun x _ => μ.dist.mass_nonneg x : 0 ≤ μ.dist.prob _).trans hb
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun j _ => hw j).trans hW
  have hper : ∀ i, ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
      ≤ d * jNormSq (μ.dist.condDiff i * g) + 4 * wmax * b * μ.dist.infNormSq g := by
    intro i
    have h1 := sum_jNormSq_interactOp_le μ w hw hW i G hb (fun x hx => hd x hx i) hd0
      (μ.dist.condDiff i * g)
    have h2 : μ.dist.infNormSq (μ.dist.condDiff i * g) ≤ 4 * μ.dist.infNormSq g :=
      μ.dist.infNormSq_condDiff_mul_le i g
    have hnn : 0 ≤ wmax * b := mul_nonneg hwmax hb0
    have h3 := mul_le_mul_of_nonneg_left h2 hnn
    linarith
  have eper : ∀ i, w i * (d * jNormSq (μ.dist.condDiff i * g)
        + 4 * wmax * b * μ.dist.infNormSq g)
      = d * (w i * jNormSq (μ.dist.condDiff i * g))
        + 4 * wmax * b * μ.dist.infNormSq g * w i := fun i => by ring
  have e : ∑ i, w i * (d * jNormSq (μ.dist.condDiff i * g)
        + 4 * wmax * b * μ.dist.infNormSq g)
      = d * (∑ i, w i * jNormSq (μ.dist.condDiff i * g))
        + 4 * wmax * b * μ.dist.infNormSq g * (∑ i, w i) := by
    rw [Finset.sum_congr rfl fun i _ => eper i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  calc ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
      ≤ ∑ i, w i * (d * jNormSq (μ.dist.condDiff i * g)
          + 4 * wmax * b * μ.dist.infNormSq g) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hper i) (hw i)
    _ = d * (∑ i, w i * jNormSq (μ.dist.condDiff i * g))
          + 4 * wmax * b * μ.dist.infNormSq g * (∑ i, w i) := e
    _ = d * (jInner g (μ.dist.varOp w * g)).re
          + 4 * wmax * b * μ.dist.infNormSq g * (∑ i, w i) := by
        rw [μ.dist.jInner_varOp_mul w g]
    _ ≤ d * (jInner g (μ.dist.varOp w * g)).re + 4 * wmax ^ 2 * b * μ.dist.infNormSq g := by
        have hnn : 0 ≤ 4 * wmax * b * μ.dist.infNormSq g :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hwmax) hb0) hI
        have h2 := mul_le_mul_of_nonneg_right hW hnn
        have h3 : 4 * wmax * b * μ.dist.infNormSq g * wmax
            = 4 * wmax ^ 2 * b * μ.dist.infNormSq g := by ring
        linarith

/-- **The second-slot interaction sum equals the first-slot interaction sum**: swapping the two
summation indices and using the symmetry `Λ_{ij} = Λ_{ji}` of the interaction projection turns
the `Dⱼ`-terms into `Dᵢ`-terms. -/
private lemma sum_w_interact_second_eq (μ : CondBern ι) (w : ι → ℝ)
    (g : JVec μ.dist.Supp A) :
    ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))
      = ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)) := by
  have hswap : ∑ i, ∑ j ∈ Finset.univ.erase i, w i * (w j
      * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))
      = ∑ i, ∑ j ∈ Finset.univ.erase i, w j * (w i
        * jNormSq (μ.interactOp j i * (μ.dist.condDiff i * g))) :=
    sum_sum_erase_swap' Finset.univ (fun i j => w i * (w j
      * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))))
  calc ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))
      = ∑ i, ∑ j ∈ Finset.univ.erase i, w i * (w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, w j * (w i
          * jNormSq (μ.interactOp j i * (μ.dist.condDiff i * g))) := hswap
    _ = ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfix : ∀ j ∈ Finset.univ.erase i, w j * (w i
            * jNormSq (μ.interactOp j i * (μ.dist.condDiff i * g)))
            = w i * (w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))) := by
          intro j _
          rw [interactOp_symm'' μ j i]
          ring
        calc ∑ j ∈ Finset.univ.erase i, w j * (w i
              * jNormSq (μ.interactOp j i * (μ.dist.condDiff i * g)))
            = ∑ j ∈ Finset.univ.erase i, w i * (w j
                * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))) :=
              Finset.sum_congr rfl hfix
          _ = w i * ∑ j ∈ Finset.univ.erase i, w j
                * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)) := by
              rw [Finset.mul_sum]

/-- **The commutator bound, weighted and summed over coordinates** (first half of the summed
commutator estimate): with `H = ∑ⱼ wⱼ Dⱼ`, `Aᵢ = [Dᵢ, H]` and `c = 4 p² wmax² b ‖g‖∞²`,
`∑ᵢ wᵢ ‖Aᵢ g‖² ≤ d ∑ᵢ wᵢ ∑_{j ≠ i} wⱼ ‖[Dᵢ, Dⱼ] g‖² + c ∑ᵢ wᵢ`. -/
private lemma sum_w_comm_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ}
    (hW : ∑ j, w j ≤ wmax) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    ∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
        - μ.dist.varOp w * μ.dist.condDiff i) * g)
      ≤ d * ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
        + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g * (∑ i, w i) := by
  have e : ∀ i : ι, w i * (d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
      + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g)
      = d * (w i * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g))
        + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g * w i := fun i => by ring
  calc ∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
        - μ.dist.varOp w * μ.dist.condDiff i) * g)
      ≤ ∑ i, w i * (d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
          + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (CondBern.jNormSq_comm_le_sum' μ w hw hW i G hb (fun x hx => hd x hx i) hd0 g) (hw i)
    _ = d * ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
          + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g * (∑ i, w i) := by
        rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib,
          ← Finset.mul_sum (f := fun i => w i * ∑ j ∈ Finset.univ.erase i, w j
            * jNormSq (μ.diffComm i j * g)),
          ← Finset.mul_sum (f := fun i => w i)]

/-- **The pair-commutator double sum, weighted and localized** (second half of the summed
commutator estimate): `∑ᵢ wᵢ ∑_{j ≠ i} wⱼ ‖[Dᵢ, Dⱼ] g‖²` is at most `p²(1+p)` times the sum of
the first-slot and second-slot interaction sums. -/
private lemma sum_w_diffComm_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (g : JVec μ.dist.Supp A) :
    ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
      ≤ μ.p ^ 2 * (1 + μ.p) * (∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        + ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
  have e : ∀ i : ι, w i * (μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
      * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
      + μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
      * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))
      = μ.p ^ 2 * (1 + μ.p) * (w i * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)))
        + μ.p ^ 2 * (1 + μ.p) * (w i * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := fun i => by ring
  calc ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
      ≤ ∑ i, w i * (μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (inner_comm_local_le μ w hw i g) (hw i)
    _ = μ.p ^ 2 * (1 + μ.p) * (∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
          + ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
          * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
        rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib,
          ← Finset.mul_sum (f := fun i => w i * ∑ j ∈ Finset.univ.erase i, w j
            * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))),
          ← Finset.mul_sum (f := fun i => w i * ∑ j ∈ Finset.univ.erase i, w j
            * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g)))]
        ring

/-! ## The summed commutator estimate -/

/-- Scalar helper: `2(1 + x) y ≤ 3 y` for `y ≥ 0` and `x ≤ 1/2`. -/
private lemma two_mul_one_add_le {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ 1 / 2) :
    2 * (1 + x) * y ≤ 3 * y := by
  have h1 : 0 ≤ 1 - 2 * x := by linarith
  have h2 : 0 ≤ (1 - 2 * x) * y := mul_nonneg h1 hy
  nlinarith [h2]

/-- Scalar helper: `8(1 + x) y ≤ 12 y` for `y ≥ 0` and `x ≤ 1/2`. -/
private lemma eight_mul_one_add_le {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ 1 / 2) :
    8 * (1 + x) * y ≤ 12 * y := by
  have h1 : 0 ≤ 4 - 8 * x := by linarith
  have h2 : 0 ≤ (4 - 8 * x) * y := mul_nonneg h1 hy
  nlinarith [h2]

/-- **The summed commutator estimate** (the manuscript's equation (5.summed)). Let
`H = ∑ⱼ wⱼ Dⱼ` with `wⱼ ≥ 0` and `∑ⱼ wⱼ ≤ w_max`, and `Aᵢ = [Dᵢ, H]`. If, on a good event `G`
failing with `μ`-probability at most `b`, the weighted interaction of every coordinate is at
most `d`, then for every joint vector `g` on every finite workspace,

`∑ᵢ wᵢ ‖Aᵢ g‖² ≤ 3 (p d)² ℰ_H(g) + 4 p² (3 d + w_max) w_max² b ‖g‖∞²`,

where `ℰ_H(g) = ⟨g, H g⟩.re` is the energy. The energy coefficient is `O((p d)²)`, not
`O(p² d w_max)`, because both interaction sums retain their indicators and agree after the
index swap `sum_w_interact_second_eq`. -/
theorem sum_jNormSq_comm_varOp_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {wmax : ℝ} (hW : ∑ j, w j ≤ wmax) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    ∑ i, w i * jNormSq ((μ.dist.condDiff i * μ.dist.varOp w
        - μ.dist.varOp w * μ.dist.condDiff i) * g)
      ≤ 3 * (μ.p * d) ^ 2 * (jInner g (μ.dist.varOp w * g)).re
        + 4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g := by
  -- nonnegativity
  have hI := μ.dist.infNormSq_nonneg g
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun x _ => μ.dist.mass_nonneg x : 0 ≤ μ.dist.prob _).trans hb
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun j _ => hw j).trans hW
  have hE : 0 ≤ (jInner g (μ.dist.varOp w * g)).re := by
    rw [μ.dist.jInner_varOp_mul w g]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (jNormSq_nonneg _)
  -- the three inputs
  have h1 := sum_w_comm_le μ w hw hW G hb hd hd0 g
  have h2 := sum_w_diffComm_le μ w hw g
  have hswap := sum_w_interact_second_eq μ w g
  have h3 := sum_w_interact_first_le μ w hw hW G hb hd hd0 g
  -- the pair-commutator double sum, localized to the energy
  have hU : ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
      ≤ 2 * (μ.p ^ 2 * (1 + μ.p))
        * (d * (jInner g (μ.dist.varOp w * g)).re
          + 4 * wmax ^ 2 * b * μ.dist.infNormSq g) := by
    refine h2.trans ?_
    rw [hswap]
    have hnn : 0 ≤ μ.p ^ 2 * (1 + μ.p) := mul_nonneg (sq_nonneg _) (by linarith [μ.p_pos])
    have hadd : ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        + ∑ i, w i * ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        ≤ 2 * (d * (jInner g (μ.dist.varOp w * g)).re
          + 4 * wmax ^ 2 * b * μ.dist.infNormSq g) := by linarith
    have h4 := mul_le_mul_of_nonneg_left hadd hnn
    have h5 : μ.p ^ 2 * (1 + μ.p) * (2 * (d * (jInner g (μ.dist.varOp w * g)).re
          + 4 * wmax ^ 2 * b * μ.dist.infNormSq g))
        = 2 * (μ.p ^ 2 * (1 + μ.p)) * (d * (jInner g (μ.dist.varOp w * g)).re
          + 4 * wmax ^ 2 * b * μ.dist.infNormSq g) := by ring
    linarith
  -- final assembly
  have hc : 0 ≤ 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (sq_nonneg _)) hb0) hI
  have hX : 0 ≤ μ.p ^ 2 * d ^ 2 * (jInner g (μ.dist.varOp w * g)).re :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hE
  have hY : 0 ≤ μ.p ^ 2 * d * wmax ^ 2 * b * μ.dist.infNormSq g :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hd0) (sq_nonneg _)) hb0) hI
  have hp12 : μ.p ≤ 1 / 2 := μ.p_le_half
  have hdU := mul_le_mul_of_nonneg_left hU hd0
  have hWle := mul_le_mul_of_nonneg_left hW hc
  have hrw : d * (2 * (μ.p ^ 2 * (1 + μ.p)) * (d * (jInner g (μ.dist.varOp w * g)).re
        + 4 * wmax ^ 2 * b * μ.dist.infNormSq g))
        + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g * wmax
      = 2 * (1 + μ.p) * (μ.p ^ 2 * d ^ 2 * (jInner g (μ.dist.varOp w * g)).re)
        + 8 * (1 + μ.p) * (μ.p ^ 2 * d * wmax ^ 2 * b * μ.dist.infNormSq g)
        + 4 * (μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq g) := by ring
  have hrw2 : 3 * (μ.p ^ 2 * d ^ 2 * (jInner g (μ.dist.varOp w * g)).re)
        + 12 * (μ.p ^ 2 * d * wmax ^ 2 * b * μ.dist.infNormSq g)
        + 4 * (μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq g)
      = 3 * (μ.p * d) ^ 2 * (jInner g (μ.dist.varOp w * g)).re
        + 4 * μ.p ^ 2 * (3 * d + wmax) * wmax ^ 2 * b * μ.dist.infNormSq g := by ring
  have e1 := two_mul_one_add_le hX hp12
  have e2 := eight_mul_one_add_le hY hp12
  linarith

end QuantumQueryProblems.FourCycle.Improved
