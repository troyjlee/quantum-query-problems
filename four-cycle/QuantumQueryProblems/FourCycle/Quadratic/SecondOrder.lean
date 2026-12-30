import QuantumQueryComplexity.Quantum.Records.MovingDifference
import QuantumQueryComplexity.Quantum.Records.PhaseCommutator

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Second-order calculus of conditional differences ([Ta, §5])

The estimates of Section 5 of [Ta], The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for
Four-Cycle Detection* (29 December 2026), and the bound (25) from the proof of its Lemma 13
(§6.1), for an arbitrary conditioned Bernoulli law `μ : CondBern ι` and with explicit
constants. This is milestone Q1 of
`four-cycle/LOWER_BOUND_13_12_PLAN.md`. Nothing here is specific to four-cycles.

**Notation.** `Dₖ = μ.dist.condDiff k`; `H = varOp w = ∑ₖ wₖ Dₖ`; `Aᵢ = [H, Dᵢ] = H Dᵢ − Dᵢ H`
(Ta's orientation, also that of the library's `commutator_resolvent`); `Aᵢⱼ = μ.interactOp i j`;
`E_H(g) = energy μ.dist w g = ∑ₖ wₖ ‖Dₖ g‖² = Re⟨g, H g⟩` (`energy_eq`); `‖g‖² = jNormSq g`,
`‖g‖∞² = μ.dist.infNormSq g`; `p = μ.p ≤ 1/2`; `Kₑ = μ.dist.recordComm e = [Dₑ, Qₑ]`. Every bound
holds for joint vectors on every finite workspace `A`.

**Hypotheses.** `InteractionBound μ w wmax G b d` bundles the hypotheses of the library's
Lemma 4.6 (`CondBern.lemma_4_6`) for all coordinates at once: `wₖ ≥ 0`, `∑ₖ wₖ ≤ wmax`,
`μ(¬G) ≤ b`, `∑_{j≠i} wⱼ Aᵢⱼ(x) ≤ d` at the support points of `G`, `0 ≤ d ≤ wmax` and `pd ≤ 2/5`.
The bound `wⱼ ≤ 2` of [Ta] is assumed separately, where it is used.

## Main results

* **Lemma 7.** `Xᵢ = xOp` (multiplication by the bit `xᵢ`) and `Zᵢ = zOp = Dᵢ − Xᵢ`:
  `zOp_mul_self` (`Zᵢ² = p` on free fibres, `0` on forced ones), `zOp_sq_le` (`‖Zᵢ‖ ≤ √p`),
  `infNormSq_zOp_mul_le` (`‖Zᵢ g‖∞ ≤ 3‖g‖∞`), `condDiff_comm_zOp_sq_le` (`‖[Dᵢ, Zᵢ]‖ ≤ 2√p`),
  `commute_xOp_condDiff` and `condDiff_comm_zOp_of_ne` (`[D_l, Zⱼ] = [D_l, Dⱼ]` for `l ≠ j`).
* **(13)** `sum_jNormSq_interactOp_le`: `∑_{j≠i} vⱼ ‖Aᵢⱼ h‖² ≤ d‖h‖² + wmax·b‖h‖∞²` for every
  vector `h` and all weights `0 ≤ v ≤ w`.
* **Lemma 9.** The first step of (16), `jNormSq_varOp_comm_condDiff_le_sum`; (14),
  `jNormSq_varOp_comm_condDiff_le` (CGZ (4.29)) and its simplified form
  `jNormSq_varOp_comm_condDiff_le'`; (15), `sum_jNormSq_varOp_comm_condDiff_le`.
* **Lemma 10.** (18) `energy_zOp_mul_le`; (19) `varOp_comm_condDiff_mul_condDiff`;
  `jNormSq_condDiff_comm_varOp_comm_le` (the term `[Dⱼ, Aᵢ]`); (17)
  `jNormSq_varOp_comm_condDiff_mul_condDiff_le`, in squared form and without the `√p‖Dⱼ g‖` term.
* **Lemma 11.** (20) `condDiff_comm_condDiff_comm_recordComm_sq_le`. The other two bounds of the
  lemma are the library's `CondBern.recordComm_sq_le` and `CondBern.condDiff_comm_recordComm_sq_le`.
* **Lemma 13 (§6.1).** (25) `jNormSq_varOp_partial_le`, for every partial sum `varOp l`,
  `0 ≤ l ≤ w`.
* Joint-vector norm identities, public for the later `Quadratic` modules: `jNormSq_neg`,
  `jNormSq_add_le_two`, `jNormSq_sub_le_two` and `jNormSq_add_eq`.

**Provenance (Decision D4 of the plan).** CGZ (4.29) and its intermediate estimate are private
in the library's `QuantumQueryComplexity.Quantum.Records.MovingDifference` (pin `194b3f5`).
`qNormSq_row_eq`, `sqrt_qNormSq_sum_le'`, `qNormSq_sum_smul_le`, `condDiff_comm_varOp`,
`condDiff_comm_varOp_mul_apply`, `qNormSq_comm_row_le`, `jNormSq_interactOp_mul` and
`jNormSq_interactOp_mul_le` are copies of its helpers. `jNormSq_varOp_comm_condDiff_le_sum` and
`jNormSq_varOp_comm_condDiff_le` restate its `jNormSq_comm_le_sum` and `CondBern.jNormSq_comm_le`
with the same right-hand sides, for `[H, Dᵢ]` (whose norm is that of `[Dᵢ, H]`) and under
`InteractionBound`; the second is reproved from (13). The order helpers `conj_le_conj`,
`real_smul_le_smul` and `sub_sq_le_two_smul` repeat private helpers of the library's
`PhaseCommutator`.
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder
open Matrix

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

/-! ## Norm and order helpers -/

section Helpers

variable {X : Type} [Fintype X] [DecidableEq X]

private lemma qNormSq_neg (v : A → ℂ) : qNormSq (-v) = qNormSq v := by
  simp [qNormSq_def]

/-- `‖−f‖² = ‖f‖²`. -/
theorem jNormSq_neg (f : JVec X A) : jNormSq (-f) = jNormSq f := by
  have h : -f = ((-1 : ℂ)) • f := by simp
  rw [h, jNormSq_smul]
  simp

private lemma qNormSq_add_le_two (u v : A → ℂ) :
    qNormSq (u + v) ≤ 2 * qNormSq u + 2 * qNormSq v := by
  classical
  have h := sqrt_qNormSq_add_le u v
  have hu := Real.sq_sqrt (qNormSq_nonneg u)
  have hv := Real.sq_sqrt (qNormSq_nonneg v)
  have huv := Real.sq_sqrt (qNormSq_nonneg (u + v))
  have h0 := Real.sqrt_nonneg (qNormSq (u + v))
  have h2 := mul_self_le_mul_self h0 h
  nlinarith [sq_nonneg (√(qNormSq u) - √(qNormSq v))]

private lemma qNormSq_add_add_le_three (u v w : A → ℂ) :
    qNormSq (u + v + w) ≤ 3 * qNormSq u + 3 * qNormSq v + 3 * qNormSq w := by
  classical
  have h1 := sqrt_qNormSq_add_le (u + v) w
  have h2 := sqrt_qNormSq_add_le u v
  have hu := Real.sq_sqrt (qNormSq_nonneg u)
  have hv := Real.sq_sqrt (qNormSq_nonneg v)
  have hw := Real.sq_sqrt (qNormSq_nonneg w)
  have hs := Real.sq_sqrt (qNormSq_nonneg (u + v + w))
  have h0 := Real.sqrt_nonneg (qNormSq (u + v + w))
  have hle : √(qNormSq (u + v + w)) ≤ √(qNormSq u) + √(qNormSq v) + √(qNormSq w) :=
    h1.trans (by linarith)
  have h3 := mul_self_le_mul_self h0 hle
  nlinarith [sq_nonneg (√(qNormSq u) - √(qNormSq v)), sq_nonneg (√(qNormSq v) - √(qNormSq w)),
    sq_nonneg (√(qNormSq u) - √(qNormSq w))]

/-- `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
theorem jNormSq_add_le_two (f g : JVec X A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qNormSq_add_le_two (f x) (g x)

/-- `‖f − g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
theorem jNormSq_sub_le_two (f g : JVec X A) :
    jNormSq (f - g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  rw [sub_eq_add_neg, ← jNormSq_neg g]
  exact jNormSq_add_le_two f (-g)

/-- `‖f + g + h‖² ≤ 3(‖f‖² + ‖g‖² + ‖h‖²)`. -/
private lemma jNormSq_add_add_le_three (f g h : JVec X A) :
    jNormSq (f + g + h) ≤ 3 * jNormSq f + 3 * jNormSq g + 3 * jNormSq h := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qNormSq_add_add_le_three (f x) (g x) (h x)

/-- Conjugation preserves the Loewner order. -/
private lemma conj_le_conj {B C : Matrix X X ℂ} (h : B ≤ C) (M : Matrix X X ℂ) :
    Mᴴ * B * M ≤ Mᴴ * C * M := by
  rw [Matrix.le_iff] at h ⊢
  have := h.conjTranspose_mul_mul_same M
  rwa [Matrix.mul_sub, Matrix.sub_mul] at this

/-- Nonnegative real scaling preserves the Loewner order. -/
private lemma real_smul_le_smul {B C : Matrix X X ℂ} (h : B ≤ C) {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) • B ≤ (r : ℂ) • C := by
  rw [Matrix.le_iff] at h ⊢
  rw [← smul_sub]
  exact h.smul (Complex.zero_le_real.mpr hr)

/-- `(a − b)†(a − b) ≤ 2 a†a + 2 b†b`. -/
private lemma sub_sq_le_two_smul (a b : Matrix X X ℂ) :
    (a - b)ᴴ * (a - b) ≤ ((2 : ℝ) : ℂ) • (aᴴ * a) + ((2 : ℝ) : ℂ) • (bᴴ * b) := by
  rw [Matrix.le_iff]
  have h : ((2 : ℝ) : ℂ) • (aᴴ * a) + ((2 : ℝ) : ℂ) • (bᴴ * b) - (a - b)ᴴ * (a - b)
      = (a + b)ᴴ * (a + b) := by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    push_cast
    module
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- The quadratic form of a real multiple. -/
private lemma re_jInner_real_smul_mul (c : ℝ) (B : Matrix X X ℂ) (g : JVec X A) :
    (jInner g (((c : ℝ) : ℂ) • B * g)).re = c * (jInner g (B * g)).re := by
  rw [Matrix.smul_mul, jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, ← jInner_eq_trace,
    smul_eq_mul, Complex.re_ofReal_mul]

/-- The quadratic form is additive in the operator. -/
private lemma re_jInner_add_mul (B C : Matrix X X ℂ) (g : JVec X A) :
    (jInner g ((B + C) * g)).re = (jInner g (B * g)).re + (jInner g (C * g)).re := by
  rw [Matrix.add_mul, jInner_eq_trace, Matrix.mul_add, Matrix.trace_add, ← jInner_eq_trace,
    ← jInner_eq_trace, Complex.add_re]

/-- The quadratic form commutes with finite sums of operators. -/
private lemma re_jInner_sum_mul {β : Type*} (s : Finset β) (B : β → Matrix X X ℂ)
    (g : JVec X A) :
    (jInner g ((∑ k ∈ s, B k) * g)).re = ∑ k ∈ s, (jInner g (B k * g)).re := by
  rw [Matrix.sum_mul, jInner_eq_trace, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [← jInner_eq_trace]

/-- Swapping the two indices of an off-diagonal double sum. -/
private lemma sum_sum_erase_swap {M : Type*} [AddCommGroup M] (f : ι → ι → M) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = ∑ i, ∑ j ∈ Finset.univ.erase i, f j i := by
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]

end Helpers

/-! ## The energy and the standing hypotheses -/

section Energy

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **The energy** `E_H(g) = ∑ⱼ wⱼ ‖Dⱼ g‖²` of `H = ∑ⱼ wⱼ Dⱼ` ([Ta, §5.2]); it equals
`⟨g, H g⟩` (`energy_eq`). -/
noncomputable def energy (ρ : FinDist (ι → σ)) (w : ι → ℝ) (g : JVec ρ.Supp A) : ℝ :=
  ∑ j, w j * jNormSq (ρ.condDiff j * g)

/-- `E_H(g) = Re⟨g, H g⟩`. -/
theorem energy_eq (ρ : FinDist (ι → σ)) (w : ι → ℝ) (g : JVec ρ.Supp A) :
    energy ρ w g = (jInner g (ρ.varOp w * g)).re :=
  (ρ.jInner_varOp_mul w g).symm

/-- The energy of nonnegative weights is nonnegative. -/
theorem energy_nonneg (ρ : FinDist (ι → σ)) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (g : JVec ρ.Supp A) : 0 ≤ energy ρ w g :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (jNormSq_nonneg _)

/-- The energy is monotone in the weights. -/
theorem energy_mono (ρ : FinDist (ι → σ)) {v w : ι → ℝ} (hvw : ∀ j, v j ≤ w j)
    (g : JVec ρ.Supp A) : energy ρ v g ≤ energy ρ w g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hvw j) (jNormSq_nonneg _)

end Energy

/-- **The standing hypotheses of [Ta, §5.2–5.3]** for `H = ∑ⱼ wⱼ Dⱼ`, in the form of the
library's Lemma 4.6 (`CondBern.lemma_4_6`), for every coordinate at once: nonnegative weights of
total at most `wmax`; an event `G` failing with `μ`-probability at most `b`; on `G`, every
coordinate `i` has weighted interaction `∑_{j ≠ i} wⱼ Aᵢⱼ(x) ≤ d`; and `0 ≤ d ≤ wmax`,
`p d ≤ 2/5`. -/
structure InteractionBound (μ : CondBern ι) (w : ι → ℝ) (wmax : ℝ) (G : (ι → Bool) → Prop)
    [DecidablePred G] (b d : ℝ) : Prop where
  weight_nonneg : ∀ j, 0 ≤ w j
  sum_weight_le : ∑ j, w j ≤ wmax
  prob_le : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b
  interact_le : ∀ (i : ι) (x : μ.dist.Supp), G x.1 →
    ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d
  d_nonneg : 0 ≤ d
  d_le : d ≤ wmax
  p_mul_d_le : μ.p * d ≤ 2 / 5

namespace InteractionBound

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
  {b d : ℝ}

/-- The failure bound is nonnegative. -/
theorem b_nonneg (h : InteractionBound μ w wmax G b d) : 0 ≤ b :=
  (Finset.sum_nonneg fun x _ => μ.dist.mass_nonneg x : 0 ≤ μ.dist.prob _).trans h.prob_le

/-- The total weight bound is nonnegative. -/
theorem wmax_nonneg (h : InteractionBound μ w wmax G b d) : 0 ≤ wmax :=
  (Finset.sum_nonneg fun j _ => h.weight_nonneg j).trans h.sum_weight_le

/-- Smaller nonnegative weights (a partial sum of the stars) keep the hypotheses. -/
theorem mono (h : InteractionBound μ w wmax G b d) {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hvw : ∀ j, v j ≤ w j) : InteractionBound μ v wmax G b d where
  weight_nonneg := hv
  sum_weight_le := (Finset.sum_le_sum fun j _ => hvw j).trans h.sum_weight_le
  prob_le := h.prob_le
  interact_le i x hx := (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hvw j)
    (by split_ifs <;> norm_num)).trans (h.interact_le i x hx)
  d_nonneg := h.d_nonneg
  d_le := h.d_le
  p_mul_d_le := h.p_mul_d_le

end InteractionBound

/-! ## Two-slot operators ([Ta, §5.1, Lemma 7]) -/

section TwoSlot

variable (ρ : FinDist (ι → Bool))

/-- **`Xᵢ`**: multiplication by the bit `xᵢ` on the input register. The phase query is
`Qᵢ = I − 2Xᵢ`. -/
noncomputable def xOp (i : ι) : Matrix ρ.Supp ρ.Supp ℂ :=
  ρ.coordDiag i fun c => if c then 1 else 0

/-- **`Zᵢ = Dᵢ − Xᵢ`** ([Ta, Lemma 7]). -/
noncomputable def zOp (i : ι) : Matrix ρ.Supp ρ.Supp ℂ :=
  ρ.condDiff i - xOp ρ i

/-- `Xᵢ` is Hermitian. -/
theorem xOp_isHermitian (i : ι) : (xOp ρ i).IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- `Xᵢ` is a projection. -/
theorem xOp_mul_self (i : ι) : xOp ρ i * xOp ρ i = xOp ρ i := by
  unfold xOp FinDist.coordDiag
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  dsimp only
  split_ifs <;> simp

/-- `Zᵢ` is Hermitian. -/
theorem zOp_isHermitian (i : ι) : (zOp ρ i).IsHermitian :=
  (ρ.condDiff_isHermitian i).sub (xOp_isHermitian ρ i)

/-- `‖Xᵢ g‖ ≤ ‖g‖`. -/
theorem jNormSq_xOp_mul_le (i : ι) (g : JVec ρ.Supp A) :
    jNormSq (xOp ρ i * g) ≤ jNormSq g := by
  have hle : (xOp ρ i)ᴴ * xOp ρ i ≤ ((1 : ℝ) : ℂ) • (1 : Matrix ρ.Supp ρ.Supp ℂ) := by
    rw [(xOp_isHermitian ρ i).eq, xOp_mul_self, Complex.ofReal_one, one_smul, Matrix.le_iff,
      xOp, FinDist.coordDiag, ← Matrix.diagonal_one, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro x
    split_ifs <;> simp
  simpa using jNormSq_mul_le_smul hle g

/-- `Xᵢ` commutes with `Dⱼ` for `i ≠ j`: conditioning at `j` leaves slot `i` fixed. -/
theorem commute_xOp_condDiff {i j : ι} (hij : i ≠ j) : Commute (xOp ρ i) (ρ.condDiff j) :=
  (ρ.commute_condDiff_coordDiag hij.symm _).symm

/-- `Xⱼ` commutes with every phase query: both are diagonal. -/
theorem commute_xOp_phaseOp (j e : ι) : Commute (xOp ρ j) (ρ.phaseOp e) := by
  unfold Commute SemiconjBy xOp FinDist.phaseOp FinDist.coordDiag
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

end TwoSlot

section ZOp

variable (μ : CondBern ι)

/-- **`Zᵢ² = p` on free fibres, `0` on forced fibres** ([Ta, Lemma 7]): on a free fibre, in the
order `0, 1`, `Zᵢ = [[p, −√(p(1−p))], [−√(p(1−p)), −p]]`. -/
theorem zOp_mul_self (i : ι) :
    zOp μ.dist i * zOp μ.dist i
      = ((μ.p : ℝ) : ℂ) • Matrix.diagonal fun x : μ.dist.Supp =>
          if μ.Free i x.1 then (1 : ℂ) else 0 := by
  have hEE := μ.dist.condExp_mul_self i
  have hXX := xOp_mul_self μ.dist i
  have h1 : zOp μ.dist i * zOp μ.dist i = 1 - μ.dist.condExp i - xOp μ.dist i
      + μ.dist.condExp i * xOp μ.dist i + xOp μ.dist i * μ.dist.condExp i := by
    have hz : zOp μ.dist i = 1 - μ.dist.condExp i - xOp μ.dist i := by
      rw [zOp, FinDist.condDiff]
    rw [hz]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEE, hXX]
    abel
  rw [h1]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, xOp, FinDist.coordDiag,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply,
    μ.condExp_apply_eq, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [AgreeOff.refl, ite_true]
    by_cases hf : μ.Free i x.1
    · simp only [hf, ite_true]
      have hb : 0 ≤ μ.bitWeight (x.1 i) := by
        unfold CondBern.bitWeight
        split_ifs <;> linarith [μ.p_pos, μ.p_le_half]
      rw [Real.sqrt_mul_self hb]
      cases hxi : x.1 i <;> simp [CondBern.bitWeight]
    · have hxi : x.1 i = false := by
        by_contra h
        exact hf (μ.free_of_true x (by simpa using h))
      simp [hf, hxi]
  · simp only [hxy, ite_false]
    by_cases hag : AgreeOff i x.1 y.1
    · have hne : x.1 i ≠ y.1 i := fun h => hxy (Subtype.ext (funext fun k => by
        by_cases hk : k = i
        · subst hk; exact h
        · exact hag k hk))
      simp only [hag, ite_true]
      by_cases hf : μ.Free i x.1
      · simp only [hf, ite_true]
        cases hxi : x.1 i <;> cases hyi : y.1 i <;> simp_all
      · simp [hf]
    · simp [hag]

/-- **`‖Zᵢ‖ ≤ √p`** ([Ta, Lemma 7]). -/
theorem zOp_sq_le (i : ι) :
    (zOp μ.dist i)ᴴ * zOp μ.dist i ≤ ((μ.p : ℝ) : ℂ) • (1 : Matrix μ.dist.Supp μ.dist.Supp ℂ) := by
  rw [(zOp_isHermitian μ.dist i).eq, zOp_mul_self]
  refine real_smul_le_smul ?_ μ.p_pos.le
  rw [Matrix.le_iff, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

/-- `‖Zᵢ g‖² ≤ p ‖g‖²`, on every finite workspace. -/
theorem jNormSq_zOp_mul_le (i : ι) (g : JVec μ.dist.Supp A) :
    jNormSq (zOp μ.dist i * g) ≤ μ.p * jNormSq g :=
  jNormSq_mul_le_smul (zOp_sq_le μ i) g

/-- **`‖Zᵢ g‖∞ ≤ 3‖g‖∞`** ([Ta, proof of Lemma 10]), on every finite workspace. -/
theorem infNormSq_zOp_mul_le (i : ι) (g : JVec μ.dist.Supp A) :
    μ.dist.infNormSq (zOp μ.dist i * g) ≤ 9 * μ.dist.infNormSq g := by
  classical
  refine μ.dist.infNormSq_le fun x => ?_
  have hI := μ.dist.infNormSq_nonneg g
  set K := √(μ.dist.infNormSq g) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKK : K * K = μ.dist.infNormSq g := Real.mul_self_sqrt hI
  have hD : √(qNormSq (μ.dist.wvec (μ.dist.condDiff i * g) x)) ≤ 2 * K := by
    have h := (μ.dist.qNormSq_wvec_le_infNormSq _ x).trans (μ.dist.infNormSq_condDiff_mul_le i g)
    have h4 : √(4 * μ.dist.infNormSq g) = 2 * K := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt h).trans h4.le
  have hX : √(qNormSq (μ.dist.wvec (xOp μ.dist i * g) x)) ≤ K := by
    have h : qNormSq (μ.dist.wvec (xOp μ.dist i * g) x) ≤ μ.dist.infNormSq g := by
      rw [xOp, FinDist.coordDiag, FinDist.wvec_diagonal_mul, qNormSq_smul]
      have hq := μ.dist.qNormSq_wvec_le_infNormSq g x
      have hq0 := qNormSq_nonneg (μ.dist.wvec g x)
      split_ifs <;> simp <;> linarith
    exact Real.sqrt_le_sqrt h
  have hsub : μ.dist.wvec (zOp μ.dist i * g) x
      = μ.dist.wvec (μ.dist.condDiff i * g) x + -(μ.dist.wvec (xOp μ.dist i * g) x) := by
    rw [zOp, Matrix.sub_mul, FinDist.wvec_sub, sub_eq_add_neg]
  have htri := sqrt_qNormSq_add_le (μ.dist.wvec (μ.dist.condDiff i * g) x)
    (-(μ.dist.wvec (xOp μ.dist i * g) x))
  rw [← hsub, qNormSq_neg] at htri
  have h3 : √(qNormSq (μ.dist.wvec (zOp μ.dist i * g) x)) ≤ 3 * K := htri.trans (by linarith)
  have h0 := Real.sqrt_nonneg (qNormSq (μ.dist.wvec (zOp μ.dist i * g) x))
  calc qNormSq (μ.dist.wvec (zOp μ.dist i * g) x)
      = √(qNormSq (μ.dist.wvec (zOp μ.dist i * g) x)) ^ 2 :=
        (Real.sq_sqrt (qNormSq_nonneg _)).symm
    _ ≤ (3 * K) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ = 9 * μ.dist.infNormSq g := by rw [← hKK]; ring

/-- **`‖[Dᵢ, Zᵢ]‖ ≤ 2√p`** ([Ta, proof of Lemma 10]). -/
theorem condDiff_comm_zOp_sq_le (i : ι) :
    (μ.dist.condDiff i * zOp μ.dist i - zOp μ.dist i * μ.dist.condDiff i)ᴴ
      * (μ.dist.condDiff i * zOp μ.dist i - zOp μ.dist i * μ.dist.condDiff i)
      ≤ ((4 * μ.p : ℝ) : ℂ) • (1 : Matrix μ.dist.Supp μ.dist.Supp ℂ) := by
  set D := μ.dist.condDiff i with hDdef
  set Z := zOp μ.dist i with hZdef
  have hD : Dᴴ = D := μ.dist.condDiff_isHermitian i
  have hDD : Dᴴ * D ≤ 1 := by rw [hD, μ.dist.condDiff_mul_self]; exact μ.dist.condDiff_le_one i
  have hZZ : Zᴴ * Z ≤ ((μ.p : ℝ) : ℂ) • 1 := zOp_sq_le μ i
  have hp := μ.p_pos.le
  have ha : (D * Z)ᴴ * (D * Z) ≤ ((μ.p : ℝ) : ℂ) • 1 := by
    calc (D * Z)ᴴ * (D * Z) = Zᴴ * (Dᴴ * D) * Z := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ ≤ Zᴴ * 1 * Z := conj_le_conj hDD Z
      _ = Zᴴ * Z := by rw [Matrix.mul_one]
      _ ≤ _ := hZZ
  have hb : (Z * D)ᴴ * (Z * D) ≤ ((μ.p : ℝ) : ℂ) • 1 := by
    calc (Z * D)ᴴ * (Z * D) = Dᴴ * (Zᴴ * Z) * D := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ ≤ Dᴴ * (((μ.p : ℝ) : ℂ) • 1) * D := conj_le_conj hZZ D
      _ = ((μ.p : ℝ) : ℂ) • (Dᴴ * D) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ ≤ ((μ.p : ℝ) : ℂ) • 1 := real_smul_le_smul hDD hp
  calc _ ≤ ((2 : ℝ) : ℂ) • ((D * Z)ᴴ * (D * Z)) + ((2 : ℝ) : ℂ) • ((Z * D)ᴴ * (Z * D)) :=
        sub_sq_le_two_smul _ _
    _ ≤ ((2 : ℝ) : ℂ) • (((μ.p : ℝ) : ℂ) • 1) + ((2 : ℝ) : ℂ) • (((μ.p : ℝ) : ℂ) • 1) :=
        add_le_add (real_smul_le_smul ha (by norm_num)) (real_smul_le_smul hb (by norm_num))
    _ = _ := by
        rw [smul_smul, ← add_smul]
        congr 1
        push_cast
        ring

/-- For `l ≠ j`, `[D_l, Zⱼ] = [D_l, Dⱼ]`, since `Xⱼ` commutes with `D_l`. -/
theorem condDiff_comm_zOp_of_ne {l j : ι} (h : l ≠ j) :
    μ.dist.condDiff l * zOp μ.dist j - zOp μ.dist j * μ.dist.condDiff l = μ.diffComm l j := by
  have hc : xOp μ.dist j * μ.dist.condDiff l = μ.dist.condDiff l * xOp μ.dist j :=
    (commute_xOp_condDiff μ.dist h.symm).eq
  unfold zOp CondBern.diffComm
  rw [Matrix.mul_sub, Matrix.sub_mul, hc]
  abel

end ZOp

/-! ## Interactions -/

section Interactions

variable (μ : CondBern ι)

/-- `Aᵢⱼ = Aⱼᵢ`. -/
theorem interactOp_comm (i j : ι) : μ.interactOp i j = μ.interactOp j i := by
  unfold CondBern.interactOp
  congr 1
  funext x
  by_cases h : μ.Interact i j x.1
  · rw [ite_eq_left h, ite_eq_left ((μ.interact_comm i j _).mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((μ.interact_comm i j _).mpr h')]

/-- `⟨h, Aᵢⱼ h⟩ = ‖Aᵢⱼ h‖²`. -/
private lemma jInner_interactOp_mul (i j : ι) (h : JVec μ.dist.Supp A) :
    jInner h (μ.interactOp i j * h) = (jNormSq (μ.interactOp i j * h) : ℂ) := by
  have e : μ.interactOp i j * h = (μ.interactOp i j)ᴴ * (μ.interactOp i j * h) := by
    rw [(μ.interactOp_isHermitian i j).eq, ← Matrix.mul_assoc, μ.interactOp_mul_self]
  conv_lhs => rw [e]
  rw [jInner_mul_right, conjTranspose_conjTranspose, jInner_self]

/-- `‖Aᵢⱼ h‖² = ∑ₓ Aᵢⱼ(x) ‖h x‖²`. -/
private lemma jNormSq_interactOp_mul (i j : ι) (h : JVec μ.dist.Supp A) :
    jNormSq (μ.interactOp i j * h)
      = ∑ x : μ.dist.Supp, (if μ.Interact i j x.1 then 1 else 0) * qNormSq (h x) := by
  classical
  unfold jNormSq
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (μ.interactOp i j * h) x
      = ((if μ.Interact i j x.1 then 1 else 0 : ℂ)) • h x := by
    funext a
    simp [CondBern.interactOp, Matrix.diagonal_mul]
  rw [e, qNormSq_smul]
  split_ifs <;> simp

/-- `‖Aᵢⱼ h‖ ≤ ‖h‖`. -/
private lemma jNormSq_interactOp_mul_le (i j : ι) (h : JVec μ.dist.Supp A) :
    jNormSq (μ.interactOp i j * h) ≤ jNormSq h := by
  have hle : (μ.interactOp i j)ᴴ * μ.interactOp i j
      ≤ ((1 : ℝ) : ℂ) • (1 : Matrix μ.dist.Supp μ.dist.Supp ℂ) := by
    rw [(μ.interactOp_isHermitian i j).eq, μ.interactOp_mul_self, Complex.ofReal_one, one_smul]
    exact μ.interactOp_le_one i j
  simpa using jNormSq_mul_le_smul hle h

/-- (4.17) in norm form: `‖[Dᵢ, Dⱼ] g‖² ≤ p² ‖Aᵢⱼ g‖²`. -/
theorem jNormSq_diffComm_le_interactOp {i j : ι} (hij : i ≠ j) (g : JVec μ.dist.Supp A) :
    jNormSq (μ.diffComm i j * g) ≤ μ.p ^ 2 * jNormSq (μ.interactOp i j * g) := by
  refine (jNormSq_mul_le (μ.diffComm_sq_le_interactOp hij) g).trans (le_of_eq ?_)
  rw [re_jInner_real_smul_mul, jInner_interactOp_mul, Complex.ofReal_re]

/-- `‖[Dᵢ, Dⱼ] g‖² ≤ p² ‖g‖²` ([Ta, Lemma 7]). -/
theorem jNormSq_diffComm_le {i j : ι} (hij : i ≠ j) (g : JVec μ.dist.Supp A) :
    jNormSq (μ.diffComm i j * g) ≤ μ.p ^ 2 * jNormSq g :=
  (jNormSq_diffComm_le_interactOp μ hij g).trans
    (mul_le_mul_of_nonneg_left (jNormSq_interactOp_mul_le μ i j g) (sq_nonneg _))

/-- (4.18) in norm form: `‖[Dᵢ, Dⱼ] g‖² ≤ p²(1+p)(‖AᵢⱼDᵢ g‖² + ‖AᵢⱼDⱼ g‖²)`. -/
private lemma jNormSq_diffComm_le_two {i j : ι} (hij : i ≠ j) (g : JVec μ.dist.Supp A) :
    jNormSq (μ.diffComm i j * g) ≤ μ.p ^ 2 * (1 + μ.p) *
      (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
  have h := jNormSq_mul_le (μ.diffComm_sq_le_interact_condDiff hij) g
  refine h.trans (le_of_eq ?_)
  set P := μ.interactOp i j * μ.dist.condDiff i
  set Q := μ.interactOp i j * μ.dist.condDiff j
  have hP : jInner g (Pᴴ * P * g) = (jNormSq (P * g) : ℂ) := by
    rw [Matrix.mul_assoc, jInner_mul_right, Matrix.conjTranspose_conjTranspose, jInner_self]
  have hQ : jInner g (Qᴴ * Q * g) = (jNormSq (Q * g) : ℂ) := by
    rw [Matrix.mul_assoc, jInner_mul_right, Matrix.conjTranspose_conjTranspose, jInner_self]
  rw [re_jInner_real_smul_mul, re_jInner_add_mul, hP, hQ, Complex.ofReal_re, Complex.ofReal_re,
    Matrix.mul_assoc, Matrix.mul_assoc]

variable {μ} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}

/-- **(13) of [Ta]**: for weights `0 ≤ v ≤ w` and every joint vector `h`,
`∑_{j≠i} vⱼ ‖Aᵢⱼ h‖² ≤ d ‖h‖² + wmax b ‖h‖∞²`. -/
theorem sum_jNormSq_interactOp_le (hI : InteractionBound μ w wmax G b d) {v : ι → ℝ}
    (hv : ∀ j, 0 ≤ v j) (hvw : ∀ j, v j ≤ w j) (i : ι) (h : JVec μ.dist.Supp A) :
    ∑ j ∈ Finset.univ.erase i, v j * jNormSq (μ.interactOp i j * h)
      ≤ d * jNormSq h + wmax * b * μ.dist.infNormSq h := by
  classical
  have hd0 := hI.d_nonneg
  have hW0 := hI.wmax_nonneg
  have hvW : ∑ j ∈ Finset.univ.erase i, v j ≤ wmax :=
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hv j).trans
      (Finset.sum_le_sum fun j _ => hvw j)).trans hI.sum_weight_le
  have e1 : ∑ j ∈ Finset.univ.erase i, v j * jNormSq (μ.interactOp i j * h)
      = ∑ x : μ.dist.Supp,
        (∑ j ∈ Finset.univ.erase i, v j * (if μ.Interact i j x.1 then 1 else 0))
          * qNormSq (h x) := by
    simp only [jNormSq_interactOp_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
  have hpt : ∀ x : μ.dist.Supp,
      (∑ j ∈ Finset.univ.erase i, v j * (if μ.Interact i j x.1 then 1 else 0)) * qNormSq (h x)
        ≤ d * qNormSq (h x) + (if G x.1 then 0 else wmax * qNormSq (h x)) := by
    intro x
    have hq0 := qNormSq_nonneg (h x)
    by_cases hG : G x.1
    · simp only [hG, ite_true, add_zero]
      have hle : ∑ j ∈ Finset.univ.erase i, v j * (if μ.Interact i j x.1 then 1 else 0)
          ≤ ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hvw j)
          (by split_ifs <;> norm_num)
      exact mul_le_mul_of_nonneg_right (hle.trans (hI.interact_le i x hG)) hq0
    · simp only [hG, ite_false]
      have h1 : ∑ j ∈ Finset.univ.erase i, v j * (if μ.Interact i j x.1 then 1 else 0) ≤ wmax :=
        (Finset.sum_le_sum fun j _ => by split_ifs <;> simp [hv j]).trans hvW
      nlinarith [mul_nonneg hd0 hq0]
  have e2 : ∑ x : μ.dist.Supp, (if G x.1 then 0 else wmax * qNormSq (h x))
      = wmax * ∑ x ∈ Finset.univ.filter (fun x : μ.dist.Supp => ¬ G x.1), qNormSq (h x) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have hrare := μ.dist.sum_qNormSq_le_prob_mul_infNormSq
    (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) h
  have hb := mul_le_mul_of_nonneg_right hI.prob_le (μ.dist.infNormSq_nonneg h)
  rw [e1]
  calc _ ≤ ∑ x : μ.dist.Supp, (d * qNormSq (h x) + (if G x.1 then 0 else wmax * qNormSq (h x))) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = d * jNormSq h
          + wmax * ∑ x ∈ Finset.univ.filter (fun x : μ.dist.Supp => ¬ G x.1), qNormSq (h x) := by
        rw [Finset.sum_add_distrib, e2, ← Finset.mul_sum]
        rfl
    _ ≤ d * jNormSq h + wmax * (b * μ.dist.infNormSq h) := by
        have := mul_le_mul_of_nonneg_left (hrare.trans hb) hW0
        linarith
    _ = _ := by ring

end Interactions

/-! ## One difference: CGZ (4.29) and [Ta, Lemma 9]

The first block copies the private proof of CGZ (4.29) from the library's
`QuantumQueryComplexity.Quantum.Records.MovingDifference` (Decision D4 of the plan), so that its
intermediate estimate `jNormSq_varOp_comm_condDiff_le_sum` (the first step of [Ta, (16)]) is
available. -/

section OneDifference

variable (μ : CondBern ι)

/-- A row of a joint vector has squared norm `ρ(x)` times that of its workspace vector. -/
private lemma qNormSq_row_eq {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (f : JVec ρ.Supp A) (x : ρ.Supp) : qNormSq (f x) = ρ.mass x * qNormSq (ρ.wvec f x) := by
  classical
  conv_lhs => rw [← ρ.ofWvec_wvec f]
  rw [FinDist.ofWvec, qNormSq_smul, Complex.normSq_ofReal, Real.mul_self_sqrt (ρ.mass_nonneg x)]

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

/-- `[Dᵢ, H] = ∑_{j ≠ i} wⱼ [Dᵢ, Dⱼ]`. -/
private lemma condDiff_comm_varOp (w : ι → ℝ) (i : ι) :
    μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i
      = ∑ j ∈ Finset.univ.erase i, ((w j : ℝ) : ℂ) • μ.diffComm i j := by
  rw [Finset.sum_erase _ (by simp [CondBern.diffComm])]
  simp only [FinDist.varOp, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    CondBern.diffComm, smul_sub, ← Finset.sum_sub_distrib]

private lemma condDiff_comm_varOp_mul_apply (w : ι → ℝ) (i : ι) (g : JVec μ.dist.Supp A)
    (x : μ.dist.Supp) :
    ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g) x
      = ∑ j ∈ Finset.univ.erase i, ((w j : ℝ) : ℂ) • (μ.diffComm i j * g) x := by
  rw [condDiff_comm_varOp, Matrix.sum_mul]
  funext a
  simp [Matrix.sum_apply, Matrix.smul_mul]

/-- The pointwise form of CGZ (4.29): weighted Cauchy–Schwarz with (4.20) on `G`, and the crude
bound `‖([Dᵢ, H] g)ˣ‖ ≤ 2p wmax ‖g‖∞` off `G`. -/
private lemma qNormSq_comm_row_le (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ}
    (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G] {d : ℝ}
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) (x : μ.dist.Supp) :
    qNormSq (((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g) x)
      ≤ d * ∑ j ∈ Finset.univ.erase i, w j * qNormSq ((μ.diffComm i j * g) x)
        + (if G x.1 then 0
          else 4 * μ.p ^ 2 * wmax ^ 2 * μ.dist.infNormSq g * μ.dist.mass x) := by
  classical
  rw [condDiff_comm_varOp_mul_apply]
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

/-- `‖[B, C] g‖ = ‖[C, B] g‖`. -/
private lemma jNormSq_comm_swap {X : Type} [Fintype X] [DecidableEq X] (B C : Matrix X X ℂ)
    (g : JVec X A) : jNormSq ((B * C - C * B) * g) = jNormSq ((C * B - B * C) * g) := by
  rw [← neg_sub, Matrix.neg_mul, jNormSq_neg]

variable {μ} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}

/-- **The first step of [Ta, (16)]** (the library's private estimate behind CGZ (4.29)):
`‖[H, Dᵢ] g‖² ≤ d ∑_{j ≠ i} wⱼ ‖[Dᵢ, Dⱼ] g‖² + 4p² wmax² b ‖g‖∞²`. -/
theorem jNormSq_varOp_comm_condDiff_le_sum (hI : InteractionBound μ w wmax G b d) (i : ι)
    (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
        + 4 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g := by
  rw [jNormSq_comm_swap]
  set K := 4 * μ.p ^ 2 * wmax ^ 2 * μ.dist.infNormSq g with hK
  have hK0 : 0 ≤ K := by have := μ.dist.infNormSq_nonneg g; positivity
  have e1 : ∑ x : μ.dist.Supp,
      d * ∑ j ∈ Finset.univ.erase i, w j * qNormSq ((μ.diffComm i j * g) x)
      = d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [jNormSq, Finset.mul_sum]
  have e2 : ∑ x : μ.dist.Supp, (if G x.1 then 0 else K * μ.dist.mass x)
      = K * μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) := by
    rw [FinDist.prob, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  calc jNormSq ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g)
      ≤ ∑ x : μ.dist.Supp,
          (d * ∑ j ∈ Finset.univ.erase i, w j * qNormSq ((μ.diffComm i j * g) x)
            + (if G x.1 then 0 else K * μ.dist.mass x)) :=
        Finset.sum_le_sum fun x _ => qNormSq_comm_row_le μ w hI.weight_nonneg hI.sum_weight_le i
          G (hI.interact_le i) hI.d_nonneg g x
    _ = d * ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
          + K * μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) := by
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hI.prob_le hK0
        rw [hK] at this ⊢
        linarith

/-- **CGZ (4.29)**, [Ta, (14)] with explicit constants (the library's private
`CondBern.jNormSq_comm_le`, copied):
`‖[H, Dᵢ] g‖² ≤ (1+p)(pd)² ‖Dᵢ g‖² + (1+p) p² d E_H(g) + 16 p² wmax² b ‖g‖∞²`. -/
theorem jNormSq_varOp_comm_condDiff_le (hI : InteractionBound μ w wmax G b d) (i : ι)
    (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ (1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (μ.dist.condDiff i * g)
        + (1 + μ.p) * μ.p ^ 2 * d * energy μ.dist w g
        + 16 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g := by
  have hp0 := μ.p_pos
  have hp1 := μ.p_le_half
  have hI0 := μ.dist.infNormSq_nonneg g
  have hb0 := hI.b_nonneg
  have hwmax := hI.wmax_nonneg
  have hd0 := hI.d_nonneg
  have hdW := hI.d_le
  set c := μ.p ^ 2 * (1 + μ.p) with hc
  have hc0 : 0 ≤ c := by positivity
  set S := ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
  set T1 := ∑ j ∈ Finset.univ.erase i,
    w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
  set T2 := ∑ j ∈ Finset.univ.erase i,
    w j * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))
  set E := energy μ.dist w g
  set X := jNormSq (μ.dist.condDiff i * g)
  have hA1 := jNormSq_varOp_comm_condDiff_le_sum hI i g
  have hA2 : S ≤ c * (T1 + T2) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have := mul_le_mul_of_nonneg_left (jNormSq_diffComm_le_two μ hij g) (hI.weight_nonneg j)
    linarith
  have hA3 : T1 ≤ d * X + 4 * wmax * b * μ.dist.infNormSq g := by
    have h := sum_jNormSq_interactOp_le hI hI.weight_nonneg (fun j => le_rfl) i
      (μ.dist.condDiff i * g)
    have h4 := mul_le_mul_of_nonneg_left (μ.dist.infNormSq_condDiff_mul_le i g)
      (mul_nonneg hwmax hb0)
    linarith
  have hA4 : T2 ≤ E := by
    calc T2 ≤ ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.dist.condDiff j * g) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (jNormSq_interactOp_mul_le μ i j _) (hI.weight_nonneg j)
      _ ≤ ∑ j, w j * jNormSq (μ.dist.condDiff j * g) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun j _ _ => mul_nonneg (hI.weight_nonneg j) (jNormSq_nonneg _)
      _ = E := rfl
  have hT : T1 + T2 ≤ d * X + 4 * wmax * b * μ.dist.infNormSq g + E := by linarith
  have h1 : d * S ≤ d * (c * (d * X + 4 * wmax * b * μ.dist.infNormSq g + E)) :=
    mul_le_mul_of_nonneg_left (hA2.trans (mul_le_mul_of_nonneg_left hT hc0)) hd0
  have hdp : d * (1 + μ.p) ≤ 3 / 2 * wmax := by nlinarith
  have h2 : d * c * (4 * wmax * b * μ.dist.infNormSq g)
      ≤ 6 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g := by
    have := mul_le_mul_of_nonneg_left hdp
      (by positivity : 0 ≤ 4 * μ.p ^ 2 * wmax * b * μ.dist.infNormSq g)
    rw [hc]
    nlinarith
  have h3 : 0 ≤ μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g := by positivity
  rw [hc] at h1 h2
  nlinarith

/-- **[Ta, (14)]**, simplified by `pd ≤ 2/5`:
`‖[H, Dᵢ] g‖² ≤ ‖Dᵢ g‖²/4 + p E_H(g) + 16 p² wmax² b ‖g‖∞²`. -/
theorem jNormSq_varOp_comm_condDiff_le' (hI : InteractionBound μ w wmax G b d) (i : ι)
    (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ jNormSq (μ.dist.condDiff i * g) / 4 + μ.p * energy μ.dist w g
        + 16 * μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g := by
  have h := jNormSq_varOp_comm_condDiff_le hI i g
  have hp0 := μ.p_pos
  have hp1 := μ.p_le_half
  have hpd := hI.p_mul_d_le
  have hpd0 : 0 ≤ μ.p * d := mul_nonneg hp0.le hI.d_nonneg
  have hX := jNormSq_nonneg (μ.dist.condDiff i * g)
  have hE := energy_nonneg μ.dist hI.weight_nonneg g
  have hsq : (μ.p * d) ^ 2 ≤ (2 / 5) ^ 2 := pow_le_pow_left₀ hpd0 hpd 2
  have h1 : (1 + μ.p) * (μ.p * d) ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : (1 + μ.p) * μ.p ^ 2 * d ≤ μ.p := by
    have e : (1 + μ.p) * μ.p ^ 2 * d = μ.p * ((1 + μ.p) * (μ.p * d)) := by ring
    rw [e]
    have : (1 + μ.p) * (μ.p * d) ≤ 1 := by nlinarith
    nlinarith
  have k1 := mul_le_mul_of_nonneg_right h1 hX
  have k2 := mul_le_mul_of_nonneg_right h2 hE
  linarith

/-- **[Ta, (15)]**: `∑ᵢ wᵢ ‖[H, Dᵢ] g‖² ≤ 3 (pd)² E_H(g) + 16 p² wmax³ b ‖g‖∞²`. -/
theorem sum_jNormSq_varOp_comm_condDiff_le (hI : InteractionBound μ w wmax G b d)
    (g : JVec μ.dist.Supp A) :
    ∑ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
        - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ 3 * (μ.p * d) ^ 2 * energy μ.dist w g
        + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq g := by
  have hp0 := μ.p_pos
  have hp1 := μ.p_le_half
  have hI0 := μ.dist.infNormSq_nonneg g
  have hb0 := hI.b_nonneg
  have hwmax := hI.wmax_nonneg
  have hd0 := hI.d_nonneg
  have hdW := hI.d_le
  have hw := hI.weight_nonneg
  set c := μ.p ^ 2 * (1 + μ.p) with hc
  have hc0 : 0 ≤ c := by positivity
  set Ib := μ.dist.infNormSq g
  -- `a i j = ‖Aᵢⱼ Dᵢ g‖²`, `a' i j = ‖Aᵢⱼ Dⱼ g‖²`
  set a : ι → ι → ℝ := fun i j => jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)) with ha
  set a' : ι → ι → ℝ := fun i j => jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))
    with ha'
  set S₁ := ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * a i j
  set S₂ := ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * a' i j
  have hrow : ∀ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
      - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ d * c * (∑ j ∈ Finset.univ.erase i, w i * w j * a i j
        + ∑ j ∈ Finset.univ.erase i, w i * w j * a' i j)
        + 4 * μ.p ^ 2 * wmax ^ 2 * b * Ib * w i := by
    intro i
    have h16 := jNormSq_varOp_comm_condDiff_le_sum hI i g
    have hS : ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * g)
        ≤ c * ∑ j ∈ Finset.univ.erase i, w j * (a i j + a' i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have := mul_le_mul_of_nonneg_left (jNormSq_diffComm_le_two μ hij g) (hw j)
      simp only [ha, ha']
      linarith
    have e : ∑ j ∈ Finset.univ.erase i, w i * w j * a i j
        + ∑ j ∈ Finset.univ.erase i, w i * w j * a' i j
        = w i * ∑ j ∈ Finset.univ.erase i, w j * (a i j + a' i j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hd0) (hw i)
    have k2 := mul_le_mul_of_nonneg_left h16 (hw i)
    nlinarith
  have hsum : ∑ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
      - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ d * c * (S₁ + S₂) + 4 * μ.p ^ 2 * wmax ^ 2 * b * Ib * ∑ i, w i := by
    refine (Finset.sum_le_sum fun i _ => hrow i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
  -- the two double sums agree
  have hswap : S₂ = S₁ := by
    have := sum_sum_erase_swap (fun i j => w i * w j * a' i j)
    change ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * a' i j
      = ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * a i j
    rw [this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, ha', interactOp_comm μ j i]
    ring
  have hS₁ : S₁ ≤ d * energy μ.dist w g + 4 * wmax ^ 2 * b * Ib := by
    have hi : ∀ i, ∑ j ∈ Finset.univ.erase i, w i * w j * a i j
        ≤ w i * (d * jNormSq (μ.dist.condDiff i * g) + 4 * wmax * b * Ib) := by
      intro i
      have h := sum_jNormSq_interactOp_le hI hw (fun j => le_rfl) i (μ.dist.condDiff i * g)
      have h4 := mul_le_mul_of_nonneg_left (μ.dist.infNormSq_condDiff_mul_le i g)
        (mul_nonneg hwmax hb0)
      have e : ∑ j ∈ Finset.univ.erase i, w i * w j * a i j
          = w i * ∑ j ∈ Finset.univ.erase i, w j * a i j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by simp only [ha]; linarith) (hw i)
    calc S₁ ≤ ∑ i, w i * (d * jNormSq (μ.dist.condDiff i * g) + 4 * wmax * b * Ib) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = d * energy μ.dist w g + 4 * wmax * b * Ib * ∑ i, w i := by
          simp only [mul_add, Finset.sum_add_distrib, energy, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => by ring
          · exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ d * energy μ.dist w g + 4 * wmax ^ 2 * b * Ib := by
          have := mul_le_mul_of_nonneg_left hI.sum_weight_le
            (by positivity : 0 ≤ 4 * wmax * b * Ib)
          nlinarith
  have hE := energy_nonneg μ.dist hw g
  have hsw := hI.sum_weight_le
  rw [hswap] at hsum
  have k1 : d * c * (S₁ + S₁) ≤ d * c * (2 * (d * energy μ.dist w g + 4 * wmax ^ 2 * b * Ib)) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hd0 hc0)
  have k2 : 4 * μ.p ^ 2 * wmax ^ 2 * b * Ib * ∑ i, w i ≤ 4 * μ.p ^ 2 * wmax ^ 2 * b * Ib * wmax :=
    mul_le_mul_of_nonneg_left hsw (by positivity)
  have k3 : 2 * (1 + μ.p) * (μ.p * d) ^ 2 * energy μ.dist w g
      ≤ 3 * (μ.p * d) ^ 2 * energy μ.dist w g :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hE
  have k4 : 8 * (1 + μ.p) * μ.p ^ 2 * d * wmax ^ 2 * b * Ib
      ≤ 12 * μ.p ^ 2 * wmax ^ 3 * b * Ib := by
    have h1 : (1 + μ.p) * d ≤ 3 / 2 * wmax := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * μ.p ^ 2 * wmax ^ 2 * b * Ib)
    nlinarith
  have e1 : d * c * (2 * (d * energy μ.dist w g + 4 * wmax ^ 2 * b * Ib))
      = 2 * (1 + μ.p) * (μ.p * d) ^ 2 * energy μ.dist w g
        + 8 * (1 + μ.p) * μ.p ^ 2 * d * wmax ^ 2 * b * Ib := by rw [hc]; ring
  nlinarith

end OneDifference

/-! ## Two differences ([Ta, Lemmas 10 and 11]) -/

section TwoDifferences

/-- **[Ta, (19)]**: `[H, DⱼDᵢ] = AⱼDᵢ + AᵢDⱼ + [Dⱼ, Aᵢ]` with `Aₖ = [H, Dₖ]`, for every
distribution and all weights. -/
theorem varOp_comm_condDiff_mul_condDiff {σ : Type} [Fintype σ] [DecidableEq σ]
    (ρ : FinDist (ι → σ)) (w : ι → ℝ) (i j : ι) :
    ρ.varOp w * (ρ.condDiff j * ρ.condDiff i) - ρ.condDiff j * ρ.condDiff i * ρ.varOp w
      = (ρ.varOp w * ρ.condDiff j - ρ.condDiff j * ρ.varOp w) * ρ.condDiff i
        + (ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * ρ.condDiff j
        + (ρ.condDiff j * (ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w)
          - (ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * ρ.condDiff j) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
  {b d : ℝ}

/-- **[Ta, (18)]**: `E_H(Zⱼ g) ≤ 2p E_H(g) + 3p ‖g‖² + 2p² wmax b ‖g‖∞²` when `wⱼ ≤ 2`. -/
theorem energy_zOp_mul_le (hI : InteractionBound μ w wmax G b d) {j : ι} (hwj : w j ≤ 2)
    (g : JVec μ.dist.Supp A) :
    energy μ.dist w (zOp μ.dist j * g)
      ≤ 2 * μ.p * energy μ.dist w g + 3 * μ.p * jNormSq g
        + 2 * μ.p ^ 2 * wmax * b * μ.dist.infNormSq g := by
  have hp0 := μ.p_pos
  have hw := hI.weight_nonneg
  have hd0 := hI.d_nonneg
  have hpd := hI.p_mul_d_le
  have hN := jNormSq_nonneg g
  have hjj : w j * jNormSq (μ.dist.condDiff j * (zOp μ.dist j * g)) ≤ 2 * (μ.p * jNormSq g) :=
    mul_le_mul hwj ((μ.dist.jNormSq_condDiff_mul_le j _).trans (jNormSq_zOp_mul_le μ j g))
      (jNormSq_nonneg _) (by norm_num)
  have hk : ∀ k ∈ Finset.univ.erase j,
      w k * jNormSq (μ.dist.condDiff k * (zOp μ.dist j * g))
        ≤ 2 * μ.p * (w k * jNormSq (μ.dist.condDiff k * g))
          + 2 * μ.p ^ 2 * (w k * jNormSq (μ.interactOp j k * g)) := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have e : μ.dist.condDiff k * (zOp μ.dist j * g)
        = zOp μ.dist j * (μ.dist.condDiff k * g) + μ.diffComm k j * g := by
      rw [← condDiff_comm_zOp_of_ne μ hkj, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [e]
    have h1 := jNormSq_add_le_two (zOp μ.dist j * (μ.dist.condDiff k * g)) (μ.diffComm k j * g)
    have h2 := jNormSq_zOp_mul_le μ j (μ.dist.condDiff k * g)
    have h3 := jNormSq_diffComm_le_interactOp μ hkj g
    rw [interactOp_comm μ k j] at h3
    have h4 : jNormSq (zOp μ.dist j * (μ.dist.condDiff k * g) + μ.diffComm k j * g)
        ≤ 2 * μ.p * jNormSq (μ.dist.condDiff k * g)
          + 2 * μ.p ^ 2 * jNormSq (μ.interactOp j k * g) := by linarith
    have := mul_le_mul_of_nonneg_left h4 (hw k)
    linarith
  have hrest : ∑ k ∈ Finset.univ.erase j, w k * jNormSq (μ.dist.condDiff k * (zOp μ.dist j * g))
      ≤ 2 * μ.p * energy μ.dist w g
        + 2 * μ.p ^ 2 * (d * jNormSq g + wmax * b * μ.dist.infNormSq g) := by
    refine (Finset.sum_le_sum hk).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h13 := sum_jNormSq_interactOp_le hI hw (fun k => le_rfl) j g
    have hE : ∑ k ∈ Finset.univ.erase j, w k * jNormSq (μ.dist.condDiff k * g)
        ≤ energy μ.dist w g :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun k _ _ => mul_nonneg (hw k) (jNormSq_nonneg _)
    have k1 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * μ.p)
    have k2 := mul_le_mul_of_nonneg_left h13 (by positivity : (0 : ℝ) ≤ 2 * μ.p ^ 2)
    linarith
  have e : energy μ.dist w (zOp μ.dist j * g)
      = w j * jNormSq (μ.dist.condDiff j * (zOp μ.dist j * g))
        + ∑ k ∈ Finset.univ.erase j, w k * jNormSq (μ.dist.condDiff k * (zOp μ.dist j * g)) := by
    unfold energy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [e]
  have hpd' : 2 * μ.p ^ 2 * d * jNormSq g ≤ 4 / 5 * μ.p * jNormSq g := by
    have e2 : 2 * μ.p ^ 2 * d * jNormSq g = 2 * μ.p * jNormSq g * (μ.p * d) := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left hpd (by positivity : (0 : ℝ) ≤ 2 * μ.p * jNormSq g)
    linarith
  nlinarith

/-- `[Xⱼ, Aᵢ] = wⱼ [Xⱼ, [Dⱼ, Dᵢ]]` for `i ≠ j`, with `Aᵢ = [H, Dᵢ]`: `Xⱼ` commutes with every
`Dₖ`, `k ≠ j`. -/
theorem xOp_comm_varOp_comm (w : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    xOp μ.dist j * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
      - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * xOp μ.dist j
      = ((w j : ℝ) : ℂ) • (xOp μ.dist j * μ.diffComm j i - μ.diffComm j i * xOp μ.dist j) := by
  have hA : μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w
      = ∑ k, ((w k : ℝ) : ℂ) • μ.diffComm k i := by
    simp only [FinDist.varOp, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
      CondBern.diffComm, smul_sub, ← Finset.sum_sub_distrib]
  rw [hA, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  · intro k _ hkj
    have h1 : Commute (xOp μ.dist j) (μ.dist.condDiff k) :=
      commute_xOp_condDiff μ.dist (Ne.symm hkj)
    have h2 : Commute (xOp μ.dist j) (μ.dist.condDiff i) :=
      commute_xOp_condDiff μ.dist (Ne.symm hij)
    have h3 : Commute (xOp μ.dist j) (μ.diffComm k i) :=
      (h1.mul_right h2).sub_right (h2.mul_right h1)
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h3.eq, sub_self, smul_zero]

/-- `‖[Xⱼ, Aᵢ] g‖² ≤ 16 p² ‖g‖²` for `i ≠ j` and `0 ≤ wⱼ ≤ 2`. -/
theorem jNormSq_xOp_comm_varOp_comm_le {i j : ι} (hij : i ≠ j) (hw0 : 0 ≤ w j) (hwj : w j ≤ 2)
    (g : JVec μ.dist.Supp A) :
    jNormSq ((xOp μ.dist j
        * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
      - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        * xOp μ.dist j) * g)
      ≤ 16 * μ.p ^ 2 * jNormSq g := by
  rw [xOp_comm_varOp_comm w hij, Matrix.smul_mul, jNormSq_smul, Complex.normSq_ofReal]
  have hji : j ≠ i := hij.symm
  have h1 : jNormSq ((xOp μ.dist j * μ.diffComm j i - μ.diffComm j i * xOp μ.dist j) * g)
      ≤ 4 * μ.p ^ 2 * jNormSq g := by
    have e : (xOp μ.dist j * μ.diffComm j i - μ.diffComm j i * xOp μ.dist j) * g
        = xOp μ.dist j * (μ.diffComm j i * g) - μ.diffComm j i * (xOp μ.dist j * g) := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [e]
    have k1 := (jNormSq_xOp_mul_le μ.dist j (μ.diffComm j i * g)).trans
      (jNormSq_diffComm_le μ hji g)
    have k2 := (jNormSq_diffComm_le μ hji (xOp μ.dist j * g)).trans
      (mul_le_mul_of_nonneg_left (jNormSq_xOp_mul_le μ.dist j g) (sq_nonneg _))
    have := jNormSq_sub_le_two (xOp μ.dist j * (μ.diffComm j i * g))
      (μ.diffComm j i * (xOp μ.dist j * g))
    linarith
  have hww : w j * w j ≤ 4 := by nlinarith
  have hJ := jNormSq_nonneg ((xOp μ.dist j * μ.diffComm j i - μ.diffComm j i * xOp μ.dist j) * g)
  calc w j * w j * jNormSq ((xOp μ.dist j * μ.diffComm j i - μ.diffComm j i * xOp μ.dist j) * g)
      ≤ 4 * jNormSq ((xOp μ.dist j * μ.diffComm j i - μ.diffComm j i * xOp μ.dist j) * g) :=
        mul_le_mul_of_nonneg_right hww hJ
    _ ≤ 4 * (4 * μ.p ^ 2 * jNormSq g) := by linarith
    _ = 16 * μ.p ^ 2 * jNormSq g := by ring

/-- `‖[Zⱼ, Aᵢ] g‖²` for `i ≠ j` and `wⱼ ≤ 2` ([Ta, proof of Lemma 10]). -/
theorem jNormSq_zOp_comm_varOp_comm_le (hI : InteractionBound μ w wmax G b d) {i j : ι}
    (hij : i ≠ j) (hwj : w j ≤ 2) (g : JVec μ.dist.Supp A) :
    jNormSq ((zOp μ.dist j
        * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
      - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        * zOp μ.dist j) * g)
      ≤ 3 / 2 * μ.p * jNormSq (μ.dist.condDiff i * g) + 6 * μ.p ^ 2 * energy μ.dist w g
        + 7 * μ.p ^ 2 * jNormSq g
        + (304 * μ.p ^ 2 * wmax ^ 2 + 2 * μ.p ^ 2 * wmax) * b * μ.dist.infNormSq g := by
  have hp0 := μ.p_pos
  have hp1 := μ.p_le_half
  have hW := hI.wmax_nonneg
  have hb := hI.b_nonneg
  have hI0 := μ.dist.infNormSq_nonneg g
  have e : (zOp μ.dist j
        * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
      - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        * zOp μ.dist j) * g
      = zOp μ.dist j
          * ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
        - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
          * (zOp μ.dist j * g) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e]
  refine (jNormSq_sub_le_two _ _).trans ?_
  have hA := jNormSq_varOp_comm_condDiff_le' hI i g
  have k1 := (jNormSq_zOp_mul_le μ j
    ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)).trans
    (mul_le_mul_of_nonneg_left hA hp0.le)
  have hA' := jNormSq_varOp_comm_condDiff_le' hI i (zOp μ.dist j * g)
  have hDZ : jNormSq (μ.dist.condDiff i * (zOp μ.dist j * g))
      ≤ 2 * μ.p * jNormSq (μ.dist.condDiff i * g) + 2 * μ.p ^ 2 * jNormSq g := by
    have e2 : μ.dist.condDiff i * (zOp μ.dist j * g)
        = zOp μ.dist j * (μ.dist.condDiff i * g) + μ.diffComm i j * g := by
      rw [← condDiff_comm_zOp_of_ne μ hij, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [e2]
    have := jNormSq_add_le_two (zOp μ.dist j * (μ.dist.condDiff i * g)) (μ.diffComm i j * g)
    have k3 := jNormSq_zOp_mul_le μ j (μ.dist.condDiff i * g)
    have k4 := jNormSq_diffComm_le μ hij g
    linarith
  have k5 := mul_le_mul_of_nonneg_left (energy_zOp_mul_le hI hwj g) hp0.le
  have k6 := mul_le_mul_of_nonneg_left (infNormSq_zOp_mul_le μ j g)
    (by positivity : (0 : ℝ) ≤ 16 * μ.p ^ 2 * wmax ^ 2 * b)
  have m1 := mul_le_mul_of_nonneg_right hp1
    (by positivity : (0 : ℝ) ≤ μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g)
  have m2 := mul_le_mul_of_nonneg_right hp1
    (by positivity : (0 : ℝ) ≤ μ.p ^ 2 * wmax * b * μ.dist.infNormSq g)
  nlinarith

/-- **`‖[Dⱼ, Aᵢ] g‖²`** for `i ≠ j` and `0 ≤ wⱼ ≤ 2` ([Ta, proof of Lemma 10]), from
`Dⱼ = Zⱼ + Xⱼ`. -/
theorem jNormSq_condDiff_comm_varOp_comm_le (hI : InteractionBound μ w wmax G b d) {i j : ι}
    (hij : i ≠ j) (hwj : w j ≤ 2) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.condDiff j
        * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
      - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        * μ.dist.condDiff j) * g)
      ≤ 3 * μ.p * jNormSq (μ.dist.condDiff i * g) + 12 * μ.p ^ 2 * energy μ.dist w g
        + 46 * μ.p ^ 2 * jNormSq g
        + (608 * μ.p ^ 2 * wmax ^ 2 + 4 * μ.p ^ 2 * wmax) * b * μ.dist.infNormSq g := by
  have hDZ : μ.dist.condDiff j = zOp μ.dist j + xOp μ.dist j := by rw [zOp, sub_add_cancel]
  have e : (μ.dist.condDiff j
        * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
      - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        * μ.dist.condDiff j) * g
      = (zOp μ.dist j
          * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
          * zOp μ.dist j) * g
        + (xOp μ.dist j
          * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
          * xOp μ.dist j) * g := by
    rw [← Matrix.add_mul]
    congr 1
    conv_lhs => rw [hDZ]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [e]
  refine (jNormSq_add_le_two _ _).trans ?_
  have h1 := jNormSq_zOp_comm_varOp_comm_le hI hij hwj g
  have h2 := jNormSq_xOp_comm_varOp_comm_le (μ := μ) hij (hI.weight_nonneg j) hwj g
  linarith

/-- **[Ta, Lemma 10, (17)]** with explicit constants: for `i ≠ j` and `wⱼ ≤ 2`,
`‖[H, DⱼDᵢ] g‖² ≤ 3 ‖DⱼDᵢ g‖² + 3p (E_H(Dᵢ g) + E_H(Dⱼ g)) + 9p ‖Dᵢ g‖² + 36 p² E_H(g)
+ 140 p² ‖g‖² + 2400 p² (wmax + 1)² b ‖g‖∞²`. -/
theorem jNormSq_varOp_comm_condDiff_mul_condDiff_le (hI : InteractionBound μ w wmax G b d)
    {i j : ι} (hij : i ≠ j) (hwj : w j ≤ 2) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * (μ.dist.condDiff j * μ.dist.condDiff i)
        - μ.dist.condDiff j * μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ 3 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * g))
        + 3 * μ.p * (energy μ.dist w (μ.dist.condDiff i * g)
          + energy μ.dist w (μ.dist.condDiff j * g))
        + 9 * μ.p * jNormSq (μ.dist.condDiff i * g) + 36 * μ.p ^ 2 * energy μ.dist w g
        + 140 * μ.p ^ 2 * jNormSq g
        + 2400 * μ.p ^ 2 * (wmax + 1) ^ 2 * b * μ.dist.infNormSq g := by
  have hp0 := μ.p_pos
  have hW := hI.wmax_nonneg
  have hb := hI.b_nonneg
  have hI0 := μ.dist.infNormSq_nonneg g
  rw [varOp_comm_condDiff_mul_condDiff]
  have e : ((μ.dist.varOp w * μ.dist.condDiff j - μ.dist.condDiff j * μ.dist.varOp w)
        * μ.dist.condDiff i
      + (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        * μ.dist.condDiff j
      + (μ.dist.condDiff j
          * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
          * μ.dist.condDiff j)) * g
      = (μ.dist.varOp w * μ.dist.condDiff j - μ.dist.condDiff j * μ.dist.varOp w)
          * (μ.dist.condDiff i * g)
        + (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
          * (μ.dist.condDiff j * g)
        + (μ.dist.condDiff j
            * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
          - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
            * μ.dist.condDiff j) * g := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e]
  refine (jNormSq_add_add_le_three _ _ _).trans ?_
  have hT1 := jNormSq_varOp_comm_condDiff_le' hI j (μ.dist.condDiff i * g)
  have hT2 := jNormSq_varOp_comm_condDiff_le' hI i (μ.dist.condDiff j * g)
  have hT3 := jNormSq_condDiff_comm_varOp_comm_le hI hij hwj g
  have k1 := mul_le_mul_of_nonneg_left (μ.dist.infNormSq_condDiff_mul_le i g)
    (by positivity : (0 : ℝ) ≤ 16 * μ.p ^ 2 * wmax ^ 2 * b)
  have k2 := mul_le_mul_of_nonneg_left (μ.dist.infNormSq_condDiff_mul_le j g)
    (by positivity : (0 : ℝ) ≤ 16 * μ.p ^ 2 * wmax ^ 2 * b)
  have hswap : jNormSq (μ.dist.condDiff i * (μ.dist.condDiff j * g))
      ≤ 2 * jNormSq (μ.dist.condDiff j * (μ.dist.condDiff i * g)) + 2 * μ.p ^ 2 * jNormSq g := by
    have e3 : μ.dist.condDiff i * (μ.dist.condDiff j * g)
        = μ.dist.condDiff j * (μ.dist.condDiff i * g) + μ.diffComm i j * g := by
      unfold CondBern.diffComm
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      abel
    rw [e3]
    have := jNormSq_add_le_two (μ.dist.condDiff j * (μ.dist.condDiff i * g)) (μ.diffComm i j * g)
    have := jNormSq_diffComm_le μ hij g
    linarith
  have hX2 := jNormSq_nonneg (μ.dist.condDiff j * (μ.dist.condDiff i * g))
  have m0 : (0 : ℝ) ≤ μ.p ^ 2 * jNormSq g := by have := jNormSq_nonneg g; positivity
  have m1 : (0 : ℝ) ≤ μ.p ^ 2 * wmax ^ 2 * b * μ.dist.infNormSq g := by positivity
  have m2 : (0 : ℝ) ≤ μ.p ^ 2 * wmax * b * μ.dist.infNormSq g := by positivity
  have m3 : (0 : ℝ) ≤ μ.p ^ 2 * b * μ.dist.infNormSq g := by positivity
  nlinarith

/-- **[Ta, Lemma 11, (20)]**: `‖[Dⱼ, [Dᵢ, Kₑ]]‖ ≤ 4 p^{3/2}` for pairwise distinct `e, i, j`,
with `Kₑ = [Dₑ, Qₑ]` (`FinDist.recordComm`). -/
theorem condDiff_comm_condDiff_comm_recordComm_sq_le {e i j : ι} (hie : i ≠ e) (hje : j ≠ e)
    (hji : j ≠ i) :
    (μ.dist.condDiff j * (μ.dist.condDiff i * μ.dist.recordComm e
          - μ.dist.recordComm e * μ.dist.condDiff i)
        - (μ.dist.condDiff i * μ.dist.recordComm e - μ.dist.recordComm e * μ.dist.condDiff i)
          * μ.dist.condDiff j)ᴴ
      * (μ.dist.condDiff j * (μ.dist.condDiff i * μ.dist.recordComm e
          - μ.dist.recordComm e * μ.dist.condDiff i)
        - (μ.dist.condDiff i * μ.dist.recordComm e - μ.dist.recordComm e * μ.dist.condDiff i)
          * μ.dist.condDiff j)
      ≤ ((16 * μ.p ^ 3 : ℝ) : ℂ) • (1 : Matrix μ.dist.Supp μ.dist.Supp ℂ) := by
  have hMM := μ.condDiff_comm_recordComm_sq_le hie
  set M := μ.dist.condDiff i * μ.dist.recordComm e - μ.dist.recordComm e * μ.dist.condDiff i
    with hMdef
  have hXi : Commute (xOp μ.dist j) (μ.dist.condDiff i) := commute_xOp_condDiff μ.dist hji
  have hXe : Commute (xOp μ.dist j) (μ.dist.condDiff e) := commute_xOp_condDiff μ.dist hje
  have hXQ : Commute (xOp μ.dist j) (μ.dist.phaseOp e) := commute_xOp_phaseOp μ.dist j e
  have hXK : Commute (xOp μ.dist j) (μ.dist.recordComm e) :=
    (hXe.mul_right hXQ).sub_right (hXQ.mul_right hXe)
  have hXM : Commute (xOp μ.dist j) M := (hXi.mul_right hXK).sub_right (hXK.mul_right hXi)
  have hDZ : μ.dist.condDiff j = zOp μ.dist j + xOp μ.dist j := by rw [zOp, sub_add_cancel]
  have e1 : μ.dist.condDiff j * M - M * μ.dist.condDiff j
      = zOp μ.dist j * M - M * zOp μ.dist j := by
    rw [hDZ, Matrix.add_mul, Matrix.mul_add, hXM.eq]
    abel
  rw [e1]
  set Z := zOp μ.dist j
  have hZZ : Zᴴ * Z ≤ ((μ.p : ℝ) : ℂ) • 1 := zOp_sq_le μ j
  have hp := μ.p_pos.le
  have ha : (Z * M)ᴴ * (Z * M) ≤ ((4 * μ.p ^ 3 : ℝ) : ℂ) • 1 := by
    calc (Z * M)ᴴ * (Z * M) = Mᴴ * (Zᴴ * Z) * M := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ ≤ Mᴴ * (((μ.p : ℝ) : ℂ) • 1) * M := conj_le_conj hZZ M
      _ = ((μ.p : ℝ) : ℂ) • (Mᴴ * M) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ ≤ ((μ.p : ℝ) : ℂ) • (((4 * μ.p ^ 2 : ℝ) : ℂ) • 1) := real_smul_le_smul hMM hp
      _ = ((4 * μ.p ^ 3 : ℝ) : ℂ) • 1 := by
          rw [smul_smul]
          congr 1
          push_cast
          ring
  have hb : (M * Z)ᴴ * (M * Z) ≤ ((4 * μ.p ^ 3 : ℝ) : ℂ) • 1 := by
    calc (M * Z)ᴴ * (M * Z) = Zᴴ * (Mᴴ * M) * Z := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ ≤ Zᴴ * (((4 * μ.p ^ 2 : ℝ) : ℂ) • 1) * Z := conj_le_conj hMM Z
      _ = ((4 * μ.p ^ 2 : ℝ) : ℂ) • (Zᴴ * Z) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ ≤ ((4 * μ.p ^ 2 : ℝ) : ℂ) • (((μ.p : ℝ) : ℂ) • 1) :=
          real_smul_le_smul hZZ (by positivity)
      _ = ((4 * μ.p ^ 3 : ℝ) : ℂ) • 1 := by
          rw [smul_smul]
          congr 1
          push_cast
          ring
  calc _ ≤ ((2 : ℝ) : ℂ) • ((Z * M)ᴴ * (Z * M)) + ((2 : ℝ) : ℂ) • ((M * Z)ᴴ * (M * Z)) :=
        sub_sq_le_two_smul _ _
    _ ≤ ((2 : ℝ) : ℂ) • (((4 * μ.p ^ 3 : ℝ) : ℂ) • 1)
          + ((2 : ℝ) : ℂ) • (((4 * μ.p ^ 3 : ℝ) : ℂ) • 1) :=
        add_le_add (real_smul_le_smul ha (by norm_num)) (real_smul_le_smul hb (by norm_num))
    _ = _ := by
        rw [smul_smul, ← add_smul]
        congr 1
        push_cast
        ring

end TwoDifferences

/-! ## Partial sums of the stars ([Ta, Lemma 13]) -/

section PartialSums

section Helpers2

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `‖f + g‖² = ‖f‖² + ‖g‖² + 2 Re⟨f, g⟩`. -/
theorem jNormSq_add_eq (f g : JVec X A) :
    jNormSq (f + g) = jNormSq f + jNormSq g + 2 * (jInner f g).re := by
  classical
  unfold jNormSq jInner
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => qNormSq_add (f x) (g x)

private lemma re_jInner_neg_mul (B : Matrix X X ℂ) (g : JVec X A) :
    (jInner g (-B * g)).re = -(jInner g (B * g)).re := by
  rw [jInner_eq_trace, jInner_eq_trace, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg,
    Complex.neg_re]

end Helpers2

/-- `Re⟨g, DₖD_m g⟩ = Re⟨g, D_mDₖ g⟩`. -/
private lemma re_jInner_condDiff_mul_condDiff_comm {σ : Type} [Fintype σ] [DecidableEq σ]
    (ρ : FinDist (ι → σ)) (k m : ι) (g : JVec ρ.Supp A) :
    (jInner g (ρ.condDiff k * ρ.condDiff m * g)).re
      = (jInner g (ρ.condDiff m * ρ.condDiff k * g)).re := by
  have hk := (ρ.condDiff_isHermitian k).eq
  have hm := (ρ.condDiff_isHermitian m).eq
  have h : jInner g (ρ.condDiff m * ρ.condDiff k * g)
      = star (jInner g (ρ.condDiff k * ρ.condDiff m * g)) := by
    rw [jInner_eq_trace, jInner_eq_trace, ← Matrix.trace_conjTranspose]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hk, hm,
      Matrix.mul_assoc]
  rw [h, Complex.star_def, Complex.conj_re]

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
  {b d : ℝ}

/-- `⟨g, Aₖₘ D_l g⟩ = ‖Aₖₘ D_l g‖²` when `Aₖₘ` commutes with `D_l`. -/
private lemma jInner_interactOp_mul_condDiff_mul {k m l : ι}
    (hc : Commute (μ.interactOp k m) (μ.dist.condDiff l)) (g : JVec μ.dist.Supp A) :
    jInner g (μ.interactOp k m * μ.dist.condDiff l * g)
      = (jNormSq (μ.interactOp k m * (μ.dist.condDiff l * g)) : ℂ) := by
  set P := μ.interactOp k m * μ.dist.condDiff l with hP
  have hPP : Pᴴ * P = P := by
    rw [hP, conjTranspose_mul, (μ.dist.condDiff_isHermitian l).eq,
      (μ.interactOp_isHermitian k m).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (μ.interactOp k m), μ.interactOp_mul_self, ← Matrix.mul_assoc,
      ← hc.eq, Matrix.mul_assoc, μ.dist.condDiff_mul_self]
  calc jInner g (P * g) = jInner g (Pᴴ * (P * g)) := by rw [← Matrix.mul_assoc, hPP]
    _ = jInner (P * g) (P * g) := by rw [jInner_mul_right Pᴴ g (P * g), conjTranspose_conjTranspose]
    _ = _ := by rw [jInner_self, hP, Matrix.mul_assoc]

/-- The weighted sum of interaction terms for weights `0 ≤ u, v ≤ w`:
`∑ₖ ∑_{m ≠ k} uₖ v_m ‖Aₖₘ Dₖ g‖² ≤ d E_H(g) + 4 wmax² b ‖g‖∞²`, by (13). -/
private lemma sum_sum_interactOp_condDiff_le (hI : InteractionBound μ w wmax G b d)
    {u v : ι → ℝ} (hu0 : ∀ k, 0 ≤ u k) (huw : ∀ k, u k ≤ w k) (hv0 : ∀ k, 0 ≤ v k)
    (hvw : ∀ k, v k ≤ w k) (g : JVec μ.dist.Supp A) :
    ∑ k, ∑ m ∈ Finset.univ.erase k,
        u k * v m * jNormSq (μ.interactOp k m * (μ.dist.condDiff k * g))
      ≤ d * energy μ.dist w g + 4 * wmax ^ 2 * b * μ.dist.infNormSq g := by
  have hW := hI.wmax_nonneg
  have hb := hI.b_nonneg
  have hI0 := μ.dist.infNormSq_nonneg g
  have hd0 := hI.d_nonneg
  have hk : ∀ k, ∑ m ∈ Finset.univ.erase k,
        u k * v m * jNormSq (μ.interactOp k m * (μ.dist.condDiff k * g))
      ≤ u k * (d * jNormSq (μ.dist.condDiff k * g))
        + 4 * wmax * b * μ.dist.infNormSq g * u k := by
    intro k
    have h := sum_jNormSq_interactOp_le hI hv0 hvw k (μ.dist.condDiff k * g)
    have h4 := mul_le_mul_of_nonneg_left (μ.dist.infNormSq_condDiff_mul_le k g)
      (mul_nonneg hW hb)
    have e : ∑ m ∈ Finset.univ.erase k,
          u k * v m * jNormSq (μ.interactOp k m * (μ.dist.condDiff k * g))
        = u k * ∑ m ∈ Finset.univ.erase k,
          v m * jNormSq (μ.interactOp k m * (μ.dist.condDiff k * g)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    have h5 : ∑ m ∈ Finset.univ.erase k,
          v m * jNormSq (μ.interactOp k m * (μ.dist.condDiff k * g))
        ≤ d * jNormSq (μ.dist.condDiff k * g) + 4 * wmax * b * μ.dist.infNormSq g := by
      linarith
    have := mul_le_mul_of_nonneg_left h5 (hu0 k)
    linarith
  calc _ ≤ ∑ k, (u k * (d * jNormSq (μ.dist.condDiff k * g))
          + 4 * wmax * b * μ.dist.infNormSq g * u k) := Finset.sum_le_sum fun k _ => hk k
    _ = d * energy μ.dist u g + 4 * wmax * b * μ.dist.infNormSq g * ∑ k, u k := by
        simp only [energy, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ d * energy μ.dist w g + 4 * wmax * b * μ.dist.infNormSq g * wmax := by
        have h1 := mul_le_mul_of_nonneg_left (energy_mono μ.dist huw g) hd0
        have h2 : ∑ k, u k ≤ wmax := (Finset.sum_le_sum fun k _ => huw k).trans hI.sum_weight_le
        have h3 := mul_le_mul_of_nonneg_left h2
          (by positivity : (0 : ℝ) ≤ 4 * wmax * b * μ.dist.infNormSq g)
        linarith
    _ = _ := by ring

/-- **[Ta, Lemma 13, (25)]**: for weights `0 ≤ l ≤ w`, the partial sum `H_l = ∑ⱼ lⱼ Dⱼ` obeys
`‖H_l g‖² ≤ ‖H g‖² + 2pd E_H(g) + 8p wmax² b ‖g‖∞²`, by (4.19) and (13). -/
theorem jNormSq_varOp_partial_le (hI : InteractionBound μ w wmax G b d) {l : ι → ℝ}
    (hl0 : ∀ k, 0 ≤ l k) (hlw : ∀ k, l k ≤ w k) (g : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.varOp l * g)
      ≤ jNormSq (μ.dist.varOp w * g) + 2 * μ.p * d * energy μ.dist w g
        + 8 * μ.p * wmax ^ 2 * b * μ.dist.infNormSq g := by
  classical
  have hp0 := μ.p_pos
  have hr0 : ∀ k, 0 ≤ w k - l k := fun k => sub_nonneg.mpr (hlw k)
  have hrw : ∀ k, w k - l k ≤ w k := fun k => by linarith [hl0 k]
  have hsplit : μ.dist.varOp w = μ.dist.varOp l + μ.dist.varOp (fun k => w k - l k) := by
    unfold FinDist.varOp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]
    congr 1
    push_cast
    ring
  have hL : (μ.dist.varOp l)ᴴ = μ.dist.varOp l :=
    (FinDist.varOp_posSemidef (ρ := μ.dist) hl0).isHermitian.eq
  have hexp : jNormSq (μ.dist.varOp w * g)
      = jNormSq (μ.dist.varOp l * g) + jNormSq (μ.dist.varOp (fun k => w k - l k) * g)
        + 2 * (jInner (μ.dist.varOp l * g) (μ.dist.varOp (fun k => w k - l k) * g)).re := by
    rw [hsplit, Matrix.add_mul, jNormSq_add_eq]
  -- the cross term as a double sum
  have hcross : (jInner (μ.dist.varOp l * g) (μ.dist.varOp (fun k => w k - l k) * g)).re
      = ∑ k, ∑ m, l k * (w m - l m)
          * (jInner g (μ.dist.condDiff k * μ.dist.condDiff m * g)).re := by
    have h1 : jInner (μ.dist.varOp l * g) (μ.dist.varOp (fun k => w k - l k) * g)
        = jInner g ((μ.dist.varOp l * μ.dist.varOp (fun k => w k - l k)) * g) := by
      rw [Matrix.mul_assoc, jInner_mul_right (μ.dist.varOp l) g, hL]
    have h2 : μ.dist.varOp l * μ.dist.varOp (fun k => w k - l k)
        = ∑ k, ∑ m, ((l k * (w m - l m) : ℝ) : ℂ)
          • (μ.dist.condDiff k * μ.dist.condDiff m) := by
      unfold FinDist.varOp
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul]
    rw [h1, h2, re_jInner_sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [re_jInner_sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [re_jInner_real_smul_mul]
  -- diagonal terms are nonnegative, off-diagonal ones are bounded by (4.19)
  have hdiag : ∀ k, 0 ≤ (jInner g (μ.dist.condDiff k * μ.dist.condDiff k * g)).re := by
    intro k
    rw [μ.dist.condDiff_mul_self, μ.dist.jInner_condDiff_mul, Complex.ofReal_re]
    exact jNormSq_nonneg _
  have hoff : ∀ k m, k ≠ m →
      -(μ.p / 2) * (jNormSq (μ.interactOp k m * (μ.dist.condDiff k * g))
        + jNormSq (μ.interactOp k m * (μ.dist.condDiff m * g)))
      ≤ (jInner g (μ.dist.condDiff k * μ.dist.condDiff m * g)).re := by
    intro k m hkm
    have h := jInner_le_of_le (μ.anticomm_ge hkm) g
    rw [re_jInner_neg_mul, re_jInner_real_smul_mul, Matrix.mul_add, re_jInner_add_mul,
      re_jInner_add_mul, ← re_jInner_condDiff_mul_condDiff_comm μ.dist k m g,
      jInner_interactOp_mul_condDiff_mul (μ.commute_interactOp_condDiff_left k m),
      jInner_interactOp_mul_condDiff_mul (μ.commute_interactOp_condDiff_right k m),
      Complex.ofReal_re, Complex.ofReal_re] at h
    linarith
  have hrow : ∀ k,
      -(μ.p / 2) * (∑ m ∈ Finset.univ.erase k,
          l k * (w m - l m) * jNormSq (μ.interactOp k m * (μ.dist.condDiff k * g))
        + ∑ m ∈ Finset.univ.erase k,
          l k * (w m - l m) * jNormSq (μ.interactOp k m * (μ.dist.condDiff m * g)))
      ≤ ∑ m, l k * (w m - l m) * (jInner g (μ.dist.condDiff k * μ.dist.condDiff m * g)).re := by
    intro k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hkk := mul_nonneg (mul_nonneg (hl0 k) (hr0 k)) (hdiag k)
    have h1 := Finset.sum_le_sum fun m (hm : m ∈ Finset.univ.erase k) =>
      mul_le_mul_of_nonneg_left (hoff k m (Finset.ne_of_mem_erase hm).symm)
        (mul_nonneg (hl0 k) (hr0 m))
    have e : ∑ m ∈ Finset.univ.erase k, l k * (w m - l m)
          * (-(μ.p / 2) * (jNormSq (μ.interactOp k m * (μ.dist.condDiff k * g))
            + jNormSq (μ.interactOp k m * (μ.dist.condDiff m * g))))
        = -(μ.p / 2) * (∑ m ∈ Finset.univ.erase k,
            l k * (w m - l m) * jNormSq (μ.interactOp k m * (μ.dist.condDiff k * g))
          + ∑ m ∈ Finset.univ.erase k,
            l k * (w m - l m) * jNormSq (μ.interactOp k m * (μ.dist.condDiff m * g))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hrow k
  rw [← hcross, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  -- the two interaction sums
  have hSa := sum_sum_interactOp_condDiff_le hI hl0 hlw hr0 hrw g
  have hSb' := sum_sum_interactOp_condDiff_le hI hr0 hrw hl0 hlw g
  have hswap := sum_sum_erase_swap
    (fun k m => l k * (w m - l m) * jNormSq (μ.interactOp k m * (μ.dist.condDiff m * g)))
  have hSb : ∑ k, ∑ m ∈ Finset.univ.erase k,
        l k * (w m - l m) * jNormSq (μ.interactOp k m * (μ.dist.condDiff m * g))
      ≤ d * energy μ.dist w g + 4 * wmax ^ 2 * b * μ.dist.infNormSq g := by
    rw [hswap]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_)
      hSb'
    rw [interactOp_comm μ m k]
    ring
  have hRg := jNormSq_nonneg (μ.dist.varOp (fun k => w k - l k) * g)
  have k1 := mul_le_mul_of_nonneg_left (add_le_add hSa hSb) (by positivity : (0 : ℝ) ≤ μ.p / 2)
  nlinarith

end PartialSums

end QuantumQueryProblems.FourCycle.Quadratic
