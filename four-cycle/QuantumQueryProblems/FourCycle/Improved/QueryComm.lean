import QuantumQueryProblems.FourCycle.Improved.CommTwo
import QuantumQueryComplexity.Quantum.Records.PhaseCommutator

/-!
# The query-phase commutators (manuscript §5, Lemma lem:K)

The comparison argument must move conditional differences past the phase query `Q_e`
(diagonal multiplication by `(−1)^{x_e}`). The query commutator is
`K_e = [D_e, Q_e]` (the library's `FinDist.recordComm`). Lemma lem:K states, for pairwise
distinct slots `e, i, j`,

* `‖K_e‖_op ≤ 2√p` (library `CondBern.recordComm_sq_le`),
* `‖[D_i, K_e]‖_op ≤ 2p` (library `CondBern.condDiff_comm_recordComm_sq_le`),
* `‖[D_j, [D_i, K_e]]‖_op ≤ 4p^{3/2}` (proved in this file).

This file packages the first two in squared-norm form for joint vectors on every finite
workspace and proves the third one: since the bit multiplication `X_j` commutes with
`D_i`, `D_e` and `Q_e` whenever `j` is distinct from `i` and `e`, the outer commutator
`[D_j, [D_i, K_e]]` equals `[Z_j, [D_i, K_e]]`, and the corrected difference `Z_j`
(`‖Z_j h‖² ≤ p‖h‖²`) combines with the operator bound `‖[D_i, K_e] h‖² ≤ 4p²‖h‖²` to give

  `‖[D_j, [D_i, K_e]] g‖² ≤ 16 p³ ‖g‖²`.

The constants are uniform in the structure and the workspace.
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

/-! ## Norm forms of the two library bounds -/

/-- **lem:K, first bound (squared norm form)**: `‖K_e g‖² ≤ 4p ‖g‖²` on every finite
workspace, directly from the operator inequality `CondBern.recordComm_sq_le`. -/
theorem jNormSq_recordComm_mul_le (μ : CondBern ι) (e : ι) (g : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.recordComm e * g) ≤ 4 * μ.p * jNormSq g :=
  jNormSq_mul_le_smul (μ.recordComm_sq_le e) g

/-- **lem:K, second bound (squared norm form)**: for `i ≠ e`,
`‖[D_i, K_e] g‖² ≤ 4p² ‖g‖²` on every finite workspace, directly from the operator
inequality `CondBern.condDiff_comm_recordComm_sq_le`. -/
theorem jNormSq_condDiff_comm_recordComm_le (μ : CondBern ι) {i e : ι} (hie : i ≠ e)
    (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.condDiff i * μ.dist.recordComm e
      - μ.dist.recordComm e * μ.dist.condDiff i) * g) ≤ 4 * μ.p ^ 2 * jNormSq g :=
  jNormSq_mul_le_smul (μ.condDiff_comm_recordComm_sq_le hie) g

/-! ## The bit multiplication commutes with the query phase

The diagonal operators `X_j` (multiplication by the bit `x_j`) and `Q_e` (multiplication by
the phase `(−1)^{x_e}`) commute, and `X_j` also commutes with `D_e` for `j ≠ e`
(`condDiff_bitMul_comm`). Hence `X_j` commutes with `K_e` and with `[D_i, K_e]` whenever
`j` is distinct from `e` and `i`. -/

/-- The two diagonal operators `X_j` and `Q_e` commute. -/
private lemma bitMul_comm_phaseOp (μ : CondBern ι) (j e : ι) :
    bitMul μ j * μ.dist.phaseOp e = μ.dist.phaseOp e * bitMul μ j := by
  unfold bitMul FinDist.phaseOp FinDist.coordDiag
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

/-- `X_j` commutes with the query commutator `K_e` for `j ≠ e`. -/
theorem bitMul_comm_recordComm (μ : CondBern ι) {j e : ι} (hje : j ≠ e) :
    bitMul μ j * μ.dist.recordComm e = μ.dist.recordComm e * bitMul μ j := by
  have hD : Commute (bitMul μ j) (μ.dist.condDiff e) := by
    unfold Commute SemiconjBy
    exact (condDiff_bitMul_comm μ (Ne.symm hje)).symm
  have hQ : Commute (bitMul μ j) (μ.dist.phaseOp e) := by
    unfold Commute SemiconjBy
    exact bitMul_comm_phaseOp μ j e
  exact (Commute.sub_right (hD.mul_right hQ) (hQ.mul_right hD)).eq

/-- `X_j` commutes with `[D_i, K_e]` whenever `j` is distinct from `i` and `e`. -/
private lemma bitMul_comm_condDiff_comm_recordComm (μ : CondBern ι) {i j e : ι}
    (hji : j ≠ i) (hje : j ≠ e) :
    bitMul μ j * (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i)
      = (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * bitMul μ j := by
  have hDi : Commute (bitMul μ j) (μ.dist.condDiff i) := by
    unfold Commute SemiconjBy
    exact (condDiff_bitMul_comm μ (Ne.symm hji)).symm
  have hK : Commute (bitMul μ j) (μ.dist.recordComm e) := by
    unfold Commute SemiconjBy
    exact bitMul_comm_recordComm μ hje
  exact (Commute.sub_right (hDi.mul_right hK) (hK.mul_right hDi)).eq

/-! ## The third bound -/

/-- The pointwise parallelogram bound (private copy). -/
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

/-- `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²` (private copy). -/
private lemma jNormSq_add_le_two'' (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qNormSq_add_le_two'' (f x) (g x)

/-- Negation preserves the squared norm (private copy). -/
private lemma jNormSq_neg_eq' (f : JVec ι A) : jNormSq (-f) = jNormSq f := by
  unfold jNormSq
  exact Finset.sum_congr rfl fun x _ => by
    simp [qNormSq, Complex.normSq_neg]

/-- `‖f − g‖² ≤ 2‖f‖² + 2‖g‖²` (private copy). -/
private lemma jNormSq_sub_le_two'' (f g : JVec ι A) :
    jNormSq (f - g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h1 := jNormSq_add_le_two'' f (-g)
  rw [jNormSq_neg_eq'] at h1
  rwa [sub_eq_add_neg]

/-- If `C` commutes with `M`, then `[D, M] = [D − C, M]`: subtracting a commuting operator
from the outer slot does not change the commutator. A pure ring fact. -/
private lemma comm_sub_comm_eq {X : Type} [Fintype X] [DecidableEq X]
    (D M C : Matrix X X ℂ) (h : C * M = M * C) :
    D * M - M * D = (D - C) * M - M * (D - C) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, h]
  abel

/-- **lem:K, third bound (squared norm form)**: for pairwise distinct `i`, `j`, `e`,
`‖[D_j, [D_i, K_e]] g‖² ≤ 16 p³ ‖g‖²` on every finite workspace. Since `X_j` commutes with
`[D_i, K_e]`, the outer commutator equals `[Z_j, [D_i, K_e]]`; the parallelogram identity
and the two contractions `‖Z_j h‖² ≤ p‖h‖²`, `‖[D_i, K_e] h‖² ≤ 4p²‖h‖²` give the bound. -/
theorem jNormSq_condDiff_comm_recordComm_comm_le (μ : CondBern ι) {i j e : ι}
    (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.condDiff j * (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i)
      - (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * μ.dist.condDiff j) * g)
      ≤ 16 * μ.p ^ 3 * jNormSq g := by
  have hMle : ∀ h : JVec μ.dist.Supp A,
      jNormSq ((μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * h) ≤ 4 * μ.p ^ 2 * jNormSq h :=
    fun h => jNormSq_condDiff_comm_recordComm_le μ hie h
  have hcommX : bitMul μ j * (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i)
      = (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * bitMul μ j :=
    bitMul_comm_condDiff_comm_recordComm μ (Ne.symm hij) hje
  have hid : μ.dist.condDiff j * (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i)
      - (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * μ.dist.condDiff j
      = zOp μ j * (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i)
      - (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * zOp μ j :=
    comm_sub_comm_eq _ _ _ hcommX
  have happly : (μ.dist.condDiff j * (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i)
      - (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * μ.dist.condDiff j) * g
      = zOp μ j * ((μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * g)
      - (μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * (zOp μ j * g) := by
    rw [hid, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have h1 : jNormSq (zOp μ j * ((μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * g))
      ≤ μ.p * (4 * μ.p ^ 2 * jNormSq g) :=
    (jNormSq_zOp_mul_le μ j ((μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * g)).trans
      (mul_le_mul_of_nonneg_left (hMle g) μ.p_pos.le)
  have h2 : jNormSq ((μ.dist.condDiff i * μ.dist.recordComm e
        - μ.dist.recordComm e * μ.dist.condDiff i) * (zOp μ j * g))
      ≤ 4 * μ.p ^ 2 * (μ.p * jNormSq g) :=
    (hMle (zOp μ j * g)).trans
      (mul_le_mul_of_nonneg_left (jNormSq_zOp_mul_le μ j g) (by positivity))
  rw [happly]
  have hpar := jNormSq_sub_le_two''
    (zOp μ j * ((μ.dist.condDiff i * μ.dist.recordComm e
      - μ.dist.recordComm e * μ.dist.condDiff i) * g))
    ((μ.dist.condDiff i * μ.dist.recordComm e
      - μ.dist.recordComm e * μ.dist.condDiff i) * (zOp μ j * g))
  calc jNormSq (zOp μ j * ((μ.dist.condDiff i * μ.dist.recordComm e
          - μ.dist.recordComm e * μ.dist.condDiff i) * g)
        - (μ.dist.condDiff i * μ.dist.recordComm e
          - μ.dist.recordComm e * μ.dist.condDiff i) * (zOp μ j * g))
      ≤ 2 * jNormSq (zOp μ j * ((μ.dist.condDiff i * μ.dist.recordComm e
          - μ.dist.recordComm e * μ.dist.condDiff i) * g))
          + 2 * jNormSq ((μ.dist.condDiff i * μ.dist.recordComm e
          - μ.dist.recordComm e * μ.dist.condDiff i) * (zOp μ j * g)) := hpar
    _ ≤ 2 * (μ.p * (4 * μ.p ^ 2 * jNormSq g))
          + 2 * (4 * μ.p ^ 2 * (μ.p * jNormSq g)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = 16 * μ.p ^ 3 * jNormSq g := by ring

end QuantumQueryProblems.FourCycle.Improved
