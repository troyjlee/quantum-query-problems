import QuantumQueryProblems.GraphCollision.Lower.Tree.Untouched

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Exact transfer of a point query with exposed coordinates held fixed
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

variable {u : A}

theorem point_read_eq (ha : ¬ D.Hit u e.1.2) :
    D.readOp (.inl u) e = D.negMarks.P (.inl u) := by
  ext x y
  simp [readOp,negMarks,physical,bitDiag,posRead,ha]

theorem partial_transfer (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : ¬ D.Hit u e.1.2) :
    let V := D.partialCorrection (D.Touched u) p r s e
    let U := D.positiveMat p r s e
    let P := D.negMarks.P (.inl u)
    V * Uᵀ * (P * U) = P * V := by
  let V := D.partialCorrection (D.Touched u) p r s e
  let U := D.positiveMat p r s e
  let P := D.negMarks.P (.inl u)
  have hu : Uᵀ * U = 1 := D.positiveMat_iso hp hp' hr hr' hs hs' e
  have hv : V * Uᵀ * U = V := by rw [Matrix.mul_assoc,hu,Matrix.mul_one]
  ext x j
  let c := insertion r s e.1.2 (D.relaxed u e j) x
  let x' := reset (D.relaxed u e j) x
  let ev := fun y => (LinearMap.proj y : (StringIdx A X Y → ℝ) →ₗ[ℝ] ℝ)
  let M := LinearMap.ker ((ev x).comp (Matrix.mulVecLin (V * Uᵀ)) - c • ev x')
  have hx (i : D.Row e) (he : ∀ a, a ≠ u → i.1.1 a = j.1.1 a) :
      (fun y => U y i) ∈ M := by
    change (V * Uᵀ * U) x i - c * U x' i = 0
    rw [hv,sub_eq_zero]
    unfold V
    rw [D.partial_column,D.relaxed_eq he]
  have hm : (fun y => (P * U) y j) ∈ M := by
    unfold P
    rw [← D.point_read_eq ha]
    exact D.query_point_mem hp hp' hr hr' hs hs' j u ha fun _ _ _ i he _ => hx i he
  change (V * Uᵀ * (P * U)) x j - c * (P * U) x' j = 0 at hm
  change (V * Uᵀ * (P * U)) x j = (P * V) x j
  rw [sub_eq_zero] at hm
  rw [hm]
  have hread : D.negRead (raw x') (.inl u) = D.negRead (raw x) (.inl u) :=
    D.reset_read ha j x
  change c * (D.negMarks.P (.inl u) * U) x' j = (D.negMarks.P (.inl u) * V) x j
  have hcol : V x j = c * U x' j := D.partial_column p r s u e j x
  simp only [negMarks,physical,bitDiag,diagonal_mul,hread,hcol,mul_left_comm]

theorem partial_intertwine (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : ¬ D.Hit u e.1.2) :
    let V := D.partialCorrection (D.Touched u) p r s e
    let U := D.positiveMat p r s e
    let P := D.negMarks.P (.inl u)
    Uᵀ * P * U * Vᵀ = Vᵀ * P := by
  have he := congrArg Matrix.transpose (D.partial_transfer hp hp' hr hr' hs hs' ha)
  simpa only [transpose_mul,transpose_transpose,D.negMarks.symm,Matrix.mul_assoc] using he

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
