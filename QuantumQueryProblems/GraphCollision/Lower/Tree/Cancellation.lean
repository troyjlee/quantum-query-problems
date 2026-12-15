import QuantumQueryProblems.GraphCollision.Lower.Tree.ResidualEnergy

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# The fixed-label cancellation and its consequence for point queries

The common basis keeps the planted path and the label's value, with no
further reference to a particular incident point. The cost of the residual
at one common-basis coordinate is bounded by summing the design codegrees.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

theorem label_edge_sum (y : Path X × Y) (f : A → ℝ) :
    (∑ e : D.edges, if e.1.2 = y then f e.1.1 else 0) = ∑ a ∈ D.points y, f a := by
  rw [← sum_filter]
  apply sum_bij (fun e _ => e.1.1)
  · intro e he
    rw [← (mem_filter.mp he).2]
    exact (D.mem_points _ _).mpr (D.edge_hit e)
  · intro e he l hl hel
    exact Subtype.ext (Prod.ext hel ((mem_filter.mp he).2.trans (mem_filter.mp hl).2.symm))
  · intro a ha
    let e : D.edges := ⟨(a,y),(D.mem_edges a y).mpr ((D.mem_points y a).mp ha)⟩
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  exact fun _ _ => rfl

theorem cancelLabel_le (reg : D.Regular z d) (sp : D.Sparse z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (bal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s)
    {h : Fin (k + 1) → ℝ} (hh : ∀ i, 0 < h i) {b : ℝ} (hb : 0 ≤ b)
    (hbound : 2 * p * ((k : ℝ) * z * r + d * s + 2) ^ 2 *
      ((∑ i : Fin k, (4 * h i.castSucc + 1) * (2 * ((z : ℝ) ^ k * d) * z / Fintype.card (X i))) +
      (4 * h (Fin.last k) + 1) * (2 * ((z : ℝ) ^ k * d) * d / Fintype.card Y)) ≤ b ^ 2)
    (y : Path X × Y) : ‖D.cancelLabel p r s (D.weights h) y‖ ≤ b := by
  refine op_bound _ hb fun x => ?_
  let U := D.labelMat p r s y
  let v := Uᵀ *ᵥ x
  let μ := (k : ℝ) * z * r + d * s
  let C := 2 * p * (μ + 2) ^ 2
  have hc : 0 ≤ C := by unfold C; positivity
  let f (a : A) := C * ∑ j : D.LabelIdx y, D.levelCost j r s μ h a * v j ^ 2
  have hnorm : ‖Uᵀ‖ ≤ 1 := by
    rw [transpose_norm]
    exact norm_le_one_of_transpose_mul (D.labelMat_iso hp hp' hr hr' hs hs' y)
  have hv : ∑ j, v j ^ 2 ≤ ∑ u, x u ^ 2 :=
    (mul_vec_sq Uᵀ x).trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hnorm))
  rw [cancelLabel,stack_mul,stack_sq]
  calc
    _ ≤ ∑ e : D.edges, if e.1.2 = y then f e.1.1 else 0 := by
      refine sum_le_sum fun e _ => ?_
      by_cases he : e.1.2 = y
      · simp only [onlyOn,ite_eq_left he]
        subst y
        exact D.residual_energy reg hp hp' hr hr' hs hs' bal hh e x
      simp [onlyOn,he]
    _ = ∑ a ∈ D.points y, f a := D.label_edge_sum y f
    _ ≤ b ^ 2 * ∑ j, v j ^ 2 := by
      unfold f
      rw [← mul_sum, sum_comm, mul_sum, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_mul,← mul_assoc]
      have hlevel := D.levelCost_sum reg sp j hr hs hh
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hlevel hc).trans hbound) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (sq_nonneg _)

/-- Combined cancellation estimate, using the label inequality once for each
neighbor and the default point coin for a point query. -/
theorem cancellation (reg : D.Regular z d) (sp : D.Sparse z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (bal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s)
    {h : Fin (k + 1) → ℝ} (hh : ∀ i, 0 < h i) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hnum : ((z : ℝ) ^ k * d) * (b ^ 2 * p) ≤ 1)
    (hbound : 2 * p * ((k : ℝ) * z * r + d * s + 2) ^ 2 *
      ((∑ i : Fin k, (4 * h i.castSucc + 1) * (2 * ((z : ℝ) ^ k * d) * z / Fintype.card (X i))) +
      (4 * h (Fin.last k) + 1) * (2 * ((z : ℝ) ^ k * d) * d / Fintype.card Y)) ≤ b ^ 2) :
    D.Cancellation p r s (D.weights h) :=
  D.cancellation_of_label reg hp hp' r s _ hb' hnum
    (D.cancelLabel_le reg sp hp hp' hr hr' hs hs' bal hh hb hbound)

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
