import QuantumQueryProblems.GraphCollision.Lower.Tree.Energy
import QuantumQueryProblems.GraphCollision.Lower.Tree.Physical

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Stacks of physical edge blocks

The physical input space is the same for all edges. The internal basis may
depend on the edge. A contraction on each output block cannot increase the
norm of their stack. We also record versions using a support in an arbitrary
orthonormal family on the input.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {E I J K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def stack (A : E → Matrix I J ℝ) : Matrix (E × I) J ℝ :=
  of fun y x => A y.1 y.2 x

open Classical in
def onlyOn (X : E → Prop) (A : E → Matrix I J ℝ) (e : E) : Matrix I J ℝ :=
  if X e then A e else 0

lemma stack_mul (A : E → Matrix I J ℝ) (B : Matrix J K ℝ) :
    stack A * B = stack (fun e => A e * B) := rfl

lemma stack_add (A B : E → Matrix I J ℝ) :
    stack (fun e => A e + B e) = stack A + stack B := rfl

lemma stack_sub (A B : E → Matrix I J ℝ) :
    stack (fun e => A e - B e) = stack A - stack B := rfl

lemma stack_sum {L : Type} (S : Finset L) (f : L → E → Matrix I J ℝ) :
    stack (fun e => ∑ i ∈ S, f i e) = ∑ i ∈ S, stack (f i) := by
  ext x y
  simp only [stack, of_apply, Matrix.sum_apply]

lemma stack_sq (A : E → Matrix I J ℝ) (x : J → ℝ) :
    ∑ i, (stack A *ᵥ x) i ^ 2 = ∑ e, ∑ i, (A e *ᵥ x) i ^ 2 := by
  rw [Fintype.sum_prod_type]
  rfl

lemma stack_left (A : E → Matrix I J ℝ) (B : E → Matrix K I ℝ)
    (h : ∀ e, ‖B e‖ ≤ 1) : ‖stack (fun e => B e * A e)‖ ≤ ‖stack A‖ := by
  refine op_bound _ (norm_nonneg _) fun x => ?_
  refine le_trans ?_ (mul_vec_sq (stack A) x)
  rw [stack_sq, stack_sq]
  refine sum_le_sum fun e _ => ?_
  rw [← mulVec_mulVec]
  refine (mul_vec_sq _ _).trans ?_
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (h e))

lemma stack_norm (A : E → Matrix I J ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ e, ‖A e‖ ^ 2 ≤ c ^ 2) : ‖stack A‖ ≤ c := by
  refine op_bound _ hc fun x => ?_
  rw [stack_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun _ _ => mul_vec_sq _ _

lemma stack_energy (A : E → Matrix I J ℝ) (S : E → Finset J)
    (hs : ∀ e i j, A e i j ≠ 0 → j ∈ S e)
    (cost : E → ℝ) (hcost : ∀ e, ‖A e‖ ^ 2 ≤ cost e)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ∑ e ∈ univ.filter (fun e => j ∈ S e), cost e ≤ c ^ 2) :
    ‖stack A‖ ≤ c := by
  refine op_bound _ hc fun x => ?_
  rw [stack_sq]
  calc
    _ ≤ ∑ e, cost e * ∑ j ∈ S e, x j ^ 2 :=
      sum_le_sum fun e _ => (block_energy _ (S e) (hs e) x).trans
        (mul_le_mul_of_nonneg_right (hcost e) (sum_nonneg fun _ _ => sq_nonneg _))
    _ = ∑ j, (∑ e ∈ univ.filter (fun e => j ∈ S e), cost e) * x j ^ 2 := by
      have he (e : E) : ∑ j ∈ S e, x j ^ 2 = ∑ j, if j ∈ S e then x j ^ 2 else 0 := by
        rw [← sum_filter]
        simp
      simp_rw [he, mul_sum, sum_mul, sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun e _ => by simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)

/-- The input basis is allowed to omit unused physical directions. -/
lemma stack_change (A : E → Matrix I J ℝ) (U : Matrix J K ℝ) (hU : Uᵀ * U = 1)
    (h : ∀ e, A e * U * Uᵀ = A e) : ‖stack A‖ ≤ ‖stack (fun e => A e * U)‖ := by
  have he : stack (fun e => A e * U) * Uᵀ = stack A := by
    rw [stack_mul]
    exact congrArg stack (funext h)
  conv_lhs => rw [← he]
  refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [transpose_norm]
  exact norm_le_one_of_transpose_mul hU

/-- Count incident supports after a common change of coordinates. -/
lemma stack_count (A : E → Matrix I J ℝ) (U : Matrix J K ℝ) (hU : Uᵀ * U = 1)
    (h : ∀ e, A e * U * Uᵀ = A e) (S : E → Finset K)
    (hs : ∀ e i j, (A e * U) i j ≠ 0 → j ∈ S e)
    {c b : ℝ} (hc : 0 ≤ c) (hb : ∀ e, ‖A e‖ ≤ b)
    (hn : ∀ j, ((univ.filter fun e => j ∈ S e).card : ℝ) * b ^ 2 ≤ c ^ 2) :
    ‖stack A‖ ≤ c := by
  refine (stack_change A U hU h).trans
    (stack_energy _ S hs (fun _ => b ^ 2) (fun e => ?_) hc (fun j => ?_))
  · exact pow_le_pow_left₀ (norm_nonneg _)
      ((l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_le_one_of_transpose_mul hU)).trans (hb e))) 2
  · simpa only [sum_const, nsmul_eq_mul] using hn j

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
