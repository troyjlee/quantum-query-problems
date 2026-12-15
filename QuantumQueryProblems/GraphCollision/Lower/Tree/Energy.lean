import QuantumQueryProblems.GraphCollision.Lower.Tree.Tensor

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Local norm accounting in the tree adversary

For each block of orthogonal outputs only the input coordinates actually read
by that block incur its squared norm. The blocks may be the edge blocks, or a
finer partition by the assignments of unqueried points.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B]

theorem op_bound (A : Matrix I J ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : J → ℝ, ∑ i, (A *ᵥ x) i ^ 2 ≤ c ^ 2 * ∑ j, x j ^ 2) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  change ‖(EuclideanSpace.equiv _ ℝ).symm (A *ᵥ x)‖ ≤ c * ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  change ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ _
  simp only [Real.norm_eq_abs, sq_abs]
  exact h x

theorem mul_vec_sq (A : Matrix I J ℝ) (x : J → ℝ) :
    ∑ i, (A *ᵥ x) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, x j ^ 2 := by
  have hm := l2_opNorm_mulVec A (WithLp.toLp 2 x)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hs
  simp only [Real.norm_eq_abs, sq_abs] at hs
  exact hs

/-- A block can discard all coordinates it does not read before applying its norm bound. -/
theorem block_energy (A : Matrix I J ℝ) (D : Finset J)
    (hD : ∀ i j, A i j ≠ 0 → j ∈ D) (x : J → ℝ) :
    ∑ i, (A *ᵥ x) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ j ∈ D, x j ^ 2 := by
  let y (j : J) := if j ∈ D then x j else 0
  have hv : A *ᵥ x = A *ᵥ y := by
    ext i
    apply sum_congr rfl
    intro j _
    by_cases h : A i j = 0
    · simp [h]
    simp [y, hD i j h]
  rw [hv]
  have he : ∑ j ∈ D, x j ^ 2 = ∑ j, y j ^ 2 := by
    have hs : univ.filter (fun j => j ∈ D) = D := by ext; simp
    conv_lhs => rw [← hs, sum_filter]
    simp [y, ite_pow]
  rw [he]
  exact mul_vec_sq _ _

/-- Squared operator norms are added only for blocks reading the same coordinate. -/
theorem stack_bound (A : Matrix I J ℝ) (blocks : B → Matrix I J ℝ) (tag : I → B)
    (hparts : ∀ i j, blocks (tag i) i j = A i j)
    (D : B → Finset J) (hD : ∀ b i j, blocks b i j ≠ 0 → j ∈ D b)
    (cost : B → ℝ) (hcost : ∀ b, ‖blocks b‖ ^ 2 ≤ cost b)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ j, ∑ b ∈ univ.filter (fun b => j ∈ D b), cost b ≤ c ^ 2) : ‖A‖ ≤ c := by
  refine op_bound _ hc fun x => ?_
  calc
    _ ≤ ∑ i, ∑ b, (blocks b *ᵥ x) i ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      have he : (A *ᵥ x) i = (blocks (tag i) *ᵥ x) i :=
        sum_congr rfl fun j _ => congrArg (· * x j) (hparts i j).symm
      rw [he]
      exact single_le_sum (f := fun b => (blocks b *ᵥ x) i ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ (tag i))
    _ = ∑ b, ∑ i, (blocks b *ᵥ x) i ^ 2 := sum_comm
    _ ≤ ∑ b, cost b * ∑ j ∈ D b, x j ^ 2 :=
      sum_le_sum fun b _ => (block_energy _ (D b) (hD b) x).trans
        (mul_le_mul_of_nonneg_right (hcost b) (sum_nonneg fun _ _ => sq_nonneg _))
    _ = ∑ j, (∑ b ∈ univ.filter (fun b => j ∈ D b), cost b) * x j ^ 2 := by
      have he (b : B) : ∑ j ∈ D b, x j ^ 2 = ∑ j, if j ∈ D b then x j ^ 2 else 0 := by
        rw [← sum_filter]
        simp
      simp_rw [he, mul_sum, sum_mul, sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)

/-- The uniform-cost version, with an upper bound on the number of applicable blocks. -/
theorem stack_uniform (A : Matrix I J ℝ) (blocks : B → Matrix I J ℝ) (tag : I → B)
    (hparts : ∀ i j, blocks (tag i) i j = A i j)
    (D : B → Finset J) (hD : ∀ b i j, blocks b i j ≠ 0 → j ∈ D b)
    {c n : ℝ} (hcost : ∀ b, ‖blocks b‖ ≤ c)
    (hb : ∀ j, ((univ.filter fun b => j ∈ D b).card : ℝ) ≤ n) :
    ‖A‖ ≤ √(n * c ^ 2) := by
  refine stack_bound A blocks tag hparts D hD (fun _ => c ^ 2)
    (fun b => pow_le_pow_left₀ (norm_nonneg _) (hcost b) _) (by positivity) fun j => ?_
  rw [sum_const, nsmul_eq_mul, Real.sq_sqrt
    (mul_nonneg ((Nat.cast_nonneg _).trans (hb j)) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
