import QuantumQueryProblems.GraphCollision.Lower.Tree.Blocks
import QuantumQueryProblems.GraphCollision.Lower.Tree.Weights

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Telescoping output cutoffs on physical edge blocks

The uncommuted part keeps the entire cutoff. Each remaining term contains
only one commutator, with an arbitrary subproduct on its right. At each
level we can cover all affected blocks by prefixes of the queried paths.
The cover need not be disjoint.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {E I J L : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

theorem stack_cover (A : E → Matrix I J ℝ) (T : Finset L) (X : L → E → Prop)
    (h : ∀ e, A e ≠ 0 → ∃ t ∈ T, X t e)
    {c : ℝ} (hc : 0 ≤ c) (hX : ∀ t ∈ T, ‖stack (onlyOn (X t) A)‖ ≤ c) :
    ‖stack A‖ ≤ T.card * c := by
  classical
  refine op_bound _ (by positivity) fun x => ?_
  rw [stack_sq]
  calc
    _ ≤ ∑ e, ∑ t ∈ T, ∑ i, (onlyOn (X t) A e *ᵥ x) i ^ 2 := by
      refine sum_le_sum fun e _ => ?_
      by_cases hz : A e = 0
      · rw [hz, zero_mulVec]
        simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sum_const_zero]
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      obtain ⟨t, ht, he⟩ := h e hz
      refine le_trans ?_ (single_le_sum (f := fun t => ∑ i, (onlyOn (X t) A e *ᵥ x) i ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ht)
      simp [onlyOn, he]
    _ = ∑ t ∈ T, ∑ j, (stack (onlyOn (X t) A) *ᵥ x) j ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ => (stack_sq _ x).symm
    _ ≤ ∑ _t ∈ T, c ^ 2 * ∑ j, x j ^ 2 := by
      refine sum_le_sum fun t ht => (mul_vec_sq _ x).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hX t ht) _)
        (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc]
      have hsq : (T.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) T.card
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _)

/-- The pointwise commutator of the two diagonal oracles with a rectangular family. -/
def blockDiff (P : E → Matrix I I ℝ) (Q : Matrix J J ℝ)
    (A : E → Matrix I J ℝ) (e : E) := P e * A e - A e * Q

/-- A list of cutoffs, in a fixed order. -/
def applyCuts (F : L → E → Matrix I I ℝ) (A : E → Matrix I J ℝ)
    (l : List L) (e : E) := (l.map (fun i => F i e)).prod * A e

@[simp] theorem applyCuts_nil (F : L → E → Matrix I I ℝ) (A : E → Matrix I J ℝ) :
    applyCuts F A [] = A := by ext; simp [applyCuts]

theorem applyCuts_cons (F : L → E → Matrix I I ℝ) (A : E → Matrix I J ℝ)
    (i : L) (l : List L) (e : E) :
    applyCuts F A (i :: l) e = F i e * applyCuts F A l e := by
  simp [applyCuts, Matrix.mul_assoc]

def cutError (P : E → Matrix I I ℝ) (F : L → E → Matrix I I ℝ) (A : E → Matrix I J ℝ)
    (i : L) (l : List L) (e : E) :=
  (P e * F i e - F i e * P e) * applyCuts F A l e

theorem telescope (P : E → Matrix I I ℝ) (Q : Matrix J J ℝ) (F : L → E → Matrix I I ℝ)
    (A : E → Matrix I J ℝ) (hF : ∀ i e, ‖F i e‖ ≤ 1)
    {c : ℝ} (h : ∀ i l, ‖stack (cutError P F A i l)‖ ≤ c) (l : List L) :
    ‖stack (fun e => blockDiff P Q (applyCuts F A l) e -
      applyCuts F (blockDiff P Q A) l e)‖ ≤ l.length * c := by
  induction l with
  | nil =>
    have hz : stack (fun _ : E => (0 : Matrix I J ℝ)) = 0 := rfl
    simp [hz]
  | cons i l ih =>
    let B e := blockDiff P Q (applyCuts F A l) e - applyCuts F (blockDiff P Q A) l e
    have he (e : E) :
        blockDiff P Q (applyCuts F A (i :: l)) e - applyCuts F (blockDiff P Q A) (i :: l) e =
          cutError P F A i l e + F i e * B e := by
      simp only [blockDiff, cutError, B, applyCuts_cons, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      abel
    simp_rw [he]
    rw [stack_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * c)]
    exact (norm_add_le _ _).trans (add_le_add (h i l) ((stack_left B _ (hF i)).trans ih))

theorem telescope_bound (P : E → Matrix I I ℝ) (Q : Matrix J J ℝ)
    (F : L → E → Matrix I I ℝ) (A : E → Matrix I J ℝ) (hF : ∀ i e, ‖F i e‖ ≤ 1)
    {c b : ℝ} (h : ∀ i l, ‖stack (cutError P F A i l)‖ ≤ c) (l : List L)
    (hb : ‖stack (applyCuts F (blockDiff P Q A) l)‖ ≤ b) :
    ‖stack (blockDiff P Q (applyCuts F A l))‖ ≤ l.length * c + b := by
  have he := telescope P Q F A hF h l
  rw [stack_sub] at he
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he hb)

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
