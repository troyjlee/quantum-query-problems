import QuantumQueryProblems.GraphCollision.Lower.Tree.Discount

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Projecting a default coin to one

The identity is proved on pairs of physical inputs that differ in one bit.
It therefore applies to arbitrary linear combinations of rows with a
default factor, before choosing any common negative assignment basis.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {H I J : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- Flip one physical coordinate. -/
def toggle (u : H) (x : H → Bool) (v : H) : Bool := if v = u then !x u else x v

@[simp] theorem toggle_self (u : H) (x : H → Bool) : toggle u x u = !x u := by simp [toggle]

theorem toggle_involutive (u : H) : Function.Involutive (toggle u) := by
  intro x
  funext v
  by_cases h : v = u <;> simp [toggle,h]

/-- All rows have the same default factor on one coin. -/
def DefaultAt (B : Matrix I (H → Bool) ℝ) (u : H) (p : ℝ) : Prop :=
  ∀ i x, B i x * rot p false (!x u) = B i (toggle u x) * rot p false (x u)

namespace DefaultAt

variable {B C : Matrix I (H → Bool) ℝ} {u : H} {p : ℝ}

theorem add (h : DefaultAt B u p) (h' : DefaultAt C u p) : DefaultAt (B + C) u p := by
  intro i x
  rw [Matrix.add_apply, Matrix.add_apply, add_mul, add_mul, h i x, h' i x]

theorem smul (h : DefaultAt B u p) (c : ℝ) : DefaultAt (c • B) u p := by
  intro i x
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, h i x]

theorem mul_left (h : DefaultAt B u p) (M : Matrix J I ℝ) : DefaultAt (M * B) u p := by
  intro j x
  rw [mul_apply, mul_apply, sum_mul, sum_mul]
  exact sum_congr rfl fun i _ => by rw [mul_assoc, h i x, mul_assoc]

theorem prod {f : I → H → Bool → ℝ} (h : ∀ i, f i u = rot p false) :
    DefaultAt (prodMat f)ᵀ u p := by
  intro i x
  rw [transpose_apply, transpose_apply, prodMat, of_apply, of_apply,
    ← mul_prod_erase _ _ (mem_univ u),
    ← mul_prod_erase _ (fun v => f i v (toggle u x v)) (mem_univ u)]
  have hsame : ∏ v ∈ univ.erase u, f i v (toggle u x v) = ∏ v ∈ univ.erase u, f i v (x v) :=
    prod_congr rfl fun v hv => by rw [toggle, ite_eq_right (mem_erase.mp hv).1]
  rw [hsame, toggle_self, h]
  ring

private theorem pair (h : DefaultAt B u p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (i j : I) (x : H → Bool) (hx : x u = true) :
    B i x * B j x * (1 - p) = B i (toggle u x) * B j (toggle u x) * p := by
  have hi := h i x
  have hj := h j x
  simp only [hx, Bool.not_true, rot, Bool.false_eq_true, ite_false, ite_true] at hi hj
  calc
    _ = (B i x * √(1 - p)) * (B j x * √(1 - p)) := by
      rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (sub_nonneg.mpr hp')]
    _ = _ := by rw [hi, hj, mul_mul_mul_comm, ← sq, Real.sq_sqrt hp]

theorem gram (h : DefaultAt B u p) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    B * coin u * (B * coin u)ᵀ = p • (B * Bᵀ) := by
  ext i j
  let F (x : H → Bool) := B i x * B j x * ((if x u then 1 else 0) - p)
  have he (x : H → Bool) : F x + F (toggle u x) = 0 := by
    cases hx : x u with
    | true =>
      have hpair := h.pair hp hp' i j x hx
      simp only [F, hx, toggle_self, Bool.not_true, Bool.false_eq_true, ite_false,
        ite_true, zero_sub, mul_neg]
      rw [hpair, add_neg_cancel]
    | false =>
      have hpair := h.pair hp hp' i j (toggle u x) (by simp [hx])
      rw [(toggle_involutive u) x] at hpair
      simp only [F, hx, toggle_self, Bool.not_false, Bool.false_eq_true, ite_false,
        ite_true, zero_sub, mul_neg]
      rw [hpair, neg_add_cancel]
  have hsum : ∑ x, F x = 0 := by
    have h1 : ∑ x, F (toggle u x) = ∑ x, F x :=
      Equiv.sum_comp (toggle_involutive u).toPerm F
    have h2 : ∑ x, (F x + F (toggle u x)) = 0 := sum_eq_zero fun x _ => he x
    rw [sum_add_distrib, h1] at h2
    linarith
  rw [mul_apply, Matrix.smul_apply, smul_eq_mul, mul_apply, mul_sum, ← sub_eq_zero,
    ← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl ?_) hsum
  intro x _
  cases hx : x u <;> simp [F,coin,mul_diagonal,hx] <;> ring

theorem norm_coin (h : DefaultAt B u p) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ‖B * coin u‖ = ‖B‖ * √p := by
  have hh (A : Matrix I (H → Bool) ℝ) : ‖A * Aᵀ‖ = ‖A‖ ^ 2 := by
    have ha := l2_opNorm_conjTranspose_mul_self Aᵀ
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose, transpose_norm, ← sq] at ha
  have he := congrArg (‖·‖) (h.gram hp hp')
  rw [hh, norm_smul, Real.norm_of_nonneg hp, hh] at he
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hp, he, mul_comm]

theorem project (h : DefaultAt B u p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (Q : Matrix (H → Bool) (H → Bool) ℝ) (hQ : coin u * Q = Q) (hn : ‖Q‖ ≤ 1) :
    ‖B * Q‖ ≤ ‖B‖ * √p := by
  calc
    _ = ‖B * coin u * Q‖ := by rw [Matrix.mul_assoc,hQ]
    _ ≤ _ := (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans
      (h.norm_coin hp hp').le)

end DefaultAt

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
