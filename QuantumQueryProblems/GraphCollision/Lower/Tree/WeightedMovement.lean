import QuantumQueryProblems.GraphCollision.Lower.Tree.Movement

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# A weighted commutator estimate with no jump-tail term

Conjugation with a linear weight needs only the second moment. Moving
the weight across the inclusion incurs a linear error, and the remaining
cutoff difference can absorb the original weight.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section


variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def rise (w : I → ℝ) (h : ℝ) := diagonal fun i => 1 + w i / h

theorem phi_weighted {x y : ℝ} (hy : 0 ≤ y) :
    |(phi x - phi y) * (1 + y)| ≤ 5 * |x - y| := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 + y)]
  by_cases h : y ≤ 4
  · rw [mul_comm]
    exact mul_le_mul (by linarith) (phi_lip x y) (abs_nonneg _) (by norm_num)
  rw [phi_eq_zero (show 2 ≤ y by linarith),sub_zero,abs_of_nonneg (phi_nonneg _)]
  by_cases hx : 2 ≤ x
  · rw [phi_eq_zero hx,zero_mul]
    positivity
  rw [abs_of_nonpos (show x - y ≤ 0 by linarith)]
  exact (mul_le_of_le_one_left (by positivity : 0 ≤ 1 + y) (phi_le_one x)).trans (by linarith)

theorem Separated.scale_bound {U : Matrix I J ℝ} (hs : Separated U)
    {w : I → ℝ} {w' : J → ℝ} {b t : ℝ} (hm : SecondMoment U w w' b)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (M : Matrix I J ℝ) (a : I → J → ℝ)
    (he : ∀ i j, M i j = a i j * U i j)
    (ha : ∀ i j, |a i j| ≤ t * |w i - w' j|) : ‖M‖ ≤ t * b := by
  have he' : M = of fun i j => a i j * U i j := Matrix.ext he
  rw [he']
  refine (hs.weight a).bound (by positivity) fun j => ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm j) (sq_nonneg t))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh := pow_le_pow_left₀ (abs_nonneg _) (ha i j) 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  rw [of_apply,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem Separated.rise_bound {U : Matrix I J ℝ} (hs : Separated U)
    {w : I → ℝ} {w' : J → ℝ} {b h : ℝ} (hm : SecondMoment U w w' b)
    (hb : 0 ≤ b) (hh : 0 < h) :
    ‖rise w h * U - U * rise w' h‖ ≤ (1 / h) * b := by
  refine hs.scale_bound hm hb (by positivity) _ (fun i j => (w i - w' j) / h) ?_ ?_
  · intro i j
    rw [rise,rise,Matrix.sub_apply,diagonal_mul,mul_diagonal]
    ring
  intro i j
  rw [abs_div,abs_of_pos hh,one_div,inv_mul_eq_div]

theorem Separated.cut_rise_bound {U : Matrix I J ℝ} (hs : Separated U)
    {w : I → ℝ} {w' : J → ℝ} {b h : ℝ} (hm : SecondMoment U w w' b)
    (hb : 0 ≤ b) (hh : 0 < h) (hw : ∀ j, 0 ≤ w' j) :
    ‖(cut w h * U - U * cut w' h) * rise w' h‖ ≤ (5 / h) * b := by
  refine hs.scale_bound hm hb (by positivity) _
    (fun i j => (phi (w i / h) - phi (w' j / h)) * (1 + w' j / h)) ?_ ?_
  · intro i j
    rw [rise,cut,cut,mul_diagonal,Matrix.sub_apply,diagonal_mul,mul_diagonal]
    ring
  intro i j
  refine (phi_weighted (div_nonneg (hw j) hh.le)).trans ?_
  rw [← sub_div,abs_div,abs_of_pos hh]
  exact le_of_eq (by ring)

private theorem weighted_identity (U : Matrix I J ℝ) (w : I → ℝ) (w' : J → ℝ) (h : ℝ) :
    let A := cut w h
    let B := cut w' h
    let M := rise w h
    let N := rise w' h
    let F := M * U - U * N
    let G := (A * U - U * B) * N
    (U * Uᵀ * A - A * (U * Uᵀ)) * M =
      U * Fᵀ * A - A * (U * Fᵀ) + U * Gᵀ - G * Uᵀ := by
  have he (v : I → ℝ) : cut v h * rise v h = rise v h * cut v h := by
    simp only [cut, rise, diagonal_mul_diagonal, mul_comm]
  have he' : cut w' h * rise w' h = rise w' h * cut w' h := by
    simp only [cut, rise, diagonal_mul_diagonal, mul_comm]
  dsimp only
  simp only [transpose_mul,transpose_sub,show (cut w h)ᵀ = cut w h by simp [cut],
    show (cut w' h)ᵀ = cut w' h by simp [cut],show (rise w h)ᵀ = rise w h by simp [rise],
    show (rise w' h)ᵀ = rise w' h by simp [rise],Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc]
  rw [he,← Matrix.mul_assoc (cut w' h) (rise w' h), he']
  simp only [Matrix.mul_assoc]
  abel

theorem Separated.weighted_projection {U : Matrix I J ℝ} (hs : Separated U) (hu : ‖U‖ ≤ 1)
    {w : I → ℝ} {w' : J → ℝ} {b h : ℝ} (hm : SecondMoment U w w' b)
    (hb : 0 ≤ b) (hh : 0 < h) (hw : ∀ j, 0 ≤ w' j) :
    ‖(U * Uᵀ * cut w h - cut w h * (U * Uᵀ)) * rise w h‖ ≤ 12 * b / h := by
  let F := rise w h * U - U * rise w' h
  let G := (cut w h * U - U * cut w' h) * rise w' h
  have hf : ‖F‖ ≤ (1 / h) * b := hs.rise_bound hm hb hh
  have hg : ‖G‖ ≤ (5 / h) * b := hs.cut_rise_bound hm hb hh hw
  have ha (W : Matrix I J ℝ) : ‖U * Wᵀ‖ ≤ ‖W‖ := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [transpose_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  have hh₁ : ‖U * Fᵀ * cut w h‖ ≤ ‖F‖ :=
    (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_cut_le _ _)).trans (ha _))
  have hh₂ : ‖cut w h * (U * Fᵀ)‖ ≤ ‖F‖ :=
    (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_cut_le _ _)).trans (ha _))
  have hh₃ : ‖G * Uᵀ‖ ≤ ‖G‖ := by
    rw [← transpose_norm,transpose_mul,transpose_transpose]
    exact ha _
  rw [weighted_identity U w w' h]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hh₁ hh₂)) (ha G))) hh₃).trans ?_)
  refine (add_le_add (add_le_add (add_le_add hf hf) hg) hg).trans ?_
  exact le_of_eq (by ring)

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
