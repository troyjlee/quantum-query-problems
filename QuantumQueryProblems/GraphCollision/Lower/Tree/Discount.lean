import QuantumQueryProblems.GraphCollision.Lower.Tree.Removal

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Restricting a point projection to its absent sector

A physical point mark implies that the point's own coin is one. Restricting
to this event multiplies every Gram entry between columns with the default
point factor by p. Thus the operator norm incurs a factor at most √p, even
if the input space does not exhaust the physical coordinates.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {H J I : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

def coin (u : H) : Matrix (H → Bool) (H → Bool) ℝ :=
  diagonal (fun x => if x u then 1 else 0)

private def pin (f : J → H → Bool → ℝ) (u : H) (j : J) (v : H) (b : Bool) : ℝ :=
  if v = u then (if b then f j v b else 0) else f j v b

private theorem coin_mul (f : J → H → Bool → ℝ) (u : H) :
    coin u * prodMat f = prodMat (pin f u) := by
  ext x j
  rw [coin, diagonal_mul, prodMat, prodMat, of_apply, of_apply,
    ← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _ (fun h => pin f u j h (x h)) (mem_univ u)]
  have he : ∏ h ∈ univ.erase u, pin f u j h (x h) = ∏ h ∈ univ.erase u, f j h (x h) :=
    prod_congr rfl fun _ hh => ite_eq_right (mem_erase.mp hh).1
  rw [he]
  cases x u <;> simp [pin]

theorem coin_gram (f : J → H → Bool → ℝ) (u : H) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {i j : J} (hi : f i u = rot p false) (hj : f j u = rot p false) :
    ((coin u * prodMat f)ᵀ * (coin u * prodMat f)) i j =
      p * ((prodMat f)ᵀ * prodMat f) i j := by
  rw [coin_mul, prodMat_inner, prodMat_inner,
    ← mul_prod_erase _ _ (mem_univ u),
    ← mul_prod_erase _ (fun h => ∑ b, f i h b * f j h b) (mem_univ u)]
  have he : (∑ b, pin f u i u b * pin f u j u b) = p := by
    simp [pin, hi, hj, rot, ← sq, Real.sq_sqrt hp]
  rw [he, hi, hj, rot_inner hp hp', ite_eq_left (rfl : false = false), one_mul]
  refine congrArg (p * ·) (prod_congr rfl fun v hv => ?_)
  simp only [pin, ite_eq_right (mem_erase.mp hv).1]

theorem coin_discount (f : J → H → Bool → ℝ) (u : H) (w : J → ℝ)
    (hw : ∀ j, w j = 0 ∨ w j = 1)
    (hu : (prodMat f)ᵀ * prodMat f = 1) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : ∀ j, w j ≠ 0 → f j u = rot p false) :
    ‖diagonal w * (prodMat f)ᵀ * coin u‖ ≤ √p := by
  have he : (coin u * prodMat f * diagonal w)ᵀ * (coin u * prodMat f * diagonal w) =
      diagonal (fun j => w j * p) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (coin u * prodMat f)ᵀ]
    simp only [diagonal_transpose]
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hi : w i = 0
    · by_cases hij : i = j
      · subst j
        simp [hi]
      simp [hi,hij]
    by_cases hj : w j = 0
    · have hij : i ≠ j := fun he => hi (he ▸ hj)
      simp [hj,hij]
    rw [coin_gram f u hp hp' (hg i hi) (hg j hj), hu]
    by_cases hij : i = j
    · subst j
      simp [(hw i).resolve_left hi]
    simp [hij]
  have ht := l2_opNorm_conjTranspose_mul_self (coin u * prodMat f * diagonal w)
  rw [conjTranspose_eq_transpose_of_trivial, he, l2_opNorm_diagonal] at ht
  have hnorm : ‖fun j => w j * p‖ ≤ p := by
    refine (pi_norm_le_iff_of_nonneg hp).mpr fun j => ?_
    rcases hw j with h | h <;> simp [h, abs_of_nonneg hp, hp]
  have he' : diagonal w * (prodMat f)ᵀ * coin u = (coin u * prodMat f * diagonal w)ᵀ := by
    simp [coin, transpose_mul, Matrix.mul_assoc]
  rw [he', transpose_norm, Real.le_sqrt (norm_nonneg _) hp]
  rw [sq]
  exact le_trans ht.ge hnorm

theorem discount_absent (f : J → H → Bool → ℝ) (u : H) (w : J → ℝ)
    (hw : ∀ j, w j = 0 ∨ w j = 1)
    (hu : (prodMat f)ᵀ * prodMat f = 1) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : ∀ j, w j ≠ 0 → f j u = rot p false)
    (A : Matrix I (H → Bool) ℝ) (hA : A * prodMat f * (prodMat f)ᵀ = A)
    (hB : A * prodMat f * diagonal w = A * prodMat f)
    (Q : Matrix (H → Bool) (H → Bool) ℝ) (hQ : coin u * Q = Q) (hn : ‖Q‖ ≤ 1) :
    ‖A * Q‖ ≤ ‖A‖ * √p := by
  have he : A * Q = A * prodMat f * (diagonal w * (prodMat f)ᵀ * coin u) * Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (A * _), hB, hA, Matrix.mul_assoc, hQ]
  rw [he]
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans ?_)
  refine (l2_opNorm_mul _ _).trans ?_
  exact mul_le_mul ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (norm_le_one_of_transpose_mul hu))) (coin_discount f u w hw hu hp hp' hg)
    (norm_nonneg _) (norm_nonneg _)

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ}

theorem norm_negMarks (v : A ⊕ (Path X × Y)) : ‖D.negMarks.P v‖ ≤ 1 := by
  simp only [negMarks, physical, bitDiag, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
  split <;> norm_num

theorem negative_discount (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (u : A) (M : Matrix I (StringIdx A X Y) ℝ)
    (hM : M * D.negativeMat p r s * (D.negativeMat p r s)ᵀ = M)
    (habs : ∀ i j, (M * D.negativeMat p r s) i j ≠ 0 → j.1.1 u = none) :
    ‖M * D.negMarks.P (.inl u)‖ ≤ ‖M‖ * √p := by
  let w (j : D.Col) : ℝ := if j.1.1 u = none then 1 else 0
  refine discount_absent (D.negative.factor p (bias r s)) (.inl u) w
    (by intro j; unfold w; split <;> simp) (D.negativeMat_iso hp hp' hr hr' hs hs') hp hp'
    ?_ M hM ?_ _ ?_ (D.norm_negMarks _)
  · intro j hj
    have he : j.1.1 u = none := by_contra fun h => hj (by simp [w,h])
    simp [Rule.factor,he]
  · change M * D.negativeMat p r s * diagonal w = M * D.negativeMat p r s
    ext i j
    rw [mul_diagonal]
    by_cases hx : (M * D.negativeMat p r s) i j = 0
    · simp [hx]
    simp [w, habs _ _ hx]
  · simp only [coin, negMarks, physical, bitDiag, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun x => ?_)
    by_cases hx : D.negRead (raw x) (.inl u) = true
    · have hu : x (.inl u) = true := by simpa [raw] using ((D.neg_point _ _).mp hx).1
      simp [hx,hu]
    simp [hx]

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
