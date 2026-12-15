import QuantumQueryProblems.GraphCollision.Lower.Tree.Clean

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The planted map intertwines all surviving queries

Pinning the planted physical coin turns the positive basis into the planted
map, times its normalization. All surviving queries commute with that pin.
The correction is therefore the only contribution to the direct term.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges}

lemma coin_basis (p r s : ℝ) (e : D.edges) :
    coin (Sum.inl e.1.1) * D.positiveMat p r s e = √p • D.plant p r s e := by
  ext x j
  rw [coin, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  let v : A ⊕ Register X Y := .inl e.1.1
  let f := (D.positive e).factor p (bias r s) j
  let g := D.plantFactor p r s e j
  have he (w : A ⊕ Register X Y) (hw : w ≠ v) : g w = f w := by
    cases w with
    | inl a =>
      have hn : a ≠ e.1.1 := fun ha => hw (congrArg _ ha)
      simp [g, f, Rule.factor, plantFactor, hn]
    | inr y => rfl
  change (if x v then (1 : ℝ) else 0) * ∏ w, f w (x w) = √p * ∏ w, g w (x w)
  rw [← mul_prod_erase _ _ (mem_univ v),
    ← mul_prod_erase _ (fun w => g w (x w)) (mem_univ v), ← mul_assoc, ← mul_assoc]
  congr 1
  · have hf : f v = rot p false := funext (D.default_at_planted p r s j)
    have hg : g v = (fun b => if b then 1 else 0) := by simp [g, v, plantFactor]
    rw [hf, hg]
    cases x v <;> simp [rot]
  exact prod_congr rfl fun w hw => by rw [he w (mem_erase.mp hw).1]

theorem intertwine (hp : 0 < p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (ha : D.away v e) :
    D.readOp v e * (D.cleanBasis p r s h e * (D.plant p r s e)ᵀ) =
      D.cleanBasis p r s h e * (D.plant p r s e)ᵀ * D.negMarks.P v := by
  let K : Matrix (StringIdx A X Y) (StringIdx A X Y) ℝ := coin (Sum.inl e.1.1)
  let Q := D.negMarks.P v
  let F := D.cleanProj p r s h e
  let P := D.readOp v e
  let U := D.positiveMat p r s e
  let B := D.cleanBasis p r s h e
  have hk : K * Q = Q * K := by
    simp only [K, Q, negMarks, physical, bitDiag, coin, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _ => mul_comm _ _)
  have hR : √p • (D.plant p r s e)ᵀ = Uᵀ * K := by
    have he := congrArg Matrix.transpose (D.coin_basis p r s e)
    rw [transpose_mul, transpose_smul, coin, diagonal_transpose] at he
    exact he.symm
  have hf : F * P = F * Q := by
    have he := congrArg Matrix.transpose (D.away_read p r s v ha)
    have hpt : Pᵀ = P := by simp [P, readOp, bitDiag]
    change (P * U)ᵀ = (Q * U)ᵀ at he
    rw [transpose_mul, transpose_mul, hpt, D.negMarks.symm] at he
    change B * Uᵀ * P = B * Uᵀ * Q
    rw [Matrix.mul_assoc, Matrix.mul_assoc B Uᵀ Q, he]
  have hi : P * F = F * P := D.clean_invariant hp.le hp' hr hr' hs hs' h v ha
  apply (smul_right_injective _ (Real.sqrt_pos.mpr hp).ne')
  change √p • (P * (B * (D.plant p r s e)ᵀ)) = √p • (B * (D.plant p r s e)ᵀ * Q)
  rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
    hR, ← Matrix.mul_assoc B]
  change P * (F * K) = F * K * Q
  rw [← Matrix.mul_assoc, hi, hf, Matrix.mul_assoc, Matrix.mul_assoc F K Q, hk]

/-- Only the correction has to be bounded after the commutator is removed. -/
def correctionDiff (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y)) :=
  applyCuts (D.levelOp p r s h) (blockDiff (D.readOp v) (D.negMarks.P v)
    (onlyOn (D.away v) (D.blockC p r s (D.partialWeight h ∅)))) (stages k)

theorem direct_eq (hp : 0 < p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y)) :
    D.direct p r s h v = D.correctionDiff p r s h v := by
  unfold direct correctionDiff
  apply congrArg (fun Z => applyCuts _ Z (stages k))
  funext e
  by_cases ha : D.away v e
  · have hi := D.intertwine hp hp' hr hr' hs hs' h v ha
    unfold cleanBasis at hi
    simp only [blockDiff, bare, onlyOn, ite_eq_left ha, block, blockC,
      Matrix.mul_add, Matrix.add_mul, hi]
    abel
  simp [blockDiff, bare, onlyOn, ha]

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
