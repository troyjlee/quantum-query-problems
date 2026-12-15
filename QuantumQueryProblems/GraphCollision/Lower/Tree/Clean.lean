import QuantumQueryProblems.GraphCollision.Lower.Tree.Support
import QuantumQueryProblems.GraphCollision.Lower.Tree.Discount
import QuantumQueryProblems.GraphCollision.Lower.Tree.Endpoints

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Invariance of the clean subspace

Every positive basis column is supported on physical strings that obey
the fixed demands. The mark of a non-planted vertex agrees there with
its negative oracle bit. Queries preserve the constraint on deleted
subtrees because an active path cannot pass through an inactive sibling.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private def fixedSpace (F : Matrix I I ℝ) : Submodule ℝ (I → ℝ) where
  carrier := {x | F *ᵥ x = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change F *ᵥ x = x at hx
    change F *ᵥ y = y at hy
    change F *ᵥ (x + y) = _
    rw [mulVec_add, hx, hy]
  smul_mem' := by
    intro d x hx
    change F *ᵥ x = x at hx
    change F *ᵥ (d • x) = _
    rw [mulVec_smul, hx]

theorem commute_of_range (P U : Matrix I I ℝ) (B : Matrix I J ℝ)
    (hP : Pᵀ = P) (hU : Uᵀ = U) (h : ∃ C : Matrix J I ℝ, U = B * C)
    (hB : U * (P * B) = P * B) : P * U = U * P := by
  obtain ⟨C, hC⟩ := h
  have he : U * (P * U) = P * U := by
    conv => lhs; rhs; rhs; rw [hC]
    conv => rhs; rhs; rw [hC]
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc U, hB]
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul, transpose_mul, hU, hP, Matrix.mul_assoc] at ht
  exact he.symm.trans ht

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges}

lemma away_read (p r s : ℝ) (v : A ⊕ (Path X × Y)) (ha : D.away v e) :
    D.readOp v e * D.positiveMat p r s e = D.negMarks.P v * D.positiveMat p r s e := by
  ext x j
  simp only [readOp, negMarks, physical, bitDiag, diagonal_mul]
  by_cases hz : D.positiveMat p r s e x j = 0
  · simp [hz]
  have he : D.posRead e (raw x) v = D.negRead (raw x) v := by
    cases v with
    | inl a => exact ite_eq_right ha
    | inr y =>
      have hn : e.1.2 ≠ y := ha
      by_cases hy : D.Hit e.1.1 y
      · have hv := (D.fits_point x e.1.1 ((D.mem_paths _ _).mpr (D.edge_hit e).1)).mp
          (D.fixed_fits hz)
        have hne := Bool.eq_false_iff.mpr (mt (D.neg_label (raw x) y).mp (hv.excludes hy))
        simp [posRead, hy, Ne.symm hn, hne]
      exact ite_eq_right hy
  simp only [he]

def cleanBasis (p r s : ℝ) (h : Fin (k + 1) → ℝ) (e : D.edges) :=
  D.positiveMat p r s e * diagonal (D.partialWeight h ∅ e)

def cleanProj (p r s : ℝ) (h : Fin (k + 1) → ℝ) (e : D.edges) :=
  D.cleanBasis p r s h e * (D.positiveMat p r s e)ᵀ

theorem clean_invariant (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (ha : D.away v e) : D.readOp v e * D.cleanProj p r s h e =
      D.cleanProj p r s h e * D.readOp v e := by
  let F := D.cleanProj p r s h e
  let U := D.positiveMat p r s e
  have hf : F * U = D.cleanBasis p r s h e := by
    unfold F U cleanProj
    rw [Matrix.mul_assoc, D.positiveMat_iso hp hp' hr hr' hs hs', Matrix.mul_one]
  have he (j : D.Row e) (hc : D.Clean e j) : (fun x => U x j) ∈ fixedSpace F := by
    change F *ᵥ (fun x => U x j) = (fun x => U x j)
    funext x
    change (F * U) x j = U x j
    rw [hf, cleanBasis, mul_diagonal]
    simp [partialWeight, hc, U]
  refine commute_of_range _ _ (D.cleanBasis p r s h e) (by simp [readOp, bitDiag])
    (by simp [cleanProj, cleanBasis, transpose_mul, Matrix.mul_assoc]) ⟨Uᵀ, rfl⟩ ?_
  ext x j
  simp only [cleanBasis, ← Matrix.mul_assoc, mul_diagonal]
  by_cases hc : D.Clean e j
  · have hm : (fun y => (D.readOp v e * U) y j) ∈ fixedSpace F := by
      cases v with
      | inl a =>
        refine D.query_point_mem hp hp' hr hr' hs hs' j a ha ?_
        intro t ht hd l _ hh
        refine he l fun y hy => (hh _ ?_).trans (hc y hy)
        rintro ⟨b, hb⟩
        exact hd (hb.1 ▸ hy)
      | inr y =>
        by_cases hy : D.Hit e.1.1 y
        · have hn : e.1.2 ≠ y := ha
          have hP : D.readOp (.inr y) e = 0 := by
            ext x z
            simp [readOp, bitDiag, posRead, hy, Ne.symm hn]
          rw [hP, Matrix.zero_mul]
          exact (fixedSpace F).zero_mem
        refine D.query_label_mem p hr hr' hs hs' j y hy ?_
        intro hd l _ hh
        refine he l fun w hw => (hh _ ?_).trans (hc w hw)
        rintro ⟨b, hb⟩
        exact hd (hb.1 ▸ hw)
    have hm' : F *ᵥ (fun y => (D.readOp v e * U) y j) = (fun y => (D.readOp v e * U) y j) := hm
    rw [Matrix.mul_assoc]
    exact congrArg (· * _) (congrFun hm' x)
  simp [partialWeight, hc]

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
