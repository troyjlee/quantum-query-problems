import QuantumQueryProblems.GraphCollision.Lower.Tree.Locality

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Support of the commutator

The action lemmas put the queried column in the same cutoff eigenspace
whenever no queried path goes through the given prefix. This argument
uses the actual physical matrices, including all inactive registers.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

private def eig {I : Type} [Fintype I] (F : Matrix I I ℝ) (c : ℝ) :
    Submodule ℝ (I → ℝ) where
  carrier := {x | F *ᵥ x = c • x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change F *ᵥ x = c • x at hx
    change F *ᵥ y = c • y at hy
    change F *ᵥ (x + y) = _
    rw [mulVec_add, hx, hy, smul_add]
  smul_mem' := by
    intro d x hx
    change F *ᵥ x = c • x at hx
    change F *ᵥ (d • x) = _
    rw [mulVec_smul, hx, smul_comm]

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {e : D.edges} {p r s : ℝ}

lemma level_mul_basis (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (e : D.edges) :
    D.levelOp p r s h i e * D.positiveMat p r s e =
      D.positiveMat p r s e * cut (fun j => D.count e j i) (h i) := by
  rw [levelOp, Matrix.mul_assoc, D.positiveMat_iso hp hp' hr hr' hs hs', Matrix.mul_one]

theorem off_prefix (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (i : Fin (k + 1)) (ha : D.away v e)
    (hne : ∀ t ∈ D.queryPaths v, ¬Shared i t e.1.2.1) :
    (D.readOp v e * D.levelOp p r s h i e - D.levelOp p r s h i e * D.readOp v e) *
      D.positiveMat p r s e = 0 := by
  let F := D.levelOp p r s h i e
  let U := D.positiveMat p r s e
  let P := D.readOp v e
  let c (j : D.Row e) := phi (D.count e j i / h i)
  have hu : F * U = U * diagonal c := D.level_mul_basis hp hp' hr hr' hs hs' h i e
  have he (j l : D.Row e) (hl : D.count e l i = D.count e j i) :
      (fun x => U x l) ∈ eig F (c j) := by
    change F *ᵥ (fun x => U x l) = _
    funext x
    change (F * U) x l = c j * U x l
    rw [hu, mul_diagonal, mul_comm]
    simp [c, hl]
  have hm (j : D.Row e) : (fun x => (P * U) x j) ∈ eig F (c j) := by
    cases v with
    | inl a =>
      exact D.query_point_mem hp hp' hr hr' hs hs' j a ha (fun t ht _ l hu hh =>
        he j l (D.point_count_eq hne ht hu hh))
    | inr y =>
      by_cases hh : D.Hit e.1.1 y
      · have hy : e.1.2 ≠ y := ha
        have hP : D.readOp (.inr y) e = 0 := by
          ext x z
          simp [readOp, bitDiag, posRead, hh, Ne.symm hy]
        change (fun x => (D.readOp (.inr y) e * U) x j) ∈ _
        rw [hP, Matrix.zero_mul]
        exact (eig F (c j)).zero_mem
      exact D.query_label_mem p hr hr' hs hs' j y hh (fun _ l hu hb =>
        he j l (D.label_count_eq (hne y.1 (mem_singleton_self _)) hu hb))
  change (P * F - F * P) * U = 0
  rw [Matrix.sub_mul, Matrix.mul_assoc, hu, ← Matrix.mul_assoc, Matrix.mul_assoc F, sub_eq_zero]
  ext x j
  have hcol : F *ᵥ (fun y => (P * U) y j) = c j • (fun y => (P * U) y j) := hm j
  rw [mul_diagonal, mul_comm]
  exact (congrFun hcol x).symm

theorem moving_support (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (i : Fin (k + 1)) (l : List (Fin (k + 1))) (e : D.edges)
    (hn : D.moving p r s h v i l e ≠ 0) :
    ∃ t ∈ D.queryPaths v, Shared i t e.1.2.1 := by
  by_contra! he
  apply hn
  unfold moving cutError bare
  by_cases ha : D.away v e
  · have h0 := D.off_prefix hp hp' hr hr' hs hs' h v i ha he
    cases l with
    | nil =>
      rw [applyCuts_nil, onlyOn, ite_eq_left ha, block, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        h0, Matrix.zero_mul, Matrix.zero_mul]
    | cons u l =>
      rw [applyCuts_cons, ← Matrix.mul_assoc]
      generalize (D.readOp v e * D.levelOp p r s h i e -
        D.levelOp p r s h i e * D.readOp v e) = W at h0 ⊢
      rw [levelOp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.zero_mul]
  rw [applyCuts_onlyOn, onlyOn, ite_eq_right ha, Matrix.mul_zero]

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
