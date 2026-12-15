import QuantumQueryProblems.GraphCollision.Lower.Tree.Cross

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Splitting the planted point

In a physical coordinate the marked point is a superposition of the default
and the excited index. The excited part has orthogonal ranges for distinct
planted points incident to a fixed planted label.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e f : D.edges}

/-- Excite just the planted point relative to the positive product column. -/
def oneFactor (p r s : ℝ) (e : D.edges) (i : D.Row e) (v : A ⊕ Register X Y) : Bool → ℝ :=
  if v = .inl e.1.1 then rot p true else (D.positive e).factor p (bias r s) i v

def excited (p r s : ℝ) (e : D.edges) := prodMat (D.oneFactor p r s e)

def plantOne (p r s : ℝ) (e : D.edges) := √(1 - p) • D.excited p r s e

def plantZero (p r s : ℝ) (e : D.edges) := √p • D.positiveMat p r s e

def blockOne (p r s : ℝ) (w : D.Weight) (e : D.edges) :=
  D.positiveMat p r s e * diagonal (w e) * (D.plantOne p r s e)ᵀ

theorem default_at_planted (p r s : ℝ) (i : D.Row e) (b : Bool) :
    (D.positive e).factor p (bias r s) i (.inl e.1.1) b = rot p false b := by
  simp [Rule.factor, D.absent_on i (D.edge_hit e)]

theorem plant_eq (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : ℝ) (e : D.edges) :
    D.plant p r s e = D.plantZero p r s e + D.plantOne p r s e := by
  ext x i
  let v : A ⊕ Register X Y := .inl e.1.1
  let F := (D.positive e).factor p (bias r s) i
  have hn (h : A ⊕ Register X Y) (hne : h ≠ v) :
      D.plantFactor p r s e i h = F h := by
    cases h with
    | inl a =>
      have ha : a ≠ e.1.1 := fun h => hne (congrArg Sum.inl h)
      simp [plantFactor, ha, F, Rule.factor]
    | inr h => rfl
  have ho (h : A ⊕ Register X Y) (hne : h ≠ v) :
      D.oneFactor p r s e i h = F h := ite_eq_right hne
  let c := ∏ h ∈ univ.erase v, F h (x h)
  have hB : D.plant p r s e x i = D.plantFactor p r s e i v (x v) * c := by
    rw [plant, prodMat, of_apply, ← mul_prod_erase _ _ (mem_univ v)]
    exact congrArg (_ * ·) (prod_congr rfl fun h hh => by rw [hn h (mem_erase.mp hh).1])
  have hE : D.excited p r s e x i = rot p true (x v) * c := by
    rw [excited, prodMat, of_apply, ← mul_prod_erase _ _ (mem_univ v)]
    have hv : D.oneFactor p r s e i v = rot p true := ite_eq_left rfl
    rw [hv]
    exact congrArg (_ * ·) (prod_congr rfl fun h hh => by rw [ho h (mem_erase.mp hh).1])
  have hP : D.positiveMat p r s e x i = rot p false (x v) * c := by
    rw [positiveMat, Rule.basis, prodMat, of_apply, ← mul_prod_erase _ _ (mem_univ v)]
    exact congrArg (· * c) (D.default_at_planted p r s i (x v))
  have hh : D.plantFactor p r s e i v (x v) =
      √p * rot p false (x v) + √(1 - p) * rot p true (x v) := by
    have ht : D.plantFactor p r s e i v (x v) = if x v then 1 else 0 := by
      simp [plantFactor, v]
    rw [ht]
    cases x v <;> simp [rot] <;> nlinarith [Real.sq_sqrt hp, Real.sq_sqrt (sub_nonneg.mpr hp')]
  rw [hB, hh, Matrix.add_apply, plantZero, plantOne, Matrix.smul_apply, Matrix.smul_apply, hE, hP,
    smul_eq_mul, smul_eq_mul]
  ring

theorem excited_iso (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (e : D.edges) : (D.excited p r s e)ᵀ * D.excited p r s e = 1 := by
  rw [← D.positiveMat_iso hp hp' hr hr' hs hs' e]
  ext i j
  rw [excited, positiveMat, Rule.basis, prodMat_inner, prodMat_inner]
  refine prod_congr rfl fun v _ => ?_
  by_cases hv : v = .inl e.1.1
  · subst v
    simp only [oneFactor, ite_true, D.default_at_planted, rot_inner hp hp']
  simp only [oneFactor, ite_eq_right hv]

theorem excited_cross (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : ℝ)
    (hy : e.1.2 = f.1.2) (hef : e ≠ f) (i : D.Row e) (j : D.Row f) :
    ((D.excited p r s e)ᵀ * D.excited p r s f) i j = 0 := by
  have ha : e.1.1 ≠ f.1.1 := fun h => hef (Subtype.ext (Prod.ext h hy))
  have hno : j.1.1 e.1.1 = none := D.absent_on j (by rw [← hy]; exact D.edge_hit e)
  rw [excited, excited, prodMat_inner]
  refine prod_eq_zero (mem_univ (.inl e.1.1)) ?_
  simp only [oneFactor, ite_true, Sum.inl.injEq, ite_eq_right ha, Rule.factor, Sum.elim_inl, hno,
    Option.isSome_none, rot_inner hp hp']
  simp

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
