import QuantumQueryProblems.GraphCollision.Lower.Tree.SectorMoment

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Recovering a compressed point projection from its assigned columns

At a marked physical string the coin is one. At the string with this coin
flipped the projection vanishes. The two rotated coordinates imply an exact
identity with the projection onto assigned columns, before any cutoffs.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {A H T : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
  [Fintype T] [DecidableEq T]

namespace Rule

variable (R : Rule A T H) {p : ℝ} {q : H → ℝ} {a : A} {t : T}

def assignedOp (a : A) : Matrix R.Index R.Index ℝ :=
  diagonal fun j => if (j.1.1 a).isSome then 1 else 0

theorem sectorId_mul (a : A) (t : T) :
    R.sectorId a t * (R.sectorId a t)ᵀ = diagonal fun j => if j.1.1 a = some t then 1 else 0 := by
  ext i l
  rw [mul_apply]
  by_cases he : i = l
  · subst l
    rw [diagonal_apply_eq]
    by_cases hi : i.1.1 a = some t
    · let j : R.Sector a t := ⟨i,hi⟩
      rw [ite_eq_left hi,sum_eq_single_of_mem j (mem_univ _)]
      · simp [j,sectorId]
      intro u _ hu
      have hn : i ≠ u.1 := fun hh => hu (Subtype.ext hh.symm)
      simp [sectorId,hn]
    rw [ite_eq_right hi]
    refine sum_eq_zero fun u _ => ?_
    have hn : i ≠ u.1 := by
      rintro rfl
      exact hi u.2
    simp [sectorId,hn]
  rw [diagonal_apply_ne _ he]
  refine sum_eq_zero fun j _ => ?_
  by_cases hi : i = j.1
  · have hn : l ≠ j.1 := fun hh => he (hi.trans hh.symm)
    simp [sectorId,hn]
  simp [sectorId,hi]

theorem assignedOp_sum (a : A) (L : Finset T) (hl : ∀ t, R.allow a t → t ∈ L) :
    R.assignedOp a = ∑ t ∈ L, R.sectorId a t * (R.sectorId a t)ᵀ := by
  ext i j
  simp only [R.sectorId_mul,assignedOp,Matrix.sum_apply]
  by_cases he : i = j
  · subst j
    simp only [diagonal_apply_eq]
    cases ht : i.1.1 a with
    | none => simp
    | some t => simp [hl t (i.2.1 _ _ ht)]
  simp [diagonal_apply_ne _ he]

private theorem assigned_coin (hp : 0 ≤ p) (hp' : p ≤ 1) (c : Bool) :
    rot p c true * (if c then 1 else 0) =
      (1 - p) * rot p c true - (√p * √(1 - p)) * rot p c false := by
  cases c <;> simp [rot]
  · linear_combination √p * Real.sq_sqrt (sub_nonneg.mpr hp')
  linear_combination -√(1 - p) * Real.sq_sqrt hp

theorem assignedOp_row (hp : 0 ≤ p) (hp' : p ≤ 1) (q : H → ℝ) (a : A) (x : A ⊕ H → Bool)
    (hx : x (.inl a) = true) (j : R.Index) :
    (R.basis p q * R.assignedOp a) x j =
      (1 - p) * R.basis p q x j - (√p * √(1 - p)) * R.basis p q (toggle (.inl a) x) j := by
  let f := R.factor p q j
  let u : A ⊕ H := .inl a
  have hsame : ∏ v ∈ univ.erase u, f v (toggle u x v) = ∏ v ∈ univ.erase u, f v (x v) :=
    prod_congr rfl fun v hv => by rw [toggle,ite_eq_right (mem_erase.mp hv).1]
  rw [assignedOp,mul_diagonal]
  let c := ∏ v ∈ univ.erase u, f v (x v)
  have h1 : R.basis p q x j = rot p (j.1.1 a).isSome true * c := by
    rw [basis,prodMat,of_apply,← mul_prod_erase _ _ (mem_univ (.inl a)),hx]
    rfl
  have h0 : R.basis p q (toggle (.inl a) x) j = rot p (j.1.1 a).isSome false * c := by
    change (∏ v, f v (toggle u x v)) = _
    rw [← mul_prod_erase _ _ (mem_univ u),toggle_self,hsame,show x u = true from hx]
    rfl
  rw [h1,h0]
  linear_combination c * assigned_coin hp hp' (j.1.1 a).isSome

variable (a : A) (P : Matrix (A ⊕ H → Bool) (A ⊕ H → Bool) ℝ)
  (Q : Matrix R.Index R.Index ℝ)

theorem assigned_compression (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ g, 0 ≤ q g) (hq' : ∀ g, q g ≤ 1)
    (mark : (A ⊕ H → Bool) → Bool)
    (hP : P = diagonal fun x => if mark x then 1 else 0)
    (hmark : ∀ x, mark x = true → x (.inl a) = true)
    (hQ : R.basis p q * Q = P * R.basis p q) :
    Q * R.assignedOp a * Q = (1 - p) • Q := by
  let U := R.basis p q
  have hu : Uᵀ * U = 1 := R.basis_iso hp hp' hq hq'
  have he : U * (Q * R.assignedOp a * Q) = U * ((1 - p) • Q) := by
    change R.basis p q * _ = R.basis p q * _
    rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,hQ,
      Matrix.mul_assoc,Matrix.mul_assoc,hP]
    ext x j
    rw [diagonal_mul, Matrix.smul_apply,diagonal_mul,smul_eq_mul]
    by_cases hm : mark x = true
    · rw [ite_eq_left hm,one_mul,one_mul]
      have hx := hmark x hm
      have hn : mark (toggle (.inl a) x) ≠ true := by
        intro hm'
        have hh := hmark _ hm'
        simp [hx] at hh
      have he (w : A ⊕ H → Bool) : (R.basis p q * Q) w j =
          (if mark w then 1 else 0) * R.basis p q w j := by
        rw [hQ,hP,diagonal_mul]
      calc
        _ = (1 - p) * (R.basis p q * Q) x j -
            (√p * √(1 - p)) * (R.basis p q * Q) (toggle (.inl a) x) j := by
          rw [← Matrix.mul_assoc,mul_apply]
          simp only [R.assignedOp_row hp hp' q a x hx]
          simp only [mul_apply,mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [he,he,ite_eq_left hm,ite_eq_right hn,zero_mul,one_mul,mul_zero,sub_zero]
    simp [hm]
  simpa only [← Matrix.mul_assoc,hu,Matrix.one_mul] using congrArg (Uᵀ * ·) he

theorem sector_partition (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ g, 0 ≤ q g) (hq' : ∀ g, q g ≤ 1)
    (mark : (A ⊕ H → Bool) → Bool)
    (hP : P = diagonal fun x => if mark x then 1 else 0)
    (hmark : ∀ x, mark x = true → x (.inl a) = true)
    (hQ : R.basis p q * Q = P * R.basis p q)
    (L : Finset T) (hl : ∀ t, R.allow a t → t ∈ L)
    (hc : ∀ t ∈ L, ∀ (j : R.Sector a t) x,
      (P * R.basis p q) x j.1 = if x (.inl a) then R.basis p q x j.1 else 0) :
    (1 - p) • Q = ∑ t ∈ L, R.sectorOp a t p q hq hq' * (R.sectorOp a t p q hq hq')ᵀ := by
  let U := R.basis p q
  have hu : Uᵀ * U = 1 := R.basis_iso hp hp' hq hq'
  have huq : U * Q = P * U := hQ
  have hq'₁ : Q = Uᵀ * (P * U) := by rw [← huq,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hs : Qᵀ = Q := by
    rw [hq'₁,transpose_mul,transpose_mul,transpose_transpose,hP,diagonal_transpose,
      Matrix.mul_assoc]
  have he (t : T) (ht : t ∈ L) : Q * R.sectorId a t = R.sectorOp a t p q hq hq' := by
    have he' : U * (Q * R.sectorId a t) = U * R.sectorOp a t p q hq hq' := by
      rw [← Matrix.mul_assoc,huq]
      ext x j
      have hh : (P * U * R.sectorId a t) x j = (P * U) x j.1 := by
        simp only [mul_apply,sectorId,of_apply,mul_ite,mul_one,mul_zero,
          sum_ite_eq',mem_univ,ite_true]
      rw [hh]
      exact (hc t ht j x).trans (R.sectorOp_column hp hp' hq hq' x j).symm
    simpa only [← Matrix.mul_assoc,hu,Matrix.one_mul] using congrArg (Uᵀ * ·) he'
  rw [← R.assigned_compression a P Q hp hp' hq hq' mark hP hmark hQ,
    R.assignedOp_sum a L hl,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [← he _ ht,transpose_mul,hs]
  simp only [Matrix.mul_assoc]

end Rule

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
