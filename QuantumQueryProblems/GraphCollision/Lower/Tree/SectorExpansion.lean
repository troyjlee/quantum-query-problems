import QuantumQueryProblems.GraphCollision.Lower.Tree.Action
import QuantumQueryProblems.GraphCollision.Lower.Tree.Sector

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Point-query columns with a prescribed assignment
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section


theorem rot_dual {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (c b : Bool) :
    (if b = c then (1 : ℝ) else 0) =
      rot p false c * rot p false b + rot p true c * rot p true b := by
  cases b <;> cases c <;> simp [rot] <;>
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt (sub_nonneg.mpr hp')]

variable {A H T : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
  [Fintype T] [DecidableEq T]

namespace Rule

variable (R : Rule A T H) [DecidableEq R.Index] {p : ℝ} {q : H → ℝ} {a : A} {t : T}

theorem releasePoint_hidden (q : H → ℝ) {j : R.Index} {S : Finset H}
    (hS : S ⊆ R.fresh a j) {g : H} (hg : g ∉ R.fresh a j) (b : Bool) :
    R.hidden q (R.releasePoint a j S) g b = R.hidden q j g b := by
  by_cases he : ∃ d, R.forced (R.reduced a j) g d
  · obtain ⟨d,hd⟩ := he
    rw [R.hidden_forced _ (s := R.releasePoint a j S) hd,
      R.hidden_forced _ (R.reduced_forced hd)]
  have he' : ¬ ∃ d, R.forced j.1.1 g d :=
    fun hh => hg ((R.mem_fresh _ _ _).mpr ⟨hh,he⟩)
  rw [R.hidden_free _ (s := R.releasePoint a j S) he,R.hidden_free _ he',
    R.release_marker hS,ite_eq_right (fun hn => hg (hS hn))]

theorem pointMap_expansion (p : ℝ) (hq : ∀ g, 0 ≤ q g) (hq' : ∀ g, q g ≤ 1)
    (x : A ⊕ H → Bool) (j : R.Sector a t) :
    (R.basis p q * (R.pointMap a t q hq hq').mat) x j =
      word p (R.reduced a j.1) (R.hidden q j.1) x := by
  let E := R.pointMap a t q hq hq'
  let F (g : H) := R.hidden q j.1 g (x (.inr g))
  let G (S : Finset H) (g : H) := R.hidden q (R.releasePoint a j.1 S) g (x (.inr g))
  let U (b : Bool) (g : H) := rot (q g) b (x (.inr g))
  have hh : ∏ g, F g = ∑ S ∈ (E.free j).powerset,
      tensor (E.first j) (E.second j) (E.free j) S * ∏ g, G S g := by
    apply tensor_product _ _ _ _ (U false) (U true)
    · intro g hg
      obtain ⟨b,hb⟩ := ((R.mem_fresh _ _ _).mp hg).1
      rw [show F g = _ from R.hidden_forced q hb (x (.inr g))]
      change _ = rot _ false (R.forcedValue _ _) * _ + rot _ true (R.forcedValue _ _) * _
      rw [R.forced_value hb]
      exact rot_dual (hq g) (hq' g) _ _
    · intro S hS g hg
      rw [show G S g = _ from R.hidden_free q (s := R.releasePoint a j.1 S)
          ((R.mem_fresh _ _ _).mp hg).2 (x (.inr g)), R.release_marker hS, R.zero_fresh hg]
      split <;> rfl
    · intro S hS g hg
      exact R.releasePoint_hidden _ hS hg _
  let c := ∏ u, rot p (R.reduced a j.1 u).isSome (x (.inl u))
  rw [Expansion.left_mul]
  change _ = c * ∏ g, F g
  rw [hh,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [R.column_word,mul_left_comm]
  rfl

def sectorId (a : A) (t : T) : Matrix R.Index (R.Sector a t) ℝ :=
  of fun i j => if i = j.1 then 1 else 0

def sectorOp (a : A) (t : T) (p : ℝ) (q : H → ℝ)
    (hq : ∀ g, 0 ≤ q g) (hq' : ∀ g, q g ≤ 1) : Matrix R.Index (R.Sector a t) ℝ :=
  (1 - p) • R.sectorId a t + (√p * √(1 - p)) • (R.pointMap a t q hq hq').mat

private theorem rot_project {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) :
    (1 - p) * rot p true b + (√p * √(1 - p)) * rot p false b =
      if b then rot p true b else 0 := by
  cases b
  · simp only [rot,Bool.false_eq_true,ite_false,ite_true]
    linear_combination √p * Real.sq_sqrt (sub_nonneg.mpr hp')
  simp only [rot,Bool.false_eq_true,ite_false,ite_true]
  linear_combination √(1 - p) * Real.sq_sqrt hp

theorem sectorOp_column (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ g, 0 ≤ q g) (hq' : ∀ g, q g ≤ 1)
    (x : A ⊕ H → Bool) (j : R.Sector a t) :
    (R.basis p q * R.sectorOp a t p q hq hq') x j =
      if x (.inl a) then R.basis p q x j.1 else 0 := by
  have he : (R.basis p q * R.sectorId a t) x j = R.basis p q x j.1 := by
    simp [mul_apply,sectorId]
  rw [sectorOp,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,he,
    R.pointMap_expansion,R.column_word]
  let c := (∏ u ∈ univ.erase a, rot p (j.1.1.1 u).isSome (x (.inl u))) *
    ∏ g, R.hidden q j.1 g (x (.inr g))
  have h1 : word p j.1.1.1 (R.hidden q j.1) x = rot p true (x (.inl a)) * c := by
    rw [word,← mul_prod_erase _ _ (mem_univ a),mul_assoc,j.2]
    rfl
  have h0 : word p (R.reduced a j.1) (R.hidden q j.1) x = rot p false (x (.inl a)) * c := by
    rw [word,← mul_prod_erase _ _ (mem_univ a),mul_assoc,R.reduced_self]
    refine congrArg (rot _ false _ * ·) (congrArg (· * _) (prod_congr rfl fun u hu => ?_))
    rw [R.reduced_off _ (mem_erase.mp hu).1]
  rw [h1,h0,← mul_assoc _ (rot p true _) c,← mul_assoc _ (rot p false _) c,
    ← add_mul,rot_project hp hp',ite_mul,zero_mul]

end Rule

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
