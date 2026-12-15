import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Geometry
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.GlobalCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Closing the recursion on exceptional rows

The error allowance is proportional to the number of original rows in
an invocation. The small side case costs one elementary test. For larger
sides the target for the recursive call decreases by a factor P^50.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}
variable {P ε t X Y : ℝ} {L l : ℕ}

theorem Decides.weaken {q q' : ℕ} {ε ε' : ℝ} (d : Decides G A B q ε)
    (hq : q ≤ q') (he : ε ≤ ε') : Decides G A B q' ε' :=
  Procedure.weaken d (fun _ => id) (fun _ _ _ => id) hq he

theorem Sides.small_decides (hg : Sides G A B)
    (o : Overhead (Fintype.card V) P ε 400 L l) (ht : 1 ≤ t)
    (ha : (A.card : ℝ) ≤ t ^ 2) (hb : (B.card : ℝ) ≤ t ^ 2)
    (small : (A.card : ℝ) ≤ t ∨ (B.card : ℝ) ≤ t) :
    Decides G A B (subBudget P t) ε := by
  classical
  have h₁ := o.elementary_le_sub ht
  rcases small with h | h
  · exact (hg.exists_small o.large ht h hb o.error o.log o.log_error).weaken
      (fun _ _ => trivial) (fun _ _ _ => id) h₁ le_rfl
  · exact (hg.flip.exists_small o.large ht h ha o.error o.log o.log_error).weaken
      (fun _ _ => trivial) (fun _ _ _ => id) h₁ le_rfl

theorem Sides.recursive_call (hg : Sides G A B)
    (o : Overhead (Fintype.card V) P ε 400 L l)
    (ht : Target X Y P t 400) (hs : FitsSides A B X Y)
    (ha : 1 ≤ A.card) (sub : Smaller A B P 400 (subBudget P t) (subError A.card P ε)) :
    Decides G A B ⌈P ^ 600 * t⌉₊ (A.card * P ^ 12 * ε) := by
  classical
  have h₁ : elementaryBudget P t ≤ roundBudget (Fintype.card V) P t :=
    Nat.le_add_right _ _
  have h₂ : partCount (Fintype.card V) * pieceRoundBudget P t 400 (subBudget P t) ≤
      roundBudget (Fintype.card V) P t := Nat.le_add_left _ _
  have pr := invocation o hg ht hs sub (o.subError_nonneg _) (le_refl (roundError A.card P ε))
    (o.log_roundError _) h₁ h₂
  refine pr.weaken (o.global_budget ht.one) ?_
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using o.global_error ha

theorem Sides.decides_rect (hg : Sides G A B)
    (o : Overhead (Fintype.card V) P ε 400 L l)
    (ht : Target X Y P t 400) (hs : FitsSides A B X Y) (ha : 1 ≤ A.card) :
    Decides G A B ⌈P ^ 600 * t⌉₊ (A.card * P ^ 12 * ε) := by
  classical
  have hp := o.pos
  have he := o.error
  induction n : A.card using Nat.strong_induction_on generalizing A B G t X Y with
  | h n ih =>
    rw [← n]
    refine hg.recursive_call o ht hs ha ?_
    intro S hS hs' T hT H sh
    have hsm : ε ≤ subError A.card P ε := by
      unfold subError
      exact le_add_of_nonneg_right (by positivity)
    by_cases small : (S.card : ℝ) ≤ t ∨ (T.card : ℝ) ≤ t
    · obtain ⟨ha',hb'⟩ := (hs.mono hS hT).both ht.order ht.size
      exact (sh.small_decides o ht.one ha' hb' small).weaken le_rfl hsm
    push Not at small
    obtain ⟨x,y,fit,target⟩ := hs.child o.large ht hS hs' hT small.1 small.2
    have hlt : S.card < _ := child_strict o.large ha hs'
    have hpos : 1 ≤ S.card := by
      have hlt' := lt_of_le_of_lt ht.one small.1
      exact_mod_cast hlt'.le
    have pr := ih S.card (hlt.trans_eq n) sh target fit hpos rfl
    refine pr.weaken ?_ ?_
    · unfold subBudget
      exact le_of_eq (congrArg Nat.ceil (show P ^ 600 * (t / P ^ 50) = P ^ 550 * t
        by field_simp))
    · unfold subError
      refine le_trans ?_ (le_add_of_nonneg_left he.le)
      gcongr

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
