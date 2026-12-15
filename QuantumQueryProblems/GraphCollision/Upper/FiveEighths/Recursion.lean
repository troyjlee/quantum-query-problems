import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Recurrence
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedProcedure
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Overhead

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The recursive algorithm at the rectangular and balanced targets

For a bipartite graph the row promise is needed only on positive inputs.
Negative inputs automatically satisfy it. The signed isolation argument will
remove this last promise before passing to the double cover.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}
variable {X Y z : ℝ}

/-- Any common upper bound on the two terms of the rectangular target suffices. -/
theorem Sides.thinTest_bounded (h : Sides G A B) (hs : FitsSides A B X Y)
    (hy : 1 ≤ Y) (hxy : Y ≤ X) (hz : 1 ≤ z) (hX : X ≤ z ^ 2)
    (h8 : X ^ 3 * Y ^ 2 ≤ z ^ 8) :
    ThinTest G A B ⌈overheadN (Fintype.card V) ^ 700 * z⌉₊ := by
  let n := Fintype.card V
  let P := overheadN n
  let ε := errorN n
  let t := P ^ 100 * z
  have o : Overhead n P ε 400 (levelN n) (amplificationN n) := overheadN_spec n
  have hp := o.pos
  have hp1 := o.one
  have he := o.error
  have ht : z ≤ t := le_mul_of_one_le_left (zero_le_one.trans hz) (one_le_pow₀ hp1)
  have ht' := hz.trans ht
  have hx : X ≤ t ^ 2 := hX.trans (pow_le_pow_left₀ (zero_le_one.trans hz) ht 2)
  have err : ε ≤ 1 / 3 := by
    refine le_trans ?_ (errorN_small n)
    exact le_mul_of_one_le_left he.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) (by simp))
  by_cases small : (A.card : ℝ) ≤ t ∨ (B.card : ℝ) ≤ t
  · obtain ⟨ha,hb⟩ := hs.both hxy hx
    have p := h.small_decides o ht' ha hb small
    have hcost : subBudget P t ≤ ⌈P ^ 700 * z⌉₊ := by
      unfold subBudget t
      apply Nat.ceil_mono
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 (by decide)) (zero_le_one.trans hz)
    exact Procedure.thinTest (p.weaken hcost le_rfl) err
  push Not at small
  have htY : t ≤ Y := hs.elim (fun k => small.2.le.trans k.2) (fun k => small.1.le.trans k.1)
  have hA : 1 ≤ A.card := by exact_mod_cast ht'.trans small.1.le
  have target : Target X Y P t 400 := by
    refine ⟨hy,hxy,hx.trans (pow_le_pow_left₀ (zero_le_one.trans ht') htY 2),ht',hx,?_⟩
    exact (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)).trans (le_of_eq (by unfold t; ring))
  have p := h.decides_rect o target hs hA
  have hcost : ⌈P ^ 600 * t⌉₊ = ⌈P ^ 700 * z⌉₊ := by
    exact congrArg Nat.ceil (show P ^ 600 * t = P ^ 700 * z by unfold t; ring)
  rw [hcost] at p
  refine Procedure.thinTest p (le_trans ?_ (errorN_small n))
  have hA' : (A.card : ℝ) ≤ (n : ℝ) + 1 :=
    le_trans (Nat.cast_le.mpr (card_le_univ A)) (le_add_of_nonneg_right zero_le_one)
  change (A.card : ℝ) * P ^ 12 * ε ≤ P ^ 20 * (n + 1 : ℝ) * ε
  rw [mul_comm (A.card : ℝ)]
  gcongr
  norm_num

/-- Rectangular bound with the larger side denoted by X. -/
theorem Sides.thinTest_rect (h : Sides G A B) (hs : FitsSides A B X Y)
    (hy : 1 ≤ Y) (hxy : Y ≤ X) :
    ThinTest G A B ⌈overheadN (Fintype.card V) ^ 700 *
      max (Real.sqrt X) (rectCost X Y)⌉₊ := by
  have hx := hy.trans hxy
  have h₁ : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hx
  have h₂ := zero_le_one.trans hx
  have h₃ := zero_le_one.trans hy
  refine h.thinTest_bounded hs hy hxy (h₁.trans (le_max_left _ _)) ?_ ?_
  · exact (Real.sq_sqrt h₂).symm.le.trans (pow_le_pow_left₀
      (Real.sqrt_nonneg _) (le_max_left _ _) 2)
  · exact (rectCost_pow h₂ h₃).symm.le.trans (pow_le_pow_left₀
      (by unfold rectCost; positivity) (le_max_right _ _) 8)

/-- Equal side bounds give the five-eighths exponent. -/
theorem Sides.thinTest (h : Sides G A B) {n : ℕ}
    (ha : A.card ≤ n) (hb : B.card ≤ n) (hn : 1 ≤ n) :
    ThinTest G A B ⌈overheadN (Fintype.card V) ^ 700 * (n : ℝ) ^ ((5 : ℝ) / 8)⌉₊ := by
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : FitsSides A B n n := Or.inl ⟨Nat.cast_le.mpr ha,Nat.cast_le.mpr hb⟩
  have hmax : Real.sqrt n ≤ (n : ℝ) ^ ((5 : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  have test := h.thinTest_rect hs h₁ le_rfl
  rwa [rectCost_balanced (Nat.cast_nonneg n),max_eq_right hmax] at test

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
