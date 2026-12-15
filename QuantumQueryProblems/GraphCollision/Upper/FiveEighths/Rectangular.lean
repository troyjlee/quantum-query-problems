import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Public
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Recursion

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Unrestricted bipartite graph collision

The logarithm charges the ambient vertex type. Isolated vertices are allowed
on either side or outside the two sides.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity FiveEighths Finset


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {X Y : ℝ}

/-- Query budget for sides bounded by X and Y, with 1 ≤ Y ≤ X. -/
noncomputable def rectangularBudget (n : ℕ) (X Y : ℝ) : ℕ :=
  isolationBudget n ⌈overheadN n ^ 700 *
    max (Real.sqrt X) (X ^ ((3 : ℝ) / 8) * Y ^ ((1 : ℝ) / 4))⌉₊

/-- This algorithm works on every input, with no promise on the number of collisions. -/
theorem exists_rectangular (s : Sides G A B) (hs : FitsSides A B X Y)
    (hy : 1 ≤ Y) (hxy : Y ≤ X) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
      ComputesWithErrorOn alg (rectangularBudget (Fintype.card V) X Y)
        id (graphCollision G) (1 / 16) := by
  obtain ⟨_,⟨W,fw,dw,alg,h⟩,yes,no⟩ := s.exists_isolatedTest
    (fun _ le => (s.mono le).thinTest_rect hs hy hxy)
  refine ⟨W,fw,dw,alg,fun x => ?_⟩
  unfold rectangularBudget
  unfold rectCost at h
  rw [h x]
  by_cases hc : HasCollision G x
  · rw [(graphCollision_eq_true_iff x).mpr hc]
    exact yes x hc
  · rw [Bool.eq_false_iff.mpr (mt (graphCollision_eq_true_iff x).mp hc)]
    exact no x hc

/-- Explicit rectangular bound. The sizes can be supplied in either orientation. -/
theorem fiveEighths_rectangular (s : Sides G A B) (hs : FitsSides A B X Y)
    (hy : 1 ≤ Y) (hxy : Y ≤ X) :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      fiveEighthsConstant *
        max (Real.sqrt X) (X ^ ((3 : ℝ) / 8) * Y ^ ((1 : ℝ) / 4)) *
        (1 + Real.log (Fintype.card V + 1)) ^ 2101 := by
  obtain ⟨_,_,_,_,h⟩ := exists_rectangular s hs hy hxy
  have hq := qQueryOn_le (h.mono (by norm_num : (1 : ℝ) / 16 ≤ 1 / 3))
  exact (Nat.cast_le.mpr hq).trans
    (isolationBudget_overhead_le _ ((Real.one_le_sqrt.mpr (hy.trans hxy)).trans (le_max_left _ _)))

end QuantumQueryProblems.GraphCollision.Upper
