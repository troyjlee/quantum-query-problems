import QuantumQueryProblems.MinimumSTCut.Lower.Classification
import QuantumQueryProblems.MinimumSTCut.Lower.Endpoints
import QuantumQueryProblems.MinimumSTCut.Lower.OrderedArray

set_option linter.style.header false

/-!
# Query lower bounds on the fixed-terminal hard family

The two separate endpoint statements concern the exact value and an optimal source shore.
Both use the same sorted weighted adjacency-array oracle.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open QuantumQueryComplexity MinimumCut
open MinimumCut.Lower (hw)

variable {q W : ℕ}

private theorem cost_isolate_eq_twice_middle (hq : 8 ∣ q) (z : OffDiag q → Bool) :
    cutWeight (hardGraph q W z) (isolateShore q) = 2 * (countingLevel q W : ℚ) := by
  rw [cutWeight_isolateShore, countingLevel]
  have hdiv : q / 4 = 2 * (q / 8) := by omega
  rw [hdiv]
  push_cast
  ring

private theorem lower_shore_cost (z : OffDiag q → Bool) (hd : 1 ≤ countingLevel q W)
    (hz : hw z = countingLevel q W - 1) :
    cutWeight (hardGraph q W z) (splitShore q) = 2 * (countingLevel q W : ℚ) - 2 := by
  rw [cutWeight_splitShore, hz, Nat.cast_sub hd]
  push_cast
  ring

theorem grid_countingScale (hq : 8 ≤ q) (hq8 : 8 ∣ q) (W : ℕ) :
    ((4 * q + 1 : ℕ) : ℝ) * Real.sqrt (((4 * q + 1 : ℕ) : ℝ) * W) / 6120 ≤
      Real.sqrt ((Fintype.card (OffDiag q) : ℝ) * countingLevel q W) / 102 := by
  set n : ℝ := ((4 * q + 1 : ℕ) : ℝ) with hn
  have hnq : n ≤ 5 * (q : ℝ) := by
    rw [hn]
    exact_mod_cast (show 4 * q + 1 ≤ 5 * q by omega)
  have hW : (0 : ℝ) ≤ W := by positivity
  have hroot : Real.sqrt (n * W) ≤ 3 * Real.sqrt ((q : ℝ) * W) := by
    have hqW : 0 ≤ (q : ℝ) * W := by positivity
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
    rw [Real.sq_sqrt (mul_nonneg (by rw [hn]; positivity) hW), mul_pow, Real.sq_sqrt hqW]
    nlinarith [mul_le_mul_of_nonneg_right hnq hW]
  have hp : n * Real.sqrt (n * W) ≤ 5 * (q : ℝ) * (3 * Real.sqrt ((q : ℝ) * W)) :=
    mul_le_mul hnq hroot (by positivity) (by positivity)
  calc
    n * Real.sqrt (n * W) / 6120
        ≤ 5 * (q : ℝ) * (3 * Real.sqrt ((q : ℝ) * W)) / 6120 :=
      div_le_div_of_nonneg_right hp (by positivity)
    _ = (q : ℝ) * Real.sqrt ((q : ℝ) * W) / 408 := by ring
    _ ≤ _ := countingScale (W := W) hq hq8

/-- The upper counting layer saturates at the fixed sink cut. -/
theorem hard_value_upper_layer (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (z : OffDiag q → Bool) (hz : hw z = countingLevel q W + 1) :
    stMinCut (hardGraph q W z) (source q) (terminal q) = 2 * (countingLevel q W : ℚ) := by
  rw [hardGraph_stMinCut z hq hW, ← cutWeight_isolateShore z, cost_isolate_eq_twice_middle hq8, hz]
  push_cast
  exact min_eq_left (by linarith)

/-- The lower counting layer is governed by the variable cut. -/
theorem hard_value_lower_layer (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (hd : 1 ≤ countingLevel q W) (z : OffDiag q → Bool) (hz : hw z = countingLevel q W - 1) :
    stMinCut (hardGraph q W z) (source q) (terminal q) = 2 * (countingLevel q W : ℚ) - 2 := by
  rw [hardGraph_stMinCut z hq hW, ← cutWeight_isolateShore z, cost_isolate_eq_twice_middle hq8,
    ← cutWeight_splitShore z, lower_shore_cost z hd hz]
  exact min_eq_right (by linarith)

/-- Every optimum on the upper layer isolates the sink. -/
theorem hard_shore_upper_layer (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (z : OffDiag q → Bool) (hz : hw z = countingLevel q W + 1) {S : Finset (Fin (4 * q + 1))}
    (hS : IsMinSTShore (hardGraph q W z) (source q) (terminal q) S) : S = isolateShore q := by
  apply thresholdShore_of_threshold_lt (isolateShore_feasible (by omega))
    (fun T hT hi hs => isolateShore_lt_other z hq hW hT hi hs) ?_ hS
  rw [cost_isolate_eq_twice_middle hq8, cutWeight_splitShore, hz]
  push_cast
  linarith

/-- No optimum on the lower layer isolates the sink. -/
theorem hard_shore_lower_layer_ne_isolate (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (hd : 1 ≤ countingLevel q W) (z : OffDiag q → Bool) (hz : hw z = countingLevel q W - 1)
    {S : Finset (Fin (4 * q + 1))}
    (hS : IsMinSTShore (hardGraph q W z) (source q) (terminal q) S) : S ≠ isolateShore q := by
  intro heq
  have hval := (isMinSTShore_iff.mp hS).2
  rw [heq, cost_isolate_eq_twice_middle hq8, hard_value_lower_layer hq hq8 hW hd z hz] at hval
  linarith

/-- Exact value requires the local counting lower bound, on the original sorted array oracle. -/
theorem ordered_value_lower (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (hWq : W ≤ q)
    {C O Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (valueDecode : O → ℚ)
    (A : QAlg (ArrayQuery (4 * q + 1)) (ArrayAnswer (4 * q + 1) C) O Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun x : CountPromise (OffDiag q) (countingLevel q W) => orderedRead code (hardGraph q W x.1))
      (fun x o => IsValueOutput valueDecode (hardGraph q W x.1) (source q) (terminal q) o)
      (1 / 3)) :
    ((4 * q + 1 : ℕ) : ℝ) * Real.sqrt (((4 * q + 1 : ℕ) : ℝ) * W) / 6120 ≤ T := by
  obtain ⟨hd, hN⟩ := countingParams hq hW hWq
  refine (grid_countingScale hq hq8 W).trans ?_
  refine value_lower_of_two_shores hd hN (isLocal_orderedRead (by omega) hW code)
    (isolateShore_feasible (by omega)) (splitShore_feasible (by omega))
    (upperValue := 2 * (countingLevel q W : ℚ)) (lowerValue := 2 * (countingLevel q W : ℚ) - 2)
    (by linarith) (fun x => cost_isolate_eq_twice_middle hq8 x.1)
    (fun x S hS hi hs => isolateShore_lt_other x.1 hq hW hS hi hs)
    ?_ (fun x hx => lower_shore_cost x hd hx) valueDecode A T hA
  intro x hx
  rw [cutWeight_splitShore, hx]
  push_cast
  linarith

/-- Returning any optimal source shore requires the same number of queries. -/
theorem ordered_shore_lower (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (hWq : W ≤ q)
    {C Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C)
    (A : QAlg (ArrayQuery (4 * q + 1)) (ArrayAnswer (4 * q + 1) C)
      (Finset (Fin (4 * q + 1))) Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun x : CountPromise (OffDiag q) (countingLevel q W) => orderedRead code (hardGraph q W x.1))
      (fun x S => IsMinSTShore (hardGraph q W x.1) (source q) (terminal q) S) (1 / 3)) :
    ((4 * q + 1 : ℕ) : ℝ) * Real.sqrt (((4 * q + 1 : ℕ) : ℝ) * W) / 6120 ≤ T := by
  obtain ⟨hd, hN⟩ := countingParams hq hW hWq
  refine (grid_countingScale hq hq8 W).trans ?_
  refine shore_lower_of_two_shores hd hN (isLocal_orderedRead (by omega) hW code)
    (isolateShore_feasible (by omega)) (splitShore_feasible (by omega))
    (fun x S hS hi hs => isolateShore_lt_other x.1 hq hW hS hi hs) ?_ ?_ A T hA
  · intro x hx
    rw [cost_isolate_eq_twice_middle hq8, cutWeight_splitShore, hx]
    push_cast
    linarith
  · intro x hx
    rw [cost_isolate_eq_twice_middle hq8, lower_shore_cost x hd hx]
    linarith

end QuantumQueryProblems.MinimumSTCut.Lower
