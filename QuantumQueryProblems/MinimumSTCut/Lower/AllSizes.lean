import QuantumQueryProblems.MinimumSTCut.Lower.Main
import QuantumQueryProblems.MinimumSTCut.Lower.AllSizeParams
import QuantumQueryProblems.MinimumSTCut.Lower.PaddedArray

set_option linter.style.header false
set_option linter.unusedSectionVars false

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
/-!
# The weighted sorted-array lower bound at every sufficiently large size

Pad the four-clique hard family by at most 31 source leaves. The hard graph and the two
public terminals now live on exactly `Fin n`. A public weight cap `τ ≥ 1` sets the integral
heavy weight to `min q ⌊τ⌋₊`, where the block size `q` is chosen from `n`.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open QuantumQueryComplexity MinimumCut
open MinimumCut.Lower (IsLocal)

variable {n : ℕ} {τ : ℝ}

/-- The graph promise, expressed using positive rational input weights and a real cap. -/
def HasWeightCap (τ : ℝ) (G : WGraph (Fin n)) : Prop :=
  ∀ u v, 0 < G.w u v → 1 ≤ G.w u v ∧ (G.w u v : ℝ) ≤ τ

/-- The hard family on exactly `n` labels; padding leaves use only public weight-one records. -/
noncomputable def allSizeHardGraph (hn : 33 ≤ n) (τ : ℝ) (z : OffDiag (allSizeQ n) → Bool) :
    WGraph (Fin n) :=
  padGraph (allSizeN₀_le hn) (hardGraph (allSizeQ n) (allSizeW n τ) z) (source (allSizeQ n))

/-- The fixed source on the padded label set. -/
def allSizeSource (hn : 33 ≤ n) : Fin n :=
  Fin.castLE (allSizeN₀_le hn) (source (allSizeQ n))

/-- The fixed sink on the padded label set. -/
def allSizeTerminal (hn : 33 ≤ n) : Fin n :=
  Fin.castLE (allSizeN₀_le hn) (terminal (allSizeQ n))

theorem allSizeSource_ne_terminal (hn : 33 ≤ n) :
    allSizeSource hn ≠ allSizeTerminal hn := by
  intro h
  exact source_ne_terminal (lt_of_lt_of_le (by decide : 0 < 8) (allSizeQ_ge hn))
    ((Fin.castLE_inj (hmn := allSizeN₀_le hn)).mp h)

/-- Every member of the exact-size hard family satisfies the stated weight cap. -/
theorem allSizeHardGraph_weightCap (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    (z : OffDiag (allSizeQ n) → Bool) : HasWeightCap τ (allSizeHardGraph hn τ z) := by
  intro u v huv
  have hw : (allSizeW n τ : ℝ) ≤ τ := allSizeW_le_tau hτ
  have hw1 : (1 : ℚ) ≤ allSizeW n τ := by exact_mod_cast allSizeW_pos hn hτ
  rcases padGraph_w_cases (allSizeN₀_le hn) (hardGraph (allSizeQ n) (allSizeW n τ) z)
    (source (allSizeQ n)) u v with h | h | ⟨a, b, h⟩
  · change 0 < (padGraph _ _ _).w u v at huv
    rw [h] at huv
    exact (lt_irrefl _ huv).elim
  · change 1 ≤ (padGraph _ _ _).w u v ∧ ((padGraph _ _ _).w u v : ℝ) ≤ τ
    rw [h]
    simpa using hτ
  · change 1 ≤ (padGraph _ _ _).w u v ∧ ((padGraph _ _ _).w u v : ℝ) ≤ τ
    change 0 < (padGraph _ _ _).w u v at huv
    rw [h] at huv ⊢
    rcases hardGraph_w_mem (allSizeW n τ) z a b with h' | h' | h'
    · rw [h'] at huv
      exact (lt_irrefl _ huv).elim
    · rw [h']
      simpa using hτ
    · rw [h']
      exact ⟨hw1, by exact_mod_cast hw⟩

/-- The grid is within 31 vertices of the requested size. -/
theorem allSize_padding_le (hn : 33 ≤ n) : n - allSizeN₀ n ≤ 31 := by
  unfold allSizeN₀ allSizeQ
  omega

/-- The ordinary degree sequence of the padded hard graph is public. -/
theorem allSizeHardGraph_deg_eq (hn : 33 ≤ n) (τ : ℝ)
    (z z' : OffDiag (allSizeQ n) → Bool) (v : Fin n) :
    (allSizeHardGraph hn τ z).deg v = (allSizeHardGraph hn τ z').deg v :=
  deg_padGraph_congr (allSizeN₀_le hn) (source (allSizeQ n))
    (deg_hardGraph_eq (allSizeW n τ) z z') v

/-- The padded weighted degrees also do not depend on the switch bits. -/
theorem allSizeHardGraph_weightedDegree_eq (hn : 33 ≤ n) (τ : ℝ)
    (z z' : OffDiag (allSizeQ n) → Bool) (v : Fin n) :
    (∑ u, (allSizeHardGraph hn τ z).w v u) = ∑ u, (allSizeHardGraph hn τ z').w v u :=
  weightedDegree_padGraph_congr (allSizeN₀_le hn) (source (allSizeQ n))
    (weightedDegree_hardGraph_eq (allSizeW n τ) z z') v

theorem isLocal_allSize_orderedRead (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    {C : Type} [Fintype C] [DecidableEq C] (code : ℚ → C) :
    IsLocal (fun z => orderedRead code (allSizeHardGraph hn τ z)) := by
  have hq := allSizeQ_ge hn
  exact isLocal_orderedRead_padGraph (allSizeN₀_le hn)
    (hardGraph (allSizeQ n) (allSizeW n τ)) (source (allSizeQ n)) code
    (deg_hardGraph_eq (allSizeW n τ))
    (isLocal_orderedRead (by omega) (allSizeW_pos hn hτ) code)

private theorem allSize_stMinCut (hn : 33 ≤ n) (z : OffDiag (allSizeQ n) → Bool) :
    stMinCut (allSizeHardGraph hn τ z) (allSizeSource hn) (allSizeTerminal hn) =
      stMinCut (hardGraph (allSizeQ n) (allSizeW n τ) z) (source (allSizeQ n))
        (terminal (allSizeQ n)) :=
  stMinCut_padGraph (allSizeN₀_le hn) _ (source_ne_terminal (by have := allSizeQ_ge hn; omega))

private theorem allSizeCountingScale (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    (n : ℝ) * Real.sqrt ((n : ℝ) * min (n : ℝ) τ) / 48960 ≤
      Real.sqrt ((Fintype.card (OffDiag (allSizeQ n)) : ℝ) *
        countingLevel (allSizeQ n) (allSizeW n τ)) / 102 :=
  (allSizeScale hn hτ).trans (grid_countingScale (allSizeQ_ge hn) (allSizeQ_dvd n) _)

/-- The two common forms of the spread-sensitive query scale coincide. -/
theorem allSize_scale_eq_min (n : ℕ) (τ : ℝ) :
    (n : ℝ) * Real.sqrt ((n : ℝ) * min (n : ℝ) τ) =
      min ((n : ℝ)^2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs : Real.sqrt ((n : ℝ) * n) = n := by
    rw [← sq, Real.sqrt_sq hn]
  rcases le_total (n : ℝ) τ with h | h
  · have hc : (n : ℝ)^2 ≤ (n : ℝ) * Real.sqrt ((n : ℝ) * τ) := by
      calc
        (n : ℝ)^2 = (n : ℝ) * Real.sqrt ((n : ℝ) * n) := by rw [hs, pow_two]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hn)) hn
    rw [min_eq_left h, hs, min_eq_left hc, pow_two]
  · have hc : (n : ℝ) * Real.sqrt ((n : ℝ) * τ) ≤ (n : ℝ)^2 := by
      calc
        _ ≤ (n : ℝ) * Real.sqrt ((n : ℝ) * n) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hn)) hn
        _ = _ := by rw [hs, pow_two]
    rw [min_eq_right h, min_eq_right hc]

/-- Even on the finite hard family of weighted graphs on `n` vertices, with sorted adjacency
arrays, fixed terminals and weights in `[1, τ]`, exact value requires
`n * sqrt(n * min(n, τ)) / 48960` queries. The bound holds for every weight code
`code : ℚ → C` into a finite type: nothing is assumed about the code. -/
theorem all_n_ordered_value_lower (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    {C O Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (valueDecode : O → ℚ)
    (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
        orderedRead code (allSizeHardGraph hn τ z.1))
      (fun z o => IsValueOutput valueDecode (allSizeHardGraph hn τ z.1)
        (allSizeSource hn) (allSizeTerminal hn) o)
      (1 / 3)) :
    min ((n : ℝ)^2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T := by
  rw [← allSize_scale_eq_min]
  have hq := allSizeQ_ge hn
  have hq8 := allSizeQ_dvd n
  have hw := allSizeW_pos hn hτ
  obtain ⟨hd, hN⟩ := countingParams hq hw (allSizeW_le_q n τ)
  refine (allSizeCountingScale hn hτ).trans ?_
  refine value_lower_of_isLocal hd hN (isLocal_allSize_orderedRead hn hτ code)
    (upperValue := 2 * (countingLevel (allSizeQ n) (allSizeW n τ) : ℚ))
    (lowerValue := 2 * (countingLevel (allSizeQ n) (allSizeW n τ) : ℚ) - 2)
    (by linarith) ?_ ?_ valueDecode A T hA
  · intro z hz
    exact (allSize_stMinCut hn z).trans (hard_value_upper_layer hq hq8 hw z hz)
  · intro z hz
    exact (allSize_stMinCut hn z).trans (hard_value_lower_layer hq hq8 hw hd z hz)

/-- The same all-size lower bound holds when the output is just any optimal source shore. -/
theorem all_n_ordered_shore_lower (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    {C Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
        orderedRead code (allSizeHardGraph hn τ z.1))
      (fun z S =>
        IsMinSTShore (allSizeHardGraph hn τ z.1) (allSizeSource hn) (allSizeTerminal hn) S)
      (1 / 3)) :
    min ((n : ℝ)^2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T := by
  rw [← allSize_scale_eq_min]
  have hq := allSizeQ_ge hn
  have hq8 := allSizeQ_dvd n
  have hw := allSizeW_pos hn hτ
  obtain ⟨hd, hN⟩ := countingParams hq hw (allSizeW_le_q n τ)
  refine (allSizeCountingScale hn hτ).trans ?_
  refine shore_lower_of_public_decoder hd hN (isLocal_allSize_orderedRead hn hτ code)
    (fun S => decide (padRestrict (allSizeN₀_le hn) S = isolateShore (allSizeQ n))) ?_ ?_ A T hA
  · intro z S hz hS
    exact decide_eq_true (hard_shore_upper_layer hq hq8 hw z hz
      (isMinSTShore_padRestrict (allSizeN₀_le hn) hS))
  · intro z S hz hS
    exact decide_eq_false (hard_shore_lower_layer_ne_isolate hq hq8 hw hd z hz
      (isMinSTShore_padRestrict (allSizeN₀_le hn) hS))

end QuantumQueryProblems.MinimumSTCut.Lower
