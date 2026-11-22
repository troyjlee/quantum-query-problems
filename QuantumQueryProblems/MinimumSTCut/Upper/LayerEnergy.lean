import QuantumQueryProblems.MinimumSTCut.Upper.Polarization

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-!
# Moving one shore of a cut: spectral energy bounds

The row index is immaterial. It can be an unordered edge with a chosen orientation,
or an actual index in a padded record table with zero weight for a blank entry.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset

variable {V E : Type} [DecidableEq V]

/-- The rational quadratic form of weighted incidence records (bilinear form). -/
def layerForm (edges : Finset E) (u v : E → V) (w : E → ℚ) (x y : V → ℚ) : ℚ :=
  ∑ e ∈ edges, w e * (x (u e) - x (v e)) * (y (u e) - y (v e))

/-- Cut indicator, considered as a rational vector. -/
def indicator (S : Finset V) (x : V) : ℚ := if x ∈ S then 1 else 0

/-- Move all vertices of `Y` to the other shore. -/
def move (S Y : Finset V) : Finset V := (S \ Y) ∪ (Y \ S)

theorem layerForm_nonneg (edges : Finset E) (u v : E → V) (w : E → ℚ)
    (hw : ∀ e, 0 ≤ w e) (x : V → ℚ) : 0 ≤ layerForm edges u v w x x := by
  unfold layerForm
  exact sum_nonneg fun e _ => by
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hw e) (sq_nonneg _)

theorem layerForm_expand (edges : Finset E) (u v : E → V) (w : E → ℚ)
    (x y : V → ℚ) (t : ℚ) :
    layerForm edges u v w (fun j => t * x j + y j) (fun j => t * x j + y j) =
      layerForm edges u v w x x * (t * t) + 2 * layerForm edges u v w x y * t +
        layerForm edges u v w y y := by
  unfold layerForm
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Difference of two cut energies equals the mixed energy of the difference and sum. -/
theorem layerForm_gain (edges : Finset E) (u v : E → V) (w : E → ℚ)
    (x y : V → ℚ) :
    layerForm edges u v w x x - layerForm edges u v w y y =
      layerForm edges u v w (fun j => x j - y j) (fun j => x j + y j) := by
  unfold layerForm
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem indicator_energy_bounds (S Y : Finset V)
    (hs : Y ⊆ S ∨ Disjoint S Y) (r s : V) :
    let x := indicator S
    let y := indicator (move S Y)
    let d := indicator Y r + indicator Y s
    ((x r - y r) - (x s - y s)) ^ 2 ≤ d ∧
      ((x r + y r) - (x s + y s)) ^ 2 ≤ 4 * (x r - x s) ^ 2 + d := by
  rcases hs with hs | hs
  · have hr : r ∈ Y → r ∈ S := fun h => hs h
    have hs' : s ∈ Y → s ∈ S := fun h => hs h
    by_cases hSr : r ∈ S <;> by_cases hSs : s ∈ S <;>
      by_cases hYr : r ∈ Y <;> by_cases hYs : s ∈ Y <;>
        norm_num [indicator, move, hSr, hSs, hYr, hYs] at *
  · have hr : r ∈ Y → r ∉ S := fun h hy => (disjoint_left.mp hs) hy h
    have hs' : s ∈ Y → s ∉ S := fun h hy => (disjoint_left.mp hs) hy h
    by_cases hSr : r ∈ S <;> by_cases hSs : s ∈ S <;>
      by_cases hYr : r ∈ Y <;> by_cases hYs : s ∈ Y <;>
        norm_num [indicator, move, hSr, hSs, hYr, hYs] at *

/-- Weighted incident degree sum over `Y`; an internal edge is counted twice. -/
def layerVolume (edges : Finset E) (u v : E → V) (w : E → ℚ) (Y : Finset V) : ℚ :=
  ∑ e ∈ edges, w e * (indicator Y (u e) + indicator Y (v e))

/-- The two energy bounds directly for incidence records. -/
theorem moved_energy_bounds (edges : Finset E) (u v : E → V) (w : E → ℚ)
    (hw : ∀ e, 0 ≤ w e) (S Y : Finset V) (hs : Y ⊆ S ∨ Disjoint S Y) :
    let x := indicator S
    let y := indicator (move S Y)
    let a := fun j => x j - y j
    let b := fun j => x j + y j
    let D := layerVolume edges u v w Y
    layerForm edges u v w a a ≤ D ∧
      layerForm edges u v w b b ≤ 4 * layerForm edges u v w x x + D := by
  dsimp only
  constructor
  · unfold layerForm layerVolume
    apply sum_le_sum
    intro e _
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (indicator_energy_bounds S Y hs (u e) (v e)).1 (hw e)
  · unfold layerForm layerVolume
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [mul_assoc, ← sq]
    have he := mul_le_mul_of_nonneg_left (indicator_energy_bounds S Y hs (u e) (v e)).2 (hw e)
    convert he using 1; ring

/-- A quadratic spectral sandwich on two incidence tables suffices for their one-shore
gain error. The tables may have different slot domains. -/
theorem layer_moved_error_sq {F : Type}
    (edges : Finset E) (u v : E → V) (w : E → ℚ) (hw : ∀ e, 0 ≤ w e)
    (sketch : Finset F) (us vs : F → V) (ws : F → ℚ)
    (ε : ℚ) (S Y : Finset V) (hs : Y ⊆ S ∨ Disjoint S Y)
    (hSandwich : ∀ z : V → ℚ,
      |layerForm sketch us vs ws z z - layerForm edges u v w z z| ≤
        ε * layerForm edges u v w z z) :
    let x := indicator S
    let y := indicator (move S Y)
    let C := layerForm edges u v w x x
    let D := layerVolume edges u v w Y
    ((layerForm sketch us vs ws x x - layerForm sketch us vs ws y y) -
      (layerForm edges u v w x x - layerForm edges u v w y y)) ^ 2 ≤
      ε ^ 2 * D * (4 * C + D) := by
  dsimp only
  let x := indicator S
  let y := indicator (move S Y)
  let a := fun j => x j - y j
  let b := fun j => x j + y j
  let L := layerForm edges u v w
  let H := layerForm sketch us vs ws
  change ((H x x - H y y) - (L x x - L y y)) ^ 2 ≤ _
  have hcalc : ((H x x - H y y) - (L x x - L y y)) = H a b - L a b := by
    dsimp [H, L, a, b]
    rw [layerForm_gain, layerForm_gain]
  rw [hcalc]
  have hp : (H a b - L a b) ^ 2 ≤ ε ^ 2 * L a a * L b b := by
    apply polarization_sq (e := H a a - L a a) (f := H b b - L b b) (p := L a b)
    intro t
    have hp := hSandwich (fun j => t * a j + b j)
    change |H _ _ - L _ _| ≤ ε * L _ _ at hp
    have h1 := layerForm_expand sketch us vs ws a b t
    have h2 := layerForm_expand edges u v w a b t
    change H _ _ = _ at h1
    change L _ _ = _ at h2
    simp only [h1, h2] at hp
    convert hp using 1
    congr 1
    ring
  have hE := moved_energy_bounds edges u v w hw S Y hs
  dsimp only at hE
  refine hp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE.1 (sq_nonneg _))
    hE.2 (layerForm_nonneg _ _ _ _ hw _) ?_)
  exact mul_nonneg (sq_nonneg _) ((layerForm_nonneg _ _ _ _ hw _).trans hE.1)

theorem layerVolume_nonneg (edges : Finset E) (u v : E → V) (w : E → ℚ)
    (hw : ∀ e, 0 ≤ w e) (Y : Finset V) :
    0 ≤ layerVolume edges u v w Y := by
  unfold layerVolume
  refine sum_nonneg fun e _ => mul_nonneg (hw e) (add_nonneg ?_ ?_)
  · unfold indicator
    split_ifs <;> norm_num
  · unfold indicator
    split_ifs <;> norm_num

/-- Direct bridge from incidence-form spectral sandwiches to the scalar gain predicate.
`h` is the clipped public degree-scale coefficient of each layer. -/
theorem gainError_of_record_sandwiches {I F : Type} (layers : Finset I)
    (edges : I → Finset E) (u v : I → E → V) (w : I → E → ℚ) (hw : ∀ i e, 0 ≤ w i e)
    (sketch : I → Finset F) (us vs : I → F → V) (ws : I → F → ℚ)
    (ε h : I → ℚ) {K g ghat : ℚ} (hK : 0 ≤ K) (hh : ∀ i, 0 ≤ h i)
    (hAcc : ∀ i ∈ layers, K * ε i ^ 2 ≤ sweepAccuracy ^ 2 * h i)
    (S Y : Finset V) (hSide : Y ⊆ S ∨ Disjoint S Y)
    (hSandwich : ∀ i ∈ layers, ∀ z : V → ℚ,
      |layerForm (sketch i) (us i) (vs i) (ws i) z z -
        layerForm (edges i) (u i) (v i) (w i) z z| ≤
        ε i * layerForm (edges i) (u i) (v i) (w i) z z) :
    let x := indicator S
    let y := indicator (move S Y)
    let L i := layerForm (edges i) (u i) (v i) (w i)
    let H i := layerForm (sketch i) (us i) (vs i) (ws i)
    let D i := layerVolume (edges i) (u i) (v i) (w i) Y
    (ghat - g = ∑ i ∈ layers, ((H i x x - H i y y) - (L i x x - L i y y))) →
      GainError K g ghat (∑ i ∈ layers, L i x x) (∑ i ∈ layers, D i)
        (∑ i ∈ layers, h i * D i) := by
  dsimp only
  let x := indicator S
  let y := indicator (move S Y)
  let L i := layerForm (edges i) (u i) (v i) (w i)
  let H i := layerForm (sketch i) (us i) (vs i) (ws i)
  let D i := layerVolume (edges i) (u i) (v i) (w i) Y
  let err i := (H i x x - H i y y) - (L i x x - L i y y)
  intro hGain
  have hC i : 0 ≤ L i x x := layerForm_nonneg _ _ _ _ (hw i) _
  have hD i : 0 ≤ D i := layerVolume_nonneg _ _ _ _ (hw i) _
  have hpoint i (hi : i ∈ layers) :
      K * (err i)^2 ≤ sweepAccuracy ^ 2 * (h i * D i) * (4 * L i x x + D i) := by
    have hE := layer_moved_error_sq (edges i) (u i) (v i) (w i) (hw i)
      (sketch i) (us i) (vs i) (ws i) (ε i) S Y hSide (hSandwich i hi)
    dsimp only at hE
    calc
      _ ≤ K * (ε i ^ 2 * D i * (4 * L i x x + D i)) := mul_le_mul_of_nonneg_left hE hK
      _ = (K * ε i ^ 2) * D i * (4 * L i x x + D i) := by ring
      _ ≤ (sweepAccuracy ^ 2 * (h i)) * D i * (4 * L i x x + D i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAcc i hi) (hD i))
          (by linarith [hC i, hD i])
      _ = _ := by ring
  have hTotal := sum_sq_weighted layers err (fun i => h i * D i) (fun i => 4 * L i x x + D i)
    hK (show 0 ≤ sweepAccuracy by norm_num [sweepAccuracy])
    (fun i => mul_nonneg (hh i) (hD i)) (fun i => by linarith [hC i, hD i]) hpoint
  simp only [sum_add_distrib, ← mul_sum] at hTotal
  unfold GainError
  rw [hGain]
  exact hTotal

end QuantumQueryProblems.MinimumSTCut.Upper
