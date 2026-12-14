import QuantumQueryProblems.ImageSize.Upper.Masks

set_option linter.style.header false

/-! # Degree bounds for the two ends of an image-size profile -/

namespace QuantumQueryProblems.ImageSize.Upper

open Real Finset Surjectivity.Upper Surjectivity.SmallError
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {B k N R q : ℕ}

/-- A common degree for all mask approximants with at most q labels. -/
def cost (N q B : ℕ) : ℕ :=
  ⌊64 * √((N + 1 : ℕ) : ℝ) * √(budget (q + 140 * B) (140 * B) : ℝ)⌋₊

theorem mask_cost (N : ℕ) (hB : 0 < B) {r : ℕ} (hr : r ≤ q) :
    Surjectivity.approxDegree (N + 1) r (err (140 * B)) ≤ cost N q B :=
  Nat.le_floor (finite_small (Nat.succ_pos N) (by omega : 1 ≤ 140 * B)
    (by omega : 140 * B ≤ q + 140 * B) (by omega : r ≤ q + 140 * B))

/-- Put the integer degree bound on a fourth-root scale. -/
theorem cost_le (hN : 0 < N) (q : ℕ) (hB : 0 < B) :
    (cost N q B : ℝ) ≤ 2 ^ 16 * slackTerm N (q + B) B := by
  let n := budget (q + 140 * B) (140 * B)
  have hc : (cost N q B : ℝ) ≤ 64 * √((N + 1 : ℕ) : ℝ) * √(n : ℝ) :=
    Nat.floor_le (by positivity)
  have hn : (n : ℝ) ≤ 25 * √((q + 140 * B : ℕ) : ℝ) * √((140 * B : ℕ) : ℝ) :=
    (budget_bounds (by omega : 1 ≤ 140 * B) (by omega : 140 * B ≤ q + 140 * B)).2
  have hn' := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hn'
  have hq : (n : ℝ) ^ 2 ≤ 25 ^ 2 * (140 * ((q + B : ℕ) : ℝ)) * (140 * (B : ℝ)) := by
    push_cast at hn' ⊢
    apply hn'.trans
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hp : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + 1 ≤ 2 * N by omega)
  apply hc.trans
  apply (pow_le_pow_iff_left₀ (by positivity)
    (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, mul_pow, mul_pow, slack_fourth, show (4 : ℕ) = 2 * 2 by decide,
    pow_mul (√(n : ℝ)), Real.sq_sqrt (by positivity), pow_mul (√((N + 1 : ℕ) : ℝ)),
    Real.sq_sqrt (by positivity)]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
      (by positivity : (0 : ℝ) ≤ 64 ^ (2 * 2))) hq (by positivity) (by positivity)
  apply h.trans
  have hconst : (64 : ℝ) ^ 4 * 4 * 25 ^ 2 * 140 ^ 2 ≤ (2 ^ 16) ^ 4 := by norm_num
  convert mul_le_mul_of_nonneg_right hconst
    (show 0 ≤ (N : ℝ) ^ 2 * ((q + B : ℕ) : ℝ) * B by positivity) using 1
  ring

/-- Any bounded function supported on fewer than B missing labels. -/
theorem few_missing (N R : ℕ) (hB : 0 < B) (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1)
    (hz : ∀ i ≥ B, u i = 0) :
    ∃ f, Low ind (cost N (R + 1) B) f ∧
      ∀ x : Fin N → Fin R, |f x - u (missing x)| ≤ err (2 * B) := by
  apply recover hB u hu hz
  apply mask_powers (fun x : Fin N → Fin R => fun a => decide (occ x a = 0))
  · intro x
    simp [missing]
  · exact require_mask (by unfold err; positivity) (fun _ h => mask_cost N hB h)

/-- Any bounded function supported on image sizes strictly less than B. -/
theorem few_present (N R : ℕ) (hB : 0 < B) (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1)
    (hz : ∀ i ≥ B, u i = 0) :
    ∃ f, Low ind (cost N 2 B) f ∧
      ∀ x : Fin N → Fin R, |f x - u (univ.image x).card| ≤ err (2 * B) := by
  apply recover hB u hu hz
  apply mask_powers (fun x : Fin N → Fin R => fun a => decide (occ x a ≠ 0))
  · intro x
    congr 1
    ext a
    simp [occ, Finset.filter_eq_empty_iff]
  · exact forbid_mask (by unfold err; positivity) (mask_cost N hB le_rfl)

end
end QuantumQueryProblems.ImageSize.Upper
