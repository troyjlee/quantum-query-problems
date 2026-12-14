import QuantumQueryProblems.Surjectivity.SmallError.Lower
import QuantumQueryProblems.Surjectivity.SmallError.Upper
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option linter.style.header false

/-! # Interpolation between consecutive accuracy indices and saturation -/

namespace QuantumQueryProblems.Surjectivity

open Real SmallError

noncomputable section

/-- The accuracy index from Section 7. Below 3^(-N) the index stays N. -/
def errorIndex (N : ℕ) (ε : ℝ) : ℕ := min N ⌊logb 3 (1 / ε)⌋₊

variable {N R k : ℕ} {ε : ℝ}

namespace SmallError

/-- The cap and floor have an exact characterization by powers of 1/3.
This includes an error equal to a grid point. -/
theorem le_index (he : 0 < ε) (he' : ε ≤ 1 / 3) :
    k ≤ errorIndex N ε ↔ k ≤ N ∧ ε ≤ err k := by
  have hl : 0 ≤ logb 3 (1 / ε) :=
    logb_nonneg (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have hh : k ≤ ⌊logb 3 (1 / ε)⌋₊ ↔ (k : ℝ) ≤ logb 3 (1 / ε) :=
    ⟨fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le hl), Nat.le_floor⟩
  rw [errorIndex, le_min_iff, hh, le_logb_iff_rpow_le (by norm_num) (by positivity),
    rpow_natCast, le_div_iff₀ he, err, one_div_pow, le_div_iff₀ (by positivity), mul_comm]

/-- The index lies between one and the length of the list. The lower
comparison always holds. The upper comparison uses the next power until
the cap is reached. -/
theorem bracket (hn : 1 ≤ N) (he : 0 < ε) (he' : ε ≤ 1 / 3) :
    let k := errorIndex N ε
    1 ≤ k ∧ k ≤ N ∧ ε ≤ err k ∧ (k = N ∨ err (k + 1) ≤ ε) := by
  intro k
  have hk : 1 ≤ k := (le_index he he').mpr ⟨hn, by simpa [err] using he'⟩
  have h := (le_index he he' (k := k) (N := N)).mp (le_refl k)
  refine ⟨hk, h.1, h.2, ?_⟩
  by_cases hN : k = N
  · exact Or.inl hN
  right
  by_contra! he₀
  have h' : k + 1 ≤ k := (le_index he he').mpr ⟨by omega, he₀.le⟩
  omega

/-- Exactly on a power of 1/3 the index agrees with the exponent, up to
the cap. The calculation also covers the first exponent beyond the cap. -/
theorem index_power (N : ℕ) (hk : 1 ≤ k) : errorIndex N (err k) = min N k := by
  have he : 0 < err k := by unfold err; positivity
  have he' : err k ≤ 1 / 3 := by simpa [err] using err_anti hk
  apply le_antisymm
  · obtain ⟨hn, h⟩ := (le_index he he' (N := N)).mp (le_refl (errorIndex N (err k)))
    apply le_min hn
    by_contra! hlt
    have h' : err k ≤ err (k + 1) := h.trans (err_anti hlt)
    rw [show err (k + 1) = err k * (1 / 3) by rw [err, err, pow_succ]] at h'
    linarith
  · exact (le_index he he').mpr ⟨min_le_left _ _, err_anti (min_le_right _ _)⟩

/-- Adjacent indices change each of the three terms by at most a factor two. -/
theorem scale_step (N R : ℕ) (hk : 1 ≤ k) :
    errorScale N R (k + 1) ≤ 2 * errorScale N R k := by
  have h : ((k + 1 : ℕ) : ℝ) ≤ 2 * k := by
    exact_mod_cast (show k + 1 ≤ 2 * k by omega)
  have ha : alphabetTerm R (k + 1) ≤ 2 * alphabetTerm R k := by
    apply (pow_le_pow_iff_left₀ (by unfold alphabetTerm; positivity)
      (by unfold alphabetTerm; positivity) (by decide : 3 ≠ 0)).mp
    rw [alphabet_cube, mul_pow, alphabet_cube]
    have h' : ((k + 1 : ℕ) : ℝ) ≤ 8 * k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [mul_le_mul_of_nonneg_left h' (sq_nonneg (R : ℝ))]
  let u := min (N - R) R
  have hb : slackTerm N u (k + 1) ≤ 2 * slackTerm N u k := by
    apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
      (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
    rw [slack_fourth, mul_pow, slack_fourth]
    have h' : ((k + 1 : ℕ) : ℝ) ≤ 16 * k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ (N : ℝ) ^ 2 * u by positivity)]
  have hc : accuracyTerm N (k + 1) ≤ 2 * accuracyTerm N k := by
    apply (pow_le_pow_iff_left₀ (by unfold accuracyTerm; positivity)
      (by unfold accuracyTerm; positivity) (by decide : 2 ≠ 0)).mp
    rw [accuracy_sq, mul_pow, accuracy_sq]
    have h' : ((k + 1 : ℕ) : ℝ) ≤ 4 * k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) N)]
  unfold errorScale
  unfold u at hb
  linarith

/-- The exact list polynomial gives degree at most N for arbitrarily small errors. -/
theorem exact_bound (N R : ℕ) (he : 0 ≤ ε) : approxDegree N R ε ≤ N := by
  obtain ⟨p, hp, ha⟩ := exact_polynomial N R
  exact Nat.sInf_le ⟨p, hp, fun x => by simpa [ha] using he⟩

/-- Upper bound at arbitrary error, using the next grid point unless
the accuracy parameter has already saturated. -/
theorem continuous_upper (hR : 2 ≤ R) (hN : R ≤ N) (he : 0 < ε) (he' : ε ≤ 1 / 3) :
    (approxDegree N R ε : ℝ) ≤ 2 ^ 16 * errorScale N R (errorIndex N ε) := by
  let k := errorIndex N ε
  obtain ⟨hk, hkN, _, h⟩ := bracket (by omega : 1 ≤ N) he he'
  by_cases hcap : errorIndex N ε = N
  · rw [hcap]
    apply (Nat.cast_le (α := ℝ) |>.mpr (exact_bound N R he.le)).trans
    linarith [scale_saturates N R, Nat.cast_nonneg (α := ℝ) N]
  · have hnext := h.resolve_left hcap
    have hmono := approxDegree_antitone N R (by unfold err; positivity) hnext
    have hu := discrete_upper hR hN (by omega : 1 ≤ k + 1) (by omega)
    apply (Nat.cast_le (α := ℝ) |>.mpr hmono).trans
    change (approxDegree N R (err (k + 1)) : ℝ) ≤ 2 ^ 16 * errorScale N R k
    linarith [scale_step N R hk]

end SmallError
end
end QuantumQueryProblems.Surjectivity
