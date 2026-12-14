import QuantumQueryProblems.ImageSize.Lower.Density
import QuantumQueryProblems.Surjectivity.Lower.Grid

set_option linter.style.header false

/-! # Matched signed laws from the surjectivity count experiment

Remove the zero atom of the right law and average its positive part with
the left law, restoring the lost mass with additional copies of the left
law. This reference law dominates both positive parts. Dividing the original
difference by its mass at zero gives the required signed perturbation.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
  QuantumQueryProblems.Surjectivity.Lower

noncomputable section

variable {b m L : ℕ} {μ B : NL} {t z : ℝ}

/-- Positive mixture interval and uniform domination constants for (5). -/
structure SignedLaws (b : ℕ) (t : ℝ) (μ B : NL) : Prop where
  baseMass : μ 1 = 1
  basePresent : μ present = 1
  signedMass : B 1 = 0
  matchesThrough : Matches b μ (atom 0 + B)
  pos : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), Positive (mix μ (atom 0 + B) z)
  tilt : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), mix μ (atom 0 + B) z (tilted t) ≤ 224
  dominates : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), Dominated 66 B (mix μ (atom 0 + B) z)

/-- Remove the atom at zero from a unit-mass positive law. -/
private theorem positive_remove_zero {E : NL} (hp : Positive E) (he : E 1 = 1) :
    Positive (E - (1 - E present) • atom 0) := by
  intro f hf
  have hh (i : ℕ) : f 0 * (1 - present i) ≤ f i := by
    by_cases hi : 0 < i
    · simpa [present, hi] using hf i
    · simp [present, show i = 0 by omega]
  have h := hp.mono hh
  rw [escale, esub, econst, he] at h
  change 0 ≤ E f - (1 - E present) * f 0
  linarith

/-- The existence theorem for the reference measure and its signed correction. -/
theorem exists_signed_laws (hb : 0 < b) (ht : 0 < t) (hbt : 132 * t * b ≤ 1) :
    ∃ μ B : NL, SignedLaws b t μ B := by
  obtain ⟨A, V, h⟩ := exists_count_laws hb ht hbt
  let p := 1 - V present
  let T := V - p • atom 0
  have hp : 0 < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 16) h.missRight
  have hp₁ : p ≤ 1 := sub_le_self _ (h.posRight present (fun i => by
    unfold present
    split <;> norm_num))
  have hi : p⁻¹ ≤ 16 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith [show 1 / 16 ≤ p from h.missRight]
  have htpos : Positive T := positive_remove_zero h.posRight h.massRight
  let μ : NL := (1 / 2 : ℝ) • ((1 + p) • A + T)
  let B : NL := μ + p⁻¹ • (V - A) - atom 0
  have hT (f : ℕ → ℝ) : T f = V f - p * f 0 := rfl
  have hμ (f : ℕ → ℝ) : μ f = (1 / 2) * ((1 + p) * A f + T f) := rfl
  have hB (f : ℕ → ℝ) : B f = μ f + p⁻¹ * (V f - A f) - f 0 := rfl
  have hnorm : μ 1 = 1 := by
    rw [hμ, hT, h.massLeft, h.massRight, Pi.one_apply]
    ring
  have hmix (z : ℝ) (f : ℕ → ℝ) :
      mix μ (atom 0 + B) z f = μ f + (z * p⁻¹) * (V f - A f) := by
    rw [mix_apply, LinearMap.add_apply, atom_eval, hB]
    ring
  have hbase (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) : A f + T f ≤ 2 * μ f := by
    rw [hμ]
    linarith [mul_nonneg hp.le (h.posLeft f hf)]
  have hzbound {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 64)) :
      z * p⁻¹ ≤ 1 / 4 := by
    exact (mul_le_mul hz.2 hi (inv_nonneg.mpr hp.le) (by norm_num)).trans (by norm_num)
  have hdom {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 64)) (f : ℕ → ℝ)
      (hf : ∀ x, 0 ≤ f x) : μ f ≤ 2 * mix μ (atom 0 + B) z f := by
    rw [hmix]
    have h₁ := mul_nonneg (mul_nonneg hz.1 (inv_nonneg.mpr hp.le)) (h.posRight f hf)
    have h₂ := mul_le_mul_of_nonneg_right (hzbound hz) (h.posLeft f hf)
    linarith [hbase f hf, htpos f hf]
  refine ⟨μ, B, hnorm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ, hT, h.allLeft, show present 0 = 0 by simp [present]]
    dsimp only [p]
    ring
  · rw [hB, hnorm, h.massLeft, h.massRight, Pi.one_apply]
    ring
  · intro j hj
    rw [LinearMap.add_apply, atom_eval, hB, h.matchesThrough j hj]
    ring
  · intro z hz f hf
    linarith [hbase f hf, hdom hz f hf, h.posLeft f hf, htpos f hf]
  · intro z hz
    have hg (i : ℕ) : 0 ≤ tilted t i := by unfold tilted; positivity
    have hg₀ : tilted t 0 = 0 := by simp [tilted]
    rw [hmix, hμ, hT, hg₀]
    have ha := mul_le_mul_of_nonneg_left h.boundLeft (show 0 ≤ 1 + p by positivity)
    have hv := mul_le_mul_of_nonneg_left h.boundRight
      (mul_nonneg hz.1 (inv_nonneg.mpr hp.le))
    have hpA := mul_nonneg (mul_nonneg hz.1 (inv_nonneg.mpr hp.le)) (h.posLeft _ hg)
    linarith [h.boundRight, hzbound hz]
  · intro z hz f hf
    have he : B f = μ f + p⁻¹ * (T f - A f) := by
      rw [hB, hT]
      field_simp
      ring
    have hv := h.posLeft f hf
    have ha := htpos f hf
    have hpA := mul_nonneg (inv_nonneg.mpr hp.le) hv
    have hpT := mul_nonneg (inv_nonneg.mpr hp.le) ha
    have hc := mul_le_mul_of_nonneg_right hi (add_nonneg hv ha)
    rw [he, abs_le]
    constructor <;> linarith [hbase f hf, hdom hz f hf]

namespace SignedLaws

/-- Every member of the mixture family has unit mass. -/
theorem mass (h : SignedLaws b t μ B) (z : ℝ) : mix μ (atom 0 + B) z 1 = 1 := by
  apply mix_mass h.baseMass
  rw [LinearMap.add_apply, h.signedMass, atom_eval, Pi.one_apply, add_zero]

/-- Reuse the independent exponential-moment estimate on the interval of
positive mixtures. -/
theorem iid_exp_bound (h : SignedLaws b t μ B) (ht : 0 ≤ t)
    (hz : z ∈ Set.Icc (0 : ℝ) (1 / 64)) (hcost : m * (2 * t * 224) ≤ t * L - 40) :
    iid (mix μ (atom 0 + B) z) m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40) := by
  let E := mix μ (atom 0 + B) z
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 64) := by norm_num
  have hbase : mix μ (atom 0 + B) 0 = μ := by simp [mix]
  have hμ : Positive μ := by simpa only [hbase] using h.pos 0 h₀
  have htilt : μ (tilted t) ≤ 224 := by simpa only [hbase] using h.tilt 0 h₀
  have hc : CountLaws b t 224 (1 - E present) μ E := by
    refine ⟨hμ, h.pos z hz, h.baseMass, h.mass z, ?_, h.basePresent, le_rfl,
      htilt, h.tilt z hz⟩
    intro j hj
    rw [show E = mix μ (atom 0 + B) z from rfl, mix_apply, h.matchesThrough j hj]
    ring
  have hmix : mix μ E 1 = E := by simp [mix]
  simpa only [hmix] using iid_mix_exp hc ht (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by
    norm_num) hcost

end SignedLaws

end
end QuantumQueryProblems.ImageSize.Lower
