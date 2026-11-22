import QuantumQueryProblems.MinimumSTCut.Upper.Candidates

set_option linter.style.header false

/-!
# The rational group-move test

These scalar lemmas consume the gain-error inequality furnished by the spectral layers.
They do not assert that a cut sparsifier, an oracle, or a spectral sampler exists.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

/-- No square roots in the actual acceptance predicate. -/
def PassesGain (K ghat Dhat Jhat : ℚ) : Prop :=
  ghat ≤ 0 ∨ K * ghat ^ 2 ≤ 16 * sweepAccuracy ^ 2 * Jhat * (K + Dhat)

instance (K ghat Dhat Jhat : ℚ) : Decidable (PassesGain K ghat Dhat Jhat) := by
  unfold PassesGain
  infer_instance

/-- The conclusion of the spectral layer analysis, before application of the
minority-specific incidence estimates. All quantities can be rational. -/
def GainError (K g ghat C D J : ℚ) : Prop :=
  K * (ghat - g) ^ 2 ≤ sweepAccuracy ^ 2 * J * (4 * C + D)

/-- All nonimproving moves pass the rational test, using only a coarse multiplicative
lower bound on the diagonal estimates. -/
theorem passesGain_of_nonimproving {K g ghat C D J Dhat Jhat : ℚ}
    (hK : 0 < K) (hC : C ≤ 2 * K) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hDhat : 3 * D / 4 ≤ Dhat) (hJhat : 3 * J / 4 ≤ Jhat)
    (hg : g ≤ 0) (he : GainError K g ghat C D J) :
    PassesGain K ghat Dhat Jhat := by
  by_cases h : ghat ≤ 0
  · exact Or.inl h
  · refine Or.inr ?_
    have hh : 0 ≤ ghat := le_of_lt (lt_of_not_ge h)
    have ha : 0 ≤ sweepAccuracy ^ 2 := sq_nonneg _
    have hscale : 0 ≤ sweepAccuracy ^ 2 * J := mul_nonneg ha hJ
    have hdist : ghat ^ 2 ≤ (ghat - g) ^ 2 := by
      nlinarith [mul_nonneg (neg_nonneg.mpr hg) hh, sq_nonneg g]
    have h₁ : 4 * C + D ≤ 8 * (K + D) := by linarith
    have h₂ : (3/4 : ℚ) * (K + D) ≤ K + Dhat := by linarith
    have h₃ : (3/4 : ℚ) * J ≤ Jhat := by linarith
    have hProd : ((3/4 : ℚ) * J) * ((3/4 : ℚ) * (K + D)) ≤ Jhat * (K + Dhat) :=
      mul_le_mul h₃ h₂ (by positivity) (by linarith)
    calc
      K * ghat ^ 2 ≤ K * (ghat - g) ^ 2 := mul_le_mul_of_nonneg_left hdist hK.le
      _ ≤ sweepAccuracy ^ 2 * J * (4 * C + D) := he
      _ ≤ sweepAccuracy ^ 2 * J * (8 * (K + D)) := mul_le_mul_of_nonneg_left h₁ hscale
      _ ≤ 16 * sweepAccuracy ^ 2 * Jhat * (K + Dhat) := by
        have hh₁ := mul_le_mul_of_nonneg_left hProd (show 0 ≤ 16 * sweepAccuracy ^ 2 by positivity)
        have hh₂ := mul_nonneg hscale (show 0 ≤ K + D by positivity)
        nlinarith [hh₁, hh₂]

/-- A retained minority move has small true gain. The two separate hypotheses on `J`
come from the post-peel volume bound and the layer-degree clipping, respectively. -/
theorem gain_le_three_eighths_of_passes {K g ghat C D J Dhat Jhat : ℚ}
    (hK : 0 < K) (hC : C ≤ 2 * K) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hJ1 : J ≤ 4 * D ^ 2) (hJ2 : J ≤ K * D)
    (hDhat : 0 ≤ Dhat ∧ Dhat ≤ 5 * D / 4)
    (hJhat : 0 ≤ Jhat ∧ Jhat ≤ 5 * J / 4)
    (he : GainError K g ghat C D J) (hpass : PassesGain K ghat Dhat Jhat) :
    g ≤ 3 * D / 8 := by
  have ha : 0 ≤ sweepAccuracy ^ 2 := sq_nonneg _
  have hJD := mul_le_mul_of_nonneg_right hJ2 hD
  have hJK := mul_le_mul_of_nonneg_right hJ1 hK.le
  have hblock : J * (K + D) ≤ 5 * K * D ^ 2 := by nlinarith
  have herr' : J * (4 * C + D) ≤ 33 * K * D ^ 2 := by
    have aux := mul_le_mul_of_nonneg_left (show 4 * C + D ≤ 8 * K + D by linarith) hJ
    nlinarith
  have hs₁ : K * (ghat - g) ^ 2 ≤ K * (6 * sweepAccuracy * D) ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left herr' ha
    have h₂ := mul_nonneg ha (mul_nonneg hK.le (sq_nonneg D))
    unfold GainError at he
    nlinarith
  have hs₁' := le_of_mul_le_mul_left hs₁ hK
  have hd₁ : g - ghat ≤ 6 * sweepAccuracy * D := by
    have hn : 0 ≤ 6 * sweepAccuracy * D := by norm_num [sweepAccuracy]; positivity
    by_contra! hb
    have hp := mul_pos (sub_pos.mpr hb)
      (show 0 < (g - ghat) + 6 * sweepAccuracy * D by linarith)
    nlinarith
  have hd₂ : ghat ≤ 12 * sweepAccuracy * D := by
    have hn : 0 ≤ 12 * sweepAccuracy * D := by norm_num [sweepAccuracy]; positivity
    rcases hpass with hneg | hh
    · exact hneg.trans hn
    have h1 : Jhat * (K + Dhat) ≤ (5 * J / 4) * (5 * (K + D) / 4) :=
      mul_le_mul hJhat.2 (by linarith [hDhat.2]) (by linarith [hDhat.1]) (by positivity)
    have h2 : Jhat * (K + Dhat) ≤ (125/16 : ℚ) * K * D ^ 2 := by
      nlinarith [h1, hblock]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 16 * sweepAccuracy ^ 2 by positivity)
    have h4 := mul_nonneg ha (mul_nonneg hK.le (sq_nonneg D))
    have hs₂ : K * ghat ^ 2 ≤ K * (12 * sweepAccuracy * D) ^ 2 := by nlinarith
    have hs₂' := le_of_mul_le_mul_left hs₂ hK
    by_contra! hb
    have hp := mul_pos (sub_pos.mpr hb)
      (show 0 < ghat + 12 * sweepAccuracy * D by linarith)
    nlinarith
  norm_num [sweepAccuracy] at hd₁ hd₂
  linarith

end QuantumQueryProblems.MinimumSTCut.Upper
