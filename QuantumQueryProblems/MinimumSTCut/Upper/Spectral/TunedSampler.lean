import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.RecursiveCorrectness
import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.SamplerParameters

set_option linter.style.header false

/-! End-to-end finite masked spectral query sampler with public parameters. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open QuantumQueryComplexity
open QuantumQueryProblems.MinimumSTCut.Upper

theorem tunedSamplerPlan_error_le (d N : ℕ) (ε : ℝ) {η : ℝ} (hη : 0 < η) :
    (tunedSamplerPlan d N ε η).error d (fun _ => samplerMoment d N η) N ≤ η := by
  let P := tunedSamplerPlan d N ε η
  let δ := samplerAllowance N η
  let p := samplerMoment d N η
  let E := P.error d (fun _ => p)
  have hδ := (samplerAllowance_pos N hη).le
  have hp := samplerMoment_failure_le d N hη
  have hp2 := samplerMoment_squared_failure_le d N hη
  have he (l : ℕ) : ∀ n < (2 : ℕ) ^ l, E n ≤ (l : ℝ) * (3 * δ) := by
    induction l with
    | zero =>
      intro n hn
      have hn0 : n = 0 := Nat.lt_one_iff.mp hn
      subst n
      have hdir : P.direct d 0 := Or.inl (Nat.zero_le _)
      change P.error d (fun _ => p) 0 ≤ _
      rw [SamplerPlan.error, dite_eq_left hdir]
      simp
    | succ l ih =>
      intro n hn
      change P.error d (fun _ => p) n ≤ _
      rw [SamplerPlan.error]
      split
      · positivity
      · have hhalf : n / 2 < (2 : ℕ) ^ l := by
          rw [pow_succ] at hn
          omega
        have hr := ih (n / 2) hhalf
        change E (n / 2) + ((1 / 2 : ℝ) ^ p + (1 / 2 : ℝ) ^ (2 * p) + δ) ≤ _
        have hr1 : (1 / 2 : ℝ) ^ p ≤ δ := hp
        have hr2 : (1 / 2 : ℝ) ^ (2 * p) ≤ δ := hp2
        push_cast
        linarith only [hr, hr1, hr2]
  have h := he (samplerDepth N) N (Nat.lt_pow_succ_log_self (by decide) N)
  apply h.trans
  have hpos : (0 : ℝ) < samplerDepth N := by
    unfold samplerDepth
    positivity
  unfold δ samplerAllowance
  apply le_of_eq
  field_simp [hpos.ne']

/-- Integer bound for the tuned recursion, before comparing with a full read. -/
noncomputable def tunedSamplerQueryBound (d N : ℕ) (ε η : ℝ) : ℕ :=
  samplerDepth N * max (max 1 d)
    (294913 * samplerMoment d N η *
      ((N * (⌈(9 * (64 * (samplerMoment d N η : ℝ) / ε ^ 2) * (d : ℝ) + 1) /
        samplerAllowance N η⌉₊ + 1)).sqrt + 1))

section Program
variable {ι σ V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype V] [DecidableEq V]

/-- Choose the cheaper certified program using only public parameters. -/
noncomputable def tunedSampler {L : ℕ} [NeZero L] (ε η : ℝ)
    (w : σ → ℝ) (s t : σ → V) (N : ℕ) (φ : Fin N ↪ ι) :
    Prog ι σ (Option (SketchCode ι σ L)) :=
  if N ≤ tunedSamplerQueryBound (Fintype.card V) N ε η then fullSketchProg φ
  else recursiveSampler (tunedSamplerPlan (Fintype.card V) N ε η) w s t N φ

theorem tunedSampler_budget {L : ℕ} [NeZero L] {ε η : ℝ}
    (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) (hη : 0 < η)
    (w : σ → ℝ) (s t : σ → V) (N : ℕ) (φ : Fin N ↪ ι) :
    (tunedSampler (L := L) ε η w s t N φ).budget ≤
      min N (tunedSamplerQueryBound (Fintype.card V) N ε η) := by
  unfold tunedSampler
  split
  · rename_i h
    rw [min_eq_left h, fullSketchProg_budget]
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    exact (recursiveSampler_budget _ _ _ _ _ _).trans
      (tunedSamplerPlan_budget_le _ _ hε hhalf hη)

theorem tunedSampler_failure_le {L : ℕ} [NeZero L] {ε η : ℝ}
    (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) (hη : 0 < η)
    (x : ι → σ) (w : σ → ℝ) (s t : σ → V)
    (hw : ∀ v, 0 ≤ w v) (hends : ∀ v, 0 < w v → s v ≠ t v)
    (N : ℕ) (φ : Fin N ↪ ι) (hL : N ≤ L) :
    failureMass x (tunedSampler (L := L) ε η w s t N φ) (GoodSketch x φ w s t ε) ≤ η := by
  unfold tunedSampler
  split
  · rw [fullSketchProg_failure_zero _ _ _ _ _ hw hε.le]
    exact hη.le
  · let d := Fintype.card V
    have h := recursiveSampler_failure_le (L := L) (tunedSamplerPlan d N ε η) x w s t hw hends
      (samplerAccuracy N ε) (fun _ => samplerMoment d N η)
      (fun n => samplerAccuracy_pos N n hε)
      (fun n => samplerAccuracy_le_half N n hhalf)
      (fun n => tunedSamplerPlan_multiplier_pos d N n hε)
      (fun _ => samplerAllowance_pos N hη)
      (fun _ => samplerMoment_pos d N η)
      (fun _ => dimension_le_two_pow_samplerMoment d N η)
      (fun n => tunedSamplerPlan_concentration d N n ε η)
      N φ hL
    have he : samplerAccuracy N ε N = ε := by simp [samplerAccuracy]
    rw [he] at h
    exact h.trans (tunedSamplerPlan_error_le d N ε hη)

end Program

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
