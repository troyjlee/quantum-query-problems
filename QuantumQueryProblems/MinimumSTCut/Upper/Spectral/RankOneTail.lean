import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.RankOneConcentration

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private theorem self_moment_bound {M K : ℝ} (hM : 0 ≤ M) (hK : K ≤ 1)
    (h : M ≤ K * max 1 (Real.sqrt M)) : M ≤ K := by
  by_cases hs : Real.sqrt M ≤ 1
  · simpa only [max_eq_left hs, mul_one] using h
  · have hpos : 0 < Real.sqrt M := zero_lt_one.trans (lt_of_not_ge hs)
    have h' : M ≤ K * Real.sqrt M := by
      simpa only [max_eq_right (le_of_not_ge hs)] using h
    have h'' : Real.sqrt M * Real.sqrt M ≤ K * Real.sqrt M := by
      rw [← pow_two, Real.sq_sqrt hM]
      exact h'
    exact False.elim (hs ((le_of_mul_le_mul_right h'' hpos).trans hK))

/-- Finite Markov bound for a sampled nonnegative function and a positive threshold. -/
theorem expect_indicator_ge_le_moment (f : Ω → ℝ) (hf : ∀ w, 0 ≤ f w)
    {a : ℝ} (ha : 0 < a) (r : ℕ) :
    (𝔼 w, if a ≤ f w then (1 : ℝ) else 0) ≤ (𝔼 w, f w ^ r) / a ^ r := by
  simp only [div_eq_mul_inv, Finset.expect_mul]
  apply Finset.expect_le_expect
  intro w _
  rw [← div_eq_mul_inv]
  split
  · rename_i h
    exact (le_div_iff₀ (pow_pos ha r)).mpr (by simpa using pow_le_pow_left₀ ha.le h r)
  · exact div_nonneg (pow_nonneg (hf w) r) (pow_nonneg ha.le r)

/-- A normalized sum of independent positive rank-one records has small operator-norm
failure probability. Take the shared alphabet to be `Fin (2^batchBits)` for dyadic
Bernoulli sampling. Fixed deterministic records can be omitted, as they cancel in centering. -/
theorem rankOne_centered_tail {n : ℕ}
    (b : Fin n → V → ℝ) (c : Fin n → Ω → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ i w, 0 ≤ c i w) (hcap : ∀ i w, c i w * (b i ⬝ᵥ b i) ≤ u)
    {p : ℕ} (hp : 0 < p) (hdim : Fintype.card V ≤ 2 ^ p)
    (T : (Fin n → Ω) → Matrix V V ℝ)
    (hT : ∀ w, T w = ∑ i, weightedRankOne (c i (w i)) (b i))
    (μ : Matrix V V ℝ) (hμ : μ = 𝔼 w, T w) (hμnorm : ‖μ‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hover : 16 * (p : ℝ) * u ≤ (a / 2) ^ 2) :
    (𝔼 w, if a ≤ ‖T w - μ‖ then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ (2 * p) := by
  let M := 𝔼 w, ‖T w - μ‖ ^ (2 * p)
  let K := (16 * (p : ℝ) * u) ^ p
  have hM : 0 ≤ M := Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  have hK : K ≤ (a / 2) ^ (2 * p) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hover p
  have hK1 : K ≤ 1 := by
    calc
      _ ≤ (a / 2) ^ (2 * p) := hK
      _ ≤ (1 : ℝ) ^ (2 * p) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 1 := one_pow _
  have h := rankOne_centered_moment_recurrence b c hu hc hcap hp hdim T hT μ hμ hμnorm
  have hm := self_moment_bound hM hK1 h
  calc
    _ ≤ M / a ^ (2 * p) := expect_indicator_ge_le_moment (fun w => ‖T w - μ‖)
      (fun _ => norm_nonneg _) ha (2 * p)
    _ ≤ (a / 2) ^ (2 * p) / a ^ (2 * p) :=
      div_le_div_of_nonneg_right (hm.trans hK) (pow_nonneg ha.le _)
    _ = (1 / 2 : ℝ) ^ (2 * p) := by
      rw [← div_pow, show a / 2 / a = (1 / 2 : ℝ) by field_simp [ha.ne']]

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
