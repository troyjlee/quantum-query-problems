import QuantumQueryProblems.FourCycle.Lower.QueryBound
import QuantumQueryProblems.FourCycle.Lower.Verifier
import QuantumQueryComplexity.Quantum.Transfer.Comparison

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The planted finding lower bound

Milestone 5 of the plan (second half). The paper's comparison theorem (paragraph "The comparison
criterion" of Section 2, tex lines ~106–140; Cornelissen–Gilani–Zhou [CGZ, Theorem 4.1]): if the
comparison map `Υ` preserves constants and satisfies the criterion (label `eq:criterion`)

  `‖(Q⁺ₑΥ − ΥQₑ) f‖² ≤ α‖f‖² + β‖f‖∞²`

for every coordinate `e`, then a `t`-query algorithm finding the planted rectangle with
probability `σ` under the positive law `μ⁺` satisfies (label `eq:hybrid`)

  `√σ ≤ (t + 4) √(α + mβ)`,

where `m = n²` is the number of coordinates and `4` is the cost of the verifier that queries the
four edges of the output rectangle.

We apply the library's `theorem_4_1` to:
* the negative law `μ` (`negDist`), read by the identity, and the labelled positive law `μ⁺`
  (`posMix`), read through the input `y` of `(C, y)`; success is the relation `RectOut`: output
  some present rectangle;
* the comparison map `Υ = upsilon n q R`, which preserves constants (`upsilon_mulVec_ket`);
* the query bound `queryBound` on the verified workspace, with `α = alphaShape qbK₁ n q R` and
  `β = betaShape qbK₂ n b` for every coordinate;
* the four-query verifier `rectVerifier`.

This gives `finding_bound` (XOR oracle) and `finding_bound_std` (value oracle: `t` value queries
are simulated by `2t` XOR queries, giving the factor `2t + 4`).

With the parameters of the end of Section "The lower bound" (`p = n^{-2/3}/100`,
`R = (np)^{2/3}`, the degree tail `b = K₃ n^{-7}`), `√(α + n²β) ≤ √K · n^{-19/18}`
(`sqrt_alpha_add_beta_le`), which gives the paper's `√σ ≲ (t + 4) n^{-19/18}` for `n ≥ 10⁶`
(`finding_bound_params`, `finding_bound_params_std`). This is the distributional finding bound
used in the proof of Theorem 1 (tex lines ~358–395), where the masked finder converts a promised
decider into a finder.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity

/-- **A rectangle exists** in the `n × n` square instance once `n ≥ 2`. -/
theorem nonempty_rect_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nonempty (Rect (Fin n) (Fin n)) := by
  refine Fintype.card_pos_iff.mp ?_
  rw [card_rect_fin]
  exact pow_pos (Nat.choose_pos hn) 2

variable (n : ℕ) (q : Density)

/-- For coefficients constant in `e`, `sup α + ∑ β = α + n² β`. -/
private lemma iSup_add_sum_const [Nonempty (Rect (Fin n) (Fin n))] (a c : ℝ) :
    (⨆ _e : Fin n × Fin n, a) + ∑ _e : Fin n × Fin n, c = a + (n : ℝ) ^ 2 * c := by
  have := nonempty_coord n
  rw [ciSup_const, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The planted finding lower bound**, XOR model. Assume `np ≥ 1`, `1000n²p³ ≤ 1`,
`μ(max degree > D) ≤ b` and `R ≥ 1`. Every `t`-query algorithm outputting a rectangle succeeds
under `μ⁺` with average probability `σ` satisfying `√σ ≤ (t + 4) √(α + n²β)`, where
`α = alphaShape qbK₁ n q R` and `β = betaShape qbK₂ n b` (paper, label `eq:hybrid`). -/
theorem finding_bound [Nonempty (Rect (Fin n) (Fin n))] (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {R : ℝ} (hR : 1 ≤ R)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    Real.sqrt ((posMix n q).avgXorSuccessProb A t (fun ty => ty.2) (fun ty o => RectOut n ty.2 o))
      ≤ ((t : ℝ) + 4) * Real.sqrt (alphaShape qbK₁ n q R + (n : ℝ) ^ 2 * betaShape qbK₂ n b) := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := le_trans ((negDist n q).probOf_nonneg _) hb
  have h := theorem_4_1 (negDist n q) (fun x => x) (posMix n q) (fun ty => ty.2)
    (fun ty o => RectOut n ty.2 o) (upsilon n q R) (upsilon_mulVec_ket n q hR0)
    (α := fun _ => alphaShape qbK₁ n q R) (β := fun _ => betaShape qbK₂ n b)
    (fun _ => alphaShape_nonneg qbK₁_nonneg n q hR0) (fun _ => betaShape_nonneg qbK₂_nonneg n hb0)
    (rectVerifier n) (rectVerifier_complete n q) (rectVerifier_sound n q) A t
    (queryBound n q h1 h2 hb hR _)
  rw [iSup_add_sum_const] at h
  push_cast at h
  exact h

/-- **The planted finding lower bound**, value-oracle model: `t` value queries give the factor
`2t + 4`. -/
theorem finding_bound_std [Nonempty (Rect (Fin n) (Fin n))] (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {R : ℝ} (hR : 1 ≤ R)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    Real.sqrt ((posMix n q).avgSuccessProb A t (fun ty => ty.2) (fun ty o => RectOut n ty.2 o))
      ≤ (2 * (t : ℝ) + 4)
        * Real.sqrt (alphaShape qbK₁ n q R + (n : ℝ) ^ 2 * betaShape qbK₂ n b) := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := le_trans ((negDist n q).probOf_nonneg _) hb
  -- Keeps instance synthesis for `DecidableEq (VerWS (Fin n × Fin n) _ 4)` within the size limit.
  let : DecidableEq (Option (Fin n × Fin n) × Option Bool) := inferInstance
  have h := theorem_4_1_std (negDist n q) (fun x => x) (posMix n q) (fun ty => ty.2)
    (fun ty o => RectOut n ty.2 o) (upsilon n q R) (upsilon_mulVec_ket n q hR0)
    (α := fun _ => alphaShape qbK₁ n q R) (β := fun _ => betaShape qbK₂ n b)
    (fun _ => alphaShape_nonneg qbK₁_nonneg n q hR0) (fun _ => betaShape_nonneg qbK₂_nonneg n hb0)
    (rectVerifier n) (rectVerifier_complete n q) (rectVerifier_sound n q) A t
    (queryBound n q h1 h2 hb hR _)
  rw [iSup_add_sum_const] at h
  push_cast at h
  exact h

/-- **The planted finding lower bound at the paper's parameters**, XOR model. For `n ≥ 10⁶`,
with `p = n^{-2/3}/100` (`qOf n`), `R = (np)^{2/3}` (`ROf n`) and `b = K₃ n^{-7}`, every `t`-query
algorithm finds a rectangle under `μ⁺` with average probability `σ` satisfying
`√σ ≤ (t + 4) √K n^{-19/18}`, where `K = finalConst qbK₁ qbK₂`. -/
theorem finding_bound_params {n : ℕ} (hn : 10 ^ 6 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    haveI := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
    Real.sqrt ((posMix n (qOf n)).avgXorSuccessProb A t (fun ty => ty.2)
        (fun ty o => RectOut n ty.2 o))
      ≤ ((t : ℝ) + 4) * Real.sqrt (finalConst qbK₁ qbK₂) * (n : ℝ) ^ (-(19 / 18 : ℝ)) := by
  have := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have h := finding_bound n (qOf n) (one_le_n_mul_p hn) (thousand_mul_le hn) (tail_le hn1)
    (one_le_ROf hn) A t
  have hc := sqrt_alpha_add_beta_le qbK₁_nonneg qbK₂_nonneg hn (le_refl _)
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

/-- **The planted finding lower bound at the paper's parameters**, value-oracle model: for
`n ≥ 10⁶`, `√σ ≤ (2t + 4) √K n^{-19/18}` with `K = finalConst qbK₁ qbK₂`. -/
theorem finding_bound_params_std {n : ℕ} (hn : 10 ^ 6 ≤ n) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    haveI := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
    Real.sqrt ((posMix n (qOf n)).avgSuccessProb A t (fun ty => ty.2)
        (fun ty o => RectOut n ty.2 o))
      ≤ (2 * (t : ℝ) + 4) * Real.sqrt (finalConst qbK₁ qbK₂) * (n : ℝ) ^ (-(19 / 18 : ℝ)) := by
  have := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have h := finding_bound_std n (qOf n) (one_le_n_mul_p hn) (thousand_mul_le hn) (tail_le hn1)
    (one_le_ROf hn) A t
  have hc := sqrt_alpha_add_beta_le qbK₁_nonneg qbK₂_nonneg hn (le_refl _)
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

end QuantumQueryProblems.FourCycle
