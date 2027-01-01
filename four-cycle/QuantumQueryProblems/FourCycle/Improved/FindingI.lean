import QuantumQueryProblems.FourCycle.Lower.Finding
import QuantumQueryProblems.FourCycle.Improved.Params

/-!
# The planted finding lower bound (improved comparison map)

The paper's comparison theorem (CGZ Theorem 4.1) applied to the improved comparison map
`Υ = ups n q R` of `Ups.lean`: `Υ` preserves constants (`ups_mulVec_ket`) and satisfies the
comparison criterion with `αₑ = alphaI n q R` and `βₑ = betaI n q R b` uniform in the queried
edge (`queryBoundI`, `CompTotal.lean`). With the four-query rectangle verifier
(`rectVerifier`), a `t`-query algorithm finding the planted rectangle with average
probability `σ` under the labelled positive law `posMix` therefore satisfies

  `√σ ≤ (t + 4) √(α + n² β)`,

and `2t + 4` in the value-oracle model (`finding_boundI`, `finding_boundI_std`).

At the parameters of `Params.lean` (`p = n^{-2/3}/100`, `R = n^{1/4}`, degree tail
`b = K₃ n^{-7}`), `√(α + n²β) ≤ √finalConstI · n^{-13/12}`
(`sqrt_alphaI_add_betaI_le`), giving `√σ ≤ (2t + 4)·√finalConstI·n^{-13/12}` for
`n ≥ 10⁶` (`finding_boundI_params_std`) — the improved distributional finding bound used by
the endpoints of `Main.lean`. The constant `finalConstI = 64·10¹¹ + 16·10¹¹·K₃` has
`√finalConstI ≤ 5·10⁴²` (`sqrt_finalConstI_le`).
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle

/-- **`√K ≤ 5·10⁴²`** for the constant `K = finalConstI` of the improved planted finding bound
(`K = 64·10¹¹ + 16·10¹¹·K₃ ≈ 1.99·10⁸⁴`). -/
theorem sqrt_finalConstI_le : Real.sqrt finalConstI ≤ 5 * 10 ^ 42 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  unfold finalConstI tailConst
  norm_num [Nat.factorial]

/-- For coefficients constant in `e`, `sup α + ∑ β = α + n² β`. -/
private lemma iSup_add_sum_const {n : ℕ} [Nonempty (Rect (Fin n) (Fin n))] (a c : ℝ) :
    (⨆ _e : Fin n × Fin n, a) + ∑ _e : Fin n × Fin n, c = a + (n : ℝ) ^ 2 * c := by
  have := nonempty_coord n
  rw [ciSup_const, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The planted finding lower bound, improved map, XOR model.** Assume `n ≥ 2`, `np ≥ 1`,
`1000n²p³ ≤ 1`, `μ(max degree > D) ≤ b`, `R ≥ 1` and `96 ≤ R²`. Every `t`-query algorithm
outputting a rectangle succeeds under `μ⁺` with average probability `σ` satisfying
`√σ ≤ (t + 4) √(α + n²β)`, where `α = alphaI n q R` and `β = betaI n q R b`. -/
theorem finding_boundI (n : ℕ) (q : Density) [Nonempty (Rect (Fin n) (Fin n))] (hn : 2 ≤ n)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {R : ℝ} (hR : 1 ≤ R)
    (hR96 : 96 ≤ R ^ 2) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    Real.sqrt ((posMix n q).avgXorSuccessProb A t (fun ty => ty.2) (fun ty o => RectOut n ty.2 o))
      ≤ ((t : ℝ) + 4) * Real.sqrt (alphaI n q R + (n : ℝ) ^ 2 * betaI n q R b) := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := le_trans ((negDist n q).probOf_nonneg _) hb
  have h := theorem_4_1 (negDist n q) (fun x => x) (posMix n q) (fun ty => ty.2)
    (fun ty o => RectOut n ty.2 o) (ups n q R) (ups_mulVec_ket n q hR0)
    (α := fun _ => alphaI n q R) (β := fun _ => betaI n q R b)
    (fun _ => alphaI_nonneg n q R hR0.le) (fun _ => betaI_nonneg n q R hb0 hR0.le)
    (rectVerifier n) (rectVerifier_complete n q) (rectVerifier_sound n q) A t
    (queryBoundI hn h1 h2 hb hR hR96 _)
  rw [iSup_add_sum_const] at h
  push_cast at h
  exact h

/-- **The planted finding lower bound, improved map, value-oracle model**: `t` value queries
give the factor `2t + 4`. -/
theorem finding_boundI_std (n : ℕ) (q : Density) [Nonempty (Rect (Fin n) (Fin n))] (hn : 2 ≤ n)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {R : ℝ} (hR : 1 ≤ R)
    (hR96 : 96 ≤ R ^ 2) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    Real.sqrt ((posMix n q).avgSuccessProb A t (fun ty => ty.2) (fun ty o => RectOut n ty.2 o))
      ≤ (2 * (t : ℝ) + 4)
        * Real.sqrt (alphaI n q R + (n : ℝ) ^ 2 * betaI n q R b) := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := le_trans ((negDist n q).probOf_nonneg _) hb
  -- Keeps instance synthesis for `DecidableEq (VerWS (Fin n × Fin n) _ 4)` within the size limit.
  let : DecidableEq (Option (Fin n × Fin n) × Option Bool) := inferInstance
  have h := theorem_4_1_std (negDist n q) (fun x => x) (posMix n q) (fun ty => ty.2)
    (fun ty o => RectOut n ty.2 o) (ups n q R) (ups_mulVec_ket n q hR0)
    (α := fun _ => alphaI n q R) (β := fun _ => betaI n q R b)
    (fun _ => alphaI_nonneg n q R hR0.le) (fun _ => betaI_nonneg n q R hb0 hR0.le)
    (rectVerifier n) (rectVerifier_complete n q) (rectVerifier_sound n q) A t
    (queryBoundI hn h1 h2 hb hR hR96 _)
  rw [iSup_add_sum_const] at h
  push_cast at h
  exact h

/-- **The planted finding lower bound at the parameters, improved map, value-oracle model.**
For `n ≥ 10⁶`, `√σ ≤ (2t + 4)·√finalConstI·n^{-13/12}`. -/
theorem finding_boundI_params_std {n : ℕ} (hn : 10 ^ 6 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    haveI := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
    Real.sqrt ((posMix n (qOf n)).avgSuccessProb A t (fun ty => ty.2)
        (fun ty o => RectOut n ty.2 o))
      ≤ (2 * (t : ℝ) + 4) * Real.sqrt finalConstI * (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
  have := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have h := finding_boundI_std n (qOf n) hn2 (one_le_n_mul_p hn) (thousand_mul_le hn)
    (tail_le hn1) (one_le_ROfI hn1) (ROfI_sq_ge_96 hn) A t
  have hc := sqrt_alphaI_add_betaI_le hn (le_refl _)
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

end QuantumQueryProblems.FourCycle.Improved
