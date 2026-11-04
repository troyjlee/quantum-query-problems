import QuantumQueryProblems.Triangle.Lower.Parameters
import QuantumQueryProblems.Triangle.Lower.Verifier
import QuantumQueryComplexity.Quantum.Transfer.Comparison

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 5.1: triangle search in a fixed graph

**Theorem 5.1** of Cornelissen–Gilani–Zhou [CGZ], with explicit constants `C₀ = 1` and
`C₁ = 2200`.  Let the host graph `G` have `m` edges, maximum degree `Δ` and `M ≥ 1` triangles.
Let `p` satisfy (5.1): `0 < p ≤ 1/(10√Δ)` and `C₀ log(2m) ≤ Δp`.  Then every algorithm making `t`
XOR queries has average success probability `σ` under the labelled positive distribution `μ⁺`
with

  `√σ ≤ C₁ (t + 3) Δ^{1/3} / (√M p^{1/6})`.

Success is relational (`TriOut`): output the vertices of any present triangle, in any order.  The
proof applies the library's Theorem 4.1 (`theorem_4_1`) to:
* the comparison map `Υ` with `R = (Δp)^{2/3}`;
* Lemma 5.6 on the verified workspace, with `b = bExc` from (5.17);
* the three-query verifier `triVerifier`.

Then (5.38)–(5.39) give `α + mβ ≤ 4.4·10⁶ A₀`, and `√(4.4·10⁶) < 2200`.

`q : Density` carries `p ≤ 1/2`.  This is implied by (5.1), since `M ≥ 1` forces `Δ ≥ 2`.

`theorem_5_1_std` is the value-oracle version.  `t` value queries are simulated by `2t` XOR
queries (`QAlg.simToXor`), giving the factor `2t + 3`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- (5.1) with `C₀ = 1` forces `Δp ≥ 1`, since a triangle gives `m ≥ 3` and `log 6 > 1`. -/
private lemma one_le_maxDegree_mul_p [Nonempty (Tri G)] (q : Density)
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p) :
    1 ≤ (G.maxDegree : ℝ) * q.p := by
  obtain ⟨T⟩ := ‹Nonempty (Tri G)›
  have h3 : (3 : ℝ) ≤ G.edgeFinset.card := by
    have := Finset.card_le_univ (triEdges G T)
    rw [card_triEdges, Fintype.card_coe] at this
    exact_mod_cast this
  refine le_trans ?_ hlog
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have h' : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos := Real.exp_pos (1 / 2)
  have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith
  have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  nlinarith

/-- (5.1) gives `100Δp² ≤ 1`. -/
private lemma hundred_mul_maxDegree_mul_sq_le (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ))) :
    100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1 := by
  have hq := q.pos
  have hD : 0 < (G.maxDegree : ℝ) := by
    rcases (Nat.cast_nonneg G.maxDegree : (0 : ℝ) ≤ G.maxDegree).eq_or_lt with h | h
    · rw [← h, Real.sqrt_zero, mul_zero, div_zero] at hp
      linarith
    · exact h
  have hs : 0 < Real.sqrt (G.maxDegree : ℝ) := Real.sqrt_pos.mpr hD
  have h1 : q.p * (10 * Real.sqrt (G.maxDegree : ℝ)) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hp
  have h2 : (q.p * (10 * Real.sqrt (G.maxDegree : ℝ))) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) h1
  have h3 : (q.p * (10 * Real.sqrt (G.maxDegree : ℝ))) ^ 2 = 100 * (G.maxDegree : ℝ) * q.p ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hD.le]
    ring
  linarith

private lemma alphaQ_nonneg' (q : Density) {R : ℝ} (hR : 0 < R) : 0 ≤ alphaQ G q R := by
  unfold alphaQ
  have hq := q.pos
  positivity

private lemma betaQ_nonneg' (q : Density) {R b : ℝ} (hR : 0 < R) (hb : 0 ≤ b) :
    0 ≤ betaQ G q R b := by
  unfold betaQ
  have hq := q.pos
  positivity

/-- **(5.38)–(5.39) combined**: `√(sup α + ∑ β) ≤ 2200 Δ^{1/3} / (√M p^{1/6})`. -/
private lemma sqrt_coeff_le [Nonempty (Tri G)] (q : Density)
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p) :
    Real.sqrt ((⨆ _e : Coord G, alphaQ G q (paramR G q))
        + ∑ _e : Coord G, betaQ G q (paramR G q) (bExc G q))
      ≤ 2200 * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) := by
  have := nonempty_coord G
  have h1 := one_le_maxDegree_mul_p G q hlog
  have hα := alphaQ_paramR_le G q h1
  have hβ := card_mul_betaQ_paramR_le G q hlog
  rw [ciSup_const, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hM : 0 < (Fintype.card (Tri G) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0 ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
  have hq := q.pos
  have e1 : ((G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (G.maxDegree : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
    norm_num
  have e2 : (q.p ^ ((1 : ℝ) / 6)) ^ 2 = q.p ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  have hB : (2200 * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
        / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6))) ^ 2
      = 4840000 * ((G.maxDegree : ℝ) ^ ((2 : ℝ) / 3)
          / ((Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 3))) := by
    rw [div_pow, mul_pow, mul_pow, e1, e2, Real.sq_sqrt hM.le]
    ring
  have hA₀ : 0 ≤ (G.maxDegree : ℝ) ^ ((2 : ℝ) / 3)
      / ((Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 3)) := by positivity
  have hB0 : 0 ≤ 2200 * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
      / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) := by positivity
  rw [← Real.sqrt_sq hB0]
  apply Real.sqrt_le_sqrt
  rw [hB]
  linarith

/-- **Theorem 5.1 (triangle search in a fixed graph)**, XOR model, with `C₀ = 1` and
`C₁ = 2200`. -/
theorem theorem_5_1 [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ) :
    Real.sqrt ((posMix G q).avgXorSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) := by
  have h1 := one_le_maxDegree_mul_p G q hlog
  have h2 := hundred_mul_maxDegree_mul_sq_le G q hp
  have hR := one_le_paramR G q h1
  have hR0 : 0 < paramR G q := by linarith
  -- Keeps instance synthesis for `DecidableEq (VerWS (Coord G) _ 3)` within the size limit.
  let : DecidableEq (Option (Coord G) × Option Bool) := inferInstance
  have h := theorem_4_1 (negDist G q) (fun x => x) (posMix G q) (fun ty => ty.2)
    (fun ty o => TriOut G ty.2 o) (upsilon G q (paramR G q)) (upsilon_mulVec_ket G q hR0)
    (α := fun _ => alphaQ G q (paramR G q)) (β := fun _ => betaQ G q (paramR G q) (bExc G q))
    (fun _ => alphaQ_nonneg' G q hR0) (fun _ => betaQ_nonneg' G q hR0 (bExc_nonneg G q))
    (triVerifier G) (fun y o hy => (triVerifier_accepts_iff G _ o).mpr hy)
    (fun x o => Bool.eq_false_iff.mpr fun hx =>
      not_triOut_of_mass_pos_negDist G q x.2 o ((triVerifier_accepts_iff G _ o).mp hx))
    A t (lemma_5_6 G q h1 h2 (negDist_probOf_maxDegIn_gt G q) hR _)
  have hc := sqrt_coeff_le G q hlog
  calc _ ≤ ((t : ℝ) + (3 : ℕ)) * Real.sqrt ((⨆ _e : Coord G, alphaQ G q (paramR G q))
        + ∑ _e : Coord G, betaQ G q (paramR G q) (bExc G q)) := h
    _ ≤ ((t : ℝ) + 3) * (2200 * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6))) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- **Theorem 5.1, value-oracle model**: `t` value queries give the factor `2t + 3`. -/
theorem theorem_5_1_std [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ) :
    Real.sqrt ((posMix G q).avgSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * (2 * (t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) := by
  have h1 := one_le_maxDegree_mul_p G q hlog
  have h2 := hundred_mul_maxDegree_mul_sq_le G q hp
  have hR := one_le_paramR G q h1
  have hR0 : 0 < paramR G q := by linarith
  -- Keeps instance synthesis for `DecidableEq (VerWS (Coord G) _ 3)` within the size limit.
  let : DecidableEq (Option (Coord G) × Option Bool) := inferInstance
  have h := theorem_4_1_std (negDist G q) (fun x => x) (posMix G q) (fun ty => ty.2)
    (fun ty o => TriOut G ty.2 o) (upsilon G q (paramR G q)) (upsilon_mulVec_ket G q hR0)
    (α := fun _ => alphaQ G q (paramR G q)) (β := fun _ => betaQ G q (paramR G q) (bExc G q))
    (fun _ => alphaQ_nonneg' G q hR0) (fun _ => betaQ_nonneg' G q hR0 (bExc_nonneg G q))
    (triVerifier G) (fun y o hy => (triVerifier_accepts_iff G _ o).mpr hy)
    (fun x o => Bool.eq_false_iff.mpr fun hx =>
      not_triOut_of_mass_pos_negDist G q x.2 o ((triVerifier_accepts_iff G _ o).mp hx))
    A t (lemma_5_6 G q h1 h2 (negDist_probOf_maxDegIn_gt G q) hR _)
  have hc := sqrt_coeff_le G q hlog
  calc _ ≤ (2 * (t : ℝ) + (3 : ℕ)) * Real.sqrt ((⨆ _e : Coord G, alphaQ G q (paramR G q))
        + ∑ _e : Coord G, betaQ G q (paramR G q) (bExc G q)) := h
    _ ≤ (2 * (t : ℝ) + 3) * (2200 * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6))) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end QuantumQueryProblems.Triangle.Lower
