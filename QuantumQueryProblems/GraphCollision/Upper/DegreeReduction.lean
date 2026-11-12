import QuantumQueryProblems.GraphCollision.Upper.MarkedSampling
import QuantumQueryProblems.GraphCollision.Upper.FewMarked

set_option linter.style.header false
set_option synthInstance.maxSize 3200
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Degree reduction

[CGKLPZ26, Lemma 4.2 and Algorithm 6]. The known graph `G` on `n` vertices and a degree bound
`d ≥ 1`. The routine either reports a collision (`none`) or returns a vertex set `D` whose
residual graph `isolate G D` has **maximum degree at most `d` on every execution**
(`exists_capDegrees`). Using

    capDegreesBudget n d ε = ⌈10¹⁴ n^{3/4} / d^{1/4} (1 + ln(n + 1))³ (1 + ln(1/ε))⌉

queries on every execution:
* on a positive input, a collision is reported or survives in the residual graph, except with
  probability `ε`;
* on a negative input, a collision is reported with probability at most `ε`.

Construction (for `d < n` and `ε < 1`; otherwise no query is needed). Let
`k = ⌈(n/d)^{3/2}⌉`, and let `T` be the least `t` with `n/2^t ≤ 4k`. For `i < T`, with
`R_i = n/2^i`, `H_i = highDegree G_i d` and threshold `θ_i = R_i d/(8n)`, run
`exists_sampleNbr G_i H_i R_i` with error `ε/(2T)`, stop on a reported collision, and otherwise
continue with `G_{i+1} = isolate G_i D_i`. Finally run the few-marked test (Lemma 2.9,
`exists_fewMarkedTest`) with count bound `4k` and error `ε/2` on the edges of `G_T` at
`H_T = highDegree G_T d` (`H_T` covers them), report a collision if it accepts, and otherwise
return the residual graph `isolate G_T H_T`. Every vertex of `H_T` is isolated there and every
other vertex already had degree at most `d`, so the degree bound holds on every execution.

**The invariant** `|M ∩ H_i| ≤ R_i`: it holds for `i = 0`. If every vertex of `G_{i+1}` has at most
`θ_i` marked neighbours in `H_i`, counting in two ways (`card_highDegree_marked_le`, with
`H_{i+1} ⊆ H_i`) gives `d |M ∩ H_{i+1}| ≤ n θ_i = R_i d/8`, so `|M ∩ H_{i+1}| ≤ R_{i+1}`. On a
negative input the final test then has its promise `|M ∩ H_T| ≤ R_T ≤ 4k`.

**Budget.** Call `i` costs `O(√n + √(n R_i)/θ_i) = O(√n + n 2^{i/2}/d)`; the second terms
grow geometrically and sum to `O(n^{3/2}/(d√k)) = O(n^{3/4}/d^{1/4})`, `T√n` is
`O(log n · n^{3/4}/d^{1/4})`, and the final test costs `O(√n (1 + 4k)^{1/6}) = O(n^{3/4}/d^{1/4})`.

**Change from the paper.** Algorithm 6 aborts with **No** when a global budget is exceeded. Here
every call has a fixed budget, because the sampling routine takes the invariant's bound `R_i` as
its declared count bound (`exists_sampleNbr`), so the stated budget holds on every execution and
no cutoff is needed.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The high-degree vertices** `H = {u : deg_G u > d}`. -/
def highDegree (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Finset V :=
  univ.filter fun u => d < G.degree u

private theorem hc_card_highDegree_marked_le (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (H : Finset V)
    (x : V → Bool) (d : ℕ) {θ : ℝ} (hθ : NbrBounded G' H x θ) (hH : highDegree G' d ⊆ H) :
    (d : ℝ) * (highDegree G' d ∩ marked x).card ≤ Fintype.card V * θ := by
  have h1 : d * (highDegree G' d ∩ marked x).card ≤ markedVol G' H x := by
    calc d * (highDegree G' d ∩ marked x).card
        = ∑ _v ∈ highDegree G' d ∩ marked x, d := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ highDegree G' d ∩ marked x, G'.degree v := by
          refine sum_le_sum fun v hv => ?_
          have hv' := (mem_inter.1 hv).1
          simp only [highDegree, mem_filter] at hv'
          exact hv'.2.le
      _ ≤ ∑ v ∈ H ∩ marked x, G'.degree v :=
          sum_le_sum_of_subset (inter_subset_inter_right hH)
      _ = markedVol G' H x := rfl
  have h2 : (markedVol G' H x : ℝ) ≤ Fintype.card V * θ := by
    rw [markedVol_eq_sum_card, Nat.cast_sum]
    calc ∑ u, ((G'.neighborFinset u ∩ H ∩ marked x).card : ℝ)
        ≤ ∑ _u : V, θ := by
          refine sum_le_sum fun u _ => ?_
          have := hθ u
          rwa [markedNbrs, ← inter_assoc] at this
      _ = Fintype.card V * θ := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc (d : ℝ) * (highDegree G' d ∩ marked x).card
      = ((d * (highDegree G' d ∩ marked x).card : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (markedVol G' H x : ℝ) := by exact_mod_cast h1
    _ ≤ Fintype.card V * θ := h2

/-- **Counting in two ways** [CGKLPZ26, proof of Lemma 4.2]: if every vertex of `G'` has at
most `θ` marked neighbours in `H`, and every vertex of degree more than `d` in `G'` lies in `H`,
then `d · |M ∩ H'| ≤ n θ` for `H' = highDegree G' d`. -/
theorem card_highDegree_marked_le (G' : SimpleGraph V) [DecidableRel G'.Adj] (H : Finset V)
    (x : V → Bool) (d : ℕ) {θ : ℝ} (hθ : NbrBounded G' H x θ) (hH : highDegree G' d ⊆ H) :
    (d : ℝ) * (highDegree G' d ∩ marked x).card ≤ Fintype.card V * θ := by
  exact hc_card_highDegree_marked_le G' H x d hθ hH

/-- **The degree-reduction budget** for `n` vertices, degree bound `d` and error `ε`:
`⌈10¹⁴ n^{3/4} / d^{1/4} (1 + ln(n + 1))³ (1 + ln(1/ε))⌉`. -/
noncomputable def capDegreesBudget (n d : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 14 * (n : ℝ) ^ ((3 : ℝ) / 4) / (d : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log (n + 1)) ^ 3 *
      (1 + Real.log (1 / ε))⌉₊

/-! ## Algorithm 6: the rounds, the budget and the program -/

/-- `k = ⌈(n/d)^{3/2}⌉`. -/
private noncomputable def cdK (n d : ℕ) : ℕ := ⌈((n : ℝ) / d) ^ ((3 : ℝ) / 2)⌉₊

/-- The number of sampling rounds: the least `t` with `n ≤ 4k · 2^t`
(`Nat.clog 2 ⌈n/(4k)⌉`). -/
private noncomputable def cdT (n d : ℕ) : ℕ := Nat.clog 2 ((n + 4 * cdK n d - 1) / (4 * cdK n d))

/-- The budget of Algorithm 6 for `d < n` and `ε < 1`: round `i < T` calls the
sampling routine with `a ≤ n`, `R_i = n/2^i`, `θ_i = R_i d/(8n) = d/2^{i+3}` and error `ε/(2T)`;
then the few-marked test with count bound `4k` and error `ε/2`. -/
private noncomputable def cdCore (n d : ℕ) (ε : ℝ) : ℕ :=
  ∑ i ∈ range (cdT n d),
      sampleNbrBudget n n ((n : ℝ) / 2 ^ i) ((d : ℝ) / 2 ^ (i + 3)) (ε / (2 * (cdT n d : ℝ))) +
    fewMarkedBudget n (4 * cdK n d) (ε / 2)

/-- A ceiling is at most one more than any nonnegative upper bound of its argument. -/
private lemma db_ceil_le {y z : ℝ} (h : y ≤ z) (hz : 0 ≤ z) : (⌈y⌉₊ : ℝ) ≤ z + 1 :=
  ((Nat.cast_le.mpr (Nat.ceil_mono h)).trans (Nat.ceil_lt_add_one hz).le)

/-- The rounds: if `T = clog 2 ⌈n/(4k)⌉ ≥ 1` then `2^T k ≤ n`. -/
private lemma db_pow_clog_le {n k : ℕ} (hk : 1 ≤ k)
    (hT : 1 ≤ Nat.clog 2 ((n + 4 * k - 1) / (4 * k))) :
    2 ^ Nat.clog 2 ((n + 4 * k - 1) / (4 * k)) * k ≤ n := by
  set m := (n + 4 * k - 1) / (4 * k) with hm
  set T := Nat.clog 2 m with hTdef
  have hm1 : 1 < m := by
    by_contra h
    have h0 : T = 0 := Nat.clog_of_right_le_one (by omega) 2
    omega
  have hlt : 2 ^ T.pred < m := Nat.pow_pred_clog_lt_self (by norm_num) hm1
  have hdiv : m * (4 * k) ≤ n + 4 * k - 1 := Nat.div_mul_le_self _ _
  have hT' : T = T.pred + 1 := (Nat.succ_pred_eq_of_pos hT).symm
  have h1 : (2 ^ T.pred + 1) * (4 * k) ≤ m * (4 * k) := Nat.mul_le_mul_right _ hlt
  have e1 : (2 ^ T.pred + 1) * (4 * k) = 4 * (2 ^ T.pred * k) + 4 * k := by ring
  rw [hT', pow_succ, show 2 ^ T.pred * 2 * k = 2 * (2 ^ T.pred * k) by ring]
  rw [e1] at h1
  omega

/-- `2T ≤ 2^T` for `T ≥ 1`. -/
private lemma db_two_mul_le_pow {T : ℕ} (hT : 1 ≤ T) : 2 * T ≤ 2 ^ T := by
  have h := Nat.lt_two_pow_self (n := T - 1)
  have hT' : T = T - 1 + 1 := by omega
  rw [hT', pow_succ]
  omega

/-- The geometric sum `∑_{i<T} √2^i ≤ 3 √2^T`. -/
private lemma db_geom (T : ℕ) :
    ∑ i ∈ range T, Real.sqrt 2 ^ i ≤ 3 * Real.sqrt 2 ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, pow_succ]
    have h2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hp : 0 ≤ Real.sqrt 2 ^ T := by positivity
    nlinarith

/-- `a = (n/d)^{1/4} ≥ 1` for `1 ≤ d ≤ n`. -/
private lemma db_one_le_a {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    1 ≤ ((n : ℝ) / d) ^ ((1 : ℝ) / 4) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h : (1 : ℝ) ≤ (n : ℝ) / d := by
    rw [one_le_div hd0]; exact_mod_cast hdn
  exact Real.one_le_rpow h (by norm_num)

/-- `a^4 = n/d` for `a = (n/d)^{1/4}`. -/
private lemma db_a_pow_four (n d : ℕ) : (((n : ℝ) / d) ^ ((1 : ℝ) / 4)) ^ 4 = (n : ℝ) / d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `(n/d)^{3/2} = a^6` for `a = (n/d)^{1/4}`. -/
private lemma db_a_pow_six (n d : ℕ) :
    ((n : ℝ) / d) ^ ((3 : ℝ) / 2) = (((n : ℝ) / d) ^ ((1 : ℝ) / 4)) ^ 6 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `n^{3/4}/d^{1/4} = √n · a` for `a = (n/d)^{1/4}`. -/
private lemma db_M_eq (n d : ℕ) :
    (n : ℝ) ^ ((3 : ℝ) / 4) / (d : ℝ) ^ ((1 : ℝ) / 4) =
      Real.sqrt n * ((n : ℝ) / d) ^ ((1 : ℝ) / 4) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.div_rpow hn0.le (by positivity), Real.sqrt_eq_rpow, ← mul_div_assoc,
    ← Real.rpow_add hn0]
  norm_num

/-- `a^6 ≤ k < a^6 + 1` for `k = cdK n d`. -/
private lemma db_k_bounds (n d : ℕ) :
    (((n : ℝ) / d) ^ ((1 : ℝ) / 4)) ^ 6 ≤ cdK n d ∧
      (cdK n d : ℝ) < (((n : ℝ) / d) ^ ((1 : ℝ) / 4)) ^ 6 + 1 := by
  unfold cdK
  rw [db_a_pow_six]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

/-- `√(n · n/2^i) / (d/2^{i+3}) = 8 (n/d) √2^i`. -/
private lemma db_ratio (n d i : ℕ) (hd : 1 ≤ d) :
    Real.sqrt ((n : ℝ) * ((n : ℝ) / 2 ^ i)) / ((d : ℝ) / 2 ^ (i + 3)) =
      8 * ((n : ℝ) / d) * Real.sqrt 2 ^ i := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < Real.sqrt 2 ^ i := by positivity
  have h2 : (2 : ℝ) ^ i = Real.sqrt 2 ^ i * Real.sqrt 2 ^ i := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hsq : Real.sqrt ((n : ℝ) * ((n : ℝ) / 2 ^ i)) = (n : ℝ) / Real.sqrt 2 ^ i := by
    rw [show (n : ℝ) * ((n : ℝ) / 2 ^ i) = ((n : ℝ) / Real.sqrt 2 ^ i) ^ 2 by
      rw [h2]; field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [hsq, pow_add, h2]
  field_simp
  ring

/-- The error term of a round: `1 + ln(2T/ε) ≤ (1 + ln(n+1)) (1 + ln(1/ε))` for
`1 ≤ T`, `2T ≤ n + 1`. -/
private lemma db_round_log {n T : ℕ} (hT : 1 ≤ T) (hTn : 2 * T ≤ n + 1) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    1 + Real.log (1 / (ε / (2 * (T : ℝ)))) ≤
      (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log (1 / ε)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hTn' : 2 * (T : ℝ) ≤ n + 1 := by exact_mod_cast hTn
  have he : 1 / (ε / (2 * (T : ℝ))) = 2 * T * (1 / ε) := by field_simp
  have hL : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hx : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [he, Real.log_mul (by positivity) (by positivity)]
  have h1 : Real.log (2 * (T : ℝ)) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) hTn'
  nlinarith

/-- **One round** `i < T`: the sampling budget is at most
`10⁵ x² (1 + L) (√n + 8 (n/d) √2^i) + 1`. -/
private lemma db_round {n d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hTn : 2 * T ≤ n + 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (i : ℕ) :
    (sampleNbrBudget n n ((n : ℝ) / 2 ^ i) ((d : ℝ) / 2 ^ (i + 3)) (ε / (2 * (T : ℝ))) : ℝ) ≤
      10 ^ 5 * (1 + Real.log ((n : ℝ) + 1)) ^ 2 * (1 + Real.log (1 / ε)) *
        (Real.sqrt n + 8 * ((n : ℝ) / d) * Real.sqrt 2 ^ i) + 1 := by
  have hL : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hx : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold sampleNbrBudget
  apply db_ceil_le _ (by positivity)
  rw [db_ratio n d i hd]
  have hlog := db_round_log hT hTn hε0 hε1
  have hA : 0 ≤ 10 ^ 5 * (Real.sqrt n + 8 * ((n : ℝ) / d) * Real.sqrt 2 ^ i) *
      (1 + Real.log ((n : ℝ) + 1)) := by positivity
  calc 10 ^ 5 * (Real.sqrt n + 8 * ((n : ℝ) / d) * Real.sqrt 2 ^ i) *
        (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log (1 / (ε / (2 * (T : ℝ)))))
      ≤ 10 ^ 5 * (Real.sqrt n + 8 * ((n : ℝ) / d) * Real.sqrt 2 ^ i) *
        (1 + Real.log ((n : ℝ) + 1)) *
          ((1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log (1 / ε))) :=
        mul_le_mul_of_nonneg_left hlog hA
    _ = _ := by ring

/-- **The final test**: `fewMarkedBudget n (4k) (ε/2) ≤ 4·10¹³ (√n a) x (1 + L) + 1`. -/
private lemma db_final {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (fewMarkedBudget n (4 * cdK n d) (ε / 2) : ℝ) ≤
      4 * 10 ^ 13 * (Real.sqrt n * ((n : ℝ) / d) ^ ((1 : ℝ) / 4)) *
        (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log (1 / ε)) + 1 := by
  set a := ((n : ℝ) / d) ^ ((1 : ℝ) / 4) with ha
  have ha1 : 1 ≤ a := db_one_le_a hd hdn
  obtain ⟨-, hk2⟩ := db_k_bounds n d
  rw [← ha] at hk2
  have hL : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hx : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hk0 : (0 : ℝ) ≤ cdK n d := (cdK n d).cast_nonneg
  -- `(1 + 4k)^{1/6} ≤ 2a`
  have hroot : (1 + ((4 * cdK n d : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) ≤ 2 * a := by
    have ha6 : 1 ≤ a ^ 6 := one_le_pow₀ ha1
    have hle : 1 + ((4 * cdK n d : ℕ) : ℝ) ≤ (2 * a) ^ 6 := by
      push_cast
      nlinarith
    calc (1 + ((4 * cdK n d : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) ≤ ((2 * a) ^ 6) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = 2 * a := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  -- `1 + ln(2/ε) ≤ 2 (1 + L)`
  have hlog : 1 + Real.log (1 / (ε / 2)) ≤ 2 * (1 + Real.log (1 / ε)) := by
    have he : 1 / (ε / 2) = 2 * (1 / ε) := by field_simp
    rw [he, Real.log_mul (by norm_num) (by positivity)]
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  unfold fewMarkedBudget
  apply db_ceil_le _ (by positivity)
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h1 : 10 ^ 13 * Real.sqrt n * (1 + ((4 * cdK n d : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) ≤
      10 ^ 13 * Real.sqrt n * (2 * a) := mul_le_mul_of_nonneg_left hroot (by positivity)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + Real.log ((n : ℝ) + 1))
  have hL2 : 0 ≤ Real.log (1 / (ε / 2)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have h3 := mul_le_mul h2 hlog (by linarith) (by positivity)
  calc _ ≤ 10 ^ 13 * Real.sqrt n * (2 * a) * (1 + Real.log ((n : ℝ) + 1)) *
        (2 * (1 + Real.log (1 / ε))) := h3
    _ = _ := by ring

/-- **The loop**: the sum of the round budgets is at most
`10⁵ x² (1 + L) (T √n + 8 (n/d) ∑_{i<T} √2^i) + T`, for `2T ≤ n + 1`. -/
private lemma db_loop {n d T : ℕ} (hd : 1 ≤ d) (hTn : 2 * T ≤ n + 1) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ((∑ i ∈ range T, sampleNbrBudget n n ((n : ℝ) / 2 ^ i) ((d : ℝ) / 2 ^ (i + 3))
        (ε / (2 * (T : ℝ))) : ℕ) : ℝ) ≤
      10 ^ 5 * (1 + Real.log ((n : ℝ) + 1)) ^ 2 * (1 + Real.log (1 / ε)) *
        (T * Real.sqrt n + 8 * ((n : ℝ) / d) * ∑ i ∈ range T, Real.sqrt 2 ^ i) + T := by
  rw [Nat.cast_sum]
  have hT : ∀ i ∈ range T, 1 ≤ T := fun i hi => by
    have := mem_range.mp hi
    omega
  calc ∑ i ∈ range T, (sampleNbrBudget n n ((n : ℝ) / 2 ^ i) ((d : ℝ) / 2 ^ (i + 3))
        (ε / (2 * (T : ℝ))) : ℝ)
      ≤ ∑ i ∈ range T, (10 ^ 5 * (1 + Real.log ((n : ℝ) + 1)) ^ 2 * (1 + Real.log (1 / ε)) *
        (Real.sqrt n + 8 * ((n : ℝ) / d) * Real.sqrt 2 ^ i) + 1) :=
        sum_le_sum fun i hi => db_round hd (hT i hi) hTn hε0 hε1 i
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
        simp

/-- **The rounds** `T = cdT n d`: `2T ≤ n + 1`, `T ≤ 2 x`, and
`(n/d) ∑_{i<T} √2^i ≤ 3 √n a`. -/
private lemma db_T_facts {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    2 * cdT n d ≤ n + 1 ∧ (cdT n d : ℝ) ≤ 2 * (1 + Real.log ((n : ℝ) + 1)) ∧
      (n : ℝ) / d * ∑ i ∈ range (cdT n d), Real.sqrt 2 ^ i ≤
        3 * (Real.sqrt n * ((n : ℝ) / d) ^ ((1 : ℝ) / 4)) := by
  set a := ((n : ℝ) / d) ^ ((1 : ℝ) / 4) with ha
  have ha1 : 1 ≤ a := db_one_le_a hd hdn
  have hx : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos (cdT n d) with hT0 | hT1
  · rw [hT0]
    refine ⟨by omega, by simp; linarith, ?_⟩
    simp only [range_zero, sum_empty, mul_zero]
    positivity
  set T := cdT n d with hT
  obtain ⟨hk1, -⟩ := db_k_bounds n d
  rw [← ha] at hk1
  have ha6 : 1 ≤ a ^ 6 := one_le_pow₀ ha1
  have hk : 1 ≤ cdK n d := by exact_mod_cast ha6.trans hk1
  have hpow : 2 ^ T * cdK n d ≤ n := db_pow_clog_le hk hT1
  have hpow' : 2 ^ T ≤ n := le_trans (Nat.le_mul_of_pos_right _ hk) hpow
  have h2T := db_two_mul_le_pow hT1
  refine ⟨by omega, ?_, ?_⟩
  · have hpr : (2 : ℝ) ^ T ≤ n := by exact_mod_cast hpow'
    have hl : Real.log ((2 : ℝ) ^ T) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_pow] at hl
    have hl2 : 1 / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this ⊢
      linarith
    have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
    nlinarith
  · have hpr : (2 : ℝ) ^ T * cdK n d ≤ n := by exact_mod_cast hpow
    have hnd : (n : ℝ) / d = a ^ 4 := (db_a_pow_four n d).symm
    have hsq2 : (Real.sqrt 2 ^ T) ^ 2 = 2 ^ T := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have hkey : a ^ 4 * Real.sqrt 2 ^ T ≤ a * Real.sqrt n := by
      have hp0 : 0 ≤ Real.sqrt 2 ^ T := by positivity
      have h6 : a ^ 6 * 2 ^ T ≤ (n : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hk1 (by positivity)) (by linarith)
      have hsq : (a ^ 4 * Real.sqrt 2 ^ T) ^ 2 ≤ (a * Real.sqrt n) ^ 2 := by
        rw [mul_pow, mul_pow, hsq2, Real.sq_sqrt n.cast_nonneg]
        have : (a ^ 4) ^ 2 * 2 ^ T = a ^ 2 * (a ^ 6 * 2 ^ T) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h6 (by positivity)
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq
    have hg := db_geom T
    rw [hnd]
    calc a ^ 4 * ∑ i ∈ range T, Real.sqrt 2 ^ i ≤ a ^ 4 * (3 * Real.sqrt 2 ^ T) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 3 * (a ^ 4 * Real.sqrt 2 ^ T) := by ring
      _ ≤ 3 * (Real.sqrt n * a) := by linarith

/-- **The budget of Algorithm 6** is at most `capDegreesBudget`. -/
private theorem db_cd_budget_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    cdCore n d ε ≤ capDegreesBudget n d ε := by
  obtain ⟨hTn, hTx, hgeo⟩ := db_T_facts hd hdn.le
  have hloop := db_loop (T := cdT n d) hd hTn hε0 hε1
  have hfin := db_final hd hdn.le hε0 hε1
  set a := ((n : ℝ) / d) ^ ((1 : ℝ) / 4) with ha
  have ha1 : 1 ≤ a := db_one_le_a hd hdn.le
  set X := 1 + Real.log ((n : ℝ) + 1) with hX
  set Lp := 1 + Real.log (1 / ε) with hLp
  set T := cdT n d with hT
  have hX1 : 1 ≤ X := by
    have := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1)
    linarith
  have hL1 : 1 ≤ Lp := by
    have := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith : (1 : ℝ) ≤ 1 / ε)
    linarith
  have hsn1 : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (show 1 ≤ n by omega)
  set M := Real.sqrt n * a with hM
  have hsnM : Real.sqrt n ≤ M := by nlinarith
  have hM1 : 1 ≤ M := by nlinarith
  have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
  -- the loop
  have h1 : (T : ℝ) * Real.sqrt n + 8 * ((n : ℝ) / d) * ∑ i ∈ range T, Real.sqrt 2 ^ i ≤
      2 * X * M + 24 * M := by
    have h := mul_le_mul hTx hsnM (Real.sqrt_nonneg _) (by linarith)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 ^ 5 * X ^ 2 * Lp)
  -- powers of the factors
  have hX2 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hX3 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hW1 : X ^ 2 * Lp * M ≤ X ^ 3 * Lp * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX2 (by linarith)) (by linarith)
  have hW0 : 1 ≤ Lp * M := by nlinarith
  have hW2 : X ≤ X ^ 3 * Lp * M := by nlinarith
  have hW3 : M * X * Lp ≤ X ^ 3 * Lp * M := by nlinarith
  have hW4 : 1 ≤ X ^ 3 * Lp * M := by nlinarith
  have hreal : (cdCore n d ε : ℝ) ≤ 10 ^ 14 * M * X ^ 3 * Lp := by
    unfold cdCore
    rw [Nat.cast_add]
    linarith
  unfold capDegreesBudget
  rw [mul_div_assoc, db_M_eq, ← ha, ← hM, ← hX, ← hLp]
  exact_mod_cast hreal.trans (Nat.le_ceil _)

/-- **The budget of Algorithm 6** is at most `capDegreesBudget`. -/
private theorem cd_budget_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    cdCore n d ε ≤ capDegreesBudget n d ε := by
  exact db_cd_budget_le hd hdn hε0 hε1

/-! ## Realizations -/

/-- Padding a realization to a larger budget (copy of the library's private
`prg_realizes_mono`). -/
private lemma dc_realizes_mono {O : Type} [DecidableEq O] {q q' : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q (q' - q), fun x o => ?_⟩
  have h1 := padAlg_prob A q (q' - q) (id x) o
  rw [show q + (q' - q) = q' by omega] at h1
  rw [h1, hA]

/-- A realized law has total mass one. -/
private lemma dc_sum_eq_one {O : Type} [Fintype O] [DecidableEq O] {q : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) :
    ∑ o, P x o = 1 := by
  obtain ⟨W, _, _, A, hA⟩ := h
  simp only [← hA x]
  exact A.sum_prob _ _

/-! ## The program -/

/-- The data of Algorithm 6: the round budgets `q` and laws `S` (round `i`, removed set `D`),
the final budget `qf` and laws `F`, and the high-degree map `H`. -/
private structure dc_Data (V : Type) [Fintype V] [DecidableEq V] where
  /-- The round budgets. -/
  q : ℕ → ℕ
  /-- The round laws. -/
  S : ℕ → Finset V → (V → Bool) → Option (Finset V) → ℝ
  /-- The round realizations. -/
  hS : ∀ i D, Realizes (id : (V → Bool) → V → Bool) (q i) (S i D)
  /-- The final budget. -/
  qf : ℕ
  /-- The final laws. -/
  F : Finset V → (V → Bool) → Bool → ℝ
  /-- The final realizations. -/
  hF : ∀ D, Realizes (id : (V → Bool) → V → Bool) qf (F D)
  /-- The high-degree map. -/
  H : Finset V → Finset V

/-- The final node: report a collision if the test accepts, else return `D ∪ H D`. -/
private noncomputable def dc_final (Dt : dc_Data V) (D : Finset V) :
    Prog V Bool (Option (Finset V)) :=
  .call Bool Dt.qf (Dt.F D) (Dt.hF D) fun b => if b then .ret none else .ret (some (D ∪ Dt.H D))

/-- The program from round `i` with `m` rounds left and removed set `D`. -/
private noncomputable def dc_loop (Dt : dc_Data V) :
    ℕ → ℕ → Finset V → Prog V Bool (Option (Finset V))
  | _, 0, D => dc_final Dt D
  | i, m + 1, D => .call (Option (Finset V)) (Dt.q i) (Dt.S i D) (Dt.hS i D) fun o =>
      match o with
      | none => .ret none
      | some D' => dc_loop Dt (i + 1) m (D ∪ D')

/-- The budget of the program. -/
private lemma dc_budget (Dt : dc_Data V) (m : ℕ) :
    ∀ i D, (dc_loop Dt i m D).budget ≤ ∑ j ∈ range m, Dt.q (i + j) + Dt.qf := by
  induction m with
  | zero =>
    intro i D
    simp only [dc_loop, dc_final, Prog.budget_call, range_zero, sum_empty, zero_add]
    have : (univ.sup fun b : Bool =>
        (if b = true then (Prog.ret none : Prog V Bool (Option (Finset V)))
          else Prog.ret (some (D ∪ Dt.H D))).budget) = 0 := by
      refine Finset.sup_eq_bot_iff _ _ |>.mpr fun b _ => ?_
      cases b <;> simp [Prog.budget]
    omega
  | succ m ih =>
    intro i D
    simp only [dc_loop, Prog.budget_call]
    rw [Finset.sum_range_succ']
    have hs : (univ.sup fun o : Option (Finset V) => (match o with
        | none => (Prog.ret none : Prog V Bool (Option (Finset V)))
        | some D' => dc_loop Dt (i + 1) m (D ∪ D')).budget) ≤
        ∑ j ∈ range m, Dt.q (i + 1 + j) + Dt.qf := by
      refine Finset.sup_le fun o _ => ?_
      cases o with
      | none => simp [Prog.budget]
      | some D' => exact ih (i + 1) (D ∪ D')
    have he : ∑ j ∈ range m, Dt.q (i + (j + 1)) = ∑ j ∈ range m, Dt.q (i + 1 + j) :=
      Finset.sum_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by ring]
    rw [he]
    simp only [add_zero]
    omega

/-- A sum of the complementary part. -/
private lemma dc_sum_ite_compl {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ a, (if p a then 0 else f a) = ∑ a, f a - ∑ a, (if p a then f a else 0) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- The law of the final node. -/
private lemma dc_final_law (Dt : dc_Data V) (D : Finset V) (x : V → Bool)
    (o : Option (Finset V)) :
    (dc_final Dt D).law x o = Dt.F D x true * (if o = none then 1 else 0) +
      Dt.F D x false * (if o = some (D ∪ Dt.H D) then 1 else 0) := by
  rw [dc_final, Prog.law_call, Fintype.sum_bool]
  simp [Prog.law]

/-- **Support**: every returned set is `D₀ ∪ H D₀` for some `D₀`. -/
private lemma dc_support (Dt : dc_Data V) (x : V → Bool) (m : ℕ) :
    ∀ i D D'', (dc_loop Dt i m D).law x (some D'') ≠ 0 → ∃ D₀, D'' = D₀ ∪ Dt.H D₀ := by
  induction m with
  | zero =>
    intro i D D'' h
    simp only [dc_loop, dc_final_law] at h
    refine ⟨D, ?_⟩
    by_contra hne
    simp [hne] at h
  | succ m ih =>
    intro i D D'' h
    simp only [dc_loop] at h
    rw [Prog.law_call] at h
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    cases o with
    | none => simp [Prog.law] at ho
    | some D' => exact ih (i + 1) (D ∪ D') D'' (right_ne_zero_of_mul ho)

open Classical in
/-- **Negative inputs**: if the round outputs are never `none` and good except with mass `δ`,
good outputs keep the invariant, and the final test accepts with mass at most `ε'` under the
invariant, then the program reports with mass at most `m δ + ε'`. -/
private lemma dc_neg (Dt : dc_Data V) (x : V → Bool) (T : ℕ) (Inv : ℕ → Finset V → Prop)
    (Good : ℕ → Finset V → Finset V → Prop) [∀ i D, DecidablePred (Good i D)] {δ ε' : ℝ}
    (hδ : 0 ≤ δ) (hε' : 0 ≤ ε')
    (hS0 : ∀ i D, Inv i D → Dt.S i D x none = 0)
    (hS : ∀ i D, Inv i D → 1 - δ ≤ ∑ D', if Good i D D' then Dt.S i D x (some D') else 0)
    (hstep : ∀ i D D', Inv i D → Good i D D' → Inv (i + 1) (D ∪ D'))
    (hF : ∀ D, Inv T D → Dt.F D x true ≤ ε') (m : ℕ) :
    ∀ i D, i + m = T → Inv i D → (dc_loop Dt i m D).law x none ≤ m * δ + ε' := by
  induction m with
  | zero =>
    intro i D hi hinv
    simp only [dc_loop, dc_final_law]
    simp only [add_zero] at hi
    subst hi
    simpa using hF D hinv
  | succ m ih =>
    intro i D hi hinv
    simp only [dc_loop]
    have key := Prog.bad_call_le x (hP := Dt.hS i D) (k := fun o => match o with
        | none => .ret none
        | some D' => dc_loop Dt (i + 1) m (D ∪ D'))
      (fun o' => ∃ D', o' = some D' ∧ Good i D D') (fun o => o ≠ none)
      (by positivity : 0 ≤ (m : ℝ) * δ + ε') (ε := δ) ?_ ?_
    · rw [Fintype.sum_option] at key
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, reduceCtorEq, not_false_eq_true,
        sum_const_zero, add_zero] at key
      push_cast
      linarith
    · rw [Fintype.sum_option]
      have h1 := dc_sum_eq_one (Dt.hS i D) x
      rw [Fintype.sum_option] at h1
      have h2 := hS i D hinv
      have h3 := hS0 i D hinv
      simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, Option.some.injEq,
        exists_eq_left', h3, zero_add]
      rw [dc_sum_ite_compl]
      linarith
    · rintro o' ⟨D', rfl, hg⟩
      rw [Fintype.sum_option]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, reduceCtorEq, not_false_eq_true,
        sum_const_zero, add_zero]
      exact ih (i + 1) (D ∪ D') (by omega) (hstep i D D' hinv hg)

open Classical in
/-- **Positive inputs, error form**: if a round loses `Ok` with mass at most `δ` and the final
node loses it with mass at most `ε'`, the program loses it with mass at most `m δ + ε'`. -/
private lemma dc_pos_err (Dt : dc_Data V) (x : V → Bool) (Ok : Finset V → Prop)
    [DecidablePred Ok] {δ ε' : ℝ} (hδ : 0 ≤ δ) (hε' : 0 ≤ ε')
    (hS : ∀ i D, Ok D →
      1 - δ ≤ Dt.S i D x none + ∑ D', if Ok (D ∪ D') then Dt.S i D x (some D') else 0)
    (hF : ∀ D, Ok D → 1 - ε' ≤ Dt.F D x true + if Ok (D ∪ Dt.H D) then Dt.F D x false else 0)
    (m : ℕ) :
    ∀ i D, Ok D → ∑ o, (if (∀ D'', o = some D'' → Ok D'') then 0 else
      (dc_loop Dt i m D).law x o) ≤ m * δ + ε' := by
  induction m with
  | zero =>
    intro i D hD
    simp only [dc_loop, dc_final_law]
    rw [Fintype.sum_option]
    have h1 := dc_sum_eq_one (Dt.hF D) x
    rw [Fintype.sum_bool] at h1
    have h2 := hF D hD
    simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte, Option.some.injEq,
      forall_eq', mul_ite, mul_one, mul_zero, zero_add, CharP.cast_eq_zero, zero_mul]
    rw [Finset.sum_eq_single (D ∪ Dt.H D) (fun b _ hb => by simp [hb]) (by simp)]
    by_cases hok : Ok (D ∪ Dt.H D)
    · simpa [hok] using hε'
    · simp only [hok, ↓reduceIte, add_zero] at h2 ⊢
      linarith
  | succ m ih =>
    intro i D hD
    simp only [dc_loop]
    have key := Prog.bad_call_le x (hP := Dt.hS i D) (k := fun o => match o with
        | none => .ret none
        | some D' => dc_loop Dt (i + 1) m (D ∪ D'))
      (fun o' => ∀ D', o' = some D' → Ok (D ∪ D')) (fun o => ∀ D'', o = some D'' → Ok D'')
      (by positivity : 0 ≤ (m : ℝ) * δ + ε') (ε := δ) ?_ ?_
    · push_cast
      linarith
    · rw [Fintype.sum_option]
      have h1 := dc_sum_eq_one (Dt.hS i D) x
      rw [Fintype.sum_option] at h1
      have h2 := hS i D hD
      simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte, Option.some.injEq,
        forall_eq', zero_add]
      rw [dc_sum_ite_compl]
      linarith
    · intro o' hg
      cases o' with
      | none =>
        rw [Fintype.sum_option]
        simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte,
          Option.some.injEq, forall_eq', zero_add, Prog.law, ite_self, sum_const_zero]
        positivity
      | some D' =>
        exact ih (i + 1) (D ∪ D') (hg D' rfl)

open Classical in
/-- **Positive inputs**: if a round loses `Ok` with mass at most `δ` and the final node loses
it with mass at most `ε'`, then with mass at least `1 − (m δ + ε')` the program reports or
returns a set satisfying `Ok`. -/
private lemma dc_pos (Dt : dc_Data V) (x : V → Bool) (Ok : Finset V → Prop)
    [DecidablePred Ok] {δ ε' : ℝ} (hδ : 0 ≤ δ) (hε' : 0 ≤ ε')
    (hS : ∀ i D, Ok D →
      1 - δ ≤ Dt.S i D x none + ∑ D', if Ok (D ∪ D') then Dt.S i D x (some D') else 0)
    (hF : ∀ D, Ok D → 1 - ε' ≤ Dt.F D x true + if Ok (D ∪ Dt.H D) then Dt.F D x false else 0)
    (m i : ℕ) (D : Finset V) (hD : Ok D) :
    1 - (m * δ + ε') ≤ (dc_loop Dt i m D).law x none +
      ∑ D'', if Ok D'' then (dc_loop Dt i m D).law x (some D'') else 0 := by
  have h1 := dc_pos_err Dt x Ok hδ hε' hS hF m i D hD
  have h2 := Prog.sum_law x (dc_loop Dt i m D)
  rw [Fintype.sum_option] at h1 h2
  simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte, Option.some.injEq,
    forall_eq', zero_add] at h1
  rw [dc_sum_ite_compl] at h1
  linarith

/-! ## Graph facts -/

/-- Isolating twice is isolating the union. -/
private lemma dc_isolate_isolate_adj (G : SimpleGraph V) (D D' : Finset V) (u v : V) :
    (isolate (isolate G D) D').Adj u v ↔ (isolate G (D ∪ D')).Adj u v := by
  change (G.Adj u v ∧ u ∉ D ∧ v ∉ D) ∧ u ∉ D' ∧ v ∉ D' ↔ G.Adj u v ∧ u ∉ D ∪ D' ∧ v ∉ D ∪ D'
  simp only [mem_union]
  tauto

/-- Collisions after isolating twice. -/
private lemma dc_hc_isolate_isolate (G : SimpleGraph V) (D D' : Finset V) (x : V → Bool) :
    HasCollision (isolate (isolate G D) D') x ↔ HasCollision (isolate G (D ∪ D')) x := by
  simp only [HasCollision, dc_isolate_isolate_adj]

/-- Isolating nothing keeps every collision. -/
private lemma dc_hc_isolate_empty (G : SimpleGraph V) (x : V → Bool) :
    HasCollision (isolate G ∅) x ↔ HasCollision G x := by
  change (∃ u v, (G.Adj u v ∧ u ∉ (∅ : Finset V) ∧ v ∉ (∅ : Finset V)) ∧ x u = true ∧
    x v = true) ↔ _
  simp only [notMem_empty, not_false_eq_true, and_self, and_true]
  rfl

/-- Marked neighbours after isolating twice. -/
private lemma dc_markedNbrs_isolate_isolate (G : SimpleGraph V) [DecidableRel G.Adj]
    (D D' S : Finset V) (x : V → Bool) (u : V) :
    markedNbrs (isolate (isolate G D) D') S x u = markedNbrs (isolate G (D ∪ D')) S x u := by
  ext v
  simp only [markedNbrs, mem_inter, SimpleGraph.mem_neighborFinset, dc_isolate_isolate_adj]

/-- The neighbour bound after isolating twice. -/
private lemma dc_nbr_isolate_isolate (G : SimpleGraph V) [DecidableRel G.Adj]
    (D D' S : Finset V) (x : V → Bool) (θ : ℝ) :
    NbrBounded (isolate (isolate G D) D') S x θ ↔ NbrBounded (isolate G (D ∪ D')) S x θ := by
  simp only [NbrBounded, dc_markedNbrs_isolate_isolate]

/-- Isolating more deletes more edges. -/
private lemma dc_isolate_mono (G : SimpleGraph V) {D D' : Finset V} (h : D ⊆ D') :
    isolate G D' ≤ isolate G D :=
  fun _ _ huv => ⟨huv.1, fun hu => huv.2.1 (h hu), fun hv => huv.2.2 (h hv)⟩

/-- Isolating deletes edges. -/
private lemma dc_isolate_le (G : SimpleGraph V) (D : Finset V) : isolate G D ≤ G :=
  fun _ _ huv => huv.1

/-- Isolating more leaves fewer high-degree vertices. -/
private lemma dc_highDegree_mono (G : SimpleGraph V) [DecidableRel G.Adj] {D D' : Finset V}
    (h : D ⊆ D') (d : ℕ) : highDegree (isolate G D') d ⊆ highDegree (isolate G D) d := by
  intro u hu
  simp only [highDegree, mem_filter, mem_univ, true_and] at hu ⊢
  exact lt_of_lt_of_le hu (SimpleGraph.degree_le_of_le (dc_isolate_mono G h))

/-- **The degree bound** at the final node: isolating the high-degree vertices leaves every
degree at most `d`. -/
private lemma dc_degree_final (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (d : ℕ)
    (v : V) : (isolate G (D ∪ highDegree (isolate G D) d)).degree v ≤ d := by
  by_cases hv : v ∈ D ∪ highDegree (isolate G D) d
  · have : (isolate G (D ∪ highDegree (isolate G D) d)).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      exact fun h => h.2.1 hv
    omega
  · have h1 : v ∉ highDegree (isolate G D) d := fun h => hv (mem_union_right _ h)
    simp only [highDegree, mem_filter, mem_univ, true_and, not_lt] at h1
    exact (SimpleGraph.degree_le_of_le (dc_isolate_mono G subset_union_left)).trans h1

/-- The edges at `H`, `isolate G D \ isolate G (D ∪ H)`, are covered by `H`. -/
private lemma dc_cover (G : SimpleGraph V) (D H : Finset V) :
    ∀ u v, (isolate G D \ isolate G (D ∪ H)).Adj u v → u ∈ H ∨ v ∈ H := by
  intro u v huv
  rw [SimpleGraph.sdiff_adj] at huv
  obtain ⟨⟨hG, hu, hv⟩, hn⟩ := huv
  by_contra hc
  simp only [not_or] at hc
  exact hn ⟨hG, by simp [hu, hc.1], by simp [hv, hc.2]⟩

/-- A collision that does not survive isolating `H` is a collision of the edges at `H`. -/
private lemma dc_hc_sdiff (G : SimpleGraph V) (D H : Finset V) (x : V → Bool)
    (h : HasCollision (isolate G D) x) (h' : ¬ HasCollision (isolate G (D ∪ H)) x) :
    HasCollision (isolate G D \ isolate G (D ∪ H)) x := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  exact ⟨u, v, (SimpleGraph.sdiff_adj _ _ _ _).mpr ⟨huv, fun h => h' ⟨u, v, h, hu, hv⟩⟩, hu, hv⟩

/-- The edges at `H` have no collision on a negative input. -/
private lemma dc_not_hc_sdiff (G : SimpleGraph V) (D H : Finset V) (x : V → Bool)
    (h : ¬ HasCollision G x) : ¬ HasCollision (isolate G D \ isolate G (D ∪ H)) x := by
  rintro ⟨u, v, huv, hu, hv⟩
  exact h ⟨u, v, ((SimpleGraph.sdiff_adj _ _ _ _).mp huv).1.1, hu, hv⟩

/-! ## Budget facts -/

/-- The sampling budget is monotone in the source size. -/
private lemma dc_snb_mono {n a : ℕ} (han : a ≤ n) {R θ ε : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : sampleNbrBudget n a R θ ε ≤ sampleNbrBudget n n R θ ε := by
  unfold sampleNbrBudget
  apply Nat.ceil_mono
  have h1 : 0 ≤ 1 + Real.log (n + 1) := by
    have := Real.log_nonneg (by have := n.cast_nonneg (α := ℝ); linarith : (1 : ℝ) ≤ n + 1)
    linarith
  have h2 : 0 ≤ 1 + Real.log (1 / ε) := by
    have := Real.log_nonneg (one_le_one_div hε0 hε1)
    linarith
  have h3 : (a : ℝ) ≤ n := by exact_mod_cast han
  gcongr

/-- `k ≥ 1` for `1 ≤ d < n`. -/
private lemma dc_one_le_cdK {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) : 1 ≤ cdK n d := by
  unfold cdK
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (div_pos hn hd') _)

/-- `n ≤ 4k · 2^T`. -/
private lemma dc_n_le {n d : ℕ} (hk : 1 ≤ cdK n d) : n ≤ 4 * cdK n d * 2 ^ cdT n d := by
  have hc : 0 < 4 * cdK n d := by omega
  have h1 := Nat.lt_div_mul_add (a := n + 4 * cdK n d - 1) hc
  have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) ((n + 4 * cdK n d - 1) / (4 * cdK n d))
  rw [cdT]
  calc n ≤ (n + 4 * cdK n d - 1) / (4 * cdK n d) * (4 * cdK n d) := by omega
    _ ≤ 2 ^ Nat.clog 2 ((n + 4 * cdK n d - 1) / (4 * cdK n d)) * (4 * cdK n d) :=
        Nat.mul_le_mul_right _ h2
    _ = _ := by ring

/-- `T ε/(2 max(T, 1)) ≤ ε/2`. -/
private lemma dc_err_le (T : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    (T : ℝ) * (ε / (2 * ((max T 1 : ℕ) : ℝ))) ≤ ε / 2 := by
  have hM : (0 : ℝ) < ((max T 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max T 1)
  have hTM : (T : ℝ) ≤ ((max T 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left T 1
  calc (T : ℝ) * (ε / (2 * ((max T 1 : ℕ) : ℝ))) = T * ε / (2 * ((max T 1 : ℕ) : ℝ)) := by ring
    _ ≤ ((max T 1 : ℕ) : ℝ) * ε / (2 * ((max T 1 : ℕ) : ℝ)) := by gcongr
    _ = ε / 2 := by field_simp

/-- **The invariant step**: if every vertex has at most `θ_i = d/2^{i+3}` marked neighbours in
`H_i` after the round, then `|H_{i+1} ∩ M| ≤ n/2^{i+1}`. -/
private lemma dc_inv_step (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (D D' : Finset V) (x : V → Bool) (i : ℕ)
    (h : NbrBounded (isolate G (D ∪ D')) (highDegree (isolate G D) d) x ((d : ℝ) / 2 ^ (i + 3))) :
    ((highDegree (isolate G (D ∪ D')) d ∩ marked x).card : ℝ) ≤
      (Fintype.card V : ℝ) / 2 ^ (i + 1) := by
  have h1 := card_highDegree_marked_le (isolate G (D ∪ D')) (highDegree (isolate G D) d) x d h
    (dc_highDegree_mono G subset_union_left d)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : ((highDegree (isolate G (D ∪ D')) d ∩ marked x).card : ℝ) ≤
      (Fintype.card V : ℝ) / 2 ^ (i + 3) := by
    refine le_of_mul_le_mul_left ?_ hd'
    calc (d : ℝ) * ((highDegree (isolate G (D ∪ D')) d ∩ marked x).card : ℝ)
        ≤ Fintype.card V * ((d : ℝ) / 2 ^ (i + 3)) := h1
      _ = d * ((Fintype.card V : ℝ) / 2 ^ (i + 3)) := by ring
  refine h2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **The final promise**: `|H_T ∩ M| ≤ n/2^T` gives `|H_T ∩ M| ≤ 4k`. -/
private lemma dc_final_promise {n d c : ℕ} (hk : 1 ≤ cdK n d)
    (h : (c : ℝ) ≤ (n : ℝ) / 2 ^ cdT n d) : c ≤ 4 * cdK n d := by
  have h1 : (c : ℝ) * 2 ^ cdT n d ≤ n := by
    rwa [le_div_iff₀ (by positivity)] at h
  have h2 : c * 2 ^ cdT n d ≤ n := by exact_mod_cast h1
  have h3 := dc_n_le hk
  exact Nat.le_of_mul_le_mul_right (h2.trans h3) (by positivity)

/-! ## Algorithm 6 -/

open Classical in
/-- **Algorithm 6 for `d < n` and `ε < 1`**, with the budget `cdCore`. -/
private theorem dc_cd_core (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdn : d < Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (cdCore (Fintype.card V) d ε) P ∧
      (∀ x D, P x (some D) ≠ 0 → ∀ v, (isolate G D).degree v ≤ d) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ¬ HasCollision G x → P x none ≤ ε := by
  have hk := dc_one_le_cdK hd hdn
  have hM : (0 : ℝ) < ((max (cdT (Fintype.card V) d) 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < max (cdT (Fintype.card V) d) 1)
  have hε₂0 : 0 < ε / (2 * ((max (cdT (Fintype.card V) d) 1 : ℕ) : ℝ)) := by positivity
  have hε₂1 : ε / (2 * ((max (cdT (Fintype.card V) d) 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((max (cdT (Fintype.card V) d) 1 : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    linarith
  have hθ : ∀ i : ℕ, 0 < (d : ℝ) / 2 ^ (i + 3) := fun i => by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hSex : ∀ (i : ℕ) (D : Finset V), ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (sampleNbrBudget (Fintype.card V) (Fintype.card V) ((Fintype.card V : ℝ) / 2 ^ i)
          ((d : ℝ) / 2 ^ (i + 3)) (ε / (2 * ((max (cdT (Fintype.card V) d) 1 : ℕ) : ℝ)))) P ∧
      (∀ x, ¬ HasCollision (isolate G D) x → P x none = 0) ∧
      (∀ x, HasCollision (isolate G D) x →
        1 - ε / (2 * ((max (cdT (Fintype.card V) d) 1 : ℕ) : ℝ)) ≤ P x none +
          ∑ D', if HasCollision (isolate G (D ∪ D')) x then P x (some D') else 0) ∧
      ∀ x, ((highDegree (isolate G D) d ∩ marked x).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 ^ i →
        1 - ε / (2 * ((max (cdT (Fintype.card V) d) 1 : ℕ) : ℝ)) ≤ P x none +
          ∑ D', if NbrBounded (isolate G (D ∪ D')) (highDegree (isolate G D) d) x
            ((d : ℝ) / 2 ^ (i + 3)) then P x (some D') else 0 := by
    intro i D
    obtain ⟨P, hP, h1, h2, h3⟩ := exists_sampleNbr (isolate G D) (highDegree (isolate G D) d)
      ((Fintype.card V : ℝ) / 2 ^ i) (hθ i) hε₂0
    refine ⟨P, dc_realizes_mono hP (dc_snb_mono (card_le_univ _) (by positivity) (hθ i) hε₂0
      hε₂1), h1, fun x hx => (h2 x hx).trans_eq ?_, fun x hx => (h3 x hx).trans_eq ?_⟩
    · congr 1
      refine Finset.sum_congr rfl fun D' _ => ?_
      simp only [dc_hc_isolate_isolate]
    · congr 1
      refine Finset.sum_congr rfl fun D' _ => ?_
      simp only [dc_nbr_isolate_isolate]
  choose S hSr hSneg hSpos hSnbr using hSex
  have hFex : ∀ D : Finset V, ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (fewMarkedBudget (Fintype.card V) (4 * cdK (Fintype.card V) d) (ε / 2)) P ∧
      IsPromiseLaw P (HasCollision (isolate G D \ isolate G (D ∪ highDegree (isolate G D) d)))
        (fun x => ¬ HasCollision (isolate G D \ isolate G (D ∪ highDegree (isolate G D) d)) x ∧
          (highDegree (isolate G D) d ∩ marked x).card ≤ 4 * cdK (Fintype.card V) d) (ε / 2) :=
    fun D => exists_fewMarkedTest _ _ (dc_cover G D _) _ (by positivity)
  choose F hFr hFlaw using hFex
  let Dt : dc_Data V := ⟨fun i => sampleNbrBudget (Fintype.card V) (Fintype.card V)
      ((Fintype.card V : ℝ) / 2 ^ i) ((d : ℝ) / 2 ^ (i + 3))
      (ε / (2 * ((max (cdT (Fintype.card V) d) 1 : ℕ) : ℝ))), S, hSr,
    fewMarkedBudget (Fintype.card V) (4 * cdK (Fintype.card V) d) (ε / 2), F, hFr,
    fun D => highDegree (isolate G D) d⟩
  have hcore : ∑ j ∈ range (cdT (Fintype.card V) d), Dt.q (0 + j) + Dt.qf =
      cdCore (Fintype.card V) d ε := by
    unfold cdCore
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hT1 : max (cdT (Fintype.card V) d) 1 = cdT (Fintype.card V) d :=
      max_eq_left (by simp only [mem_range] at hj; omega)
    simp only [Dt, zero_add, hT1]
  have hεT := dc_err_le (cdT (Fintype.card V) d) hε0
  refine ⟨fun x o => (dc_loop Dt 0 (cdT (Fintype.card V) d) ∅).law x o,
    dc_realizes_mono (dc_loop Dt 0 _ ∅).realizes ((dc_budget Dt _ 0 ∅).trans hcore.le),
    ?_, ?_, ?_⟩
  · intro x D h v
    obtain ⟨D₀, rfl⟩ := dc_support Dt x _ 0 ∅ D h
    exact dc_degree_final G D₀ d v
  · intro x hx
    have := dc_pos Dt x (fun D => HasCollision (isolate G D) x) hε₂0.le (by positivity : 0 ≤ ε / 2)
      (fun i D hD => hSpos i D x hD) ?_ (cdT (Fintype.card V) d) 0 ∅
      ((dc_hc_isolate_empty G x).mpr hx)
    · linarith
    · intro D hD
      have h1 := dc_sum_eq_one (hFr D) x
      rw [Fintype.sum_bool] at h1
      by_cases hok : HasCollision (isolate G (D ∪ highDegree (isolate G D) d)) x
      · have h0 := (hFr D).nonneg x false
        simp only [Dt, hok, ↓reduceIte]
        linarith
      · have h2 := (hFlaw D).1 x (dc_hc_sdiff G D _ x hD hok)
        have h0 := (hFr D).nonneg x false
        simp only [Dt, hok, ↓reduceIte, add_zero]
        linarith
  · intro x hx
    have := dc_neg Dt x (cdT (Fintype.card V) d)
      (fun i D => ((highDegree (isolate G D) d ∩ marked x).card : ℝ) ≤
        (Fintype.card V : ℝ) / 2 ^ i)
      (fun i D D' => NbrBounded (isolate G (D ∪ D')) (highDegree (isolate G D) d) x
        ((d : ℝ) / 2 ^ (i + 3))) hε₂0.le (by positivity : 0 ≤ ε / 2)
      (fun i D _ => hSneg i D x fun h => hx (h.mono (dc_isolate_le G D))) ?_
      (fun i D D' _ hg => dc_inv_step G hd D D' x i hg) ?_ (cdT (Fintype.card V) d) 0 ∅
      (by simp) ?_
    · linarith
    · intro i D hinv
      have h1 := hSnbr i D x hinv
      have h2 := hSneg i D x fun h => hx (h.mono (dc_isolate_le G D))
      simp only [Dt]
      linarith
    · intro D hinv
      have h1 := dc_sum_eq_one (hFr D) x
      rw [Fintype.sum_bool] at h1
      have h2 := (hFlaw D).2 x ⟨dc_not_hc_sdiff G D _ x hx, dc_final_promise hk hinv⟩
      simp only [Dt]
      linarith
    · simp only [pow_zero, div_one]
      exact_mod_cast card_le_univ _

open Classical in
/-- **Algorithm 6 for `d < n` and `ε < 1`**, with the budget `cdCore`. -/
private theorem cd_core (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdn : d < Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (cdCore (Fintype.card V) d ε) P ∧
      (∀ x D, P x (some D) ≠ 0 → ∀ v, (isolate G D).degree v ≤ d) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ¬ HasCollision G x → P x none ≤ ε := by
  exact dc_cd_core G hd hdn hε0 hε1

/-- A constant law on `Option (Finset V)` needs no queries. -/
private lemma as_realizes_const' (c : Option (Finset V)) :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ o => if o = c then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, constAlg V Bool c, fun x o => ?_⟩
  simp only [QAlg.prob, constAlg]
  simp [eq_comm]

/-- The constant law `some D₀`, padded to any budget, with its `none` mass `0` and a nonnegative
filtered sum. -/
private lemma as_const_facts' (D₀ : Finset V) (q : ℕ) :
    Realizes (id : (V → Bool) → V → Bool) q
        (fun _ o => if o = some D₀ then (1 : ℝ) else 0) ∧
      ∀ p : Finset V → Prop, [DecidablePred p] →
        0 ≤ ∑ D, if p D then (if (some D : Option (Finset V)) = some D₀ then (1 : ℝ) else 0)
          else 0 := by
  refine ⟨dc_realizes_mono (as_realizes_const' (some D₀)) (Nat.zero_le q), fun p _ => ?_⟩
  exact Finset.sum_nonneg fun D _ => by split_ifs <;> norm_num

open Classical in
/-- **Degree reduction** (assembly of `exists_capDegrees`). -/
private theorem as_exists_capDegrees (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (capDegreesBudget (Fintype.card V) d ε) P ∧
      (∀ x D, P x (some D) ≠ 0 → ∀ v, (isolate G D).degree v ≤ d) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ¬ HasCollision G x → P x none ≤ ε := by
  rcases le_or_gt (Fintype.card V) d with hn | hdn
  · obtain ⟨hR, -⟩ := as_const_facts' (∅ : Finset V) (capDegreesBudget (Fintype.card V) d ε)
    refine ⟨_, hR, fun x D _ v => ?_, fun x hx => ?_, fun x _ => by simp [hε0.le]⟩
    · exact ((isolate G D).degree_lt_card_verts v).le.trans hn
    · have hc : HasCollision (isolate G ∅) x :=
        HasCollision.mono (show G ≤ isolate G ∅ from fun _ _ h => ⟨h, by simp, by simp⟩) hx
      have h1 : (1 : ℝ) ≤ ∑ D, if HasCollision (isolate G D) x then
          (if (some D : Option (Finset V)) = some ∅ then (1 : ℝ) else 0) else 0 := by
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun D =>
          if HasCollision (isolate G D) x then
            (if (some D : Option (Finset V)) = some ∅ then (1 : ℝ) else 0) else 0)
          (fun D _ => by split_ifs <;> norm_num) (Finset.mem_univ ∅))
        simp [hc]
      simp only [reduceCtorEq, ite_false, zero_add]
      linarith
  rcases lt_or_ge ε 1 with hε1 | hε1
  · obtain ⟨P, hP, h1, h2, h3⟩ := cd_core G hd hdn hε0 hε1
    exact ⟨P, dc_realizes_mono hP (cd_budget_le hd hdn hε0 hε1), h1, h2, h3⟩
  · obtain ⟨hR, hs⟩ := as_const_facts' (univ : Finset V) (capDegreesBudget (Fintype.card V) d ε)
    refine ⟨_, hR, fun x D hD v => ?_, fun x _ => ?_, fun x _ => by simp [hε0.le]⟩
    · obtain rfl : D = univ := by
        by_contra h
        simp [h] at hD
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun u hu => ?_)]
      · exact Nat.zero_le d
      · rw [SimpleGraph.mem_neighborFinset] at hu
        exact hu.2.1 (Finset.mem_univ v)
    · have := hs (fun D => HasCollision (isolate G D) x)
      simp only [reduceCtorEq, ite_false, zero_add]
      linarith

open Classical in
/-- **Degree reduction** [CGKLPZ26, Lemma 4.2 and Algorithm 6]: `none` reports a collision,
`some D` returns the residual graph `isolate G D`. With the fixed budget
`capDegreesBudget n d ε`: every returned residual graph has maximum degree at most `d`; on a
positive input a collision is reported or survives, except with probability `ε`; on a negative
input a collision is reported with probability at most `ε`. -/
theorem exists_capDegrees (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (capDegreesBudget (Fintype.card V) d ε) P ∧
      (∀ x D, P x (some D) ≠ 0 → ∀ v, (isolate G D).degree v ≤ d) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ¬ HasCollision G x → P x none ≤ ε := by
  exact as_exists_capDegrees G hd hε0

end QuantumQueryProblems.GraphCollision.Upper
