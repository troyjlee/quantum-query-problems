import QuantumQueryProblems.GraphCollision.Upper.PieceReduction

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Iterated volume reduction: the low-degree algorithm

[CGKLPZ26, Lemma 4.8 and Algorithm 10]. For a known bipartite graph with disjoint sides on
`n = |V|` vertices and maximum degree at most `d`, one algorithm with

    lowDegBudget n d ε = ⌈10³² · min(√(nd), T) · (1 + ln(n + 1))²⁰ · (1 + ln(1/ε))⌉,
    T = max(n^{13/22} d^{3/22}, n^{1/2} d^{1/3}),

queries on every execution decides graph collision with error `ε` (`exists_lowDegree`).

Algorithm 10, with `L = 1 + ln(n + 1)`, `t = 64 L³ T` (the paper's `K log^{10}(2n) T`; three
powers of the logarithm suffice here) and, for `d > n`, `d` replaced by `n`:
1. if `t ≥ √(nd)`, run the cover test (Lemma 2.7) with cover `A` and bound `nd`;
2. otherwise let `s = (nd)^{3/2}/t³`; run `⌊log₂ n⌋ + 1` rounds with declared bounds
   `ℓ = nd/2^r`, each only while `ℓ > t²` (afterwards `ℓ ≤ t²`): partition the current edge list,
   intersected with `E(G)` (Lemma C.2, `j ≤ partCount n` pieces, `γ = partGamma n`); test each
   piece with at most `t²` edges by the cover test (cover `A`, bound `⌊t²⌋`) and discard it; run
   Algorithm 9 (`exists_reduceVolume`) on every other piece, with sides its
   `pieceSide`s of sizes `a`, `b`, degree bounds its attained maxima, and
   `p = min(1, γℓ/m)`, `τ_A = ℓ/(32 j a)`, `τ_B = ℓ/(32 j b)`, `δ = c ℓ t²/(j² γ² a b)`,
   `θ_A = a √p/t`, `θ_B = b √p/t`, `s_A = s √(b/a)`, `s_B = s √(a/b)`, `c = 1/2000`; keep the
   union of the retained edge lists;
3. run the cover test with cover `A` and bound `⌊t²⌋`.
Every call has error `ε/N`, `N` a fixed bound on the number of calls. The number of rounds, `N`
and each round's padded cost are fixed from known data, so the budget holds on every execution,
including those on which the marked-volume invariant below fails.

Proof. Empty vertex types, edgeless graphs, `d = 0` and `ε ≥ 1` are handled first; otherwise `d`
is clamped to `n`. On a good negative execution the current marked volume stays at most `ℓ`: by
`piece_bounds` on the original active side sets each large piece has `|M ∩ pieceSide| ≤ a p` and
`≤ b p`; Lemma 4.7 retains at most `ℓ/(16 j) + 4 √(26 c/γ) ℓ/j ≤ ℓ/(4 j)` per piece (`γ ≥ 8`, and
`4 √(26/16000) ≤ 0.162 < 3/16`); the retained lists are disjoint, so the next volume is at most
`ℓ/4`. The preconditions `v_A, v_B ≤ δ²` follow from `v_A/δ² ≤ 2 j⁴ γ^{11/2} n⁶ d²/(c² t^{11})` and
`T^{11} ≥ n^{13/2} d^{3/2} ≥ n⁶ d²`. Each piece costs `O(t · polylog n)`: sampling `√n + t`;
extraction `√(m/s_A) ≤ t`, `√m s^{-1/3} ≤ t`, `√(m d_A/δ) ≤ j γ n^{3/2} d/(2 √(2c) t²) ≤ t`;
estimation (sharp) `a √p v_A/δ² ≤ j⁴ γ⁶ s n⁵/(16 c² t⁷)` with `s n⁵/t⁷ = n^{13/2} d^{3/2}/t^{10}
≤ t`; the cover test `√n + √b_out` with `b_out ≤ 212992 c t² < 121 t²`. (Sampling and the cover
test use the ambient size `n`; `√n ≤ t` absorbs it.) None of these cost and precondition bounds
uses the marked-volume invariant. On positive inputs every deleted collision is covered by a
preceding test, so a collision is reported or survives; a union bound over the calls gives
error `ε`.

**Proof structure.** The rounds are one program `vrProg` over its data `VrData` (which rounds run,
the pieces of the current list, one uniform per-call budget `vrQ` with the laws of the piece calls,
the final test); its budget and both error compositions are proved once, generically. The
analytic facts (`vr_var_le`, `vr_retain_le`, `vr_reduce_le`, `vr_cover_le`, `vr_total_le`,
`vr_direct_le`) are real inequalities in the explicit parameters. One piece call
(`vr_piece_law`) is the cover test or Algorithm 9 padded to `vrQ`; the iterative branch
(`vr_iterative`) instantiates the data with the partitions of the current lists; the main theorem
handles the trivial cases, clamps `d` and chooses the branch.

**Changes from the paper.** The polylogarithmic slack in `t` is `64 (1 + ln(n + 1))³` instead
of `K log^{10}(2n)`, and `c = 1/2000`; both are internal to the algorithm. No timeout and no
`d ≤ n` hypothesis are needed (for `d > n` the algorithm uses `d = n`, and the budget is monotone
in `d`). Constants: `10³²` and `(1 + ln(n + 1))²⁰`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The low-degree budget** for `n` vertices, maximum degree `d` and error `ε`:
`⌈10³² · min(√(nd), max(n^{13/22} d^{3/22}, n^{1/2} d^{1/3})) · (1 + ln(n + 1))²⁰ · (1 + ln(1/ε))⌉`.
-/
noncomputable def lowDegBudget (n d : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 32 * min (Real.sqrt (n * d))
      (max ((n : ℝ) ^ ((13 : ℝ) / 22) * (d : ℝ) ^ ((3 : ℝ) / 22))
        (Real.sqrt n * (d : ℝ) ^ ((1 : ℝ) / 3))) *
      (1 + Real.log (n + 1)) ^ 20 * (1 + Real.log (1 / ε))⌉₊

/-! ## The parameters of Algorithm 10 -/

/-- `L = 1 + ln(n + 1)`. -/
private noncomputable def vrL (n : ℕ) : ℝ := 1 + Real.log (n + 1)

/-- `T = max(n^{13/22} d^{3/22}, n^{1/2} d^{1/3})`. -/
private noncomputable def vrT (n d : ℕ) : ℝ :=
  max ((n : ℝ) ^ ((13 : ℝ) / 22) * (d : ℝ) ^ ((3 : ℝ) / 22)) (Real.sqrt n * (d : ℝ) ^ ((1 : ℝ) / 3))

/-- `t = 64 L³ T`. -/
private noncomputable def vrt (n d : ℕ) : ℝ := 64 * vrL n ^ 3 * vrT n d

/-- The number of rounds, `⌊log₂ n⌋ + 1`. -/
private def vrRounds (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- The bound on the number of calls, `N = (⌊log₂ n⌋ + 1) · partCount n + 1`. -/
private def vrCalls (n : ℕ) : ℕ := vrRounds n * partCount n + 1

/-- The declared marked-volume bound of round `r`, `ℓ_r = nd/2^r`. -/
private noncomputable def vrEll (n d r : ℕ) : ℝ := (n * d : ℝ) / 2 ^ r

/-- The uniform per-call budget `⌈7·10²² t L⁵ (1 + ln(7/ε₁))⌉`. -/
private noncomputable def vrQ (n d : ℕ) (ε₁ : ℝ) : ℕ :=
  ⌈7 * 10 ^ 22 * vrt n d * vrL n ^ 5 * (1 + Real.log (7 / ε₁))⌉₊

/-- `s = (nd)^{3/2}/t³`. -/
private noncomputable def vrS (n d : ℕ) : ℝ := (n * d : ℝ) ^ ((3 : ℝ) / 2) / vrt n d ^ 3

/-- `p = min(1, γℓ/m)`, `γ = partGamma n`. -/
private noncomputable def vrP (n m : ℕ) (ℓ : ℝ) : ℝ := min 1 (partGamma n * ℓ / m)

/-- `τ_A = ℓ/(32 j a)`. -/
private noncomputable def vrTau (j a : ℕ) (ℓ : ℝ) : ℝ := ℓ / (32 * j * a)

/-- `δ = c ℓ t²/(j² γ² a b)` with `c = 1/2000`. -/
private noncomputable def vrDelta (n d a b j : ℕ) (ℓ : ℝ) : ℝ :=
  1 / 2000 * ℓ * vrt n d ^ 2 / (j ^ 2 * partGamma n ^ 2 * a * b)

/-- `θ_A = a √p/t`. -/
private noncomputable def vrTheta (n d a m : ℕ) (ℓ : ℝ) : ℝ := a * Real.sqrt (vrP n m ℓ) / vrt n d

/-- `s_A = s √(b/a)`. -/
private noncomputable def vrSA (n d a b : ℕ) : ℝ := vrS n d * Real.sqrt (b / a)

/-! ## Analytic facts -/

/-- `2/3 < ln 2`, from `exp(1/24) ≤ 24/23` and `(24/23)¹⁶ < 2`. -/
private lemma vs_two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have h1 : Real.exp (1 / 24) ≤ 1 / (1 - 1 / 24) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h2 : Real.exp (2 / 3) = Real.exp (1 / 24) ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [Real.lt_log_iff_exp_lt (by norm_num), h2]
  calc Real.exp (1 / 24) ^ 16 ≤ (1 / (1 - 1 / 24)) ^ 16 := by gcongr
    _ < 2 := by norm_num

/-- `L = 1 + ln(n + 1) ≥ 1`. -/
private lemma vs_one_le_L (n : ℕ) : 1 ≤ vrL n := by
  have : 0 ≤ Real.log (n + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  unfold vrL
  linarith

/-- The number of rounds is at most `(3/2) L` (for `n ≥ 1`), since `ln 2 > 2/3`. -/
private lemma vs_rounds_le {n : ℕ} (hn : 1 ≤ n) : (vrRounds n : ℝ) ≤ 3 / 2 * vrL n := by
  have h2 : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n + 1) := by
    rw [← Real.log_pow]
    calc Real.log (2 ^ Nat.log 2 n) ≤ Real.log n := Real.log_le_log (by positivity) h2
      _ ≤ Real.log (n + 1) := Real.log_le_log (by positivity) (by linarith)
  have hl2 := vs_two_thirds_lt_log_two
  have hk : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  have hL := vs_one_le_L n
  unfold vrRounds
  unfold vrL at hL ⊢
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl2.le hk]

/-- **[N1]** Basic sizes. -/
private theorem vs_vr_sizes {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) :
    1 ≤ vrL n ∧ (partGamma n : ℝ) ≤ 18 * vrL n ^ 2 ∧ 8 ≤ partGamma n ∧
      (partCount n : ℝ) ≤ 14 * vrL n ^ 3 ∧ (vrRounds n : ℝ) ≤ 2 * vrL n ∧
      (vrCalls n : ℝ) ≤ 29 * vrL n ^ 4 ∧ Real.sqrt n ≤ vrT n d ∧ vrT n d ≤ vrt n d ∧
      1 ≤ vrt n d := by
  have hL : 1 ≤ vrL n := vs_one_le_L n
  have hR : (vrRounds n : ℝ) ≤ 3 / 2 * vrL n := vs_rounds_le (by omega)
  have hR0 : (0 : ℝ) ≤ vrRounds n := Nat.cast_nonneg _
  have hγ : (partGamma n : ℝ) = 8 * (vrRounds n : ℝ) ^ 2 := by
    simp [partGamma, vrRounds]
  have hJ : (partCount n : ℝ) = 4 * (vrRounds n : ℝ) ^ 3 := by
    simp [partCount, vrRounds]
  have hN : (vrCalls n : ℝ) = 4 * (vrRounds n : ℝ) ^ 4 + 1 := by
    simp [vrCalls, partCount, vrRounds]; ring
  have hsq : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hT : Real.sqrt n ≤ vrT n d := by
    unfold vrT
    refine le_max_of_le_right (le_mul_of_one_le_right (Real.sqrt_nonneg _) ?_)
    exact Real.one_le_rpow (by exact_mod_cast hd1) (by norm_num)
  have hTt : vrT n d ≤ vrt n d := by
    unfold vrt
    have : 1 ≤ 64 * vrL n ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hL]
    exact le_mul_of_one_le_left (by linarith) this
  refine ⟨hL, ?_, ?_, ?_, by linarith, ?_, hT, hTt, by linarith⟩
  · rw [hγ]
    have := pow_le_pow_left₀ hR0 hR 2
    nlinarith
  · unfold partGamma
    have : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  · rw [hJ]
    have := pow_le_pow_left₀ hR0 hR 3
    have : 0 ≤ vrL n ^ 3 := by positivity
    nlinarith
  · rw [hN]
    have := pow_le_pow_left₀ hR0 hR 4
    have : 1 ≤ vrL n ^ 4 := one_le_pow₀ hL
    nlinarith

/-- **[N2]** The powers of `T`. -/
private theorem vs_vr_T_pow {n d : ℕ} :
    (n : ℝ) ^ ((13 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2) ≤ vrT n d ^ 11 ∧
      (n : ℝ) ^ ((3 : ℝ) / 2) * d ≤ vrT n d ^ 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  constructor
  · have h1 : (n : ℝ) ^ ((13 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2) =
        ((n : ℝ) ^ ((13 : ℝ) / 22) * (d : ℝ) ^ ((3 : ℝ) / 22)) ^ 11 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn, ← Real.rpow_mul_natCast hd]
      norm_num
    rw [h1]
    exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) 11
  · have h1 : (n : ℝ) ^ ((3 : ℝ) / 2) * d = (Real.sqrt n * (d : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn, ← Real.rpow_mul_natCast hd]
      norm_num
    rw [h1]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) 3

/-- **[N10]** The rounds suffice. -/
private theorem vs_vr_rounds_end {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    vrEll n d (vrRounds n) ≤ vrt n d ^ 2 := by
  obtain ⟨-, -, -, -, -, -, hT, hTt, -⟩ := vs_vr_sizes hn hd1
  have hpowN : n < 2 ^ vrRounds n := Nat.lt_pow_succ_log_self (by norm_num) n
  have hpow : (n : ℝ) < 2 ^ vrRounds n := by exact_mod_cast hpowN
  have hsq : (n : ℝ) ≤ vrt n d ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hT.trans hTt) 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  have hd : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  unfold vrEll
  rw [div_le_iff₀ (by positivity)]
  calc (n : ℝ) * d ≤ 2 ^ vrRounds n * d := mul_le_mul_of_nonneg_right hpow.le hd0
    _ ≤ 2 ^ vrRounds n * vrt n d ^ 2 :=
        mul_le_mul_of_nonneg_left (hd.trans hsq) (by positivity)
    _ = vrt n d ^ 2 * 2 ^ vrRounds n := mul_comm _ _

/-- **[N9]** `lowDegBudget` is monotone in `d`. -/
private theorem vs_vr_lowDeg_mono {n d d' : ℕ} (hdd : d ≤ d') {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    lowDegBudget n d ε ≤ lowDegBudget n d' ε := by
  have hE : 0 ≤ 1 + Real.log (1 / ε) := by
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have hL : 0 ≤ 1 + Real.log (n + 1) := by
    have := vs_one_le_L n
    unfold vrL at this
    linarith
  have hdd' : (d : ℝ) ≤ d' := by exact_mod_cast hdd
  unfold lowDegBudget
  apply Nat.ceil_mono
  gcongr

/-- **[N8]** The direct branch. -/
private theorem vs_vr_direct_le {n d u : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hu : u ≤ n)
    (hdir : Real.sqrt (n * d) ≤ vrt n d) (hε0 : 0 < ε) (hε1 : ε < 1) :
    coverBudget n u (n * d) ε ≤ lowDegBudget n d ε := by
  obtain ⟨hL, -, -, -, -, -, hT, -, -⟩ := vs_vr_sizes hn hd1
  have hE : 1 ≤ 1 + Real.log (1 / ε) := by
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have h1 : coverBudget n u (n * d) ε =
      ⌈10 ^ 6 * (Real.sqrt u + Real.sqrt (n * d)) * vrL n ^ 2 * (1 + Real.log (1 / ε))⌉₊ := by
    simp only [coverBudget, vrL, Nat.cast_mul]
  have h2 : lowDegBudget n d ε =
      ⌈10 ^ 32 * min (Real.sqrt (n * d)) (vrT n d) * vrL n ^ 20 *
        (1 + Real.log (1 / ε))⌉₊ := rfl
  rw [h1, h2]
  apply Nat.ceil_mono
  have hS0 : 0 ≤ Real.sqrt (n * d) := Real.sqrt_nonneg _
  have hT0 : 0 ≤ vrT n d := (Real.sqrt_nonneg _).trans hT
  have hm0 : 0 ≤ min (Real.sqrt (n * d)) (vrT n d) := le_min hS0 hT0
  have hL3 : 1 ≤ vrL n ^ 3 := one_le_pow₀ hL
  have hud : (u : ℝ) ≤ n * d := by
    have : u ≤ n * d := hu.trans (Nat.le_mul_of_pos_right n hd1)
    exact_mod_cast this
  have huS : Real.sqrt u ≤ Real.sqrt (n * d) := Real.sqrt_le_sqrt hud
  have hmin : Real.sqrt (n * d) ≤ 64 * vrL n ^ 3 * min (Real.sqrt (n * d)) (vrT n d) := by
    rcases le_total (Real.sqrt (n * d)) (vrT n d) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; exact hdir
  calc 10 ^ 6 * (Real.sqrt u + Real.sqrt (n * d)) * vrL n ^ 2 * (1 + Real.log (1 / ε))
      ≤ 10 ^ 6 * (2 * Real.sqrt (n * d)) * vrL n ^ 2 * (1 + Real.log (1 / ε)) := by
        gcongr; linarith
    _ ≤ 10 ^ 6 * (2 * (64 * vrL n ^ 3 * min (Real.sqrt (n * d)) (vrT n d))) * vrL n ^ 2 *
          (1 + Real.log (1 / ε)) := by gcongr
    _ = 128 * 10 ^ 6 * min (Real.sqrt (n * d)) (vrT n d) * vrL n ^ 5 *
          (1 + Real.log (1 / ε)) := by ring
    _ ≤ 10 ^ 32 * min (Real.sqrt (n * d)) (vrT n d) * vrL n ^ 20 * (1 + Real.log (1 / ε)) := by
        gcongr <;> norm_num

/-- **[N7]** The total budget of the iterative branch. -/
private theorem vs_vr_total_le {n d : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (_hdn : d ≤ n)
    (hit : vrt n d < Real.sqrt (n * d)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    vrCalls n * vrQ n d (ε / vrCalls n) ≤ lowDegBudget n d ε := by
  obtain ⟨hL, -, -, -, -, hN, hT, hTt, -⟩ := vs_vr_sizes hn hd1
  have hN1 : (1 : ℝ) ≤ vrCalls n := by
    have : 1 ≤ vrCalls n := by unfold vrCalls; omega
    exact_mod_cast this
  have hT1 : 1 ≤ vrT n d := by
    have : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hA : 1 + Real.log (7 / (ε / vrCalls n)) ≤
      7 * (29 * vrL n ^ 4) * (1 + Real.log (1 / ε)) := by
    have h7 : 7 / (ε / vrCalls n) = (7 * vrCalls n) * (1 / ε) := by field_simp
    rw [h7, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 * vrCalls n by positivity)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 7 * vrCalls n - 1 by linarith) hlogε]
  have hA0 : 0 ≤ 1 + Real.log (7 / (ε / vrCalls n)) := by
    have : 0 ≤ Real.log (7 / (ε / vrCalls n)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by positivity)]
      have := div_le_self hε0.le hN1
      linarith
    linarith
  have hL0 : 0 ≤ vrL n := by linarith
  have hT0 : 0 ≤ vrT n d := by linarith
  have hQ : (vrQ n d (ε / vrCalls n) : ℝ) ≤
      7 * 10 ^ 22 * (64 * vrL n ^ 3 * vrT n d) * vrL n ^ 5 *
        (1 + Real.log (7 / (ε / vrCalls n))) + 1 := by
    unfold vrQ vrt
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hmain : (vrCalls n : ℝ) * vrQ n d (ε / vrCalls n) ≤
      10 ^ 32 * vrT n d * vrL n ^ 20 * (1 + Real.log (1 / ε)) := by
    calc (vrCalls n : ℝ) * vrQ n d (ε / vrCalls n)
        ≤ (29 * vrL n ^ 4) * (7 * 10 ^ 22 * (64 * vrL n ^ 3 * vrT n d) * vrL n ^ 5 *
            (7 * (29 * vrL n ^ 4) * (1 + Real.log (1 / ε))) + 1) := by
          gcongr
          exact hQ.trans (by gcongr)
      _ = 29 * 7 * 64 * 7 * 29 * 10 ^ 22 * (vrT n d * vrL n ^ 16 * (1 + Real.log (1 / ε))) +
            29 * vrL n ^ 4 := by ring
      _ ≤ 10 ^ 32 * vrT n d * vrL n ^ 20 * (1 + Real.log (1 / ε)) := by
          have h1 : vrT n d * vrL n ^ 16 * (1 + Real.log (1 / ε)) ≤
              vrT n d * vrL n ^ 20 * (1 + Real.log (1 / ε)) := by
            gcongr
            norm_num
          have h2 : vrL n ^ 4 ≤ vrT n d * vrL n ^ 20 * (1 + Real.log (1 / ε)) := by
            calc vrL n ^ 4 ≤ 1 * vrL n ^ 20 * 1 := by
                  rw [one_mul, mul_one]; exact pow_le_pow_right₀ hL (by norm_num)
              _ ≤ vrT n d * vrL n ^ 20 * (1 + Real.log (1 / ε)) := by
                  gcongr; linarith
          nlinarith
  have h2 : lowDegBudget n d ε = ⌈10 ^ 32 * min (Real.sqrt (n * d)) (vrT n d) * vrL n ^ 20 *
      (1 + Real.log (1 / ε))⌉₊ := rfl
  have hceil : ((vrCalls n * vrQ n d (ε / vrCalls n) : ℕ) : ℝ) ≤ (lowDegBudget n d ε : ℝ) := by
    push_cast
    refine hmain.trans ?_
    rw [h2, min_eq_right (hTt.trans hit.le)]
    exact Nat.le_ceil _
  exact_mod_cast hceil

/-- Basic sizes: `L ≥ 1`, `γ ≤ 18 L²`, `8 ≤ γ`, `partCount n ≤ 14 L³`, at most `2L`
rounds, `N ≤ 29 L⁴`, and `√n ≤ T ≤ t`, `1 ≤ t` (for `n ≥ 2`, `1 ≤ d`). -/
private theorem vr_sizes {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) :
    1 ≤ vrL n ∧ (partGamma n : ℝ) ≤ 18 * vrL n ^ 2 ∧ 8 ≤ partGamma n ∧
      (partCount n : ℝ) ≤ 14 * vrL n ^ 3 ∧ (vrRounds n : ℝ) ≤ 2 * vrL n ∧
      (vrCalls n : ℝ) ≤ 29 * vrL n ^ 4 ∧ Real.sqrt n ≤ vrT n d ∧ vrT n d ≤ vrt n d ∧
      1 ≤ vrt n d := by
  exact vs_vr_sizes hn hd1

/-- The powers of `T`: `n^{13/2} d^{3/2} ≤ T¹¹` and `n^{3/2} d ≤ T³`. -/
private theorem vr_T_pow {n d : ℕ} :
    (n : ℝ) ^ ((13 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2) ≤ vrT n d ^ 11 ∧
      (n : ℝ) ^ ((3 : ℝ) / 2) * d ≤ vrT n d ^ 3 := by
  exact vs_vr_T_pow

/-- `δ` is symmetric in the two side sizes. -/
private lemma vv_delta_comm (n d a b j : ℕ) (ℓ : ℝ) :
    vrDelta n d a b j ℓ = vrDelta n d b a j ℓ := by
  unfold vrDelta; ring

/-- One side of `vr_var_le`: `2 s_A θ_A d_A ≤ δ²`. -/
private lemma vv_side {n d a b m dA j : ℕ} {ℓ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hb : 1 ≤ b) (han : a ≤ n)
    (hbn : b ≤ n) (hdA : dA ≤ d) (hmA : (m : ℝ) ≤ a * dA)
    (hAm : (dA : ℝ) * a ≤ partGamma n * m) (hj1 : 1 ≤ j) (hjJ : j ≤ partCount n) :
    2 * vrSA n d a b * vrTheta n d a m ℓ * dA ≤ vrDelta n d a b j ℓ ^ 2 := by
  obtain ⟨hL1, hγL, hγ8, hJL, -, -, -, -, ht1⟩ := vr_sizes hn hd1
  have hT11 := (vr_T_pow (n := n) (d := d)).1
  have hγ8' : (8 : ℝ) ≤ partGamma n := by exact_mod_cast hγ8
  have hjJ' : (j : ℝ) ≤ partCount n := by exact_mod_cast hjJ
  unfold vrSA vrTheta vrS vrDelta
  have htdef : vrt n d = 64 * vrL n ^ 3 * vrT n d := rfl
  set t := vrt n d with ht
  set L := vrL n with hL
  set T := vrT n d with hT
  set γ : ℝ := (partGamma n : ℝ) with hγ
  set p := vrP n m ℓ with hp
  set X : ℝ := ((n : ℝ) * d) ^ ((3 : ℝ) / 2) with hXdef
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have ht0 : 0 < t := by linarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hℓ0 : 0 < ℓ := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hγ0 : 0 < γ := by linarith
  have hT0 : 0 ≤ T := by rw [hT]; unfold vrT; positivity
  have hp0 : 0 ≤ p := le_min zero_le_one (by positivity)
  have hpm : p * m ≤ γ * ℓ := by
    have : p ≤ γ * ℓ / m := min_le_right _ _
    rwa [le_div_iff₀ hm0] at this
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ^ 2 = ((n : ℝ) * d) ^ 3 := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hTsq : (n : ℝ) ^ 13 * (d : ℝ) ^ 3 ≤ T ^ 22 := by
    have h := pow_le_pow_left₀ (by positivity) hT11 2
    have e3 : ((n : ℝ) ^ ((13 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 13 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have e4 : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [mul_pow, ← pow_mul, e3, e4] at h
    exact h
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hdA' : (dA : ℝ) ≤ d := by exact_mod_cast hdA
  have hj14 : (j : ℝ) ≤ 14 * L ^ 3 := by linarith
  have hmnd : (m : ℝ) ≤ n * d := by
    calc (m : ℝ) ≤ a * dA := hmA
      _ ≤ n * d := by gcongr
  have hpa : p * (dA * a) ^ 2 ≤ γ ^ 3 * ℓ * m := by
    calc p * (dA * a) ^ 2 ≤ p * (γ * m) ^ 2 := by gcongr
      _ = (p * m) * γ ^ 2 * m := by ring
      _ ≤ (γ * ℓ) * γ ^ 2 * m := by gcongr
      _ = γ ^ 3 * ℓ * m := by ring
  have hLn : (n : ℝ) ^ 12 * d ^ 4 ≤ T ^ 22 := by
    calc (n : ℝ) ^ 12 * d ^ 4 = (n : ℝ) ^ 12 * (d : ℝ) ^ 3 * d := by ring
      _ ≤ (n : ℝ) ^ 12 * (d : ℝ) ^ 3 * n := by gcongr
      _ = (n : ℝ) ^ 13 * (d : ℝ) ^ 3 := by ring
      _ ≤ T ^ 22 := hTsq
  have key : 4 * ((n : ℝ) * d) ^ 3 * a * b * p * dA ^ 2 * (j ^ 2 * γ ^ 2 * a * b) ^ 4 ≤
      (1 / 2000) ^ 4 * ℓ ^ 4 * t ^ 16 := by
    calc 4 * ((n : ℝ) * d) ^ 3 * a * b * p * dA ^ 2 * (j ^ 2 * γ ^ 2 * a * b) ^ 4
        = 4 * ((n : ℝ) * d) ^ 3 * (p * (dA * a) ^ 2) * a ^ 3 * b ^ 5 * j ^ 8 * γ ^ 8 := by
          ring
      _ ≤ 4 * ((n : ℝ) * d) ^ 3 * (γ ^ 3 * ℓ * m) * a ^ 3 * b ^ 5 * j ^ 8 * γ ^ 8 := by
          gcongr
      _ ≤ 4 * ((n : ℝ) * d) ^ 3 * (γ ^ 3 * ℓ * (n * d)) * n ^ 3 * n ^ 5 * j ^ 8 * γ ^ 8 := by
          gcongr
      _ = 4 * ((n : ℝ) ^ 12 * d ^ 4) * γ ^ 11 * j ^ 8 * ℓ := by ring
      _ ≤ 4 * T ^ 22 * (18 * L ^ 2) ^ 11 * (14 * L ^ 3) ^ 8 * ℓ := by gcongr
      _ = 4 * 18 ^ 11 * 14 ^ 8 * L ^ 46 * T ^ 22 * ℓ := by ring
      _ ≤ (1 / 2000) ^ 4 * 64 ^ 22 * L ^ 66 * T ^ 22 * ℓ := by
          gcongr ?_ * ?_ * _ * _
          · norm_num
          · exact pow_le_pow_right₀ hL1 (by norm_num)
      _ = (1 / 2000) ^ 4 * ℓ * (t ^ 2) ^ 3 * t ^ 16 := by rw [htdef]; ring
      _ ≤ (1 / 2000) ^ 4 * ℓ * ℓ ^ 3 * t ^ 16 := by gcongr
      _ = (1 / 2000) ^ 4 * ℓ ^ 4 * t ^ 16 := by ring
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  have e1 : (2 * (X / t ^ 3 * √(b / a)) * (a * √p / t) * dA) ^ 2 =
      4 * ((n : ℝ) * d) ^ 3 * a * b * p * dA ^ 2 / t ^ 8 := by
    have h1 : √((b : ℝ) / a) ^ 2 = b / a := Real.sq_sqrt (by positivity)
    have h2 : √p ^ 2 = p := Real.sq_sqrt hp0
    calc (2 * (X / t ^ 3 * √(b / a)) * (a * √p / t) * dA) ^ 2
        = 4 * X ^ 2 * √((b : ℝ) / a) ^ 2 * a ^ 2 * √p ^ 2 * dA ^ 2 / t ^ 8 := by ring
      _ = _ := by rw [hX2, h1, h2]; field_simp
  have e2 : ((1 / 2000 * ℓ * t ^ 2 / (j ^ 2 * γ ^ 2 * a * b)) ^ 2) ^ 2 =
      (1 / 2000) ^ 4 * ℓ ^ 4 * t ^ 8 / (j ^ 2 * γ ^ 2 * a * b) ^ 4 := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (1 / 2000) ^ 4 * ℓ ^ 4 * t ^ 16 := key
    _ = _ := by ring

private theorem vv_vr_var_le {n d a b m dA dB j : ℕ} {ℓ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d ≤ n)
    (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n)
    (hdA : dA ≤ d) (hdB : dB ≤ d) (hmA : (m : ℝ) ≤ a * dA) (hmB : (m : ℝ) ≤ b * dB)
    (hAm : (dA : ℝ) * a ≤ partGamma n * m) (hBm : (dB : ℝ) * b ≤ partGamma n * m)
    (hj1 : 1 ≤ j) (hjJ : j ≤ partCount n) :
    2 * vrSA n d a b * vrTheta n d a m ℓ * dA ≤ vrDelta n d a b j ℓ ^ 2 ∧
      2 * vrSA n d b a * vrTheta n d b m ℓ * dB ≤ vrDelta n d a b j ℓ ^ 2 := by
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  refine ⟨vv_side hn hd1 hdn hℓ hm ha hb han hbn hdA hmA hAm hj1 hjJ, ?_⟩
  rw [vv_delta_comm]
  exact vv_side hn hd1 hdn hℓ hm hb ha hbn han hdB hmB hBm hj1 hjJ

private theorem vv_vr_retain_le {n d a b m j : ℕ} {ℓ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hℓ : vrt n d ^ 2 < ℓ)
    (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hj1 : 1 ≤ j) :
    (a : ℝ) * vrTau j a ℓ + b * vrTau j b ℓ +
        4 * Real.sqrt (26 * a * b * vrP n m ℓ * vrDelta n d a b j ℓ) ≤ ℓ / (4 * j) := by
  obtain ⟨-, -, hγ8, -, -, -, -, -, -⟩ := vr_sizes hn hd1
  have hγ8' : (8 : ℝ) ≤ partGamma n := by exact_mod_cast hγ8
  set t := vrt n d with ht
  set γ : ℝ := (partGamma n : ℝ) with hγ
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hℓ0 : 0 < ℓ := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hγ0 : 0 < γ := by linarith
  have hp0 : 0 ≤ vrP n m ℓ := le_min zero_le_one (by positivity)
  have hpm : vrP n m ℓ * m ≤ γ * ℓ := by
    have : vrP n m ℓ ≤ γ * ℓ / m := min_le_right _ _
    rwa [le_div_iff₀ hm0] at this
  have hpt : vrP n m ℓ * t ^ 2 ≤ γ * ℓ :=
    le_trans (mul_le_mul_of_nonneg_left hm.le hp0) hpm
  have hA : (a : ℝ) * vrTau j a ℓ = ℓ / (32 * j) := by
    unfold vrTau; field_simp
  have hB : (b : ℝ) * vrTau j b ℓ = ℓ / (32 * j) := by
    unfold vrTau; field_simp
  have hX : 26 * a * b * vrP n m ℓ * vrDelta n d a b j ℓ =
      26 / 2000 * ℓ * (vrP n m ℓ * t ^ 2) / (j ^ 2 * γ ^ 2) := by
    unfold vrDelta; rw [← ht, ← hγ]; field_simp
  have hsq : Real.sqrt (26 * a * b * vrP n m ℓ * vrDelta n d a b j ℓ) ≤ 3 * ℓ / (64 * j) := by
    rw [Real.sqrt_le_left (by positivity), hX, div_le_iff₀ (by positivity)]
    have e : (3 * ℓ / (64 * j)) ^ 2 * (j ^ 2 * γ ^ 2) = ℓ ^ 2 * (9 * γ ^ 2 / 4096) := by
      field_simp; ring
    have hc : 26 / 2000 * γ ≤ 9 * γ ^ 2 / 4096 := by nlinarith
    rw [e]
    calc 26 / 2000 * ℓ * (vrP n m ℓ * t ^ 2) ≤ 26 / 2000 * ℓ * (γ * ℓ) := by gcongr
      _ = ℓ ^ 2 * (26 / 2000 * γ) := by ring
      _ ≤ ℓ ^ 2 * (9 * γ ^ 2 / 4096) := by gcongr
  have hsum : ℓ / (32 * j) + ℓ / (32 * j) + 4 * (3 * ℓ / (64 * j)) = ℓ / (4 * j) := by
    field_simp; ring
  rw [hA, hB]
  linarith

/-! ## The per-call costs -/

/-- A ceiling is at most a nonnegative real upper bound plus one. -/
private lemma vq_ceil_le {X Y : ℝ} (h : X ≤ Y) (hY : 0 ≤ Y) : (⌈X⌉₊ : ℝ) ≤ Y + 1 :=
  (Nat.cast_le.mpr (Nat.ceil_mono h)).trans (Nat.ceil_lt_add_one hY).le

/-- The error factor `E₁ = 1 + ln(7/ε₁)` is at least one. -/
private lemma vq_E_ge {ε₁ : ℝ} (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) : 1 ≤ 1 + Real.log (7 / ε₁) := by
  have : 0 ≤ Real.log (7 / ε₁) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  linarith

/-- `x^{3/2} = (√x)³` for `x ≥ 0`. -/
private lemma vq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = Real.sqrt x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The powers of `T` in the form used below: `n⁵ √(nd)³ ≤ T¹¹` and `n³ d² ≤ T⁶`. -/
private lemma vq_T_facts (n d : ℕ) :
    (n : ℝ) ^ 5 * Real.sqrt (n * d) ^ 3 ≤ vrT n d ^ 11 ∧
      (n : ℝ) ^ 3 * (d : ℝ) ^ 2 ≤ vrT n d ^ 6 := by
  obtain ⟨h1, h2⟩ := vr_T_pow (n := n) (d := d)
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  constructor
  · refine le_trans (le_of_eq ?_) h1
    rw [← vq_rpow_three_halves (by positivity), Real.mul_rpow hN hD,
      show (13 : ℝ) / 2 = ((5 : ℕ) : ℝ) + 3 / 2 by norm_num, Real.rpow_add' hN (by norm_num),
      Real.rpow_natCast]
    ring
  · calc (n : ℝ) ^ 3 * (d : ℝ) ^ 2 = ((n : ℝ) ^ ((3 : ℝ) / 2) * d) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul hN]
          norm_num
      _ ≤ (vrT n d ^ 3) ^ 2 := by gcongr
      _ = vrT n d ^ 6 := by ring

/-- `p = vrP n m ℓ` is positive and `p m ≤ γ ℓ`. -/
private lemma vq_p_facts {n d m : ℕ} {ℓ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m) :
    0 < vrP n m ℓ ∧ vrP n m ℓ * m ≤ partGamma n * ℓ := by
  obtain ⟨-, -, hγ8, -, -, -, -, -, -⟩ := vr_sizes hn hd1
  have hℓ0 : 0 < ℓ := lt_of_le_of_lt (by positivity) hℓ
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hγ0 : (0 : ℝ) < partGamma n := by exact_mod_cast (show 0 < partGamma n by omega)
  unfold vrP
  refine ⟨lt_min one_pos (by positivity), ?_⟩
  calc min 1 (partGamma n * ℓ / m) * m ≤ partGamma n * ℓ / m * m := by
        gcongr; exact min_le_right _ _
    _ = partGamma n * ℓ := div_mul_cancel₀ _ hm0.ne'

/-- `m² ≤ a b d²` from `m ≤ a d_A`, `m ≤ b d_B` and `d_A, d_B ≤ d`. -/
private lemma vq_m_sq {a b m dA dB d : ℕ} (hdA : dA ≤ d) (hdB : dB ≤ d)
    (hmA : (m : ℝ) ≤ a * dA) (hmB : (m : ℝ) ≤ b * dB) :
    (m : ℝ) ^ 2 ≤ a * b * d ^ 2 := by
  have hmAd : (m : ℝ) ≤ a * d := hmA.trans (by gcongr)
  have hmBd : (m : ℝ) ≤ b * d := hmB.trans (by gcongr)
  calc (m : ℝ) ^ 2 = m * m := sq _
    _ ≤ (a * d) * (b * d) := mul_le_mul hmAd hmBd (Nat.cast_nonneg _) (by positivity)
    _ = a * b * d ^ 2 := by ring

/-- `4 a b ≤ n²` from `a + b ≤ n`. -/
private lemma vq_ab {a b n : ℕ} (hab : a + b ≤ n) : 4 * ((a : ℝ) * b) ≤ (n : ℝ) ^ 2 := by
  have h : (a : ℝ) + b ≤ n := by exact_mod_cast hab
  have h0 : (0 : ℝ) ≤ a + b := by positivity
  nlinarith [sq_nonneg ((a : ℝ) - b), mul_le_mul h h h0 (h0.trans h)]

/-- **Terms 1–2** (sampling): `√(a · a p)/θ_A = t`, so the cost is at most
`2·10⁵ t L E₁ + 1`. -/
private lemma vq_sample_le {n d a m : ℕ} {ℓ ε₁ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    (sampleNbrBudget n a (a * vrP n m ℓ) (vrTheta n d a m ℓ) (ε₁ / 7) : ℝ) ≤
      2 * 10 ^ 5 * vrt n d * vrL n * (1 + Real.log (7 / ε₁)) + 1 := by
  obtain ⟨hL1, -, -, -, -, -, hnT, hTt, ht1⟩ := vr_sizes hn hd1
  have hE := vq_E_ge hε0 hε1
  have hp := (vq_p_facts hn hd1 hℓ hm).1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hq : 0 < Real.sqrt (vrP n m ℓ) := Real.sqrt_pos.mpr hp
  have ht0 : 0 < vrt n d := by linarith
  have hkey : Real.sqrt (a * (a * vrP n m ℓ)) / vrTheta n d a m ℓ = vrt n d := by
    unfold vrTheta
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self ha0.le]
    field_simp
  unfold sampleNbrBudget
  rw [hkey, one_div_div]
  refine vq_ceil_le ?_ (by positivity)
  have : Real.sqrt n + vrt n d ≤ 2 * vrt n d := by linarith
  calc 10 ^ 5 * (Real.sqrt n + vrt n d) * vrL n * (1 + Real.log (7 / ε₁))
      ≤ 10 ^ 5 * (2 * vrt n d) * vrL n * (1 + Real.log (7 / ε₁)) := by gcongr
    _ = _ := by ring

/-- **Extraction, first term**: `√m/√s_A ≤ t` (from `m √(a/b) ≤ nd < √(nd)³/t`). -/
private lemma vq_ext1 {n d a b m dA dB : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hit : vrt n d < Real.sqrt (n * d)) (ha : 1 ≤ a) (hb : 1 ≤ b) (han : a ≤ n) (hdA : dA ≤ d)
    (hdB : dB ≤ d) (hmA : (m : ℝ) ≤ a * dA) (hmB : (m : ℝ) ≤ b * dB) :
    Real.sqrt m * (1 / Real.sqrt (vrSA n d a b)) ≤ vrt n d := by
  obtain ⟨-, -, -, -, -, -, -, -, ht1⟩ := vr_sizes hn hd1
  have ht0 : 0 < vrt n d := by linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hN0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm2 := vq_m_sq hdA hdB hmA hmB
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hw0 : 0 < Real.sqrt (n * d) := ht0.trans hit
  have hw2 : Real.sqrt (n * d) ^ 2 = n * d := Real.sq_sqrt (by positivity)
  have hr0 : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : Real.sqrt (b / a) ^ 2 = b / a := Real.sq_sqrt (by positivity)
  have hsA : vrSA n d a b = Real.sqrt (n * d) ^ 3 / vrt n d ^ 3 * Real.sqrt (b / a) := by
    unfold vrSA vrS
    rw [vq_rpow_three_halves (by positivity)]
  rw [hsA]
  generalize Real.sqrt (n * d) = w at *
  generalize Real.sqrt (b / a) = r at *
  generalize vrt n d = t at *
  have hs0 : 0 < w ^ 3 / t ^ 3 * r := by positivity
  have hmd : (m : ℝ) ≤ w ^ 2 * r := by
    rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero, mul_pow, hw2, hr2,
      mul_div_assoc', le_div_iff₀ ha0]
    calc (m : ℝ) ^ 2 * a ≤ (a : ℝ) * b * d ^ 2 * a := by gcongr
      _ = (a : ℝ) ^ 2 * (b * d ^ 2) := by ring
      _ ≤ (n : ℝ) ^ 2 * (b * d ^ 2) := by gcongr
      _ = ((n : ℝ) * d) ^ 2 * b := by ring
  rw [mul_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hs0), Real.sqrt_le_left (by positivity),
    mul_pow, Real.sq_sqrt hs0.le]
  calc (m : ℝ) ≤ w ^ 2 * r := hmd
    _ ≤ w ^ 2 * r * (w / t) :=
        le_mul_of_one_le_right (by positivity) (by rw [le_div_iff₀ ht0]; linarith)
    _ = t ^ 2 * (w ^ 3 / t ^ 3 * r) := by field_simp

/-- The core monomial inequality of the second extraction term:
`2000 m d_A j² γ² a b ≤ (64 L³ T)⁶` (compared after squaring). -/
private lemma vq_ext2_core {M A B D N dA j γ L T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdA0 : 0 ≤ dA) (hj : 0 ≤ j) (hγ : 0 ≤ γ) (hL : 1 ≤ L) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hM2 : M ^ 2 ≤ A * B * D ^ 2) (hAB : 4 * (A * B) ≤ N ^ 2)
    (hdA : dA ≤ D) (hjL : j ≤ 14 * L ^ 3) (hγL : γ ≤ 18 * L ^ 2)
    (hT6 : N ^ 3 * D ^ 2 ≤ T ^ 6) :
    2000 * (M * dA * j ^ 2 * γ ^ 2 * A * B) ≤ (64 * L ^ 3 * T) ^ 6 := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (2000 * (M * dA * j ^ 2 * γ ^ 2 * A * B)) ^ 2
      = 4000000 * M ^ 2 * dA ^ 2 * j ^ 4 * γ ^ 4 * (A ^ 2 * B ^ 2) := by ring
    _ ≤ 4000000 * (A * B * D ^ 2) * D ^ 2 * (14 * L ^ 3) ^ 4 * (18 * L ^ 2) ^ 4 *
          (A ^ 2 * B ^ 2) := by gcongr
    _ = 4000000 * 14 ^ 4 * 18 ^ 4 * (A * B) ^ 3 * D ^ 4 * L ^ 20 := by ring
    _ ≤ 4000000 * 14 ^ 4 * 18 ^ 4 * (N ^ 2 / 4) ^ 3 * D ^ 4 * L ^ 36 := by
        gcongr
        · linarith
        · norm_num
    _ = 4000000 * 14 ^ 4 * 18 ^ 4 / 64 * L ^ 36 * (N ^ 3 * D ^ 2) ^ 2 := by ring
    _ ≤ 64 ^ 12 * L ^ 36 * (T ^ 6) ^ 2 := by
        gcongr
        norm_num
    _ = ((64 * L ^ 3 * T) ^ 6) ^ 2 := by ring

/-- **Extraction, second term**: `√m √(d_A/δ) ≤ t`. -/
private lemma vq_ext2 {n d a b m dA dB j : ℕ} {ℓ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hℓ : vrt n d ^ 2 < ℓ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n) (hdA : dA ≤ d)
    (hdB : dB ≤ d) (hmA : (m : ℝ) ≤ a * dA) (hmB : (m : ℝ) ≤ b * dB) (hj1 : 1 ≤ j)
    (hjJ : j ≤ partCount n) :
    Real.sqrt m * Real.sqrt (dA / vrDelta n d a b j ℓ) ≤ vrt n d := by
  obtain ⟨hL1, hγL, hγ8, hJL, -, -, -, -, ht1⟩ := vr_sizes hn hd1
  obtain ⟨-, hT6⟩ := vq_T_facts n d
  have ht0 : 0 < vrt n d := by linarith
  have hℓ0 : 0 < ℓ := lt_of_le_of_lt (by positivity) hℓ
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hγ0 : (0 : ℝ) < partGamma n := by exact_mod_cast (show 0 < partGamma n by omega)
  have hjL : (j : ℝ) ≤ 14 * vrL n ^ 3 := (Nat.cast_le.mpr hjJ).trans hJL
  have hcore : 2000 * ((m : ℝ) * dA * j ^ 2 * partGamma n ^ 2 * a * b) ≤ vrt n d ^ 6 :=
    vq_ext2_core ha0.le hb0.le (Nat.cast_nonneg _) hj0.le hγ0.le hL1 (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (vq_m_sq hdA hdB hmA hmB) (vq_ab hab)
      (by exact_mod_cast hdA) hjL hγL hT6
  have hδ : 0 < vrDelta n d a b j ℓ := by unfold vrDelta; positivity
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_le_left ht0.le, mul_div_assoc',
    div_le_iff₀ hδ]
  unfold vrDelta
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  calc (m : ℝ) * dA * (j ^ 2 * partGamma n ^ 2 * a * b)
      = 2000 * ((m : ℝ) * dA * j ^ 2 * partGamma n ^ 2 * a * b) / 2000 := by ring
    _ ≤ vrt n d ^ 6 / 2000 := by gcongr
    _ = 1 / 2000 * vrt n d ^ 2 * vrt n d ^ 2 * vrt n d ^ 2 := by ring
    _ ≤ 1 / 2000 * ℓ * vrt n d ^ 2 * vrt n d ^ 2 := by gcongr
    _ = vrt n d ^ 2 * (1 / 2000 * ℓ * vrt n d ^ 2) := by ring

/-- **Extraction, third term**: `√m (θ_B/θ_A)^{1/6}/s_A^{1/3} = √m t/√(nd) ≤ t`. -/
private lemma vq_ext3 {n d a b m : ℕ} {ℓ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hmnd : (m : ℝ) ≤ n * d) :
    Real.sqrt m * ((vrTheta n d b m ℓ / vrTheta n d a m ℓ) ^ ((1 : ℝ) / 6) /
        vrSA n d a b ^ ((1 : ℝ) / 3)) ≤ vrt n d := by
  obtain ⟨-, -, -, -, -, -, -, -, ht1⟩ := vr_sizes hn hd1
  have hp := (vq_p_facts hn hd1 hℓ hm).1
  have ht0 : 0 < vrt n d := by linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hN0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hq : 0 < Real.sqrt (vrP n m ℓ) := Real.sqrt_pos.mpr hp
  have hθ : vrTheta n d b m ℓ / vrTheta n d a m ℓ = b / a := by
    unfold vrTheta
    field_simp
  have hw0 : 0 < Real.sqrt (n * d) := Real.sqrt_pos.mpr (by positivity)
  have hu0 : 0 < ((b : ℝ) / a) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : (((b : ℝ) / a) ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt (b / a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    norm_num
  have hsA : vrSA n d a b =
      (Real.sqrt (n * d) * ((b : ℝ) / a) ^ ((1 : ℝ) / 6) / vrt n d) ^ 3 := by
    unfold vrSA vrS
    rw [vq_rpow_three_halves (by positivity), ← hu3]
    ring
  have hs3 : vrSA n d a b ^ ((1 : ℝ) / 3) =
      Real.sqrt (n * d) * ((b : ℝ) / a) ^ ((1 : ℝ) / 6) / vrt n d := by
    rw [hsA, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hθ, hs3]
  have hmw : Real.sqrt m ≤ Real.sqrt (n * d) := Real.sqrt_le_sqrt hmnd
  generalize Real.sqrt (n * d) = w at *
  generalize ((b : ℝ) / a) ^ ((1 : ℝ) / 6) = u at *
  generalize vrt n d = t at *
  calc Real.sqrt m * (u / (w * u / t)) = Real.sqrt m * t / w := by field_simp
    _ ≤ w * t / w := by gcongr
    _ = t := by field_simp

/-- **Terms 3–4** (extraction): each of the three terms times `√m` is at most `t`, so the cost
is at most `3·10²² t L⁵ E₁ + 1`. -/
private lemma vq_extract_le {n d a b m dA dB j : ℕ} {ℓ ε₁ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hit : vrt n d < Real.sqrt (n * d)) (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n) (hdA : dA ≤ d) (hdB : dB ≤ d)
    (hmA : (m : ℝ) ≤ a * dA) (hmB : (m : ℝ) ≤ b * dB) (hj1 : 1 ≤ j) (hjJ : j ≤ partCount n)
    (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    (extractBudget n m (vrSA n d a b) (vrTheta n d a m ℓ) (vrTheta n d b m ℓ) dA
        (vrDelta n d a b j ℓ) (ε₁ / 7) : ℝ) ≤
      3 * 10 ^ 22 * vrt n d * vrL n ^ 5 * (1 + Real.log (7 / ε₁)) + 1 := by
  obtain ⟨hL1, -, -, -, -, -, -, -, ht1⟩ := vr_sizes hn hd1
  have hE := vq_E_ge hε0 hε1
  have han : a ≤ n := by omega
  have hmnd : (m : ℝ) ≤ n * d := hmA.trans (by gcongr)
  have h1 := vq_ext1 hn hd1 hit ha hb han hdA hdB hmA hmB
  have h2 := vq_ext2 (ℓ := ℓ) hn hd1 hℓ ha hb hab hdA hdB hmA hmB hj1 hjJ
  have h3 := vq_ext3 hn hd1 hℓ hm ha hb hmnd
  have ht0 : 0 < vrt n d := by linarith
  unfold extractBudget
  rw [one_div_div, mul_assoc (10 ^ 22 : ℝ) (Real.sqrt m) _,
    show (1 + Real.log ((n : ℝ) + 1)) = vrL n from rfl]
  refine vq_ceil_le (le_trans ?_ (le_of_eq (show 10 ^ 22 * (3 * vrt n d) * vrL n ^ 5 *
    (1 + Real.log (7 / ε₁)) = 3 * 10 ^ 22 * vrt n d * vrL n ^ 5 * (1 + Real.log (7 / ε₁))
    by ring))) (by positivity)
  gcongr 10 ^ 22 * ?_ * vrL n ^ 5 * (1 + Real.log (7 / ε₁))
  rw [mul_add, mul_add]
  linarith

/-- `a³ b² √(b/a) ≤ n⁵/32` (compared after squaring: `(ab)⁵ ≤ (n²/4)⁵`). -/
private lemma vq_ab_pow {a b n : ℕ} (ha : 1 ≤ a) (hab : a + b ≤ n) :
    (a : ℝ) ^ 3 * b ^ 2 * Real.sqrt (b / a) ≤ (n : ℝ) ^ 5 / 32 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hr2 : Real.sqrt (b / a) ^ 2 * a = b := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have h4 := vq_ab hab
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc ((a : ℝ) ^ 3 * b ^ 2 * Real.sqrt (b / a)) ^ 2
      = (a : ℝ) ^ 5 * b ^ 4 * (Real.sqrt (b / a) ^ 2 * a) := by ring
    _ = ((a : ℝ) * b) ^ 5 := by rw [hr2]; ring
    _ ≤ ((n : ℝ) ^ 2 / 4) ^ 5 := by gcongr; linarith
    _ = ((n : ℝ) ^ 5 / 32) ^ 2 := by ring

/-- The core monomial inequality of the sharp estimation term:
`8·10⁶ X₁ X₂ W j⁴ γ⁴ ≤ ℓ² t⁹` for `X₁ ≤ N⁵/32`, `X₂ ≤ γ² ℓ`, `N⁵ W ≤ T¹¹`, `t = 64 L³ T`,
`t² ≤ ℓ`. -/
private lemma vq_est_core {X₁ X₂ W N j γ L T ℓ : ℝ} (hX₂0 : 0 ≤ X₂)
    (hW : 0 ≤ W) (hN : 0 ≤ N) (hj : 0 ≤ j) (hγ : 0 ≤ γ) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (hℓ0 : 0 ≤ ℓ)
    (hX₁ : X₁ ≤ N ^ 5 / 32) (hX₂ : X₂ ≤ γ ^ 2 * ℓ) (hNW : N ^ 5 * W ≤ T ^ 11)
    (hjL : j ≤ 14 * L ^ 3) (hγL : γ ≤ 18 * L ^ 2) (hℓ : (64 * L ^ 3 * T) ^ 2 ≤ ℓ) :
    8000000 * (X₁ * X₂ * W * j ^ 4 * γ ^ 4) ≤ ℓ ^ 2 * (64 * L ^ 3 * T) ^ 9 := by
  calc 8000000 * (X₁ * X₂ * W * j ^ 4 * γ ^ 4)
      ≤ 8000000 * (N ^ 5 / 32 * (γ ^ 2 * ℓ) * W * j ^ 4 * γ ^ 4) := by gcongr
    _ = 250000 * (N ^ 5 * W) * j ^ 4 * γ ^ 6 * ℓ := by ring
    _ ≤ 250000 * T ^ 11 * (14 * L ^ 3) ^ 4 * (18 * L ^ 2) ^ 6 * ℓ := by gcongr
    _ = 250000 * 14 ^ 4 * 18 ^ 6 * L ^ 24 * T ^ 11 * ℓ := by ring
    _ ≤ 64 ^ 11 * L ^ 33 * T ^ 11 * ℓ := by
        gcongr
        · norm_num
        · norm_num
    _ = (64 * L ^ 3 * T) ^ 2 * (64 * L ^ 3 * T) ^ 9 * ℓ := by ring
    _ ≤ ℓ * (64 * L ^ 3 * T) ^ 9 * ℓ := by gcongr
    _ = ℓ ^ 2 * (64 * L ^ 3 * T) ^ 9 := by ring

/-- **Terms 5–6** (sharp estimation): `a √p v_A/δ² ≤ t` and `√a ≤ t`, so the cost is at most
`2·10⁵ t L E₁ + 1`. -/
private lemma vq_est_le {n d a b m dA j : ℕ} {ℓ ε₁ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n)
    (hAm : (dA : ℝ) * a ≤ partGamma n * m) (hj1 : 1 ≤ j) (hjJ : j ≤ partCount n)
    (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    (sharpEstimateBudget n a (a * vrP n m ℓ) (2 * vrSA n d a b * vrTheta n d a m ℓ * dA)
        (vrDelta n d a b j ℓ) (ε₁ / 7) : ℝ) ≤
      2 * 10 ^ 5 * vrt n d * vrL n * (1 + Real.log (7 / ε₁)) + 1 := by
  obtain ⟨hL1, hγL, hγ8, hJL, -, -, hnT, hTt, ht1⟩ := vr_sizes hn hd1
  obtain ⟨hT11, -⟩ := vq_T_facts n d
  obtain ⟨hp, hpm⟩ := vq_p_facts hn hd1 hℓ hm
  have hE := vq_E_ge hε0 hε1
  have ht0 : 0 < vrt n d := by linarith
  have hℓ0 : 0 < ℓ := lt_of_le_of_lt (by positivity) hℓ
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hN0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hγ0 : (0 : ℝ) < partGamma n := by exact_mod_cast (show 0 < partGamma n by omega)
  have hjL : (j : ℝ) ≤ 14 * vrL n ^ 3 := (Nat.cast_le.mpr hjJ).trans hJL
  have hT0 : 0 ≤ vrT n d := (Real.sqrt_nonneg _).trans hnT
  have hpdA : vrP n m ℓ * dA * a ≤ partGamma n ^ 2 * ℓ := by
    calc vrP n m ℓ * dA * a = vrP n m ℓ * (dA * a) := by ring
      _ ≤ vrP n m ℓ * (partGamma n * m) := by gcongr
      _ = partGamma n * (vrP n m ℓ * m) := by ring
      _ ≤ partGamma n * (partGamma n * ℓ) := by gcongr
      _ = partGamma n ^ 2 * ℓ := by ring
  have hsa : Real.sqrt a ≤ vrt n d :=
    (Real.sqrt_le_sqrt (by exact_mod_cast (show a ≤ n by omega))).trans (hnT.trans hTt)
  have hX₁ := vq_ab_pow ha hab
  have hcore := vq_est_core (by positivity) (by positivity) hN0 hj0.le hγ0.le hL1
    hT0 hℓ0.le hX₁ hpdA hT11 hjL hγL hℓ.le
  have hkey : Real.sqrt (a * (a * vrP n m ℓ)) * (2 * vrSA n d a b * vrTheta n d a m ℓ * dA) /
      vrDelta n d a b j ℓ ^ 2 ≤ vrt n d := by
    have hq2 : Real.sqrt (vrP n m ℓ) ^ 2 = vrP n m ℓ := Real.sq_sqrt hp.le
    have hsq : Real.sqrt (a * (a * vrP n m ℓ)) = a * Real.sqrt (vrP n m ℓ) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self ha0.le]
    have hsA : vrSA n d a b = Real.sqrt (n * d) ^ 3 / vrt n d ^ 3 * Real.sqrt (b / a) := by
      unfold vrSA vrS
      rw [vq_rpow_three_halves (by positivity)]
    rw [hsq, hsA]
    unfold vrTheta vrDelta
    change _ ≤ ℓ ^ 2 * vrt n d ^ 9 at hcore
    generalize vrt n d = t at *
    generalize Real.sqrt (n * d) = w at *
    generalize Real.sqrt (b / a) = r at *
    generalize vrP n m ℓ = p at *
    generalize Real.sqrt p = q at *
    subst hq2
    have hZ : (a : ℝ) * q * (2 * (w ^ 3 / t ^ 3 * r) * (a * q / t) * dA) /
        (1 / 2000 * ℓ * t ^ 2 / (j ^ 2 * partGamma n ^ 2 * a * b)) ^ 2 =
        8000000 * ((a : ℝ) ^ 3 * b ^ 2 * r * (q ^ 2 * dA * a) * w ^ 3 * j ^ 4 *
          partGamma n ^ 4) / (ℓ ^ 2 * t ^ 8) := by
      field_simp
      ring
    rw [hZ, div_le_iff₀ (by positivity)]
    calc _ ≤ ℓ ^ 2 * t ^ 9 := hcore
      _ = t * (ℓ ^ 2 * t ^ 8) := by ring
  unfold sharpEstimateBudget
  rw [one_div_div]
  refine vq_ceil_le ?_ (by positivity)
  calc 10 ^ 5 * (Real.sqrt a + Real.sqrt (a * (a * vrP n m ℓ)) *
          (2 * vrSA n d a b * vrTheta n d a m ℓ * dA) / vrDelta n d a b j ℓ ^ 2) * vrL n *
          (1 + Real.log (7 / ε₁))
      ≤ 10 ^ 5 * (vrt n d + vrt n d) * vrL n * (1 + Real.log (7 / ε₁)) := by gcongr
    _ = _ := by ring

/-- **Term 7** (the cover test): `b_out ≤ 106.5 t² < 121 t²`, so the cost is at most
`1.2·10⁷ t L² E₁ + 1`. -/
private lemma vq_cover7_le {n d a b m dA dB j : ℕ} {ℓ ε₁ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hAm : (dA : ℝ) * a ≤ partGamma n * m) (hBm : (dB : ℝ) * b ≤ partGamma n * m)
    (hj1 : 1 ≤ j) (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    (coverBudget n n ⌊reduceCover a b dA dB (vrP n m ℓ) (vrDelta n d a b j ℓ) (vrTau j a ℓ)
        (vrTau j b ℓ)⌋₊ (ε₁ / 7) : ℝ) ≤
      12 * 10 ^ 6 * vrt n d * vrL n ^ 2 * (1 + Real.log (7 / ε₁)) + 1 := by
  obtain ⟨hL1, -, hγ8, -, -, -, hnT, hTt, ht1⟩ := vr_sizes hn hd1
  obtain ⟨hp, hpm⟩ := vq_p_facts hn hd1 hℓ hm
  have hE := vq_E_ge hε0 hε1
  have ht0 : 0 < vrt n d := by linarith
  have hℓ0 : 0 < ℓ := lt_of_le_of_lt (by positivity) hℓ
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hγ0 : (0 : ℝ) < partGamma n := by exact_mod_cast (show 0 < partGamma n by omega)
  have hpd : ∀ {x dx : ℕ}, (dx : ℝ) * x ≤ partGamma n * m →
      vrP n m ℓ * dx * x ≤ partGamma n ^ 2 * ℓ := by
    intro x dx h
    calc vrP n m ℓ * dx * x = vrP n m ℓ * (dx * x) := by ring
      _ ≤ vrP n m ℓ * (partGamma n * m) := by gcongr
      _ = partGamma n * (vrP n m ℓ * m) := by ring
      _ ≤ partGamma n * (partGamma n * ℓ) := by gcongr
      _ = partGamma n ^ 2 * ℓ := by ring
  have hpA := hpd hAm
  have hpB := hpd hBm
  have hform : reduceCover a b dA dB (vrP n m ℓ) (vrDelta n d a b j ℓ) (vrTau j a ℓ)
      (vrTau j b ℓ) = 104 * 1024 / 2000 * vrt n d ^ 2 *
        (vrP n m ℓ * dA * a + vrP n m ℓ * dB * b) / (partGamma n ^ 2 * ℓ) := by
    unfold reduceCover vrDelta vrTau
    field_simp
    ring
  have hb0' : 0 ≤ reduceCover a b dA dB (vrP n m ℓ) (vrDelta n d a b j ℓ) (vrTau j a ℓ)
      (vrTau j b ℓ) := by
    rw [hform]
    positivity
  have hbout : reduceCover a b dA dB (vrP n m ℓ) (vrDelta n d a b j ℓ) (vrTau j a ℓ)
      (vrTau j b ℓ) ≤ 121 * vrt n d ^ 2 := by
    rw [hform, div_le_iff₀ (by positivity)]
    have hX : 0 ≤ vrt n d ^ 2 * (partGamma n ^ 2 * ℓ) := by positivity
    calc 104 * 1024 / 2000 * vrt n d ^ 2 * (vrP n m ℓ * dA * a + vrP n m ℓ * dB * b)
        ≤ 104 * 1024 / 2000 * vrt n d ^ 2 * (partGamma n ^ 2 * ℓ + partGamma n ^ 2 * ℓ) := by
          gcongr
      _ ≤ 121 * vrt n d ^ 2 * (partGamma n ^ 2 * ℓ) := by linarith
  have hsq : Real.sqrt (⌊reduceCover a b dA dB (vrP n m ℓ) (vrDelta n d a b j ℓ) (vrTau j a ℓ)
      (vrTau j b ℓ)⌋₊ : ℝ) ≤ 11 * vrt n d := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ reduceCover a b dA dB (vrP n m ℓ) (vrDelta n d a b j ℓ) (vrTau j a ℓ)
          (vrTau j b ℓ) := Nat.floor_le hb0'
      _ ≤ 121 * vrt n d ^ 2 := hbout
      _ = (11 * vrt n d) ^ 2 := by ring
  unfold coverBudget
  rw [one_div_div]
  refine vq_ceil_le ?_ (by positivity)
  calc 10 ^ 6 * (Real.sqrt n + Real.sqrt (⌊reduceCover a b dA dB (vrP n m ℓ)
          (vrDelta n d a b j ℓ) (vrTau j a ℓ) (vrTau j b ℓ)⌋₊ : ℝ)) * vrL n ^ 2 *
          (1 + Real.log (7 / ε₁))
      ≤ 10 ^ 6 * (vrt n d + 11 * vrt n d) * vrL n ^ 2 * (1 + Real.log (7 / ε₁)) := by
        gcongr
        exact hnT.trans hTt
    _ = _ := by ring

/-- **The cost of a large piece**: Algorithm 9's budget with the parameters (4.4)
is at most the uniform per-call budget, in the iterative branch. -/
private theorem vq_vr_reduce_le {n d a b m dA dB j : ℕ} {ℓ ε₁ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (_hdn : d ≤ n) (hit : vrt n d < Real.sqrt (n * d)) (hℓ : vrt n d ^ 2 < ℓ)
    (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n) (_hdA1 : 1 ≤ dA)
    (_hdB1 : 1 ≤ dB) (hdA : dA ≤ d)
    (hdB : dB ≤ d) (hmA : (m : ℝ) ≤ a * dA) (hmB : (m : ℝ) ≤ b * dB)
    (hAm : (dA : ℝ) * a ≤ partGamma n * m) (hBm : (dB : ℝ) * b ≤ partGamma n * m)
    (hj1 : 1 ≤ j) (hjJ : j ≤ partCount n) (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    reduceBudget n a b m dA dB (vrP n m ℓ) (vrTheta n d a m ℓ) (vrTheta n d b m ℓ)
        (vrDelta n d a b j ℓ) (vrTau j a ℓ) (vrTau j b ℓ) (vrSA n d a b) (vrSA n d b a) ε₁ ≤
      vrQ n d ε₁ := by
  obtain ⟨hL1, -, -, -, -, -, -, -, ht1⟩ := vr_sizes hn hd1
  have hE := vq_E_ge hε0 hε1
  have hδ : vrDelta n d b a j ℓ = vrDelta n d a b j ℓ := by
    unfold vrDelta
    ring
  have h1 := vq_sample_le (a := a) hn hd1 hℓ hm ha hε0 hε1
  have h2 := vq_sample_le (a := b) hn hd1 hℓ hm hb hε0 hε1
  have h3 := vq_extract_le hn hd1 hit hℓ hm ha hb hab hdA hdB hmA hmB hj1 hjJ hε0 hε1
  have h4 := vq_extract_le hn hd1 hit hℓ hm hb ha (by omega) hdB hdA hmB hmA hj1 hjJ hε0 hε1
  have h5 := vq_est_le hn hd1 hℓ hm ha hb hab hAm hj1 hjJ hε0 hε1
  have h6 := vq_est_le hn hd1 hℓ hm hb ha (by omega) hBm hj1 hjJ hε0 hε1
  have h7 := vq_cover7_le hn hd1 hℓ hm ha hb hAm hBm hj1 hε0 hε1
  rw [hδ] at h4 h6
  have hL2 : vrL n ^ 2 ≤ vrL n ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL5 : vrL n ≤ vrL n ^ 5 := le_self_pow₀ hL1 (by norm_num)
  have hP : vrt n d * vrL n * (1 + Real.log (7 / ε₁)) ≤
      vrt n d * vrL n ^ 5 * (1 + Real.log (7 / ε₁)) := by gcongr
  have hQ : vrt n d * vrL n ^ 2 * (1 + Real.log (7 / ε₁)) ≤
      vrt n d * vrL n ^ 5 * (1 + Real.log (7 / ε₁)) := by gcongr
  have hR : 1 ≤ vrt n d * vrL n ^ 5 * (1 + Real.log (7 / ε₁)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ht1 (one_le_pow₀ hL1)) hE
  unfold reduceBudget vrQ
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  linarith

/-- **The cost of a cover test** with a cover of at most `n` vertices and bound
`⌊t²⌋` is at most the uniform per-call budget. -/
private theorem vq_vr_cover_le {n d u : ℕ} {ε₁ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hu : u ≤ n)
    (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) : coverBudget n u ⌊vrt n d ^ 2⌋₊ ε₁ ≤ vrQ n d ε₁ := by
  obtain ⟨hL1, -, -, -, -, -, hnT, hTt, ht1⟩ := vr_sizes hn hd1
  have hE := vq_E_ge hε0 hε1
  have ht0 : 0 < vrt n d := by linarith
  have hu' : Real.sqrt u ≤ vrt n d :=
    (Real.sqrt_le_sqrt (by exact_mod_cast hu)).trans (hnT.trans hTt)
  have hf : Real.sqrt (⌊vrt n d ^ 2⌋₊ : ℝ) ≤ vrt n d := by
    rw [Real.sqrt_le_left ht0.le]
    exact Nat.floor_le (by positivity)
  have hl0 : 0 ≤ Real.log (1 / ε₁) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hlog : Real.log (1 / ε₁) ≤ Real.log (7 / ε₁) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hL2 : vrL n ^ 2 ≤ vrL n ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  unfold coverBudget vrQ
  apply Nat.ceil_mono
  calc 10 ^ 6 * (Real.sqrt u + Real.sqrt (⌊vrt n d ^ 2⌋₊ : ℝ)) * vrL n ^ 2 *
        (1 + Real.log (1 / ε₁))
      ≤ 10 ^ 6 * (vrt n d + vrt n d) * vrL n ^ 5 * (1 + Real.log (7 / ε₁)) := by gcongr
    _ = 2 * 10 ^ 6 * (vrt n d * vrL n ^ 5 * (1 + Real.log (7 / ε₁))) := by ring
    _ ≤ 7 * 10 ^ 22 * (vrt n d * vrL n ^ 5 * (1 + Real.log (7 / ε₁))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 7 * 10 ^ 22 * vrt n d * vrL n ^ 5 * (1 + Real.log (7 / ε₁)) := by ring

/-- **The preconditions of Algorithm 9** on a large piece of a running round:
`v_A = 2 s_A θ_A d_A ≤ δ²` and `v_B ≤ δ²`. -/
private theorem vr_var_le {n d a b m dA dB j : ℕ} {ℓ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n)
    (hdA : dA ≤ d) (hdB : dB ≤ d) (hmA : (m : ℝ) ≤ a * dA) (hmB : (m : ℝ) ≤ b * dB)
    (hAm : (dA : ℝ) * a ≤ partGamma n * m) (hBm : (dB : ℝ) * b ≤ partGamma n * m)
    (hj1 : 1 ≤ j) (hjJ : j ≤ partCount n) :
    2 * vrSA n d a b * vrTheta n d a m ℓ * dA ≤ vrDelta n d a b j ℓ ^ 2 ∧
      2 * vrSA n d b a * vrTheta n d b m ℓ * dB ≤ vrDelta n d a b j ℓ ^ 2 := by
  exact vv_vr_var_le hn hd1 hdn hℓ hm ha hb hab hdA hdB hmA hmB hAm hBm hj1 hjJ

/-- **The retained volume** of a large piece: `a τ_A + b τ_B + 4 √(26 a b p δ) ≤
ℓ/(4j)`. -/
private theorem vr_retain_le {n d a b m j : ℕ} {ℓ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hℓ : vrt n d ^ 2 < ℓ)
    (hm : vrt n d ^ 2 < m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hj1 : 1 ≤ j) :
    (a : ℝ) * vrTau j a ℓ + b * vrTau j b ℓ +
        4 * Real.sqrt (26 * a * b * vrP n m ℓ * vrDelta n d a b j ℓ) ≤ ℓ / (4 * j) := by
  exact vv_vr_retain_le hn hd1 hℓ hm ha hb hj1

/-- **The cost of a large piece**: Algorithm 9's budget with the parameters (4.4)
is at most the uniform per-call budget, in the iterative branch. -/
private theorem vr_reduce_le {n d a b m dA dB j : ℕ} {ℓ ε₁ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d ≤ n)
    (hit : vrt n d < Real.sqrt (n * d)) (hℓ : vrt n d ^ 2 < ℓ) (hm : vrt n d ^ 2 < m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n) (hdA1 : 1 ≤ dA) (hdB1 : 1 ≤ dB) (hdA : dA ≤ d)
    (hdB : dB ≤ d) (hmA : (m : ℝ) ≤ a * dA) (hmB : (m : ℝ) ≤ b * dB)
    (hAm : (dA : ℝ) * a ≤ partGamma n * m) (hBm : (dB : ℝ) * b ≤ partGamma n * m)
    (hj1 : 1 ≤ j) (hjJ : j ≤ partCount n) (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    reduceBudget n a b m dA dB (vrP n m ℓ) (vrTheta n d a m ℓ) (vrTheta n d b m ℓ)
        (vrDelta n d a b j ℓ) (vrTau j a ℓ) (vrTau j b ℓ) (vrSA n d a b) (vrSA n d b a) ε₁ ≤
      vrQ n d ε₁ := by
  exact vq_vr_reduce_le hn hd1 hdn hit hℓ hm ha hb hab hdA1 hdB1 hdA hdB hmA hmB hAm hBm hj1 hjJ
    hε0 hε1

/-- **The cost of a cover test** with a cover of at most `n` vertices and bound
`⌊t²⌋` is at most the uniform per-call budget. -/
private theorem vr_cover_le {n d u : ℕ} {ε₁ : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hu : u ≤ n)
    (hε0 : 0 < ε₁)
    (hε1 : ε₁ < 1) : coverBudget n u ⌊vrt n d ^ 2⌋₊ ε₁ ≤ vrQ n d ε₁ := by
  exact vq_vr_cover_le hn hd1 hu hε0 hε1

/-- **The total budget** of the iterative branch: `N` calls with error `ε/N` each
fit in `lowDegBudget`. -/
private theorem vr_total_le {n d : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hit : vrt n d < Real.sqrt (n * d)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    vrCalls n * vrQ n d (ε / vrCalls n) ≤ lowDegBudget n d ε := by
  exact vs_vr_total_le hn hd1 hdn hit hε0 hε1

/-- **The direct branch**: one cover test with a cover of at most `n` vertices and
bound `nd` fits in `lowDegBudget` when `√(nd) ≤ t`. -/
private theorem vr_direct_le {n d u : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hu : u ≤ n)
    (hdir : Real.sqrt (n * d) ≤ vrt n d) (hε0 : 0 < ε) (hε1 : ε < 1) :
    coverBudget n u (n * d) ε ≤ lowDegBudget n d ε := by
  exact vs_vr_direct_le hn hd1 hu hdir hε0 hε1

/-- `lowDegBudget` is monotone in `d` (for `ε < 1`). -/
private theorem vr_lowDeg_mono {n d d' : ℕ} (hdd : d ≤ d') {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    lowDegBudget n d ε ≤ lowDegBudget n d' ε := by
  exact vs_vr_lowDeg_mono hdd hε0 hε1

/-- **The rounds suffice**: `ℓ_R ≤ t²` after `R = ⌊log₂ n⌋ + 1` halvings (for
`1 ≤ d ≤ n`). -/
private theorem vr_rounds_end {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    vrEll n d (vrRounds n) ≤ vrt n d ^ 2 := by
  exact vs_vr_rounds_end hn hd1 hdn

/-! ## Algorithm 10 as a program over its data -/

/-- **The data of the rounds of Algorithm 10**: the number of rounds, which rounds
run, the number of pieces of the current edge list in each round (at most `J`), one uniform
per-call budget with the laws of the piece calls (`none` reports a collision, `some E'` returns a
retained edge list), and the final test (`true` reports a collision). -/
private structure VrData (V : Type) [Fintype V] [DecidableEq V] where
  /-- The number of rounds. -/
  R : ℕ
  /-- Whether round `r` runs. -/
  run : ℕ → Bool
  /-- The bound on the number of pieces. -/
  J : ℕ
  /-- The number of pieces of the current edge list in round `r`. -/
  j : ℕ → Finset (Sym2 V) → ℕ
  /-- At most `J` pieces. -/
  hj : ∀ r E, j r E ≤ J
  /-- The per-call budget. -/
  q : ℕ
  /-- The law of the call on piece `k` of the current list `E` in round `r`. -/
  P : ℕ → Finset (Sym2 V) → ℕ → (V → Bool) → Option (Finset (Sym2 V)) → ℝ
  /-- Their realizations. -/
  hP : ∀ r E k, Realizes (id : (V → Bool) → V → Bool) q (P r E k)
  /-- The budget of the final test. -/
  qF : ℕ
  /-- The final test on the current list (`true` reports a collision). -/
  F : Finset (Sym2 V) → (V → Bool) → Bool → ℝ
  /-- Its realizations. -/
  hF : ∀ E, Realizes (id : (V → Bool) → V → Bool) qF (F E)

/-- **One round**: call the remaining `m` pieces (indices `j − m, …, j − 1`) of the
current list `E`, accumulating the retained lists in `Acc`; a reported collision returns `true`;
then continue with `cont` on the accumulated list. -/
private noncomputable def vrPieces (Dt : VrData V) (r : ℕ) (E : Finset (Sym2 V))
    (cont : Finset (Sym2 V) → Prog V Bool Bool) : ℕ → Finset (Sym2 V) → Prog V Bool Bool
  | 0, Acc => cont Acc
  | m + 1, Acc =>
    .call (Option (Finset (Sym2 V))) Dt.q (Dt.P r E (Dt.j r E - (m + 1)))
      (Dt.hP r E (Dt.j r E - (m + 1))) fun o =>
        match o with
        | none => .ret true
        | some E' => vrPieces Dt r E cont m (Acc ∪ E')

/-- **The rounds** from round `r` with `m` rounds left and current list `E`: a
running round processes its pieces and continues on the union of the retained lists; a round that
does not run keeps `E`; after the last round, the final test decides. -/
private noncomputable def vrRoundsProg (Dt : VrData V) : ℕ → ℕ → Finset (Sym2 V) → Prog V Bool Bool
  | _, 0, E => .call Bool Dt.qF (Dt.F E) (Dt.hF E) fun b => .ret b
  | r, m + 1, E =>
    if Dt.run r then vrPieces Dt r E (fun E' => vrRoundsProg Dt (r + 1) m E') (Dt.j r E) ∅
    else vrRoundsProg Dt (r + 1) m E

/-- **Algorithm 10's iterative branch** over its data, from the edge list `E₀`. -/
private noncomputable def vrProg (Dt : VrData V) (E₀ : Finset (Sym2 V)) : Prog V Bool Bool :=
  vrRoundsProg Dt 0 Dt.R E₀

/-! ## The budget -/

/-- The budget of a call whose continuations all have budget at most `c`. -/
private lemma vp_budget_call_le {O O' : Type} [Fintype O'] [DecidableEq O'] {q : ℕ}
    {P : (V → Bool) → O' → ℝ} {hP : Realizes (id : (V → Bool) → V → Bool) q P}
    {k : O' → Prog V Bool O} {c : ℕ} (hk : ∀ o', (k o').budget ≤ c) :
    (Prog.call O' q P hP k).budget ≤ q + c := by
  rw [Prog.budget_call]
  exact Nat.add_le_add_left (Finset.sup_le fun o' _ => hk o') q

/-- The remaining `m` piece calls of a round, followed by a continuation of budget at most `C`,
cost at most `m q + C`. -/
private lemma vp_pieces_budget (Dt : VrData V) (r : ℕ) (E : Finset (Sym2 V))
    (cont : Finset (Sym2 V) → Prog V Bool Bool) {C : ℕ} (hC : ∀ E', (cont E').budget ≤ C) :
    ∀ m Acc, (vrPieces Dt r E cont m Acc).budget ≤ m * Dt.q + C := by
  intro m
  induction m with
  | zero =>
    intro Acc
    rw [vrPieces]
    simpa using hC Acc
  | succ m ih =>
    intro Acc
    rw [vrPieces]
    refine (vp_budget_call_le (c := m * Dt.q + C) fun o => ?_).trans (by rw [Nat.succ_mul]; omega)
    cases o with
    | none => simp [Prog.budget]
    | some E' => exact ih (Acc ∪ E')

/-- The rounds from round `r` with `m` rounds left cost at most `m (J q) + q_F`. -/
private lemma vp_rounds_budget (Dt : VrData V) :
    ∀ m r E, (vrRoundsProg Dt r m E).budget ≤ m * (Dt.J * Dt.q) + Dt.qF := by
  intro m
  induction m with
  | zero =>
    intro r E
    rw [vrRoundsProg]
    refine (vp_budget_call_le (c := 0) fun b => ?_).trans (by omega)
    simp [Prog.budget]
  | succ m ih =>
    intro r E
    rw [vrRoundsProg]
    split_ifs
    · refine (vp_pieces_budget Dt r E _ (ih (r + 1)) _ _).trans ?_
      have := Nat.mul_le_mul_right Dt.q (Dt.hj r E)
      rw [Nat.succ_mul]
      omega
    · refine (ih (r + 1) E).trans ?_
      rw [Nat.succ_mul]
      omega

private theorem vp_vr_budget (Dt : VrData V) (E₀ : Finset (Sym2 V)) :
    (vrProg Dt E₀).budget ≤ Dt.R * (Dt.J * Dt.q) + Dt.qF := by
  exact vp_rounds_budget Dt Dt.R 0 E₀

/-! ## Positive composition -/

/-- A sum of the complementary part. -/
private lemma vp_sum_ite_compl {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ a, (if p a then 0 else f a) = ∑ a, f a - ∑ a, (if p a then f a else 0) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- A realized law has total mass one. -/
private lemma vp_sum_eq_one {O : Type} [Fintype O] [DecidableEq O] {q : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) :
    ∑ o, P x o = 1 := by
  obtain ⟨W, _, _, A, hA⟩ := h
  simp only [← hA x]
  exact A.sum_prob _ _

/-- A return of `true` has no bad mass. -/
private lemma vp_bad_ret_true (x : V → Bool) :
    ∑ b, (if b = true then 0 else (Prog.ret true : Prog V Bool Bool).law x b) = 0 := by
  simp [Prog.law]

/-- The pieces of a running round: if each remaining piece call reports or returns a `G`-list
except with probability `e`, and the continuation on the union of `G`-lists accepts except with
probability `C`, then the round accepts except with probability `m e + C`. -/
private lemma vp_pieces_bad (Dt : VrData V) (x : V → Bool) (r : ℕ) (E : Finset (Sym2 V))
    (G : ℕ → Finset (Sym2 V) → Prop) [∀ k, DecidablePred (G k)] {e C : ℝ} (he : 0 ≤ e)
    (hC : 0 ≤ C)
    (hP : ∀ k, k < Dt.j r E →
      1 - e ≤ Dt.P r E k x none + ∑ E', if G k E' then Dt.P r E k x (some E') else 0)
    (cont : Finset (Sym2 V) → Prog V Bool Bool)
    (hcont : ∀ Es : ℕ → Finset (Sym2 V), (∀ k < Dt.j r E, G k (Es k)) →
      ∑ b, (if b = true then 0 else (cont ((range (Dt.j r E)).biUnion Es)).law x b) ≤ C) :
    ∀ m Acc (Es : ℕ → Finset (Sym2 V)), m ≤ Dt.j r E →
      Acc = (range (Dt.j r E - m)).biUnion Es → (∀ k < Dt.j r E - m, G k (Es k)) →
      ∑ b, (if b = true then 0 else (vrPieces Dt r E cont m Acc).law x b) ≤ m * e + C := by
  intro m
  induction m with
  | zero =>
    intro Acc Es _ hAcc hEs
    rw [vrPieces]
    simp only [Nat.sub_zero] at hAcc hEs
    subst hAcc
    simpa using hcont Es hEs
  | succ m ih =>
    intro Acc Es hm hAcc hEs
    rw [vrPieces]
    have hk₀ : Dt.j r E - (m + 1) < Dt.j r E := by omega
    refine le_trans (Prog.bad_call_le x
      (fun o' => ∀ E', o' = some E' → G (Dt.j r E - (m + 1)) E') (fun b => b = true)
      (by positivity : 0 ≤ (m : ℝ) * e + C) (ε := e) ?_ ?_) (by push_cast; linarith)
    · rw [Fintype.sum_option]
      have h1 := vp_sum_eq_one (Dt.hP r E (Dt.j r E - (m + 1))) x
      rw [Fintype.sum_option] at h1
      have h2 := hP _ hk₀
      simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte, Option.some.injEq,
        forall_eq', zero_add]
      rw [vp_sum_ite_compl]
      linarith
    · intro o' hg
      cases o' with
      | none => exact (vp_bad_ret_true x).le.trans (by positivity)
      | some E' =>
        refine ih (Acc ∪ E') (fun k => if k = Dt.j r E - (m + 1) then E' else Es k) (by omega)
          ?_ ?_
        · rw [show Dt.j r E - m = Dt.j r E - (m + 1) + 1 by omega, Finset.range_add_one,
            Finset.biUnion_insert, hAcc]
          simp only [↓reduceIte]
          rw [Finset.union_comm]
          congr 1
          refine Finset.biUnion_congr rfl fun k hk => ?_
          simp only [Finset.mem_range] at hk
          simp [hk.ne]
        · intro k hk
          by_cases hkk : k = Dt.j r E - (m + 1)
          · subst hkk
            simpa using hg E' rfl
          · simp only [hkk, ↓reduceIte]
            exact hEs k (by omega)

/-- The rounds from round `r` with `m` rounds left, on a list with `Keep`, accept except with
probability `(m J + 1) e`. -/
private lemma vp_rounds_bad (Dt : VrData V) (x : V → Bool) (Keep : Finset (Sym2 V) → Prop)
    (Good : ℕ → Finset (Sym2 V) → ℕ → Finset (Sym2 V) → Prop)
    [∀ r E k, DecidablePred (Good r E k)] {e : ℝ} (he : 0 ≤ e)
    (hP : ∀ r E k, Dt.run r = true → k < Dt.j r E → Keep E →
      1 - e ≤ Dt.P r E k x none + ∑ E', if Good r E k E' then Dt.P r E k x (some E') else 0)
    (hstep : ∀ r E (Es : ℕ → Finset (Sym2 V)), Dt.run r = true → Keep E →
      (∀ k < Dt.j r E, Good r E k (Es k)) → Keep ((range (Dt.j r E)).biUnion Es))
    (hF : ∀ E, Keep E → 1 - e ≤ Dt.F E x true) :
    ∀ m r E, Keep E →
      ∑ b, (if b = true then 0 else (vrRoundsProg Dt r m E).law x b) ≤ (m * Dt.J + 1) * e := by
  intro m
  induction m with
  | zero =>
    intro r E hK
    rw [vrRoundsProg]
    refine le_trans (Prog.bad_call_le x (fun b => b = true) (fun b => b = true) le_rfl
      (ε := e) ?_ ?_) (by simp)
    · have h1 := vp_sum_eq_one (Dt.hF E) x
      have h2 := hF E hK
      rw [Fintype.sum_bool] at h1 ⊢
      simp only [↓reduceIte, Bool.false_eq_true, zero_add]
      linarith
    · rintro b rfl
      exact (vp_bad_ret_true x).le
  | succ m ih =>
    intro r E hK
    rw [vrRoundsProg]
    split_ifs with hrun
    · have hJ : (Dt.j r E : ℝ) * e ≤ Dt.J * e :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Dt.hj r E) he
      refine le_trans (vp_pieces_bad Dt x r E (Good r E) he (by positivity)
        (fun k hk => hP r E k hrun hk hK) _ (fun Es hEs => ih (r + 1) _ (hstep r E Es hrun hK hEs))
        (Dt.j r E) ∅ (fun _ => ∅) le_rfl (by simp) (by omega)) ?_
      push_cast
      nlinarith
    · refine (ih (r + 1) E hK).trans ?_
      push_cast
      nlinarith

private theorem vp_vr_pos (Dt : VrData V) (x : V → Bool) (Keep : Finset (Sym2 V) → Prop)
    (Good : ℕ → Finset (Sym2 V) → ℕ → Finset (Sym2 V) → Prop)
    [∀ r E k, DecidablePred (Good r E k)] {e : ℝ} (he : 0 ≤ e)
    (hP : ∀ r E k, Dt.run r = true → k < Dt.j r E → Keep E →
      1 - e ≤ Dt.P r E k x none + ∑ E', if Good r E k E' then Dt.P r E k x (some E') else 0)
    (hstep : ∀ r E (Es : ℕ → Finset (Sym2 V)), Dt.run r = true → Keep E →
      (∀ k < Dt.j r E, Good r E k (Es k)) → Keep ((range (Dt.j r E)).biUnion Es))
    (hF : ∀ E, Keep E → 1 - e ≤ Dt.F E x true) (E₀ : Finset (Sym2 V)) (h0 : Keep E₀) :
    1 - (Dt.R * Dt.J + 1) * e ≤ (vrProg Dt E₀).law x true := by
  have h := vp_rounds_bad Dt x Keep Good he hP hstep hF Dt.R 0 E₀ h0
  have h1 := Prog.sum_law x (vrProg Dt E₀)
  rw [Fintype.sum_bool] at h h1
  simp only [↓reduceIte, Bool.false_eq_true, zero_add] at h
  rw [vrProg] at h1 ⊢
  linarith

/-! ## Negative composition -/

/-- The mass of a realized law outside a good event of mass at least `1 - e` is at most `e`
(copy of `rn_bad_le`). -/
private lemma vn_bad_le {O : Type} [Fintype O] [DecidableEq O] {q : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool)
    (G : O → Prop) [DecidablePred G] {e : ℝ} (hG : 1 - e ≤ ∑ o, if G o then P x o else 0) :
    ∑ o, (if G o then 0 else P x o) ≤ e := by
  rw [vp_sum_ite_compl, vp_sum_eq_one h x]
  linarith

/-- The mass of a realized Boolean test at `true` is at most `e` when it rejects with
probability at least `1 - e` (copy of `rn_bad_false`). -/
private lemma vn_bad_false {q : ℕ} {P : (V → Bool) → Bool → ℝ}
    (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) {e : ℝ}
    (hG : 1 - e ≤ P x false) : ∑ b, (if b = false then 0 else P x b) ≤ e := by
  refine vn_bad_le h x _ ?_
  simpa [Fintype.sum_bool] using hG

/-- A correct return has no bad mass (copy of `rn_bad_ret`). -/
private lemma vn_bad_ret {O : Type} [Fintype O] [DecidableEq O] (Corr : O → Prop)
    [DecidablePred Corr] (o₀ : O) (h : Corr o₀) (x : V → Bool) :
    ∑ o, (if Corr o then 0 else (Prog.ret o₀ : Prog V Bool O).law x o) ≤ 0 := by
  refine le_of_eq (Finset.sum_eq_zero fun o _ => ?_)
  simp only [Prog.law]
  split_ifs with h1 h2
  · rfl
  · subst h2
    exact absurd h h1
  · rfl

/-- **One running round**: if every remaining piece call returns a `Good` list except with mass
`e`, the pieces already processed returned `Good` lists accumulated in `Acc`, and the
continuation on the union of `Good` lists accepts with mass at most `B`, then the round accepts
with mass at most `m e + B`. -/
private lemma vn_pieces (Dt : VrData V) (x : V → Bool) (r : ℕ) (E : Finset (Sym2 V))
    (Good : ℕ → Finset (Sym2 V) → ℕ → Finset (Sym2 V) → Prop)
    [∀ r E k, DecidablePred (Good r E k)] {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hP : ∀ k, k < Dt.j r E →
      1 - e ≤ ∑ E', if Good r E k E' then Dt.P r E k x (some E') else 0)
    (cont : Finset (Sym2 V) → Prog V Bool Bool)
    (hc : ∀ Es : ℕ → Finset (Sym2 V), (∀ k < Dt.j r E, Good r E k (Es k)) →
      ∑ b, (if b = false then 0 else (cont ((range (Dt.j r E)).biUnion Es)).law x b) ≤ B) :
    ∀ (m : ℕ) (Acc : Finset (Sym2 V)) (Es : ℕ → Finset (Sym2 V)), m ≤ Dt.j r E →
      (∀ k < Dt.j r E - m, Good r E k (Es k)) → Acc = (range (Dt.j r E - m)).biUnion Es →
      ∑ b, (if b = false then 0 else (vrPieces Dt r E cont m Acc).law x b) ≤ m * e + B := by
  intro m
  induction m with
  | zero =>
    intro Acc Es _ hEs hAcc
    rw [vrPieces, hAcc, Nat.sub_zero]
    simpa using hc Es (by simpa using hEs)
  | succ m ih =>
    intro Acc Es hm hEs hAcc
    rw [vrPieces]
    refine (Prog.bad_call_le x
      (fun o' => ∃ E', o' = some E' ∧ Good r E (Dt.j r E - (m + 1)) E') (fun b : Bool => b = false)
      (ε := e) (ε' := m * e + B) (by positivity) ?_ ?_).trans (by push_cast; linarith)
    · refine vn_bad_le (Dt.hP r E _) x _ ?_
      rw [Fintype.sum_option]
      simpa using hP _ (by omega)
    · rintro o' ⟨E', rfl, hg⟩
      dsimp only
      have hi : Dt.j r E - m = Dt.j r E - (m + 1) + 1 := by omega
      refine ih (Acc ∪ E') (Function.update Es (Dt.j r E - (m + 1)) E') (by omega) ?_ ?_
      · intro k hk
        by_cases hki : k = Dt.j r E - (m + 1)
        · subst hki
          simpa using hg
        · rw [Function.update_of_ne hki]
          exact hEs k (by omega)
      · rw [hi, range_add_one, biUnion_insert, Function.update_self, hAcc, union_comm]
        congr 1
        refine biUnion_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (by simp at hk; omega)]

/-- **The rounds**: from round `r` with `m` rounds left and a current list with the invariant,
the program accepts with mass at most `(m J + 1) e`. -/
private lemma vn_rounds (Dt : VrData V) (x : V → Bool) (Inv : ℕ → Finset (Sym2 V) → Prop)
    (Good : ℕ → Finset (Sym2 V) → ℕ → Finset (Sym2 V) → Prop)
    [∀ r E k, DecidablePred (Good r E k)] {e : ℝ} (he : 0 ≤ e)
    (hP : ∀ r E k, Dt.run r = true → k < Dt.j r E → Inv r E →
      1 - e ≤ ∑ E', if Good r E k E' then Dt.P r E k x (some E') else 0)
    (hstep : ∀ r E (Es : ℕ → Finset (Sym2 V)), Dt.run r = true → Inv r E →
      (∀ k < Dt.j r E, Good r E k (Es k)) → Inv (r + 1) ((range (Dt.j r E)).biUnion Es))
    (hskip : ∀ r E, Dt.run r = false → Inv r E → Inv (r + 1) E)
    (hF : ∀ E, Inv Dt.R E → 1 - e ≤ Dt.F E x false) :
    ∀ (m r : ℕ) (E : Finset (Sym2 V)), r + m = Dt.R → Inv r E →
      ∑ b, (if b = false then 0 else (vrRoundsProg Dt r m E).law x b) ≤
        ((m : ℝ) * Dt.J + 1) * e := by
  intro m
  induction m with
  | zero =>
    intro r E hr hinv
    rw [Nat.add_zero] at hr
    subst hr
    rw [vrRoundsProg]
    refine (Prog.bad_call_le x (fun b : Bool => b = false) (fun b : Bool => b = false) le_rfl
      (vn_bad_false (Dt.hF E) x (hF E hinv)) ?_).trans (by simp)
    rintro b rfl
    exact vn_bad_ret (fun b : Bool => b = false) false rfl x
  | succ m ih =>
    intro r E hr hinv
    have hJe : 0 ≤ (Dt.J : ℝ) * e := by positivity
    rw [vrRoundsProg]
    by_cases hrun : Dt.run r = true
    · simp only [hrun, ↓reduceIte]
      have hj : (Dt.j r E : ℝ) ≤ Dt.J := by exact_mod_cast Dt.hj r E
      refine (vn_pieces Dt x r E Good he (by positivity) (fun k hk => hP r E k hrun hk hinv) _
        (fun Es hEs => ih (r + 1) _ (by omega) (hstep r E Es hrun hinv hEs)) (Dt.j r E) ∅
        (fun _ => ∅) le_rfl (fun k hk => by omega) (by simp)).trans ?_
      push_cast
      nlinarith
    · have hf : Dt.run r = false := by simpa using hrun
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      refine (ih (r + 1) E (by omega) (hskip r E hf hinv)).trans ?_
      push_cast
      nlinarith

/-- **Negative composition** of Algorithm 10's rounds (proof of `vr_neg`). -/
private theorem vn_vr_neg (Dt : VrData V) (x : V → Bool) (Inv : ℕ → Finset (Sym2 V) → Prop)
    (Good : ℕ → Finset (Sym2 V) → ℕ → Finset (Sym2 V) → Prop)
    [∀ r E k, DecidablePred (Good r E k)] {e : ℝ} (he : 0 ≤ e)
    (hP : ∀ r E k, Dt.run r = true → k < Dt.j r E → Inv r E →
      1 - e ≤ ∑ E', if Good r E k E' then Dt.P r E k x (some E') else 0)
    (hstep : ∀ r E (Es : ℕ → Finset (Sym2 V)), Dt.run r = true → Inv r E →
      (∀ k < Dt.j r E, Good r E k (Es k)) → Inv (r + 1) ((range (Dt.j r E)).biUnion Es))
    (hskip : ∀ r E, Dt.run r = false → Inv r E → Inv (r + 1) E)
    (hF : ∀ E, Inv Dt.R E → 1 - e ≤ Dt.F E x false) (E₀ : Finset (Sym2 V)) (h0 : Inv 0 E₀) :
    1 - (Dt.R * Dt.J + 1) * e ≤ (vrProg Dt E₀).law x false := by
  have hb := vn_rounds Dt x Inv Good he hP hstep hskip hF Dt.R 0 E₀ (Nat.zero_add _) h0
  have h1 := Prog.sum_law x (vrProg Dt E₀)
  rw [Fintype.sum_bool] at h1 hb
  simp only [Bool.true_eq_false, ↓reduceIte] at hb
  change 1 - _ ≤ (vrRoundsProg Dt 0 Dt.R E₀).law x false
  change (vrRoundsProg Dt 0 Dt.R E₀).law x true + (vrRoundsProg Dt 0 Dt.R E₀).law x false = 1
    at h1
  linarith

/-! ## The three facts about the program -/

/-- **The budget**: at most `R` rounds of at most `J` calls, and the final test. -/
private theorem vr_budget (Dt : VrData V) (E₀ : Finset (Sym2 V)) :
    (vrProg Dt E₀).budget ≤ Dt.R * (Dt.J * Dt.q) + Dt.qF := by
  exact vp_vr_budget Dt E₀

/-- **Positive composition**: if `Keep` holds initially, every piece call of a
running round on a list with `Keep` reports or returns a list with `Good` except with probability
`e`, `Keep` passes to the union of `Good` retained lists, and the final test accepts `Keep` lists
except with probability `e`, then the program accepts except with probability `(RJ + 1) e`. -/
private theorem vr_pos (Dt : VrData V) (x : V → Bool) (Keep : Finset (Sym2 V) → Prop)
    (Good : ℕ → Finset (Sym2 V) → ℕ → Finset (Sym2 V) → Prop)
    [∀ r E k, DecidablePred (Good r E k)] {e : ℝ} (he : 0 ≤ e)
    (hP : ∀ r E k, Dt.run r = true → k < Dt.j r E → Keep E →
      1 - e ≤ Dt.P r E k x none + ∑ E', if Good r E k E' then Dt.P r E k x (some E') else 0)
    (hstep : ∀ r E (Es : ℕ → Finset (Sym2 V)), Dt.run r = true → Keep E →
      (∀ k < Dt.j r E, Good r E k (Es k)) → Keep ((range (Dt.j r E)).biUnion Es))
    (hF : ∀ E, Keep E → 1 - e ≤ Dt.F E x true) (E₀ : Finset (Sym2 V)) (h0 : Keep E₀) :
    1 - (Dt.R * Dt.J + 1) * e ≤ (vrProg Dt E₀).law x true := by
  exact vp_vr_pos Dt x Keep Good he hP hstep hF E₀ h0

/-- **Negative composition**: if the invariant `Inv` holds initially, every piece
call of a running round on a list with `Inv r` returns a list with `Good` except with probability
`e` (never a report), `Inv (r + 1)` holds for the union of `Good` retained lists and for the
unchanged list after a round that does not run, and the final test rejects `Inv R` lists except
with probability `e`, then the program rejects except with probability `(RJ + 1) e`. -/
private theorem vr_neg (Dt : VrData V) (x : V → Bool) (Inv : ℕ → Finset (Sym2 V) → Prop)
    (Good : ℕ → Finset (Sym2 V) → ℕ → Finset (Sym2 V) → Prop)
    [∀ r E k, DecidablePred (Good r E k)] {e : ℝ} (he : 0 ≤ e)
    (hP : ∀ r E k, Dt.run r = true → k < Dt.j r E → Inv r E →
      1 - e ≤ ∑ E', if Good r E k E' then Dt.P r E k x (some E') else 0)
    (hstep : ∀ r E (Es : ℕ → Finset (Sym2 V)), Dt.run r = true → Inv r E →
      (∀ k < Dt.j r E, Good r E k (Es k)) → Inv (r + 1) ((range (Dt.j r E)).biUnion Es))
    (hskip : ∀ r E, Dt.run r = false → Inv r E → Inv (r + 1) E)
    (hF : ∀ E, Inv Dt.R E → 1 - e ≤ Dt.F E x false) (E₀ : Finset (Sym2 V)) (h0 : Inv 0 E₀) :
    1 - (Dt.R * Dt.J + 1) * e ≤ (vrProg Dt E₀).law x false := by
  exact vn_vr_neg Dt x Inv Good he hP hstep hskip hF E₀ h0

/-! ## Graph facts for Algorithm 10 -/

/-- The graph of an edge list has an edge `uv` iff `s(u, v)` is listed and `u ≠ v`. -/
private lemma vg_edgeGraph_adj (E : Finset (Sym2 V)) (u v : V) :
    (edgeGraph E).Adj u v ↔ s(u, v) ∈ E ∧ u ≠ v := by
  simp [edgeGraph]

/-- The graph of the edge list of `H` has the adjacency of `H`. -/
private lemma vg_edgeGraph_edgeFinset_adj (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (edgeGraph H.edgeFinset).Adj u v ↔ H.Adj u v := by
  rw [edgeGraph, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

/-- The graph of the edge list of `H` has the collisions of `H`. -/
private theorem vg_vr_hc_edgeGraph (H : SimpleGraph V) [DecidableRel H.Adj] (x : V → Bool) :
    HasCollision (edgeGraph H.edgeFinset) x ↔ HasCollision H x := by
  simp only [HasCollision, vg_edgeGraph_edgeFinset_adj]

/-- The graph of the edge list of `H` has the marked volumes of `H`. -/
private theorem vg_vr_markedVol_edgeGraph (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (x : V → Bool) : markedVol (edgeGraph H.edgeFinset) S x = markedVol H S x := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset, vg_edgeGraph_edgeFinset_adj]

/-- The graph of an edge list grows with the list. -/
private theorem vg_vr_edgeGraph_mono {E E' : Finset (Sym2 V)} (h : E ⊆ E') :
    edgeGraph E ≤ edgeGraph E' := by
  intro u v huv
  rw [vg_edgeGraph_adj] at huv ⊢
  exact ⟨h huv.1, huv.2⟩

/-- A graph of a subset of the edges of `H` is a subgraph of `H`. -/
private theorem vg_vr_edgeGraph_le {H : SimpleGraph V} [DecidableRel H.Adj] {E : Finset (Sym2 V)}
    (h : E ⊆ H.edgeFinset) : edgeGraph E ≤ H := by
  intro u v huv
  rw [edgeGraph, SimpleGraph.fromEdgeSet_adj] at huv
  have := h huv.1
  rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this

/-- Marked volume grows with the graph. -/
private theorem vg_vr_markedVol_mono {H H' : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel H'.Adj]
    (hle : H ≤ H') (S : Finset V) (x : V → Bool) : markedVol H S x ≤ markedVol H' S x :=
  Finset.sum_le_sum fun _ _ => SimpleGraph.degree_le_of_le hle

/-- Marked volume grows with the vertex set. -/
private theorem vg_vr_markedVol_subset (H : SimpleGraph V) [DecidableRel H.Adj] {S S' : Finset V}
    (h : S ⊆ S') (x : V → Bool) : markedVol H S x ≤ markedVol H S' x :=
  Finset.sum_le_sum_of_subset (Finset.inter_subset_inter h subset_rfl)

/-- With degrees at most `d`, every marked volume is at most `n d`. -/
private theorem vg_vr_markedVol_le (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hdeg : ∀ v, H.degree v ≤ d) (S : Finset V) (x : V → Bool) :
    (markedVol H S x : ℝ) ≤ Fintype.card V * d := by
  have h1 : markedVol H S x ≤ (S ∩ marked x).card * d := by
    simpa [markedVol] using Finset.sum_le_card_nsmul (S ∩ marked x) (fun v => H.degree v) d
      (fun v _ => hdeg v)
  have h2 : (S ∩ marked x).card ≤ Fintype.card V := Finset.card_le_univ _
  exact_mod_cast h1.trans (Nat.mul_le_mul_right d h2)

/-- The neighbours of `v` in the graph of a union of edge lists are the union of its neighbours
in the graphs of the lists. -/
private lemma vg_neighborFinset_biUnion (j : ℕ) (Es : ℕ → Finset (Sym2 V)) (v : V) :
    (edgeGraph ((range j).biUnion Es)).neighborFinset v =
      (range j).biUnion fun k => (edgeGraph (Es k)).neighborFinset v := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, mem_biUnion, vg_edgeGraph_adj]
  constructor
  · rintro ⟨⟨k, hk, he⟩, hne⟩
    exact ⟨k, hk, he, hne⟩
  · rintro ⟨k, hk, he, hne⟩
    exact ⟨⟨k, hk, he⟩, hne⟩

/-- The marked volume of a union of pairwise disjoint edge lists is the sum. -/
private theorem vg_vr_markedVol_union (j : ℕ) (Es : ℕ → Finset (Sym2 V))
    (hdisj : ∀ k < j, ∀ l < j, k ≠ l → Disjoint (Es k) (Es l)) (S : Finset V) (x : V → Bool) :
    markedVol (edgeGraph ((range j).biUnion Es)) S x =
      ∑ k ∈ range j, markedVol (edgeGraph (Es k)) S x := by
  have hdeg : ∀ v, (edgeGraph ((range j).biUnion Es)).degree v =
      ∑ k ∈ range j, (edgeGraph (Es k)).degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, vg_neighborFinset_biUnion,
      Finset.card_biUnion]
    · simp_rw [SimpleGraph.card_neighborFinset_eq_degree]
    · intro k hk l hl hkl
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwk hwl
      rw [SimpleGraph.mem_neighborFinset, vg_edgeGraph_adj] at hwk hwl
      exact Finset.disjoint_left.mp (hdisj k (mem_range.mp hk) l (mem_range.mp hl) hkl)
        hwk.1 hwl.1
  simp_rw [markedVol, hdeg]
  exact Finset.sum_comm

/-- A union of edge lists has a collision iff one of the lists has. -/
private theorem vg_vr_hc_union (j : ℕ) (Es : ℕ → Finset (Sym2 V)) (x : V → Bool) :
    HasCollision (edgeGraph ((range j).biUnion Es)) x ↔
      ∃ k < j, HasCollision (edgeGraph (Es k)) x := by
  simp only [HasCollision, vg_edgeGraph_adj, mem_biUnion, mem_range]
  constructor
  · rintro ⟨u, v, ⟨⟨k, hk, he⟩, hne⟩, hu, hv⟩
    exact ⟨k, hk, u, v, ⟨he, hne⟩, hu, hv⟩
  · rintro ⟨k, hk, u, v, ⟨he, hne⟩, hu, hv⟩
    exact ⟨u, v, ⟨⟨k, hk, he⟩, hne⟩, hu, hv⟩

/-- The graph of the edge list of `H` has the collisions of `H`. -/
private theorem vr_hc_edgeGraph (H : SimpleGraph V) [DecidableRel H.Adj] (x : V → Bool) :
    HasCollision (edgeGraph H.edgeFinset) x ↔ HasCollision H x := by
  exact vg_vr_hc_edgeGraph H x

/-- The graph of the edge list of `H` has the marked volumes of `H`. -/
private theorem vr_markedVol_edgeGraph (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (x : V → Bool) : markedVol (edgeGraph H.edgeFinset) S x = markedVol H S x := by
  exact vg_vr_markedVol_edgeGraph H S x

/-- The graph of an edge list grows with the list. -/
private theorem vr_edgeGraph_mono {E E' : Finset (Sym2 V)}
    (h : E ⊆ E') : edgeGraph E ≤ edgeGraph E' := by
  exact vg_vr_edgeGraph_mono h

/-- A graph of a subset of the edges of `H` is a subgraph of `H`. -/
private theorem vr_edgeGraph_le {H : SimpleGraph V} [DecidableRel H.Adj] {E : Finset (Sym2 V)}
    (h : E ⊆ H.edgeFinset) : edgeGraph E ≤ H := by
  exact vg_vr_edgeGraph_le h

/-- Marked volume grows with the graph. -/
private theorem vr_markedVol_mono {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H ≤ H') (S : Finset V) (x : V → Bool) : markedVol H S x ≤ markedVol H' S x := by
  exact vg_vr_markedVol_mono hle S x

/-- Marked volume grows with the vertex set. -/
private theorem vr_markedVol_subset (H : SimpleGraph V) [DecidableRel H.Adj] {S S' : Finset V}
    (h : S ⊆ S') (x : V → Bool) : markedVol H S x ≤ markedVol H S' x := by
  exact vg_vr_markedVol_subset H h x

/-- With degrees at most `d`, every marked volume is at most `n d`. -/
private theorem vr_markedVol_le (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hdeg : ∀ v, H.degree v ≤ d) (S : Finset V) (x : V → Bool) :
    (markedVol H S x : ℝ) ≤ Fintype.card V * d := by
  exact vg_vr_markedVol_le H hdeg S x

/-- The marked volume of a union of pairwise disjoint edge lists is the sum. -/
private theorem vr_markedVol_union (j : ℕ) (Es : ℕ → Finset (Sym2 V))
    (hdisj : ∀ k < j, ∀ l < j, k ≠ l → Disjoint (Es k) (Es l)) (S : Finset V) (x : V → Bool) :
    markedVol (edgeGraph ((range j).biUnion Es)) S x =
      ∑ k ∈ range j, markedVol (edgeGraph (Es k)) S x := by
  exact vg_vr_markedVol_union j Es hdisj S x

/-- A union of edge lists has a collision iff one of the lists has. -/
private theorem vr_hc_union (j : ℕ) (Es : ℕ → Finset (Sym2 V)) (x : V → Bool) :
    HasCollision (edgeGraph ((range j).biUnion Es)) x ↔
      ∃ k < j, HasCollision (edgeGraph (Es k)) x := by
  exact vg_vr_hc_union j Es x

/-! ## One piece -/

/-- Padding a realization to a larger budget (copy of `sc_realizes_mono`). -/
private lemma vl_realizes_mono {O : Type} [DecidableEq O] {q q' : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q (q' - q), fun x o => ?_⟩
  have h1 := padAlg_prob A q (q' - q) (id x) o
  rw [show q + (q' - q) = q' by omega] at h1
  rw [h1, hA]

/-- Degrees as incidences in a loopless edge list (copy of `pb_pt_degree_eq`). -/
private theorem vl_degree_eq (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : V) :
    (edgeGraph E).degree v = (E.filter (v ∈ ·)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj] at hw
    simp only [mem_filter, Sym2.mem_mk_left, and_true]
    exact hw.1
  · intro w₁ _ w₂ _ h
    exact Sym2.congr_right.mp h
  · intro e he
    rw [mem_filter] at he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.2
    refine ⟨w, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    have hvw : v ≠ w := fun h => hE _ he.1 (by simp [h])
    simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj]
    exact ⟨he.1, hvw⟩

/-- The degrees on one side of a loopless bipartite edge list sum to its size (copy of
`pb_pt_sum_degree`). -/
private theorem vl_sum_degree (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {A B : Finset V}
    (hAB : Disjoint A B)
    (hbip : ∀ u v, (edgeGraph E).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) :
    ∑ v ∈ A, (edgeGraph E).degree v = E.card := by
  simp_rw [vl_degree_eq E hE, Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.card_filter, Finset.card_eq_one]
  induction e using Sym2.ind with
  | h u w =>
    have huw : u ≠ w := fun h => hE _ he (by simp [h])
    have hadj : (edgeGraph E).Adj u w := by
      simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨he, huw⟩
    rcases hbip u w hadj with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
    · refine ⟨u, ?_⟩
      ext y
      simp only [mem_filter, Sym2.mem_iff, mem_singleton]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · rfl
        · exact absurd hwB (Finset.disjoint_left.mp hAB hy)
      · rintro rfl
        exact ⟨huA, Or.inl rfl⟩
    · refine ⟨w, ?_⟩
      ext y
      simp only [mem_filter, Sym2.mem_iff, mem_singleton]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · exact absurd huB (Finset.disjoint_left.mp hAB hy)
        · rfl
      · rintro rfl
        exact ⟨hwA, Or.inr rfl⟩

/-- The edge list of the graph of a loopless edge list is the list itself. -/
private lemma vl_edgeFinset_eq {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    (edgeGraph F).edgeFinset = F := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, edgeGraph, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  exact ⟨fun h => h.1, fun h => ⟨h, hF e h⟩⟩

/-- The empty edge list has marked volume zero. -/
private lemma vl_markedVol_empty (x : V → Bool) :
    markedVol (edgeGraph (∅ : Finset (Sym2 V))) univ x = 0 := by
  unfold markedVol
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [vl_degree_eq ∅ (by simp) v]
  simp

open Classical in
/-- The call on one piece. -/
private theorem vl_vr_piece_law (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hn : 2 ≤ Fintype.card V) (hd1 : 1 ≤ d)
    (hdn : d ≤ Fintype.card V) (hit : vrt (Fintype.card V) d < Real.sqrt (Fintype.card V * d))
    {ℓ : ℝ} (hℓ : vrt (Fintype.card V) d ^ 2 < ℓ) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset)
    (hFne : F.Nonempty) {dA dB : ℕ}
    (hpc : IsPiece (edgeGraph F) A B (partGamma (Fintype.card V)) dA dB) {j : ℕ} (hj1 : 1 ≤ j)
    (hjJ : j ≤ partCount (Fintype.card V)) {ε₁ : ℝ} (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    ∃ P : (V → Bool) → Option (Finset (Sym2 V)) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (vrQ (Fintype.card V) d ε₁) P ∧
      (∀ x E', P x (some E') ≠ 0 → E' ⊆ F) ∧
      (∀ x, HasCollision (edgeGraph F) x →
        1 - ε₁ ≤ P x none + ∑ E', if HasCollision (edgeGraph E') x then P x (some E') else 0) ∧
      ∀ x, ¬ HasCollision G x → (markedVol (edgeGraph F) univ x : ℝ) ≤ ℓ →
        1 - ε₁ ≤ ∑ E', if (markedVol (edgeGraph E') univ x : ℝ) ≤ ℓ / (4 * j) then P x (some E')
          else 0 := by
  have hFl : ∀ e ∈ F, ¬ e.IsDiag := fun e he =>
    SimpleGraph.not_isDiag_of_mem_edgeSet G (SimpleGraph.mem_edgeFinset.mp (hF he))
  have hle : edgeGraph F ≤ G := vr_edgeGraph_le hF
  have hbipF : ∀ u v, (edgeGraph F).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A :=
    fun u v h => hbip u v (hle h)
  have hEF : (edgeGraph F).edgeFinset = F := vl_edgeFinset_eq hFl
  have ht0 : 0 < vrt (Fintype.card V) d :=
    lt_of_lt_of_le one_pos (vr_sizes hn hd1).2.2.2.2.2.2.2.2
  have hℓ0 : 0 < ℓ := lt_of_le_of_lt (sq_nonneg _) hℓ
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
  by_cases hsmall : (F.card : ℝ) ≤ vrt (Fintype.card V) d ^ 2
  · -- few edges: the cover test, pushed forward to `Option`
    obtain ⟨P₀, hP₀, hpos, hneg⟩ := exists_coverTest (edgeGraph F) A
      (fun u v h => by rcases hbipF u v h with h' | h' <;> tauto) ⌊vrt (Fintype.card V) d ^ 2⌋₊
      hε0
    let g : Bool → Option (Finset (Sym2 V)) := fun b => if b then none else some ∅
    have hPr : Realizes (id : (V → Bool) → V → Bool) (vrQ (Fintype.card V) d ε₁)
        (fun x o => ∑ b ∈ univ.filter (fun b => g b = o), P₀ x b) :=
      vl_realizes_mono (hP₀.map g) (vr_cover_le hn hd1 (card_le_univ A) hε0 hε1)
    have hnone : ∀ x, ∑ b ∈ univ.filter (fun b => g b = none), P₀ x b = P₀ x true := by
      intro x
      rw [Finset.sum_filter, Fintype.sum_bool]
      simp [g]
    have hsome : ∀ x E', ∑ b ∈ univ.filter (fun b => g b = some E'), P₀ x b =
        if E' = ∅ then P₀ x false else 0 := by
      intro x E'
      rw [Finset.sum_filter, Fintype.sum_bool]
      by_cases hE' : E' = ∅ <;> simp [g, hE', eq_comm]
    refine ⟨_, hPr, fun x E' h => ?_, fun x hx => ?_, fun x hx _ => ?_⟩
    · rw [hsome] at h
      by_cases hE' : E' = ∅
      · rw [hE']
        exact empty_subset F
      · simp [hE'] at h
    · rw [hnone]
      have h0 : 0 ≤ ∑ E', if HasCollision (edgeGraph E') x then
          ∑ b ∈ univ.filter (fun b => g b = some E'), P₀ x b else 0 :=
        Finset.sum_nonneg fun E' _ => by
          split_ifs
          · exact hPr.nonneg x _
          · exact le_rfl
      linarith [hpos x hx]
    · have hvA : markedVol (edgeGraph F) A x ≤ ⌊vrt (Fintype.card V) d ^ 2⌋₊ := by
        refine Nat.le_floor (le_trans ?_ hsmall)
        rw [← vl_sum_degree F hFl hAB hbipF]
        exact_mod_cast Finset.sum_le_sum_of_subset (inter_subset_left)
      have h1 := hneg x ⟨fun hc => hx (hc.mono hle), hvA⟩
      have h2 : (markedVol (edgeGraph (∅ : Finset (Sym2 V))) univ x : ℝ) ≤ ℓ / (4 * j) := by
        rw [vl_markedVol_empty, Nat.cast_zero]
        exact div_nonneg hℓ0.le (by positivity)
      refine le_trans ?_ (Finset.single_le_sum (f := fun E' =>
        if (markedVol (edgeGraph E') univ x : ℝ) ≤ ℓ / (4 * j) then
          ∑ b ∈ univ.filter (fun b => g b = some E'), P₀ x b else 0) (fun E' _ => ?_)
        (mem_univ ∅))
      · simp only [h2, hsome, ↓reduceIte]
        simpa using h1
      · split_ifs
        · exact hPr.nonneg x _
        · exact le_rfl
  · -- many edges: Algorithm 9 with the parameters (4.4) on the `pieceSide`s
    have hm : vrt (Fintype.card V) d ^ 2 < F.card := lt_of_not_ge hsmall
    have hm1 : 1 ≤ F.card := card_pos.mpr hFne
    obtain ⟨⟨hmA, hAm⟩, ⟨hmB, hBm⟩, -, -⟩ :=
      piece_bounds hFl hAB hbipF hpc (fun _ => false) (ℓ := _) le_rfl
    have hpos1 : ∀ k l : ℕ, (F.card : ℝ) ≤ k * l → 1 ≤ k ∧ 1 ≤ l := by
      intro k l h
      have hR : (1 : ℝ) ≤ k * l := le_trans (by exact_mod_cast hm1) h
      have h' : 1 ≤ k * l := by exact_mod_cast hR
      exact ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h'),
        Nat.pos_of_ne_zero (by rintro rfl; simp at h')⟩
    obtain ⟨ha, hdA1⟩ := hpos1 _ _ hmA
    obtain ⟨hb, hdB1⟩ := hpos1 _ _ hmB
    have hdisj : Disjoint (pieceSide (edgeGraph F) A) (pieceSide (edgeGraph F) B) :=
      Finset.disjoint_filter_filter hAB
    have hab : (pieceSide (edgeGraph F) A).card + (pieceSide (edgeGraph F) B).card ≤
        Fintype.card V := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_univ _
    have hdA : dA ≤ d := by
      obtain ⟨v, -, hv⟩ := hpc.2.2.1
      rw [← hv]
      exact (SimpleGraph.degree_le_of_le hle).trans (hdeg v)
    have hdB : dB ≤ d := by
      obtain ⟨v, -, hv⟩ := hpc.2.2.2
      rw [← hv]
      exact (SimpleGraph.degree_le_of_le hle).trans (hdeg v)
    have hdegA : ∀ v ∈ pieceSide (edgeGraph F) A, (edgeGraph F).degree v ≤ dA := by
      intro v hv
      rw [pieceSide, mem_filter] at hv
      exact (hpc.1 v hv.1 hv.2).2
    have hdegB : ∀ v ∈ pieceSide (edgeGraph F) B, (edgeGraph F).degree v ≤ dB := by
      intro v hv
      rw [pieceSide, mem_filter] at hv
      exact (hpc.2.1 v hv.1 hv.2).2
    have hdeg0 : ∀ u v, (edgeGraph F).Adj u v → (edgeGraph F).degree u ≠ 0 := fun u v h =>
      Nat.pos_iff_ne_zero.mp ((SimpleGraph.degree_pos_iff_exists_adj _ _).mpr ⟨v, h⟩)
    have hbip' : ∀ u v, (edgeGraph F).Adj u v →
        u ∈ pieceSide (edgeGraph F) A ∧ v ∈ pieceSide (edgeGraph F) B ∨
          u ∈ pieceSide (edgeGraph F) B ∧ v ∈ pieceSide (edgeGraph F) A := by
      intro u v h
      have hu := hdeg0 u v h
      have hv := hdeg0 v u h.symm
      simp only [pieceSide, mem_filter]
      rcases hbipF u v h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨⟨h1, hu⟩, h2, hv⟩
      · exact Or.inr ⟨⟨h1, hu⟩, h2, hv⟩
    have haR : (0 : ℝ) < (pieceSide (edgeGraph F) A).card := by exact_mod_cast ha
    have hbR : (0 : ℝ) < (pieceSide (edgeGraph F) B).card := by exact_mod_cast hb
    have hmR : (0 : ℝ) < F.card := by exact_mod_cast hm1
    have hγ : (0 : ℝ) < partGamma (Fintype.card V) := by
      unfold partGamma
      positivity
    have hp : 0 < vrP (Fintype.card V) F.card ℓ :=
      lt_min one_pos (div_pos (mul_pos hγ hℓ0) hmR)
    have hθ : ∀ a : ℕ, (0 : ℝ) < a → 0 < vrTheta (Fintype.card V) d a F.card ℓ := fun a ha =>
      div_pos (mul_pos ha (Real.sqrt_pos.mpr hp)) ht0
    have hτ : ∀ a : ℕ, (0 : ℝ) < a → 0 < vrTau j a ℓ := fun a ha =>
      div_pos hℓ0 (mul_pos (mul_pos (by norm_num) hjR) ha)
    have hS : 0 < vrS (Fintype.card V) d := by
      have hnd : (0 : ℝ) < Fintype.card V * d := by
        have : 1 ≤ Fintype.card V * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact_mod_cast this
      exact div_pos (Real.rpow_pos_of_pos hnd _) (pow_pos ht0 3)
    have hsA : ∀ a b : ℕ, (0 : ℝ) < a → (0 : ℝ) < b → 0 < vrSA (Fintype.card V) d a b :=
      fun a b ha hb => mul_pos hS (Real.sqrt_pos.mpr (div_pos hb ha))
    have hδ : 0 < vrDelta (Fintype.card V) d (pieceSide (edgeGraph F) A).card
        (pieceSide (edgeGraph F) B).card j ℓ :=
      div_pos (mul_pos (mul_pos (by norm_num) hℓ0) (pow_pos ht0 2))
        (mul_pos (mul_pos (mul_pos (pow_pos hjR 2) (pow_pos hγ 2)) haR) hbR)
    obtain ⟨hvA, hvB⟩ := vr_var_le hn hd1 hdn hℓ hm ha hb hab hdA hdB hmA hmB hAm hBm hj1 hjJ
    obtain ⟨P, hPr, hsupp, hpos, hneg⟩ := exists_reduceVolume (edgeGraph F)
      (pieceSide (edgeGraph F) A) (pieceSide (edgeGraph F) B) hdisj hbip' hdA1 hdB1 hdegA hdegB
      hp.le (hθ _ haR) (hθ _ hbR) hδ (hτ _ haR) (hτ _ hbR) (hsA _ _ haR hbR) (hsA _ _ hbR haR)
      hvA hvB hε0
    rw [hEF] at hPr hsupp
    refine ⟨P, vl_realizes_mono hPr ?_, hsupp, hpos, fun x hx hvol => ?_⟩
    · exact vr_reduce_le hn hd1 hdn hit hℓ hm ha hb hab hdA1 hdB1 hdA hdB hmA hmB hAm hBm hj1 hjJ
        hε0 hε1
    · obtain ⟨-, -, hcA, hcB⟩ := piece_bounds hFl hAB hbipF hpc x hvol
      have hret := vr_retain_le hn hd1 hℓ hm ha hb hj1
      refine (hneg x (fun hc => hx (hc.mono hle)) hcA hcB).trans
        (Finset.sum_le_sum fun E' _ => ?_)
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans hret) h2
      · exact hPr.nonneg x _
      · exact le_rfl

open Classical in
/-- **The call on one piece** of a running round in the iterative branch: a piece
`F ⊆ E(G)` of the partition (Lemma C.2) is searched by the cover test (cover `A`, bound `⌊t²⌋`)
if it has at most `t²` edges, and otherwise reduced by Algorithm 9 with the parameters (4.4) on its
`pieceSide`s; padded to the uniform budget. Every returned list lies in `F`; a collision of `F` is
reported or kept, except with probability `ε₁`; on a negative input with `vol(F) ≤ ℓ`, except with
probability `ε₁`, the call returns a list of marked volume at most `ℓ/(4j)`. -/
private theorem vr_piece_law (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hn : 2 ≤ Fintype.card V) (hd1 : 1 ≤ d)
    (hdn : d ≤ Fintype.card V) (hit : vrt (Fintype.card V) d < Real.sqrt (Fintype.card V * d))
    {ℓ : ℝ} (hℓ : vrt (Fintype.card V) d ^ 2 < ℓ) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset)
    (hFne : F.Nonempty) {dA dB : ℕ}
    (hpc : IsPiece (edgeGraph F) A B (partGamma (Fintype.card V)) dA dB) {j : ℕ} (hj1 : 1 ≤ j)
    (hjJ : j ≤ partCount (Fintype.card V)) {ε₁ : ℝ} (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    ∃ P : (V → Bool) → Option (Finset (Sym2 V)) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (vrQ (Fintype.card V) d ε₁) P ∧
      (∀ x E', P x (some E') ≠ 0 → E' ⊆ F) ∧
      (∀ x, HasCollision (edgeGraph F) x →
        1 - ε₁ ≤ P x none + ∑ E', if HasCollision (edgeGraph E') x then P x (some E') else 0) ∧
      ∀ x, ¬ HasCollision G x → (markedVol (edgeGraph F) univ x : ℝ) ≤ ℓ →
        1 - ε₁ ≤ ∑ E', if (markedVol (edgeGraph E') univ x : ℝ) ≤ ℓ / (4 * j) then P x (some E')
          else 0 := by
  exact vl_vr_piece_law G A B hAB hbip hdeg hn hd1 hdn hit hℓ hF hFne hpc hj1 hjJ hε0 hε1

/-! ## Generic facts about realized laws -/

/-- A constant law on retained edge lists needs no queries. -/
private lemma vi_realizes_const (c : Option (Finset (Sym2 V))) :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ o => if o = c then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, constAlg V Bool c, fun x o => ?_⟩
  simp only [QAlg.prob, constAlg]
  simp [eq_comm]

/-- Enlarging an event on the support: if every outcome of positive mass in the event `p` lies
in `p'`, the mass of `p` is at most the mass of `p'`. -/
private lemma vi_sum_ite_mono {f : Finset (Sym2 V) → ℝ} (hf : ∀ E', 0 ≤ f E')
    (p p' : Finset (Sym2 V) → Prop) [DecidablePred p] [DecidablePred p']
    (h : ∀ E', f E' ≠ 0 → p E' → p' E') :
    ∑ E', (if p E' then f E' else 0) ≤ ∑ E', if p' E' then f E' else 0 := by
  refine sum_le_sum fun E' _ => ?_
  by_cases h0 : f E' = 0
  · simp [h0]
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h E' h0 h1) h2
    · exact hf E'
    · exact le_rfl

/-! ## Edge lists -/

/-- The graph of a list of edges of `G` has exactly that list as its edge list. -/
private lemma vi_edgeFinset_edgeGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) : (edgeGraph S).edgeFinset = S := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, edgeGraph, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Finset.mem_coe]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have h' := hS h
    rw [SimpleGraph.mem_edgeFinset] at h'
    exact G.not_isDiag_of_mem_edgeSet h'

/-- **The partition of the safe list**, indexed by `ℕ`: for every edge list `E`, the list
`E ∩ E(G)` splits into `j ≤ partCount n` nonempty pairwise disjoint pieces `Ep k` (`k < j`),
each a piece with degree bounds `dA k`, `dB k` (Lemma C.2 on `edgeGraph (E ∩ E(G))`). -/
private lemma vi_partition (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    (E : Finset (Sym2 V)) :
    ∃ (j : ℕ) (Ep : ℕ → Finset (Sym2 V)) (dA dB : ℕ → ℕ),
      j ≤ partCount (Fintype.card V) ∧ (∀ k < j, (Ep k).Nonempty) ∧
      (∀ k < j, ∀ l < j, k ≠ l → Disjoint (Ep k) (Ep l)) ∧
      (range j).biUnion Ep = E ∩ G.edgeFinset ∧
      ∀ k < j, IsPiece (edgeGraph (Ep k)) A B (partGamma (Fintype.card V)) (dA k) (dB k) := by
  have hS : E ∩ G.edgeFinset ⊆ G.edgeFinset := inter_subset_right
  have hle : edgeGraph (E ∩ G.edgeFinset) ≤ G := vr_edgeGraph_le hS
  obtain ⟨j, Ef, dA, dB, hjJ, hne, hdisj, hU, hpc⟩ :=
    exists_partition (edgeGraph (E ∩ G.edgeFinset)) A B hAB fun u v h => hbip u v (hle h)
  refine ⟨j, fun k => if h : k < j then Ef ⟨k, h⟩ else ∅,
    fun k => if h : k < j then dA ⟨k, h⟩ else 0, fun k => if h : k < j then dB ⟨k, h⟩ else 0,
    hjJ, fun k hk => ?_, fun k hk l hl hkl => ?_, ?_, fun k hk => ?_⟩
  · simpa [hk] using hne ⟨k, hk⟩
  · have hne' : (⟨k, hk⟩ : Fin j) ≠ ⟨l, hl⟩ := fun h => hkl (congrArg Fin.val h)
    simpa [hk, hl] using hdisj hne'
  · rw [← vi_edgeFinset_edgeGraph G hS, ← hU]
    ext e
    simp only [mem_biUnion, mem_range, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, he⟩
      exact ⟨⟨k, hk⟩, by simpa [hk] using he⟩
    · rintro ⟨i, he⟩
      exact ⟨i.1, i.2, by simpa [i.2] using he⟩
  · simpa [hk] using hpc ⟨k, hk⟩

/-! ## The calls -/

open Classical in
/-- **One piece call** with the uniform budget: if `t² < ℓ` and `F` is a nonempty piece of a list
of edges of `G` with `1 ≤ j ≤ partCount n`, the law has the guarantees of `vr_piece_law`;
otherwise it is the constant `some ∅`. -/
private lemma vi_piece (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hn : 2 ≤ Fintype.card V) (hd1 : 1 ≤ d)
    (hdn : d ≤ Fintype.card V) (hit : vrt (Fintype.card V) d < Real.sqrt (Fintype.card V * d))
    {ε₁ : ℝ} (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) (ℓ : ℝ) (F : Finset (Sym2 V)) (dA dB j : ℕ) :
    ∃ P : (V → Bool) → Option (Finset (Sym2 V)) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (vrQ (Fintype.card V) d ε₁) P ∧
      (vrt (Fintype.card V) d ^ 2 < ℓ → F ⊆ G.edgeFinset → F.Nonempty →
        IsPiece (edgeGraph F) A B (partGamma (Fintype.card V)) dA dB → 1 ≤ j →
        j ≤ partCount (Fintype.card V) →
        (∀ x E', P x (some E') ≠ 0 → E' ⊆ F) ∧
        (∀ x, HasCollision (edgeGraph F) x →
          1 - ε₁ ≤ P x none + ∑ E', if HasCollision (edgeGraph E') x then P x (some E') else 0) ∧
        ∀ x, ¬ HasCollision G x → (markedVol (edgeGraph F) univ x : ℝ) ≤ ℓ →
          1 - ε₁ ≤ ∑ E', if (markedVol (edgeGraph E') univ x : ℝ) ≤ ℓ / (4 * j) then P x (some E')
            else 0) := by
  by_cases h : vrt (Fintype.card V) d ^ 2 < ℓ ∧ F ⊆ G.edgeFinset ∧ F.Nonempty ∧
      IsPiece (edgeGraph F) A B (partGamma (Fintype.card V)) dA dB ∧ 1 ≤ j ∧
      j ≤ partCount (Fintype.card V)
  · obtain ⟨hℓ, hF, hFne, hpc, hj1, hjJ⟩ := h
    obtain ⟨P, hP, hrest⟩ :=
      vr_piece_law G A B hAB hbip hdeg hn hd1 hdn hit hℓ hF hFne hpc hj1 hjJ hε0 hε1
    exact ⟨P, hP, fun _ _ _ _ _ _ => hrest⟩
  · exact ⟨fun _ o => if o = some ∅ then 1 else 0,
      vl_realizes_mono (vi_realizes_const _) (Nat.zero_le _),
      fun hℓ hF hFne hpc hj1 hjJ => absurd ⟨hℓ, hF, hFne, hpc, hj1, hjJ⟩ h⟩

/-- **The final test** on the safe list of `E`: the cover test on `edgeGraph (E ∩ E(G))` with
cover `A`, bound `⌊t²⌋` and error `ε₁`, padded to the uniform budget. -/
private lemma vi_final (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hn : 2 ≤ Fintype.card V) (hd1 : 1 ≤ d) {ε₁ : ℝ} (hε0 : 0 < ε₁) (hε1 : ε₁ < 1)
    (E : Finset (Sym2 V)) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (vrQ (Fintype.card V) d ε₁) P ∧
      IsPromiseLaw P (HasCollision (edgeGraph (E ∩ G.edgeFinset)))
        (fun x => ¬ HasCollision (edgeGraph (E ∩ G.edgeFinset)) x ∧
          markedVol (edgeGraph (E ∩ G.edgeFinset)) A x ≤ ⌊vrt (Fintype.card V) d ^ 2⌋₊) ε₁ := by
  have hle : edgeGraph (E ∩ G.edgeFinset) ≤ G := vr_edgeGraph_le inter_subset_right
  have hU : ∀ u v, (edgeGraph (E ∩ G.edgeFinset)).Adj u v → u ∈ A ∨ v ∈ A := fun u v h => by
    rcases hbip u v (hle h) with h' | h'
    · exact Or.inl h'.1
    · exact Or.inr h'.2
  obtain ⟨P, hP, hlaw⟩ :=
    exists_coverTest (edgeGraph (E ∩ G.edgeFinset)) A hU ⌊vrt (Fintype.card V) d ^ 2⌋₊ hε0
  exact ⟨P, vl_realizes_mono hP (vr_cover_le hn hd1 (card_le_univ A) hε0 hε1), hlaw⟩

/-! ## The data of Algorithm 10 -/

open Classical in
/-- **The data of Algorithm 10** in the iterative branch (error `ε₁` per call), with the pieces
`Ep E k` of the safe list `E ∩ E(G)` and the guarantees used by the two compositions. -/
private lemma vi_data (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hn : 2 ≤ Fintype.card V) (hd1 : 1 ≤ d)
    (hdn : d ≤ Fintype.card V) (hit : vrt (Fintype.card V) d < Real.sqrt (Fintype.card V * d))
    {ε₁ : ℝ} (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    ∃ (Dt : VrData V) (Ep : Finset (Sym2 V) → ℕ → Finset (Sym2 V)),
      Dt.R = vrRounds (Fintype.card V) ∧ Dt.J = partCount (Fintype.card V) ∧
      Dt.q = vrQ (Fintype.card V) d ε₁ ∧ Dt.qF = vrQ (Fintype.card V) d ε₁ ∧
      (∀ r, Dt.run r = true ↔ vrt (Fintype.card V) d ^ 2 < vrEll (Fintype.card V) d r) ∧
      (∀ r E, (range (Dt.j r E)).biUnion (Ep E) = E ∩ G.edgeFinset) ∧
      (∀ r E, ∀ k < Dt.j r E, ∀ l < Dt.j r E, k ≠ l → Disjoint (Ep E k) (Ep E l)) ∧
      (∀ r E k, Dt.run r = true → k < Dt.j r E → ∀ x E', Dt.P r E k x (some E') ≠ 0 →
        E' ⊆ Ep E k) ∧
      (∀ r E k, Dt.run r = true → k < Dt.j r E → ∀ x, HasCollision (edgeGraph (Ep E k)) x →
        1 - ε₁ ≤ Dt.P r E k x none +
          ∑ E', if HasCollision (edgeGraph E') x then Dt.P r E k x (some E') else 0) ∧
      (∀ r E k, Dt.run r = true → k < Dt.j r E → ∀ x, ¬ HasCollision G x →
        (markedVol (edgeGraph (Ep E k)) univ x : ℝ) ≤ vrEll (Fintype.card V) d r →
        1 - ε₁ ≤ ∑ E', if (markedVol (edgeGraph E') univ x : ℝ) ≤
          vrEll (Fintype.card V) d r / (4 * Dt.j r E) then Dt.P r E k x (some E') else 0) ∧
      (∀ E x, HasCollision (edgeGraph (E ∩ G.edgeFinset)) x → 1 - ε₁ ≤ Dt.F E x true) ∧
      (∀ E x, ¬ HasCollision (edgeGraph (E ∩ G.edgeFinset)) x →
        markedVol (edgeGraph (E ∩ G.edgeFinset)) A x ≤ ⌊vrt (Fintype.card V) d ^ 2⌋₊ →
        1 - ε₁ ≤ Dt.F E x false) := by
  choose jf Ep dA dB hjJ hne hdisj hU hpc using vi_partition G A B hAB hbip
  have hsub : ∀ E, ∀ k < jf E, Ep E k ⊆ G.edgeFinset := fun E k hk e he => by
    have he' : e ∈ (range (jf E)).biUnion (Ep E) := mem_biUnion.2 ⟨k, mem_range.2 hk, he⟩
    rw [hU E] at he'
    exact (mem_inter.1 he').2
  choose Pc hPc hPcp using fun r E k => vi_piece G A B hAB hbip hdeg hn hd1 hdn hit hε0 hε1
    (vrEll (Fintype.card V) d r) (Ep E k) (dA E k) (dB E k) (jf E)
  choose Ft hFt hFtl using fun E => vi_final G A B hbip (d := d) hn hd1 hε0 hε1 E
  have hp : ∀ r E k, vrt (Fintype.card V) d ^ 2 < vrEll (Fintype.card V) d r → k < jf E → _ :=
    fun r E k hr hk => hPcp r E k hr (hsub E k hk) (hne E k hk) (hpc E k hk) (by omega) (hjJ E)
  refine ⟨⟨vrRounds (Fintype.card V),
    fun r => decide (vrt (Fintype.card V) d ^ 2 < vrEll (Fintype.card V) d r),
    partCount (Fintype.card V), fun _ E => jf E, fun _ E => hjJ E, vrQ (Fintype.card V) d ε₁,
    Pc, hPc, vrQ (Fintype.card V) d ε₁, Ft, hFt⟩, Ep, rfl, rfl, rfl, rfl, fun r => by simp,
    fun _ E => hU E, fun _ E => hdisj E, fun r E k hr hk => (hp r E k (by simpa using hr) hk).1,
    fun r E k hr hk => (hp r E k (by simpa using hr) hk).2.1,
    fun r E k hr hk => (hp r E k (by simpa using hr) hk).2.2,
    fun E x h => (hFtl E).1 x h, fun E x h1 h2 => (hFtl E).2 x ⟨h1, h2⟩⟩

/-! ## The compositions -/

/-- **A piece call on a positive input**: a realized law supported on sublists of `F` that
reports or keeps a collision of `F` reports or returns a sublist `E' ⊆ F` that keeps a collision
of `F`, except with probability `e`. -/
private lemma vi_pos_call {q : ℕ} {P : (V → Bool) → Option (Finset (Sym2 V)) → ℝ}
    (hP : Realizes (id : (V → Bool) → V → Bool) q P) {F : Finset (Sym2 V)} (x : V → Bool) {e : ℝ}
    (he : 0 ≤ e) (hsupp : ∀ E', P x (some E') ≠ 0 → E' ⊆ F)
    (hpos : HasCollision (edgeGraph F) x →
      1 - e ≤ P x none + ∑ E', if HasCollision (edgeGraph E') x then P x (some E') else 0)
    [DecidablePred fun E' : Finset (Sym2 V) => E' ⊆ F ∧
      (HasCollision (edgeGraph F) x → HasCollision (edgeGraph E') x)] :
    1 - e ≤ P x none + ∑ E', if E' ⊆ F ∧
      (HasCollision (edgeGraph F) x → HasCollision (edgeGraph E') x) then P x (some E') else 0 := by
  by_cases hc : HasCollision (edgeGraph F) x
  · exact (hpos hc).trans (add_le_add le_rfl (vi_sum_ite_mono (fun _ => hP.nonneg x _) _ _
      fun E' h0 hE' => ⟨hsupp E' h0, fun _ => hE'⟩))
  · have htot := vp_sum_eq_one hP x
    rw [Fintype.sum_option] at htot
    have hs : (∑ E', if E' ⊆ F ∧
        (HasCollision (edgeGraph F) x → HasCollision (edgeGraph E') x) then P x (some E') else 0)
        = ∑ E', P x (some E') := by
      refine sum_congr rfl fun E' _ => ?_
      by_cases h0 : P x (some E') = 0
      · simp [h0]
      · have hg : E' ⊆ F ∧ (HasCollision (edgeGraph F) x → HasCollision (edgeGraph E') x) :=
          ⟨hsupp E' h0, fun h => absurd h hc⟩
        exact ite_eq_left_iff.2 fun h => absurd hg h
    rw [hs]
    linarith

/-- **A piece call on a negative input**: a law supported on sublists of `F` that returns a list
of marked volume at most `β` except with probability `e` returns a sublist `E' ⊆ F` of marked
volume at most `β`, except with probability `e`. -/
private lemma vi_neg_call {P : (V → Bool) → Option (Finset (Sym2 V)) → ℝ}
    {F : Finset (Sym2 V)} (x : V → Bool) {e β : ℝ} (hnn : ∀ o, 0 ≤ P x o)
    (hsupp : ∀ E', P x (some E') ≠ 0 → E' ⊆ F)
    (hneg : 1 - e ≤
      ∑ E', if (markedVol (edgeGraph E') univ x : ℝ) ≤ β then P x (some E') else 0)
    [DecidablePred fun E' : Finset (Sym2 V) =>
      E' ⊆ F ∧ (markedVol (edgeGraph E') univ x : ℝ) ≤ β] :
    1 - e ≤ ∑ E', if E' ⊆ F ∧ (markedVol (edgeGraph E') univ x : ℝ) ≤ β then P x (some E')
      else 0 :=
  hneg.trans (vi_sum_ite_mono (fun _ => hnn _) _ _ fun E' h0 hE' => ⟨hsupp E' h0, hE'⟩)

/-- The declared bounds halve: `ℓ_{r+1} = ℓ_r / 2`. -/
private lemma vi_ell_succ (n d r : ℕ) : vrEll n d (r + 1) = vrEll n d r / 2 := by
  unfold vrEll
  rw [pow_succ, div_div]

/-- `j` lists of marked volume at most `ℓ/(4j)` have total marked volume at most `ℓ/2`. -/
private lemma vi_sum_quarter (j : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : (j : ℝ) * (ℓ / (4 * j)) ≤ ℓ / 2 := by
  rcases Nat.eq_zero_or_pos j with h | h
  · rw [h, Nat.cast_zero, zero_mul]
    positivity
  · have hj : (j : ℝ) ≠ 0 := by positivity
    rw [show (j : ℝ) * (ℓ / (4 * j)) = ℓ / 4 by field_simp]
    linarith

/-! ## The iterative branch -/

/-- **The iterative branch** of Algorithm 10: for `n ≥ 2`, `1 ≤ d ≤ n`,
`t < √(nd)` and `0 < ε < 1`, one algorithm with `N` calls of the uniform budget at error `ε/N`
decides graph collision with error `ε`. -/
private theorem vi_vr_iterative (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hn : 2 ≤ Fintype.card V) (hd1 : 1 ≤ d)
    (hdn : d ≤ Fintype.card V) (hit : vrt (Fintype.card V) d < Real.sqrt (Fintype.card V * d))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (vrCalls (Fintype.card V) * vrQ (Fintype.card V) d (ε / vrCalls (Fintype.card V))) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ε := by
  classical
  have hN1 : (1 : ℝ) ≤ vrCalls (Fintype.card V) := by
    exact_mod_cast Nat.le_add_left 1 _
  have hε₁0 : 0 < ε / vrCalls (Fintype.card V) := div_pos hε0 (by linarith)
  have hε₁1 : ε / vrCalls (Fintype.card V) < 1 := (div_le_self hε0.le hN1).trans_lt hε1
  have hNε : ((vrRounds (Fintype.card V) : ℝ) * partCount (Fintype.card V) + 1) *
      (ε / vrCalls (Fintype.card V)) = ε := by
    have hc : ((vrRounds (Fintype.card V) : ℝ) * partCount (Fintype.card V) + 1) =
        vrCalls (Fintype.card V) := by
      push_cast [vrCalls]
      ring
    rw [hc]
    field_simp
  obtain ⟨Dt, Ep, hR, hJ, hq, hqF, hrun, hU, hdisj, hsupp, hpos, hneg, hFpos, hFneg⟩ :=
    vi_data G A B hAB hbip hdeg hn hd1 hdn hit hε₁0 hε₁1
  have hpsub : ∀ r E, ∀ k < Dt.j r E, Ep E k ⊆ E ∩ G.edgeFinset := fun r E k hk => by
    rw [← hU r E]
    exact subset_biUnion_of_mem _ (mem_range.2 hk)
  refine ⟨fun x b => (vrProg Dt G.edgeFinset).law x b,
    vl_realizes_mono (vrProg Dt G.edgeFinset).realizes ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine (vr_budget Dt G.edgeFinset).trans (le_of_eq ?_)
    rw [hR, hJ, hq, hqF, vrCalls]
    ring
  · change 1 - ε ≤ (vrProg Dt G.edgeFinset).law x true
    rw [← hNε, ← hR, ← hJ]
    refine vr_pos Dt x (fun E => HasCollision (edgeGraph (E ∩ G.edgeFinset)) x)
      (fun _ E k E' => E' ⊆ Ep E k ∧
        (HasCollision (edgeGraph (Ep E k)) x → HasCollision (edgeGraph E') x))
      hε₁0.le (fun r E k hr hk _ => vi_pos_call (Dt.hP r E k) x hε₁0.le (hsupp r E k hr hk x)
        (hpos r E k hr hk x)) (fun r E Es _ hK hG => ?_) (fun E hK => hFpos E x hK)
      G.edgeFinset ?_
    · rw [← hU r E] at hK
      obtain ⟨k, hk, hck⟩ := (vr_hc_union _ _ x).1 hK
      refine HasCollision.mono (vr_edgeGraph_mono fun e he => ?_) ((hG k hk).2 hck)
      exact mem_inter.2 ⟨mem_biUnion.2 ⟨k, mem_range.2 hk, he⟩,
        (mem_inter.1 (hpsub r E k hk ((hG k hk).1 he))).2⟩
    · rw [inter_self, vr_hc_edgeGraph]
      exact hx
  · change 1 - ε ≤ (vrProg Dt G.edgeFinset).law x false
    rw [← hNε, ← hR, ← hJ]
    refine vr_neg Dt x
      (fun r E => (markedVol (edgeGraph (E ∩ G.edgeFinset)) univ x : ℝ) ≤
        max (vrEll (Fintype.card V) d r) (vrt (Fintype.card V) d ^ 2))
      (fun r E k E' => E' ⊆ Ep E k ∧
        (markedVol (edgeGraph E') univ x : ℝ) ≤ vrEll (Fintype.card V) d r / (4 * Dt.j r E))
      hε₁0.le (fun r E k hr hk hI => ?_) (fun r E Es _ _ hG => ?_) (fun r E hr hI => ?_)
      (fun E hI => ?_) G.edgeFinset ?_
    · have hℓ := (hrun r).1 hr
      have hpiece : (markedVol (edgeGraph (Ep E k)) univ x : ℝ) ≤ vrEll (Fintype.card V) d r := by
        refine le_trans ?_ (hI.trans (max_eq_left hℓ.le).le)
        exact_mod_cast vr_markedVol_mono (vr_edgeGraph_mono (hpsub r E k hk)) univ x
      exact vi_neg_call x ((Dt.hP r E k).nonneg x) (hsupp r E k hr hk x)
        (hneg r E k hr hk x hx hpiece)
    · have hUs : (range (Dt.j r E)).biUnion Es ⊆ G.edgeFinset := fun e he => by
        obtain ⟨k, hk, he⟩ := mem_biUnion.1 he
        exact (mem_inter.1 (hpsub r E k (mem_range.1 hk) ((hG k (mem_range.1 hk)).1 he))).2
      have hd : ∀ k < Dt.j r E, ∀ l < Dt.j r E, k ≠ l → Disjoint (Es k) (Es l) :=
        fun k hk l hl hkl => Disjoint.mono (hG k hk).1 (hG l hl).1 (hdisj r E k hk l hl hkl)
      have hℓ0 : 0 ≤ vrEll (Fintype.card V) d r := by
        unfold vrEll
        positivity
      rw [inter_eq_left.2 hUs, vr_markedVol_union _ Es hd univ x, Nat.cast_sum]
      calc ∑ k ∈ range (Dt.j r E), (markedVol (edgeGraph (Es k)) univ x : ℝ)
          ≤ ∑ k ∈ range (Dt.j r E), vrEll (Fintype.card V) d r / (4 * Dt.j r E) :=
            sum_le_sum fun k hk => (hG k (mem_range.1 hk)).2
        _ = (Dt.j r E : ℝ) * (vrEll (Fintype.card V) d r / (4 * Dt.j r E)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ vrEll (Fintype.card V) d r / 2 := vi_sum_quarter _ hℓ0
        _ ≤ _ := by
            rw [vi_ell_succ]
            exact le_max_left _ _
    · have hℓ : vrEll (Fintype.card V) d r ≤ vrt (Fintype.card V) d ^ 2 := by
        by_contra h
        have h' := (hrun r).2 (not_le.1 h)
        rw [hr] at h'
        exact Bool.false_ne_true h'
      exact le_max_of_le_right (hI.trans (max_le hℓ le_rfl))
    · rw [hR] at hI
      have hI' := hI.trans (max_le (vr_rounds_end hn hd1 hdn) le_rfl)
      refine hFneg E x (fun h => hx (h.mono (vr_edgeGraph_le inter_subset_right)))
        (Nat.le_floor ?_)
      exact le_trans (by exact_mod_cast vr_markedVol_subset _ (subset_univ A) x) hI'
    · rw [inter_self, vr_markedVol_edgeGraph]
      refine le_max_of_le_left ((vr_markedVol_le G hdeg univ x).trans ?_)
      simp [vrEll]

/-- **The iterative branch** of Algorithm 10: for `n ≥ 2`, `1 ≤ d ≤ n`,
`t < √(nd)` and `0 < ε < 1`, one algorithm with `N` calls of the uniform budget at error `ε/N`
decides graph collision with error `ε`. -/
private theorem vr_iterative (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hn : 2 ≤ Fintype.card V) (hd1 : 1 ≤ d)
    (hdn : d ≤ Fintype.card V) (hit : vrt (Fintype.card V) d < Real.sqrt (Fintype.card V * d))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (vrCalls (Fintype.card V) * vrQ (Fintype.card V) d (ε / vrCalls (Fintype.card V))) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ε := by
  exact vi_vr_iterative G A B hAB hbip hdeg hn hd1 hdn hit hε0 hε1

/-! ## Realized laws -/

/-- A constant Boolean law needs no queries (a copy of `ba_realizes_const`). -/
private lemma vg_realizes_const (c : Bool) :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ o => if o = c then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, constAlg V Bool c, fun x o => ?_⟩
  simp only [QAlg.prob, constAlg]
  simp [eq_comm]

/-! ## The low-degree algorithm -/

/-- **Iterated volume reduction** [CGKLPZ26, Lemma 4.8 and Algorithm 10]: for a known bipartite
graph with disjoint sides `A`, `B` and maximum degree at most `d`, one algorithm with
`lowDegBudget n d ε` queries accepts every positive input and rejects every negative input, each
with probability at least `1 − ε`. -/
private theorem vg_exists_lowDegree (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (lowDegBudget (Fintype.card V) d ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ε := by
  -- an error of at least one: a constant law
  by_cases hε1 : 1 ≤ ε
  · refine ⟨_, vl_realizes_mono (vg_realizes_const true) (Nat.zero_le _), fun x _ => ?_,
      fun x _ => ?_⟩
    · simp only [ite_true]
      linarith
    · simp only [Bool.false_eq_true, ite_false]
      linarith
  push Not at hε1
  -- no edge: no input is positive, reject
  by_cases hE : ∃ u v, G.Adj u v
  swap
  · refine ⟨_, vl_realizes_mono (vg_realizes_const false) (Nat.zero_le _), fun x hx => ?_,
      fun x _ => ?_⟩
    · obtain ⟨u, v, huv, -, -⟩ := hx
      exact absurd ⟨u, v, huv⟩ hE
    · simp only [ite_true]
      linarith
  obtain ⟨u, v, huv⟩ := hE
  -- clamp the degree bound to `n`
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, G.ne_of_adj huv⟩
  have hd1 : 1 ≤ d := le_trans ((G.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩) (hdeg u)
  have hdeg' : ∀ w, G.degree w ≤ min d (Fintype.card V) :=
    fun w => le_min (hdeg w) (G.degree_lt_card_verts w).le
  have hd1' : 1 ≤ min d (Fintype.card V) := le_min hd1 (by omega)
  have hdn' : min d (Fintype.card V) ≤ Fintype.card V := min_le_right _ _
  have hmono : lowDegBudget (Fintype.card V) (min d (Fintype.card V)) ε ≤
      lowDegBudget (Fintype.card V) d ε := vr_lowDeg_mono (min_le_left _ _) hε0 hε1
  by_cases hit : vrt (Fintype.card V) (min d (Fintype.card V)) <
      Real.sqrt (Fintype.card V * (min d (Fintype.card V) : ℕ))
  · -- the iterative branch
    obtain ⟨P, hP, hPl⟩ := vr_iterative G A B hAB hbip hdeg' hn hd1' hdn' hit hε0 hε1
    exact ⟨P, vl_realizes_mono hP ((vr_total_le hn hd1' hdn' hit hε0 hε1).trans hmono), hPl⟩
  · -- the direct branch: one cover test with cover `A` and bound `n d'`
    push Not at hit
    have hU : ∀ a b, G.Adj a b → a ∈ A ∨ b ∈ A := fun a b hab => by
      rcases hbip a b hab with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    obtain ⟨P, hP, hpos, hneg⟩ :=
      exists_coverTest G A hU (Fintype.card V * min d (Fintype.card V)) hε0
    refine ⟨P, vl_realizes_mono hP
      ((vr_direct_le hn hd1' (Finset.card_le_univ A) hit hε0 hε1).trans hmono), hpos,
      fun x hx => hneg x ⟨hx, ?_⟩⟩
    exact_mod_cast vr_markedVol_le G hdeg' A x

/-- **Iterated volume reduction** [CGKLPZ26, Lemma 4.8 and Algorithm 10]: for a known bipartite
graph with disjoint sides `A`, `B` and maximum degree at most `d`, one algorithm with
`lowDegBudget n d ε` queries accepts every positive input and rejects every negative input, each
with probability at least `1 − ε`. -/
theorem exists_lowDegree (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (lowDegBudget (Fintype.card V) d ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ε := by
  exact vg_exists_lowDegree G A B hAB hbip hdeg hε0

end QuantumQueryProblems.GraphCollision.Upper
