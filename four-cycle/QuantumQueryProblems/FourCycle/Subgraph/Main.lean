import QuantumQueryProblems.FourCycle.Subgraph.Parameters
import QuantumQueryProblems.FourCycle.Subgraph.Transport

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option exponentiation.threshold 1100

/-!
# Subgraph detection: the quadratic endpoints for `K₂,₃` and `K₃,₃`

Milestone S5 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, the endpoints: the first
quadratic-interpolation endpoints beyond `C₄`, `Ω(N^{11/10})` for `K₂,₃` and `Ω(N^{9/8})` for
`K₃,₃`, both at degree `d = 2`
(the exponents `expo K23 2 = 11/10` and `expo K33 2 = 9/8` of `Subgraph.Patterns`). Each is a
two-sided bounded-error **decision** bound with explicit constants, in the four forms of section
2.3 of the plan: the algorithm outputs a bit, which must be `answer H G` (`true` iff `G` contains
a copy of `H`, extra edges allowed) with probability at least `2/3` on every input of the domain,
on any finite workspace.

* `k23_unique_bipartite_detection_lower`: the input is the cross-edge bits
  `x : Fin (N / 2) × Fin (N - N / 2) → Bool` of a graph on two publicly known parts
  (`bipGraph x`), promised to contain at most one copy of `K₂,₃`, copies counted by distinct image
  edge sets (`PromisedCopies`); every XOR decider makes `t ≥ N^{11/10}/10¹⁹` queries for
  `N ≥ 10¹¹⁰`.
* `k23_detection_lower`: the input is an arbitrary graph on `Fin N`, read through `Lower.adjRead`
  on `Sym2 (Fin N)`: `t ≥ N^{11/10}/10¹⁹` for `N ≥ 10¹¹⁰`.
* `k23_detection_lower_std`: the same with the value oracle (`ComputesWithErrorOn`):
  `t ≥ N^{11/10}/(2·10¹⁹)`.
* `k23_detection_lower_plain`: the standard model (`PAlg`, `PlainComputesWithErrorOn`) on the
  pairs of distinct vertices (`Plain.OffDiag N`, read by `Plain.offRead`): `t ≥ N^{11/10}/10¹⁹`.
* `k33_…`: the same four forms for `K₃,₃` with `t ≥ N^{9/8}/10²¹` (value oracle
  `N^{9/8}/(2·10²¹)`) for `N ≥ 10⁵⁰`.
* `c4_detection_lower`, `c4_detection_lower_std`, `c4_detection_lower_plain`: the other three forms
  for `C₄ = cycleGraph 4` (`N^{13/12}/10¹²`, value oracle `N^{13/12}/(2·10¹²)`, `N ≥ 10²⁰`),
  from S0's restatement
  `c4_unique_bipartite_detection_lower` of Ta's bound (`Subgraph.Transport`). No new `C₄` proof is
  made; the four `C₄` forms are those of `Quadratic.Main` in the vocabulary of this track.

`k23_bipLowerBound` and `k33_bipLowerBound` state the promised public-bipartition bound as S0's
`BipLowerBound`, from which the other forms are derived (`Subgraph.Transport`); the other derived
forms of `BipLowerBound` (`std`, `plain`, `plain_offDiag`) apply to them as well. Yes and no
inputs exist in every form above `N₀` (`exists_yes_no`, for `N ≥ 2v`). The laws, the planted copy,
the host and the analytic hypotheses of S1–S4 do not appear in the statements.

## Proof

1. *The square instance* (`Subgraph.Parameters`, `promised_square_bound_quad`): on
   `PromisedCopies H n n`, `(3/2)·2^{−v} ≤ (192(v + 2)t + v²) √K_H/(κ n^r)` under
   `InterpHyp H 2`, a proper 2-colouring of `H` and `QuadParams H κ γ n`. The parameters
   (`quadParams_K23`, `quadParams_K33`):
   | Pattern | `v` | `m` | `θ` | `γ` | `κ` | `r` | size `n ≥` |
   | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
   | `K₂,₃` | 5 | 6 | `3/5` | `1/5` | `1/100` | `11/10` | `2³⁶⁴` |
   | `K₃,₃` | 6 | 9 | `1/2` | `1/2` | `1/250` | `9/8` | `2¹⁶⁵` |

   The gaps are those of the plan's table (the least slack of strict 2-balance, from `InterpHyp`
   and integrality: `overlapGap_K23`, `overlapGap_K33`). The planting bound is
   `2¹² 5⁵ κ⁴ = 0.128 ≤ 1`, resp. `2¹⁶ 6⁶ κ⁴ ≈ 0.783 ≤ 1`, and the moment constant
   `m² 2^{m+v} κ⁴ ≤ 10⁻³`. The size is set by the moment threshold of S2 at the tail `n^{−8}`:
   `(55⌈log₂ n⌉)⁵ ≤ n^{1/5}`, i.e. `(55k)^{25} ≤ n` at `k = ⌈log₂ n⌉`, which holds from
   `k = 364` on (`(55·364)^{25} ≈ 2^{357} ≤ 2^{363}`, and `(k + 1)^{25} ≤ 2k^{25}` for `k ≥ 50`:
   `pow_mul_clog_le`); resp. `(66⌈log₂ n⌉)⁶ ≤ n^{1/2}` from `k = 165` on. The degree threshold
   `9 log n + log 4 ≤ np = (κ n^{(1−θ)/4})⁴` holds with a wide margin (`degree_threshold`:
   `n^{1/10} ≥ 2³⁶`, resp. `n^{1/8} ≥ 2²⁰`).
2. *The constants*: `K_H = squareConst H = (3·10⁷ + 10⁹v⁴) 2^m 2^v v⁶ · 2^v v!` is
   `≈ 7.68·10²²` for `K₂,₃` and `≈ 9.13·10²⁵` for `K₃,₃`, so `√K_H ≤ 3·10¹¹`, resp. `≤ 10¹³`
   (`sqrt_squareConst_K23_le`, `sqrt_squareConst_K33_le`).
3. *The public bipartition* (`k23_bipLowerBound`): with `n = ⌊N/2⌋`, the decider restricted along
   `padIdx` decides the square instance (`BipLowerBound.of_square`, which needs `H` without
   isolated vertices). Then `N ≤ 3n` and `3^r ≤ 7/2`, and since `n^r ≥ n` is large the verifier
   cost `v²` forces `t ≥ 1` and is absorbed:
   `N^r ≤ (7/2)(192(v + 2) + v²) √K_H/((3/2) 2^{−v} κ) · t`
   (`endpoint_arith`). For `K₂,₃` the slope is `(7/2)·1369·3·10¹¹·6400/3 ≈ 3.07·10¹⁸ ≤ 10¹⁹`;
   for `K₃,₃` it is `(7/2)·1572·10¹³·32000/3 ≈ 5.87·10²⁰ ≤ 10²¹`.
4. *The derived forms*: `BipLowerBound.detection`, `.detection_std` and `.detection_plain`.

**The numerals** (Decision S-D3: the proposals of section 2.3, `N₀ = 10³⁰⁰` and `C = 10⁶⁰`, were
working values, fixed when each endpoint lands). They are fixed here at the values the proof
gives: `N₀ = 10¹¹⁰`, `C = 10¹⁹` for `K₂,₃` and `N₀ = 10⁵⁰`, `C = 10²¹` for `K₃,₃`; the proposed
ones follow from them (a larger `N₀` and a larger `C` weaken the statements).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open QuantumQueryProblems.FourCycle.Plain (OffDiag offRead)

/-! ## Arithmetic of the endpoints -/

section Arith

/-- `3^{p/q} ≤ 7/2` from `3^p ≤ (7/2)^q`. -/
theorem three_rpow_le {p q : ℕ} (hq : 0 < q) (h : (3 : ℝ) ^ p ≤ (7 / 2) ^ q) :
    (3 : ℝ) ^ ((p : ℝ) / q) ≤ 7 / 2 := by
  have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ ((p : ℝ) / q) := Real.rpow_nonneg (by norm_num) _
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpow : ((3 : ℝ) ^ ((p : ℝ) / q)) ^ q = 3 ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq',
      Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ h0 (by norm_num) hq.ne', hpow]
  exact h

/-- **From the square bound to the numerals.** If `a ≤ (bt + c)·S/(κE)` (the square bound with
`E = n^r`), `cS < aκE` (the verifier cost is small), `Y ≤ (7/2)E` (`Y = N^r`, `N ≤ 3n`) and the
slope `(7/2)(b + c)S ≤ aκC`, then `Y/C ≤ t`: `t ≥ 1`, so `bt + c ≤ (b + c)t`. -/
theorem endpoint_arith {a b c S κ E Y C : ℝ} {t : ℕ} (ha : 0 < a) (hc : 0 ≤ c) (hS : 0 ≤ S)
    (hκ : 0 < κ) (hE : 0 < E) (hC : 0 < C) (hkey : a ≤ (b * t + c) * (S / (κ * E)))
    (hbig : c * S < a * κ * E) (hY : Y ≤ 7 / 2 * E) (hslope : 7 / 2 * (b + c) * S ≤ a * κ * C) :
    Y / C ≤ t := by
  have hκE : 0 < κ * E := mul_pos hκ hE
  have h1 : a * κ * E ≤ (b * t + c) * S := by
    rw [mul_div_assoc', le_div_iff₀ hκE] at hkey
    linarith
  have ht : (1 : ℝ) ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, mul_zero, zero_add] at h1
      linarith
    · exact_mod_cast h0
  have h2 : (b * t + c) * S ≤ (b + c) * S * t := by
    have : b * t + c ≤ (b + c) * t := by nlinarith
    nlinarith
  have h3 : a * κ * Y ≤ a * κ * (C * t) := by
    have haκ : 0 < a * κ := mul_pos ha hκ
    calc a * κ * Y ≤ a * κ * (7 / 2 * E) := mul_le_mul_of_nonneg_left hY haκ.le
      _ = 7 / 2 * (a * κ * E) := by ring
      _ ≤ 7 / 2 * ((b + c) * S * t) := by linarith
      _ = 7 / 2 * (b + c) * S * t := by ring
      _ ≤ a * κ * C * t := mul_le_mul_of_nonneg_right hslope (by linarith)
      _ = a * κ * (C * t) := by ring
  have h4 : Y ≤ C * t := le_of_mul_le_mul_left h3 (mul_pos ha hκ)
  rw [div_le_iff₀ hC]
  linarith

/-- `N^r ≤ (7/2) ⌊N/2⌋^r` for `N ≥ 2`, `r = p/q ≥ 0` with `3^p ≤ (7/2)^q`. -/
theorem rpow_le_half {N p q : ℕ} (hN : 2 ≤ N) (hq : 0 < q) (h : (3 : ℝ) ^ p ≤ (7 / 2) ^ q) :
    (N : ℝ) ^ ((p : ℝ) / q) ≤ 7 / 2 * ((N / 2 : ℕ) : ℝ) ^ ((p : ℝ) / q) := by
  have h3 : N ≤ 3 * (N / 2) := by omega
  have h3' : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast h3
  have hr : 0 ≤ (p : ℝ) / q := by positivity
  calc (N : ℝ) ^ ((p : ℝ) / q) ≤ (3 * ((N / 2 : ℕ) : ℝ)) ^ ((p : ℝ) / q) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h3' hr
    _ = (3 : ℝ) ^ ((p : ℝ) / q) * ((N / 2 : ℕ) : ℝ) ^ ((p : ℝ) / q) :=
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 7 / 2 * ((N / 2 : ℕ) : ℝ) ^ ((p : ℝ) / q) :=
        mul_le_mul_of_nonneg_right (three_rpow_le hq h) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Arith

/-! ## `K₂,₃` -/

section K23

theorem card_K23 : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by simp

/-- `θ = (5 − 2)/(6 − 1) = 3/5` for `K₂,₃`. -/
theorem thetaS_K23 : thetaS K23 = 3 / 5 := by
  unfold thetaS
  rw [card_K23, card_edgeFinset_K23]
  norm_num

/-- **The overlap gap of `K₂,₃`** at `θ = 3/5`: `γ = 1/5`, the gap `γ_H` of the plan's table.
Strict 2-balance gives `3ℓ + 7 < 5a` for a proper edge set with `ℓ ≥ 2` edges and `a`
endpoints, hence `3ℓ + 8 ≤ 5a`, which is `(5 − a) + 1/5 ≤ (3/5)(6 − ℓ)`. -/
theorem overlapGap_K23 : OverlapGap K23 (thetaS K23) (1 / 5) := by
  have ov : OverlapHyp K23 (thetaS K23) := interpHyp_K23.overlapHyp
  rw [thetaS_K23] at ov ⊢
  intro J hJ hj
  have hs := (ov J hJ (Finset.card_pos.mp (by omega))).2 hj
  rw [card_K23, card_edgeFinset_K23] at hs ⊢
  have h1 : (3 : ℝ) * J.card + 7 < 5 * (support J).card := by push_cast at hs; linarith
  have h2 : 3 * J.card + 7 < 5 * (support J).card := by exact_mod_cast h1
  have h3 : (3 : ℝ) * J.card + 8 ≤ 5 * (support J).card := by
    exact_mod_cast (show 3 * J.card + 8 ≤ 5 * (support J).card by omega)
  push_cast
  linarith

/-- **The parameters for `K₂,₃`**: `κ = 1/100`, `γ = 1/5`, for every `n ≥ 2³⁶⁴`. -/
theorem quadParams_K23 {n : ℕ} (hn : 2 ^ 364 ≤ n) : QuadParams K23 (1 / 100) (1 / 5) n where
  edges := by rw [card_edgeFinset_K23]; norm_num
  gap := overlapGap_K23
  pos := by norm_num
  plant := by rw [card_edgeFinset_K23, card_K23]; norm_num
  moment_const := by unfold momentConst; rw [card_edgeFinset_K23, card_K23]; norm_num
  size := by rw [card_K23]; exact le_trans (by norm_num) hn
  moment := by
    rw [card_K23]
    have h := moment_threshold (v := 5) (g := 5) (k₀ := 364) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hn
    rw [show ((1 : ℝ) / ((5 : ℕ) : ℝ)) = 1 / 5 by norm_num] at h
    exact h
  degree := by
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_two_pow) hn
    rw [thetaS_K23, show (1 - (3 : ℝ) / 5) / 4 = 1 / (10 : ℕ) by norm_num]
    refine degree_threshold (by norm_num) hn1 ?_
    have hs : (2 : ℝ) ^ 36 ≤ (n : ℝ) ^ ((1 : ℝ) / (10 : ℕ)) := by
      refine le_rpow_of_pow_le (by norm_num) (by norm_num) ?_
      have h2 : ((2 : ℝ) ^ 36) ^ 10 = ((2 ^ 360 : ℕ) : ℝ) := by push_cast; ring
      rw [h2]
      exact_mod_cast le_trans (by norm_num) hn
    have h3 : ((2 : ℝ) ^ 36) ^ 3 ≤ ((n : ℝ) ^ ((1 : ℝ) / (10 : ℕ))) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hs 3
    calc (9 : ℝ) / (1 / (10 : ℕ)) + 3 ≤ (1 / 100) ^ 4 * ((2 : ℝ) ^ 36) ^ 3 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- `√K_H ≤ 3·10¹¹` for `K₂,₃` (`K_H = 625030000000 · 2⁶ · 2⁵ · 5⁶ · 3840 ≈ 7.68·10²²`). -/
theorem sqrt_squareConst_K23_le : Real.sqrt (squareConst K23) ≤ 3 * 10 ^ 11 := by
  rw [Real.sqrt_le_iff, squareConst_eq, card_K23, card_edgeFinset_K23]
  norm_num [Nat.factorial]

/-- **The promised public-bipartition bound for `K₂,₃`** as a `BipLowerBound`: for
`N ≥ 10¹¹⁰`, every XOR decider for `PromisedCopies K23 (N / 2) (N - N / 2)` makes at least
`N^{11/10}/10¹⁹` queries. -/
theorem k23_bipLowerBound {N : ℕ} (hN : 10 ^ 110 ≤ N) :
    BipLowerBound K23 N ((N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19) := by
  refine BipLowerBound.of_square interpHyp_K23.noIsolated fun A t hA => ?_
  have hn : 2 ^ 364 ≤ N / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (le_trans (by norm_num) hN)
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have key := promised_square_bound_quad interpHyp_K23 (sideColoring _ _) (quadParams_K23 hn) A t
    hA
  rw [card_K23, expo_K23] at key
  have hn0 : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
    have : 0 < N / 2 := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  have hn5 : (5 * 10 ^ 109 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
    have : 5 * 10 ^ 109 ≤ N / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
    exact_mod_cast this
  have hE1 : ((N / 2 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) ^ ((11 : ℝ) / 10) :=
    Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hY := rpow_le_half (p := 11) (q := 10) hN2 (by norm_num) (by norm_num)
  push_cast at hY
  have hS := sqrt_squareConst_K23_le
  have hS0 := Real.sqrt_nonneg (squareConst K23)
  refine endpoint_arith (a := 3 / 2 * (1 / 2) ^ 5) (b := 192 * ((5 : ℝ) + 2)) (c := (5 : ℝ) ^ 2)
    (κ := 1 / 100) (by norm_num) (by norm_num) hS0 (by norm_num)
    (Real.rpow_pos_of_pos hn0 _) (by norm_num) key ?_ hY ?_
  · calc (5 : ℝ) ^ 2 * Real.sqrt (squareConst K23) ≤ 25 * (3 * 10 ^ 11) := by nlinarith
      _ < 3 / 2 * (1 / 2) ^ 5 * (1 / 100) * (5 * 10 ^ 109) := by norm_num
      _ ≤ _ := by nlinarith
  · calc 7 / 2 * (192 * ((5 : ℝ) + 2) + 5 ^ 2) * Real.sqrt (squareConst K23)
        ≤ 7 / 2 * (192 * ((5 : ℝ) + 2) + 5 ^ 2) * (3 * 10 ^ 11) := by nlinarith
      _ ≤ 3 / 2 * (1 / 2) ^ 5 * (1 / 100) * 10 ^ 19 := by norm_num

/-- **`K₂,₃` detection, public bipartition and at most one copy (XOR oracle).** For
`N ≥ 10¹¹⁰`, an algorithm on any finite workspace that decides with `t` XOR queries to the
cross-edge bits `x : Fin (N / 2) × Fin (N - N / 2) → Bool` whether `bipGraph x` contains a copy
of `K₂,₃`, with error at most `1/3` on every such graph with at most one copy, satisfies
`N^{11/10}/10¹⁹ ≤ t`. -/
theorem k23_unique_bipartite_detection_lower {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies K23 (N / 2) (N - N / 2) => x.1)
      (fun x => answer K23 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_bipLowerBound hN A t hA

/-- **`K₂,₃` detection on all `N`-vertex graphs (XOR oracle)**, read through `Lower.adjRead`:
`N^{11/10}/10¹⁹ ≤ t` for `N ≥ 10¹¹⁰`. -/
theorem k23_detection_lower {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  (k23_bipLowerBound hN).detection A t hA

/-- **`K₂,₃` detection on all `N`-vertex graphs (value oracle)**:
`N^{11/10}/(2·10¹⁹) ≤ t` for `N ≥ 10¹¹⁰`. -/
theorem k23_detection_lower_std {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / (2 * 10 ^ 19) ≤ t := by
  have h := (k23_bipLowerBound hN).detection_std A t hA
  rwa [div_div, mul_comm (10 ^ 19 : ℝ)] at h

/-- **`K₂,₃` detection on all `N`-vertex graphs (standard model)**, with `Plain.offRead` on the
pairs of distinct vertices `Plain.OffDiag N`: `N^{11/10}/10¹⁹ ≤ t` for `N ≥ 10¹¹⁰`. -/
theorem k23_detection_lower_plain {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  (k23_bipLowerBound hN).detection_plain A t hA

end K23

/-! ## `K₃,₃` -/

section K33

theorem card_K33 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp

/-- `θ = (6 − 2)/(9 − 1) = 1/2` for `K₃,₃`. -/
theorem thetaS_K33 : thetaS K33 = 1 / 2 := by
  unfold thetaS
  rw [card_K33, card_edgeFinset_K33]
  norm_num

/-- **The overlap gap of `K₃,₃`** at `θ = 1/2`: `γ = 1/2`, the gap `γ_H` of the plan's table.
Strict 2-balance gives `ℓ + 3 < 2a`, hence `ℓ + 4 ≤ 2a`, which is
`(6 − a) + 1/2 ≤ (1/2)(9 − ℓ)`. -/
theorem overlapGap_K33 : OverlapGap K33 (thetaS K33) (1 / 2) := by
  have ov : OverlapHyp K33 (thetaS K33) := interpHyp_K33.overlapHyp
  rw [thetaS_K33] at ov ⊢
  intro J hJ hj
  have hs := (ov J hJ (Finset.card_pos.mp (by omega))).2 hj
  rw [card_K33, card_edgeFinset_K33] at hs ⊢
  have h1 : (1 : ℝ) * J.card + 3 < 2 * (support J).card := by push_cast at hs; linarith
  have h2 : 1 * J.card + 3 < 2 * (support J).card := by exact_mod_cast h1
  have h3 : (1 : ℝ) * J.card + 4 ≤ 2 * (support J).card := by
    exact_mod_cast (show 1 * J.card + 4 ≤ 2 * (support J).card by omega)
  push_cast
  linarith

/-- **The parameters for `K₃,₃`**: `κ = 1/250`, `γ = 1/2`, for every `n ≥ 2¹⁶⁵`. -/
theorem quadParams_K33 {n : ℕ} (hn : 2 ^ 165 ≤ n) : QuadParams K33 (1 / 250) (1 / 2) n where
  edges := by rw [card_edgeFinset_K33]; norm_num
  gap := overlapGap_K33
  pos := by norm_num
  plant := by rw [card_edgeFinset_K33, card_K33]; norm_num
  moment_const := by unfold momentConst; rw [card_edgeFinset_K33, card_K33]; norm_num
  size := by rw [card_K33]; exact le_trans (by norm_num) hn
  moment := by
    rw [card_K33]
    have h := moment_threshold (v := 6) (g := 2) (k₀ := 165) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hn
    rw [show ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num] at h
    exact h
  degree := by
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_two_pow) hn
    rw [thetaS_K33, show (1 - (1 : ℝ) / 2) / 4 = 1 / (8 : ℕ) by norm_num]
    refine degree_threshold (by norm_num) hn1 ?_
    have hs : (2 : ℝ) ^ 20 ≤ (n : ℝ) ^ ((1 : ℝ) / (8 : ℕ)) := by
      refine le_rpow_of_pow_le (by norm_num) (by norm_num) ?_
      have h2 : ((2 : ℝ) ^ 20) ^ 8 = ((2 ^ 160 : ℕ) : ℝ) := by push_cast; ring
      rw [h2]
      exact_mod_cast le_trans (by norm_num) hn
    have h3 : ((2 : ℝ) ^ 20) ^ 3 ≤ ((n : ℝ) ^ ((1 : ℝ) / (8 : ℕ))) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hs 3
    calc (9 : ℝ) / (1 / (8 : ℕ)) + 3 ≤ (1 / 250) ^ 4 * ((2 : ℝ) ^ 20) ^ 3 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- `√K_H ≤ 10¹³` for `K₃,₃` (`K_H = 1296030000000 · 2⁹ · 2⁶ · 6⁶ · 46080 ≈ 9.13·10²⁵`). -/
theorem sqrt_squareConst_K33_le : Real.sqrt (squareConst K33) ≤ 10 ^ 13 := by
  rw [Real.sqrt_le_iff, squareConst_eq, card_K33, card_edgeFinset_K33]
  norm_num [Nat.factorial]

/-- **The promised public-bipartition bound for `K₃,₃`** as a `BipLowerBound`: for
`N ≥ 10⁵⁰`, every XOR decider for `PromisedCopies K33 (N / 2) (N - N / 2)` makes at least
`N^{9/8}/10²¹` queries. -/
theorem k33_bipLowerBound {N : ℕ} (hN : 10 ^ 50 ≤ N) :
    BipLowerBound K33 N ((N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21) := by
  refine BipLowerBound.of_square interpHyp_K33.noIsolated fun A t hA => ?_
  have hn : 2 ^ 165 ≤ N / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (le_trans (by norm_num) hN)
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have key := promised_square_bound_quad interpHyp_K33 (sideColoring _ _) (quadParams_K33 hn) A t
    hA
  rw [card_K33, expo_K33] at key
  have hn0 : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
    have : 0 < N / 2 := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  have hn5 : (5 * 10 ^ 49 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
    have : 5 * 10 ^ 49 ≤ N / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
    exact_mod_cast this
  have hE1 : ((N / 2 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 8) :=
    Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hY := rpow_le_half (p := 9) (q := 8) hN2 (by norm_num) (by norm_num)
  push_cast at hY
  have hS := sqrt_squareConst_K33_le
  have hS0 := Real.sqrt_nonneg (squareConst K33)
  refine endpoint_arith (a := 3 / 2 * (1 / 2) ^ 6) (b := 192 * ((6 : ℝ) + 2)) (c := (6 : ℝ) ^ 2)
    (κ := 1 / 250) (by norm_num) (by norm_num) hS0 (by norm_num)
    (Real.rpow_pos_of_pos hn0 _) (by norm_num) key ?_ hY ?_
  · calc (6 : ℝ) ^ 2 * Real.sqrt (squareConst K33) ≤ 36 * 10 ^ 13 := by nlinarith
      _ < 3 / 2 * (1 / 2) ^ 6 * (1 / 250) * (5 * 10 ^ 49) := by norm_num
      _ ≤ _ := by nlinarith
  · calc 7 / 2 * (192 * ((6 : ℝ) + 2) + 6 ^ 2) * Real.sqrt (squareConst K33)
        ≤ 7 / 2 * (192 * ((6 : ℝ) + 2) + 6 ^ 2) * 10 ^ 13 := by nlinarith
      _ ≤ 3 / 2 * (1 / 2) ^ 6 * (1 / 250) * 10 ^ 21 := by norm_num

/-- **`K₃,₃` detection, public bipartition and at most one copy (XOR oracle).** For
`N ≥ 10⁵⁰`, an algorithm on any finite workspace that decides with `t` XOR queries to the
cross-edge bits `x : Fin (N / 2) × Fin (N - N / 2) → Bool` whether `bipGraph x` contains a copy
of `K₃,₃`, with error at most `1/3` on every such graph with at most one copy, satisfies
`N^{9/8}/10²¹ ≤ t`. -/
theorem k33_unique_bipartite_detection_lower {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies K33 (N / 2) (N - N / 2) => x.1)
      (fun x => answer K33 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_bipLowerBound hN A t hA

/-- **`K₃,₃` detection on all `N`-vertex graphs (XOR oracle)**, read through `Lower.adjRead`:
`N^{9/8}/10²¹ ≤ t` for `N ≥ 10⁵⁰`. -/
theorem k33_detection_lower {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K33 G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  (k33_bipLowerBound hN).detection A t hA

/-- **`K₃,₃` detection on all `N`-vertex graphs (value oracle)**:
`N^{9/8}/(2·10²¹) ≤ t` for `N ≥ 10⁵⁰`. -/
theorem k33_detection_lower_std {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K33 G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / (2 * 10 ^ 21) ≤ t := by
  have h := (k33_bipLowerBound hN).detection_std A t hA
  rwa [div_div, mul_comm (10 ^ 21 : ℝ)] at h

/-- **`K₃,₃` detection on all `N`-vertex graphs (standard model)**, with `Plain.offRead` on the
pairs of distinct vertices `Plain.OffDiag N`: `N^{9/8}/10²¹ ≤ t` for `N ≥ 10⁵⁰`. -/
theorem k33_detection_lower_plain {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer K33 G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  (k33_bipLowerBound hN).detection_plain A t hA

end K33

/-! ## `C₄`: the other three forms of S0's restatement -/

section C4

/-- **`C₄` detection on all `N`-vertex graphs (XOR oracle)**, in the vocabulary of this track:
`N^{13/12}/10¹² ≤ t` for `N ≥ 10²⁰`, from `c4_unique_bipartite_detection_lower`. -/
theorem c4_detection_lower {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 4) G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  (c4_bipLowerBound hN).detection A t hA

/-- **`C₄` detection on all `N`-vertex graphs (value oracle)**: `N^{13/12}/(2·10¹²) ≤ t` for
`N ≥ 10²⁰`. -/
theorem c4_detection_lower_std {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 4) G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / (2 * 10 ^ 12) ≤ t := by
  have h := (c4_bipLowerBound hN).detection_std A t hA
  rwa [div_div, mul_comm (10 ^ 12 : ℝ)] at h

/-- **`C₄` detection on all `N`-vertex graphs (standard model)**, with `Plain.offRead` on
`Plain.OffDiag N`: `N^{13/12}/10¹² ≤ t` for `N ≥ 10²⁰`. -/
theorem c4_detection_lower_plain {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 4) G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  (c4_bipLowerBound hN).detection_plain A t hA

end C4

end QuantumQueryProblems.FourCycle.Subgraph
