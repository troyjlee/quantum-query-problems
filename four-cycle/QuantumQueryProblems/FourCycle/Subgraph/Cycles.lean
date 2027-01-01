import QuantumQueryProblems.FourCycle.Subgraph.ParametersD
import QuantumQueryProblems.FourCycle.Subgraph.Main

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option exponentiation.threshold 2000

/-!
# Subgraph detection: the endpoint for `C₆`

Milestone S8 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, the `C₆` endpoint: `Ω(N^{16/15})`
for the six-cycle `C₆ = cycleGraph 6` at degree `d = 4` (`expo C6 4 = 16/15`,
`Subgraph.Patterns`), through the degree-`d` query bound of `Subgraph.QueryBoundD` and the finder
of S5. As for `K₂,₃` and `K₃,₃` (S5, `Subgraph.Main`) it is a two-sided bounded-error
**decision** bound with explicit constants, in the four forms of section 2.3 of the plan: the
algorithm outputs a bit, which must be `answer C6 G` (`true` iff `G` contains a copy of `C₆`,
extra edges allowed) with probability at least `2/3` on every input of the domain, on any finite
workspace.

* `c6_unique_bipartite_detection_lower`: the input is the cross-edge bits
  `x : Fin (N / 2) × Fin (N - N / 2) → Bool` of a graph on two publicly known parts
  (`bipGraph x`), promised to contain at most one copy of `C₆` (`PromisedCopies`); every XOR
  decider makes `t ≥ N^{16/15}/10⁵⁴` queries for `N ≥ 10²²⁷`.
* `c6_detection_lower`: the input is an arbitrary graph on `Fin N`, read through
  `Lower.adjRead` on `Sym2 (Fin N)`: `t ≥ N^{16/15}/10⁵⁴` for `N ≥ 10²²⁷`.
* `c6_detection_lower_std`: the same with the value oracle (`ComputesWithErrorOn`):
  `t ≥ N^{16/15}/(2·10⁵⁴)`.
* `c6_detection_lower_plain`: the standard model (`PAlg`, `PlainComputesWithErrorOn`) on the
  pairs of distinct vertices (`Plain.OffDiag N`, read by `Plain.offRead`): `t ≥ N^{16/15}/10⁵⁴`.

`c6_bipLowerBound` states the promised public-bipartition bound as S0's `BipLowerBound`, from
which the other forms are derived (`Subgraph.Transport`).

## Proof

1. *The square instance* (`Subgraph.ParametersD`, `promised_square_bound_deg`): on
   `PromisedCopies C6 n n`, `(3/2)·2^{−6} ≤ (192·8·t + 36) √K/(κ² n^{16/15})` under
   `DegParams C6 4 κ γ n` with `κ = 1/32`, `γ = 1/5` (`degParams_C6`, for every `n ≥ 2⁷⁵⁰`):
   `θ = 4/5`; the gap is that of the plan's table (strict 2-balance and integrality,
   `overlapGap_C6`); the planting bound is `2¹³ 6⁶ κ⁶ ≈ 0.356 ≤ 1` and the moment constant
   `36·2¹² κ⁶ ≤ 10⁻³`. The tail exponent is `A = 52`, so the moment threshold is
   `(330⌈log₂ n⌉)⁶ ≤ n^{1/5}`, from `(330·750)³⁰ ≈ 2⁵³⁷ ≤ 2⁷⁴⁹`. The size `n ≥ 2⁷⁵⁰` is set by the
   scale: `u = κ n^{1/30} ≥ 2²⁰ ≥ scaleMin 4 6 = 787173`; the degree threshold
   (`53·30 + 3 ≤ κ⁶ (n^{1/30})⁵`) and the tails (`tailConstD C6 4 2 c_M ≈ 2⁵⁶⁵ ≤ 2⁷⁵⁰`) hold
   with room.
2. *The constant*: `K = degConst C6 4 ≈ 1.8·10⁸⁹`, so `√K ≤ 5·10⁴⁴` (`sqrt_degConst_C6_le`).
3. *The public bipartition* (`c6_bipLowerBound`): with `n = ⌊N/2⌋`, as in S5 (`endpoint_arith`):
   `N ≤ 3n`, `3^{16/15} ≤ 7/2`, and the slope is
   `(7/2)·1572·5·10⁴⁴/((3/2)·2^{−6}·2^{−10}) ≈ 1.2·10⁵³ ≤ 10⁵⁴`.
4. *The derived forms*: `BipLowerBound.detection`, `.detection_std` and `.detection_plain`.

**The numerals** (Decision S-D3): the plan proposed `N₀ = 10⁴⁰⁰` and `C = 10¹⁰⁰`; the proof gives
`N₀ = 10²²⁷` and `C = 10⁵⁴`, and the proposed values follow (a larger `N₀` and a larger `C`
weaken the statements; checked in `Test/SubgraphQueryBoundD.lean`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open QuantumQueryProblems.FourCycle.Plain (OffDiag offRead)

section C6

theorem card_C6 : Fintype.card (Fin 6) = 6 := by simp

/-- `θ = (6 − 2)/(6 − 1) = 4/5` for `C₆`. -/
theorem thetaS_C6 : thetaS C6 = 4 / 5 := by
  unfold thetaS
  rw [card_C6, card_edgeFinset_C6]
  norm_num

/-- **The overlap gap of `C₆`** at `θ = 4/5`: `γ = 1/5`, the gap `γ_H` of the plan's table.
Strict 2-balance gives `4ℓ + 6 < 5a` for a proper edge set with `ℓ ≥ 2` edges and `a`
endpoints, hence `4ℓ + 7 ≤ 5a`, which is `(6 − a) + 1/5 ≤ (4/5)(6 − ℓ)`. -/
theorem overlapGap_C6 : OverlapGap C6 (thetaS C6) (1 / 5) := by
  have ov : OverlapHyp C6 (thetaS C6) := interpHyp_C6.overlapHyp
  rw [thetaS_C6] at ov ⊢
  intro J hJ hj
  have hs := (ov J hJ (Finset.card_pos.mp (by omega))).2 hj
  rw [card_C6, card_edgeFinset_C6] at hs ⊢
  have h1 : (4 : ℝ) * J.card + 6 < 5 * (support J).card := by push_cast at hs; linarith
  have h2 : 4 * J.card + 6 < 5 * (support J).card := by exact_mod_cast h1
  have h3 : (4 : ℝ) * J.card + 7 ≤ 5 * (support J).card := by
    exact_mod_cast (show 4 * J.card + 7 ≤ 5 * (support J).card by omega)
  push_cast
  linarith

/-- `(1 − θ)/(d + 2) = 1/30` for `C₆` at `d = 4`. -/
theorem rho_C6 : (1 - thetaS C6) / ((4 : ℕ) + 2 : ℝ) = 1 / (30 : ℕ) := by
  rw [thetaS_C6]; norm_num

/-- `n^{1/30} ≥ 2²⁵` for `n ≥ 2⁷⁵⁰`. -/
theorem rpow_thirtieth_ge {n : ℕ} (hn : 2 ^ 750 ≤ n) :
    (2 : ℝ) ^ 25 ≤ (n : ℝ) ^ ((1 : ℝ) / (30 : ℕ)) := by
  refine le_rpow_of_pow_le (by norm_num) (by norm_num) ?_
  have h2 : ((2 : ℝ) ^ 25) ^ 30 = ((2 ^ 750 : ℕ) : ℝ) := by push_cast; ring
  rw [h2]
  exact_mod_cast hn

/-- `tailConstD C6 4 2 c_M ≤ 2⁷⁵⁰` (it is about `2⁵⁶⁵`). -/
theorem tailConstD_C6_le :
    tailConstD C6 4 (resPow 4) (copyConst (Fintype.card (Fin 6))) ≤ 2 ^ 750 := by
  unfold tailConstD tailPolyD stbConst ftConst qtConst forestConst smoothY queryY copyConst resPow
  rw [card_edgeFinset_C6]
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]

/-- **The parameters for `C₆`** at `d = 4`: `κ = 1/32`, `γ = 1/5`, for every `n ≥ 2⁷⁵⁰`. -/
theorem degParams_C6 {n : ℕ} (hn : 2 ^ 750 ≤ n) : DegParams C6 4 (1 / 32) (1 / 5) n where
  verts := by rw [card_C6]
  edges := by rw [card_edgeFinset_C6]; norm_num
  gap := overlapGap_C6
  pos := by norm_num
  plant := by rw [card_edgeFinset_C6, card_C6]; norm_num
  moment_const := by unfold momentConst; rw [card_edgeFinset_C6, card_C6]; norm_num
  size := by rw [card_C6]; exact le_trans (by norm_num) hn
  moment := by
    rw [card_C6]
    exact moment_threshold_order (v := 6) (A := tailExp 4) (e := 30) (k₀ := 750) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [tailExp]) hn (by norm_num) (by norm_num)
  degree := by
    have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
    rw [rho_C6]
    refine degree_threshold_d (by norm_num) hn1 (by norm_num) ?_
    have hs := rpow_thirtieth_ge hn
    have h3 : ((2 : ℝ) ^ 25) ^ (4 + 2 - 1) ≤ ((n : ℝ) ^ ((1 : ℝ) / (30 : ℕ))) ^ (4 + 2 - 1) :=
      pow_le_pow_left₀ (by norm_num) hs _
    calc ((tailExp 4 : ℕ) + 1 : ℝ) / (1 / (30 : ℕ)) + 3
        ≤ (1 / 32 : ℝ) ^ (4 + 2) * ((2 : ℝ) ^ 25) ^ (4 + 2 - 1) := by norm_num [tailExp]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)
  scale := by
    rw [rho_C6, card_C6]
    have hs := rpow_thirtieth_ge hn
    calc scaleMin 4 6 ≤ (1 / 32 : ℝ) * (2 : ℝ) ^ 25 := by unfold scaleMin; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  tail := by
    refine tailConstD_C6_le.trans ?_
    exact_mod_cast hn

/-- `√K ≤ 5·10⁴⁴` for `C₆` (`K = degConst C6 4 ≈ 1.8·10⁸⁹`). -/
theorem sqrt_degConst_C6_le : Real.sqrt (degConst C6 4) ≤ 5 * 10 ^ 44 := by
  rw [Real.sqrt_le_left (by norm_num)]
  unfold degConst closingConstD forestConst smoothY queryY copyConst resPow
  rw [card_edgeFinset_C6]
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]

/-- `√(κ⁴) = κ² = 1/1024` at `κ = 1/32`. -/
theorem sqrt_kappa_C6 : Real.sqrt ((1 / 32 : ℝ) ^ 4) = 1 / 1024 := by
  rw [show (1 / 32 : ℝ) ^ 4 = (1 / 1024) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The promised public-bipartition bound for `C₆`** as a `BipLowerBound`: for `N ≥ 10²²⁷`,
every XOR decider for `PromisedCopies C6 (N / 2) (N - N / 2)` makes at least `N^{16/15}/10⁵⁴`
queries. -/
theorem c6_bipLowerBound {N : ℕ} (hN : 10 ^ 227 ≤ N) :
    BipLowerBound C6 N ((N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54) := by
  refine BipLowerBound.of_square interpHyp_C6.noIsolated fun A t hA => ?_
  have hn : 2 ^ 750 ≤ N / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (le_trans (by norm_num) hN)
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have key := promised_square_bound_deg interpHyp_C6 c6Coloring (degParams_C6 hn) A t hA
  rw [card_C6, expo_C6, sqrt_kappa_C6] at key
  have hn0 : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
    have : 0 < N / 2 := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  have hn5 : (5 * 10 ^ 226 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
    have : 5 * 10 ^ 226 ≤ N / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
    exact_mod_cast this
  have hE1 : ((N / 2 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) ^ ((16 : ℝ) / 15) :=
    Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hY := rpow_le_half (p := 16) (q := 15) hN2 (by norm_num) (by norm_num)
  push_cast at hY
  have hS := sqrt_degConst_C6_le
  have hS0 := Real.sqrt_nonneg (degConst C6 4)
  refine endpoint_arith (a := 3 / 2 * (1 / 2) ^ 6) (b := 192 * ((6 : ℝ) + 2)) (c := (6 : ℝ) ^ 2)
    (κ := 1 / 1024) (by norm_num) (by norm_num) hS0 (by norm_num)
    (Real.rpow_pos_of_pos hn0 _) (by norm_num) key ?_ hY ?_
  · calc (6 : ℝ) ^ 2 * Real.sqrt (degConst C6 4) ≤ 36 * (5 * 10 ^ 44) := by nlinarith
      _ < 3 / 2 * (1 / 2) ^ 6 * (1 / 1024) * (5 * 10 ^ 226) := by norm_num
      _ ≤ _ := by nlinarith
  · calc 7 / 2 * (192 * ((6 : ℝ) + 2) + 6 ^ 2) * Real.sqrt (degConst C6 4)
        ≤ 7 / 2 * (192 * ((6 : ℝ) + 2) + 6 ^ 2) * (5 * 10 ^ 44) := by nlinarith
      _ ≤ 3 / 2 * (1 / 2) ^ 6 * (1 / 1024) * 10 ^ 54 := by norm_num

/-- **`C₆` detection, public bipartition and at most one copy (XOR oracle).** For `N ≥ 10²²⁷`,
an algorithm on any finite workspace that decides with `t` XOR queries to the cross-edge bits
`x : Fin (N / 2) × Fin (N - N / 2) → Bool` whether `bipGraph x` contains a copy of `C₆`, with
error at most `1/3` on every such graph with at most one copy, satisfies
`N^{16/15}/10⁵⁴ ≤ t`. -/
theorem c6_unique_bipartite_detection_lower {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies C6 (N / 2) (N - N / 2) => x.1)
      (fun x => answer C6 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_bipLowerBound hN A t hA

/-- **`C₆` detection on all `N`-vertex graphs (XOR oracle)**, read through `Lower.adjRead`:
`N^{16/15}/10⁵⁴ ≤ t` for `N ≥ 10²²⁷`. -/
theorem c6_detection_lower {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer C6 G)
      (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  (c6_bipLowerBound hN).detection A t hA

/-- **`C₆` detection on all `N`-vertex graphs (value oracle)**:
`N^{16/15}/(2·10⁵⁴) ≤ t` for `N ≥ 10²²⁷`. -/
theorem c6_detection_lower_std {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer C6 G)
      (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / (2 * 10 ^ 54) ≤ t := by
  have h := (c6_bipLowerBound hN).detection_std A t hA
  rwa [div_div, mul_comm (10 ^ 54 : ℝ)] at h

/-- **`C₆` detection on all `N`-vertex graphs (standard model)**, with `Plain.offRead` on the
pairs of distinct vertices `Plain.OffDiag N`: `N^{16/15}/10⁵⁴ ≤ t` for `N ≥ 10²²⁷`. -/
theorem c6_detection_lower_plain {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer C6 G)
      (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  (c6_bipLowerBound hN).detection_plain A t hA

end C6

end QuantumQueryProblems.FourCycle.Subgraph
