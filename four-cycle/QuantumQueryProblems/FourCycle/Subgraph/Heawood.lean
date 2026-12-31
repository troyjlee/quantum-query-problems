import QuantumQueryProblems.FourCycle.Subgraph.ParametersD
import QuantumQueryProblems.FourCycle.Subgraph.Main

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option exponentiation.threshold 2000

/-!
# Subgraph detection: the endpoint for the Heawood graph

Milestone S8 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, the Heawood endpoint:
`Ω(N^{17/15})` for the Heawood graph (the incidence graph of the Fano plane, `heawood`, on
`ZMod 7 ⊕ ZMod 7`: `v = 14`, `m = 21`, girth 6) at degree `d = 4` (`expo heawood 4 = 17/15`,
`Subgraph.Patterns`), through the degree-`d` query bound of `Subgraph.QueryBoundD` and the finder
of S5. It is a two-sided bounded-error **decision** bound with explicit constants, in the four
forms of section 2.3 of the plan (as in S5's `Subgraph.Main` and `Subgraph.Cycles`):

* `heawood_unique_bipartite_detection_lower`: the input is the cross-edge bits
  `x : Fin (N / 2) × Fin (N - N / 2) → Bool` of a graph on two publicly known parts
  (`bipGraph x`), promised to contain at most one copy of the Heawood graph
  (`PromisedCopies`); every XOR decider makes `t ≥ N^{17/15}/10⁷⁴` queries for `N ≥ 10²⁰⁹`.
* `heawood_detection_lower`: arbitrary graphs on `Fin N`, read through `Lower.adjRead`:
  `t ≥ N^{17/15}/10⁷⁴` for `N ≥ 10²⁰⁹`.
* `heawood_detection_lower_std`: the value oracle: `t ≥ N^{17/15}/(2·10⁷⁴)`.
* `heawood_detection_lower_plain`: the standard model on `Plain.OffDiag N`:
  `t ≥ N^{17/15}/10⁷⁴`.

`heawood_bipLowerBound` states the promised public-bipartition bound as S0's `BipLowerBound`.

## Proof

1. *The overlap gap* (`overlapGap_heawood`): `γ = 2/5` at `θ = 3/5`, the gap `γ_H` of the plan's
   table. It is more than strict 2-balance and integrality give (`1/5`): for every proper edge
   set `J` with at least two edges, `3|J| + 9 ≤ 5|supp J|`, from a check over the `2¹⁴` vertex
   masks (`heawoodGapOK`, `heawood_gap_masks`: every vertex set `U ≠ V` spanning at least two
   edges has `3e(U) + 9 ≤ 5|U|`; the two-edge path is tight), as S0's `Balance` checks strict
   2-balance. A proper edge set with full support has at most `20` edges, and `69 ≤ 70`.
2. *The square instance* (`promised_square_bound_deg`): under `DegParams heawood 4 κ γ n` with
   `κ = 2^{−15}`, `γ = 2/5` (`degParams_heawood`, for every `n ≥ 2⁶⁹⁰`): the planting bound is
   `2³⁶ 14¹⁴ κ⁶ ≈ 0.617 ≤ 1` and the moment constant `441·2³⁵ κ⁶ ≤ 10⁻¹³`. The tail exponent is
   `A = 52`, so the moment threshold is `(770⌈log₂ n⌉)¹⁴ ≤ n^{2/5}`, from
   `(770·690)³⁵ ≈ 2⁶⁶⁶ ≤ 2⁶⁸⁹` (`moment_threshold_order` at `e = 35`). The size `n ≥ 2⁶⁹⁰` is set
   by the tails (`tailConstD heawood 4 2 c_M ≈ 2⁶⁸⁸`) and the moments; the scale
   (`u = κ n^{1/15} ≥ 2³¹ ≥ scaleMin 4 14 = 787477`) and the degree threshold hold with room.
3. *The constant*: `K = degConst heawood 4 ≈ 6.5·10¹¹¹`, so `√K ≤ 10⁵⁶`
   (`sqrt_degConst_heawood_le`).
4. *The public bipartition* (`heawood_bipLowerBound`, `endpoint_arith`): `N ≤ 3n`,
   `3^{17/15} ≤ 7/2`, and the slope is
   `(7/2)·3268·10⁵⁶/((3/2)·2^{−14}·2^{−30}) ≈ 1.3·10⁷³ ≤ 10⁷⁴`.

**The numerals** (Decision S-D3): the plan proposed `N₀ = 10⁴⁰⁰` and `C = 10¹⁰⁰`; the proof gives
`N₀ = 10²⁰⁹` and `C = 10⁷⁴`, and the proposed values follow (checked in
`Test/SubgraphQueryBoundD.lean`). With the gap `1/5` alone the moment threshold would fail at
the proposed `10⁴⁰⁰`; `moment_threshold_order` at `e = 70` gives it from `n ≥ 2¹⁴⁰⁵` on (a
sufficient threshold, not a necessary one).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open QuantumQueryProblems.FourCycle.Plain (OffDiag offRead)

section Heawood

theorem card_heawood_verts : Fintype.card (ZMod 7 ⊕ ZMod 7) = 14 := by simp

/-- `θ = (14 − 2)/(21 − 1) = 3/5` for the Heawood graph. -/
theorem thetaS_heawood : thetaS heawood = 3 / 5 := by
  unfold thetaS
  rw [card_heawood_verts, card_edgeFinset_heawood]
  norm_num

open Balance in
/-- **The gap inequality** for the vertex set coded by the mask `m`: if it is not the whole
vertex set, it spans at most one listed pair or `3 e + 9 ≤ 5 u`. -/
def heawoodGapOK (m : ℕ) : Bool :=
  decide (popc 14 m < 14 →
    ecount heawoodPairs m ≤ 1 ∨ 3 * ecount heawoodPairs m + 9 ≤ 5 * popc 14 m)

open Balance in
/-- **The gap check** over the `2¹⁴` masks. -/
theorem heawood_gap_masks : (List.range (2 ^ 14)).all heawoodGapOK = true := by
  decide +kernel

open Balance in
/-- **The overlap gap of the Heawood graph** at `θ = 3/5`: `γ = 2/5`, the gap `γ_H` of the
plan's table: `3|J| + 9 ≤ 5|supp J|` for every proper edge set `J` with at least two edges
(`heawood_gap_masks`; full support: `|J| ≤ 20`), which is `(14 − a) + 2/5 ≤ (3/5)(21 − ℓ)`. -/
theorem overlapGap_heawood : OverlapGap heawood (thetaS heawood) (2 / 5) := by
  rw [thetaS_heawood]
  intro J hJ hj
  have hlt : ∀ v, heawoodIdx v < 14 := by decide
  have hinj : Function.Injective heawoodIdx := fun v w h => (by decide :
    ∀ v w : ZMod 7 ⊕ ZMod 7, heawoodIdx v = heawoodIdx w → v = w) v w h
  have hsurj : ∀ i < 14, ∃ v, heawoodIdx v = i := by decide
  have hL : ∀ e ∈ heawood.edgeFinset, pairOf heawoodIdx e ∈ heawoodPairs := by decide +kernel
  have hLinj : ∀ e₁ ∈ heawood.edgeFinset, ∀ e₂ ∈ heawood.edgeFinset,
      pairOf heawoodIdx e₁ = pairOf heawoodIdx e₂ → e₁ = e₂ := by decide +kernel
  obtain ⟨m, hmk, hmU⟩ := exists_mask hlt hinj hsurj (support J)
  have hJe := card_le_ecount hL hLinj hJ.subset hmU
  have hpop : (support J).card = popc 14 m := by rw [← hmU, card_maskSet hlt hinj hsurj]
  have hJb : J.card ≤ 20 := by
    have := Finset.card_lt_card hJ
    rw [card_edgeFinset_heawood] at this
    omega
  have hpk : popc 14 m ≤ 14 := popc_le m
  have key : 3 * J.card + 9 ≤ 5 * (support J).card := by
    rw [hpop]
    by_cases hu : popc 14 m < 14
    · have h' := List.all_eq_true.1 heawood_gap_masks m (List.mem_range.2 hmk)
      rw [heawoodGapOK, decide_eq_true_eq] at h'
      rcases h' hu with h | h
      · omega
      · omega
    · omega
  have key' : (3 : ℝ) * J.card + 9 ≤ 5 * (support J).card := by exact_mod_cast key
  rw [card_heawood_verts, card_edgeFinset_heawood]
  push_cast
  linarith

/-- `(1 − θ)/(d + 2) = 1/15` for the Heawood graph at `d = 4`. -/
theorem rho_heawood : (1 - thetaS heawood) / ((4 : ℕ) + 2 : ℝ) = 1 / (15 : ℕ) := by
  rw [thetaS_heawood]; norm_num

/-- `n^{1/15} ≥ 2⁴⁶` for `n ≥ 2⁶⁹⁰`. -/
theorem rpow_fifteenth_ge {n : ℕ} (hn : 2 ^ 690 ≤ n) :
    (2 : ℝ) ^ 46 ≤ (n : ℝ) ^ ((1 : ℝ) / (15 : ℕ)) := by
  refine le_rpow_of_pow_le (by norm_num) (by norm_num) ?_
  have h2 : ((2 : ℝ) ^ 46) ^ 15 = ((2 ^ 690 : ℕ) : ℝ) := by push_cast; ring
  rw [h2]
  exact_mod_cast hn

/-- `tailConstD heawood 4 2 c_M ≤ 2⁶⁹⁰` (it is about `2⁶⁸⁸`). -/
theorem tailConstD_heawood_le :
    tailConstD heawood 4 (resPow 4) (copyConst (Fintype.card (ZMod 7 ⊕ ZMod 7))) ≤ 2 ^ 690 := by
  unfold tailConstD tailPolyD stbConst ftConst qtConst forestConst smoothY queryY copyConst resPow
  rw [card_edgeFinset_heawood, card_heawood_verts]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]

/-- **The parameters for the Heawood graph** at `d = 4`: `κ = 2^{−15}`, `γ = 2/5`, for every
`n ≥ 2⁶⁹⁰`. -/
theorem degParams_heawood {n : ℕ} (hn : 2 ^ 690 ≤ n) :
    DegParams heawood 4 (1 / 32768) (2 / 5) n where
  verts := by rw [card_heawood_verts]; norm_num
  edges := by rw [card_edgeFinset_heawood]; norm_num
  gap := overlapGap_heawood
  pos := by norm_num
  plant := by rw [card_edgeFinset_heawood, card_heawood_verts]; norm_num
  moment_const := by unfold momentConst; rw [card_edgeFinset_heawood, card_heawood_verts]; norm_num
  size := by rw [card_heawood_verts]; exact le_trans (by norm_num) hn
  moment := by
    rw [card_heawood_verts]
    exact moment_threshold_order (v := 14) (A := tailExp 4) (e := 35) (k₀ := 690)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [tailExp]) hn (by norm_num)
      (by norm_num)
  degree := by
    have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
    rw [rho_heawood]
    refine degree_threshold_d (by norm_num) hn1 (by norm_num) ?_
    have hs := rpow_fifteenth_ge hn
    have h3 : ((2 : ℝ) ^ 46) ^ (4 + 2 - 1) ≤ ((n : ℝ) ^ ((1 : ℝ) / (15 : ℕ))) ^ (4 + 2 - 1) :=
      pow_le_pow_left₀ (by norm_num) hs _
    calc ((tailExp 4 : ℕ) + 1 : ℝ) / (1 / (15 : ℕ)) + 3
        ≤ (1 / 32768 : ℝ) ^ (4 + 2) * ((2 : ℝ) ^ 46) ^ (4 + 2 - 1) := by norm_num [tailExp]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)
  scale := by
    rw [rho_heawood, card_heawood_verts]
    have hs := rpow_fifteenth_ge hn
    calc scaleMin 4 14 ≤ (1 / 32768 : ℝ) * (2 : ℝ) ^ 46 := by unfold scaleMin; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  tail := by
    refine tailConstD_heawood_le.trans ?_
    exact_mod_cast hn

/-- `√K ≤ 10⁵⁶` for the Heawood graph (`K = degConst heawood 4 ≈ 6.5·10¹¹¹`). -/
theorem sqrt_degConst_heawood_le : Real.sqrt (degConst heawood 4) ≤ 10 ^ 56 := by
  rw [Real.sqrt_le_left (by norm_num)]
  unfold degConst closingConstD forestConst smoothY queryY copyConst resPow
  rw [card_edgeFinset_heawood, card_heawood_verts]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]

/-- `√(κ⁴) = κ² = 2^{−30}` at `κ = 2^{−15}`. -/
theorem sqrt_kappa_heawood : Real.sqrt ((1 / 32768 : ℝ) ^ 4) = 1 / 1073741824 := by
  rw [show (1 / 32768 : ℝ) ^ 4 = (1 / 1073741824) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The promised public-bipartition bound for the Heawood graph** as a `BipLowerBound`: for
`N ≥ 10²⁰⁹`, every XOR decider for `PromisedCopies heawood (N / 2) (N - N / 2)` makes at least
`N^{17/15}/10⁷⁴` queries. -/
theorem heawood_bipLowerBound {N : ℕ} (hN : 10 ^ 209 ≤ N) :
    BipLowerBound heawood N ((N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74) := by
  refine BipLowerBound.of_square interpHyp_heawood.noIsolated fun A t hA => ?_
  have hn : 2 ^ 690 ≤ N / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (le_trans (by norm_num) hN)
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have key := promised_square_bound_deg interpHyp_heawood heawoodColoring (degParams_heawood hn)
    A t hA
  rw [card_heawood_verts, expo_heawood, sqrt_kappa_heawood] at key
  have hn0 : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
    have : 0 < N / 2 := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  have hn5 : (5 * 10 ^ 208 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
    have : 5 * 10 ^ 208 ≤ N / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
    exact_mod_cast this
  have hE1 : ((N / 2 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) ^ ((17 : ℝ) / 15) :=
    Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hY := rpow_le_half (p := 17) (q := 15) hN2 (by norm_num) (by norm_num)
  push_cast at hY
  have hS := sqrt_degConst_heawood_le
  have hS0 := Real.sqrt_nonneg (degConst heawood 4)
  refine endpoint_arith (a := 3 / 2 * (1 / 2) ^ 14) (b := 192 * ((14 : ℝ) + 2))
    (c := (14 : ℝ) ^ 2) (κ := 1 / 1073741824) (by norm_num) (by norm_num) hS0 (by norm_num)
    (Real.rpow_pos_of_pos hn0 _) (by norm_num) key ?_ hY ?_
  · calc (14 : ℝ) ^ 2 * Real.sqrt (degConst heawood 4) ≤ 196 * 10 ^ 56 := by nlinarith
      _ < 3 / 2 * (1 / 2) ^ 14 * (1 / 1073741824) * (5 * 10 ^ 208) := by norm_num
      _ ≤ _ := by nlinarith
  · calc 7 / 2 * (192 * ((14 : ℝ) + 2) + 14 ^ 2) * Real.sqrt (degConst heawood 4)
        ≤ 7 / 2 * (192 * ((14 : ℝ) + 2) + 14 ^ 2) * 10 ^ 56 := by nlinarith
      _ ≤ 3 / 2 * (1 / 2) ^ 14 * (1 / 1073741824) * 10 ^ 74 := by norm_num

/-- **Heawood detection, public bipartition and at most one copy (XOR oracle).** For
`N ≥ 10²⁰⁹`, an algorithm on any finite workspace that decides with `t` XOR queries to the
cross-edge bits `x : Fin (N / 2) × Fin (N - N / 2) → Bool` whether `bipGraph x` contains a copy
of the Heawood graph, with error at most `1/3` on every such graph with at most one copy,
satisfies `N^{17/15}/10⁷⁴ ≤ t`. -/
theorem heawood_unique_bipartite_detection_lower {N : ℕ} (hN : 10 ^ 209 ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t
      (fun x : PromisedCopies heawood (N / 2) (N - N / 2) => x.1)
      (fun x => answer heawood (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  heawood_bipLowerBound hN A t hA

/-- **Heawood detection on all `N`-vertex graphs (XOR oracle)**, read through `Lower.adjRead`:
`N^{17/15}/10⁷⁴ ≤ t` for `N ≥ 10²⁰⁹`. -/
theorem heawood_detection_lower {N : ℕ} (hN : 10 ^ 209 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer heawood G) (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  (heawood_bipLowerBound hN).detection A t hA

/-- **Heawood detection on all `N`-vertex graphs (value oracle)**:
`N^{17/15}/(2·10⁷⁴) ≤ t` for `N ≥ 10²⁰⁹`. -/
theorem heawood_detection_lower_std {N : ℕ} (hN : 10 ^ 209 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer heawood G)
      (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / (2 * 10 ^ 74) ≤ t := by
  have h := (heawood_bipLowerBound hN).detection_std A t hA
  rwa [div_div, mul_comm (10 ^ 74 : ℝ)] at h

/-- **Heawood detection on all `N`-vertex graphs (standard model)**, with `Plain.offRead` on the
pairs of distinct vertices `Plain.OffDiag N`: `N^{17/15}/10⁷⁴ ≤ t` for `N ≥ 10²⁰⁹`. -/
theorem heawood_detection_lower_plain {N : ℕ} (hN : 10 ^ 209 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => answer heawood G) (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  (heawood_bipLowerBound hN).detection_plain A t hA

end Heawood

end QuantumQueryProblems.FourCycle.Subgraph
