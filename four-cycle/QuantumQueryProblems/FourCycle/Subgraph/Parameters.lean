import QuantumQueryProblems.FourCycle.Subgraph.QueryBound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option synthInstance.maxSize 1600

/-!
# Subgraph detection: the parameters at `d = 2` and the planted finding bound

Milestone S5 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, first part of the endpoints: the
parameters of the quadratic route (`d = 2`, one resolvent power) on the square bipartite host
`Host.square n` (side length `n`, `2n` vertices, `n²` slots), the planted finding bound by the
library's `theorem_4_1_std` with the full contract of section 4 of the plan, and the promised
square bound, for every pattern `H` with `InterpHyp H 2`, a proper 2-colouring and at least three
edges. This is the analogue of `Quadratic.Parameters` (Q8 of the `13/12` plan); the endpoints for
`K₂,₃` and `K₃,₃` are in `Subgraph.Main`.

## The parameters

With `v = |V(H)|`, `m = |E(H)|`, the planting exponent `θ = thetaS H = (v − 2)/(m − 1)` and a
constant `κ > 0`, the density is `p = κ⁴ n^{−θ}` (any `q : Density` with `q.p = κ⁴ n^{−θ}`; one
exists for `n ≥ 1` and `κ⁴ ≤ 1/2`, `exists_density`), so that with the scale
`u = κ n^{(1−θ)/4}` every parameter of S4's closing condition is a power of `u`:
* the mean degree `D = np = u⁴` (`n_mul_p_eq`), the radius `R = D^{3/4} = u³`
  (`radiusS_eq`) and `D^{−1/2} = u^{−2}` (`n_mul_p_rpow_eq`);
* `n u = κ n^{1 + (1−θ)/4} = κ n^{r}` with `r = expo H 2 = 1 + (1 − θ)/4`, the exponent
  `r(H, 2)` of the notes (`expo_two_eq`, `mul_scale_eq`), so the closing bound
  `K_H n^{−2} D^{−1/2}` of `queryBound_closing` is `K_H/(κ n^r)²` and its square root is
  `√K_H/(κ n^r)` (`sqrt_closing_eq`).

The copy-count constant of the square host is `c_M = (2^v v!)^{−1}`
(`Host.card_slotCopies_square_bounds`: `n^v ≤ 2^v v! M` for `n ≥ 2v`), so the constant of the
closing condition is `squareConst H = closingConst H c_M = (3·10⁷ + 10⁹ v⁴) 2^m 2^v v⁶ · 2^v v!`.

**The hypotheses** (`QuadParams H κ γ n`): `m ≥ 3`; the overlap gap `γ` at `θ`
(`OverlapGap H θ γ`, from which S2's moment bound starts); `κ > 0` with the planting bound
`2^{m+v+1} v^v κ⁴ ≤ 1` (S1: `μ(G_C) ≥ 1/2` and `r_C ≤ 4`) and the moment constant
`momentConst H κ⁴ = m² 2^{m+v} κ⁴ ≤ 1/10` (S2); the size `n ≥ 2v` (for a pattern without
isolated vertices and with a proper 2-colouring there is a copy in the square host, and
`M ≥ c_M n^v`; the theorems take `InterpHyp H 2` and the colouring beside `QuadParams`, since
`C₅` meets `InterpHyp` and `QuadParams` and has no copy there); the moment threshold
`(v · momentOrder 8 n)^v ≤ n^γ` of S2 at the tail `n^{−8}`
(`momentOrder 8 n = 11⌈log₂ n⌉`); and the degree threshold `9 log n + log 4 ≤ u⁴ = np` of S2.
The remaining hypotheses of `queryBound_closing` follow: `0 ≤ κ⁴ ≤ 1`, `p ≤ κ⁴ n^{−θ}`,
`m p ≤ 1/2` (from the planting bound, as `θ ≥ 0`), `R² = u⁶ ≥ 12` (from the degree threshold,
as `n ≥ 8`), and `H` triangle-free (`InterpHyp.cliqueFree_three`). Two helpers discharge the
thresholds for all large `n`: `pow_mul_clog_le` (a polynomial in `⌈log₂ n⌉` against `n`, by
induction from one value, `moment_threshold`) and `degree_threshold` (`log n ≤ s/ρ` for
`s = n^ρ`).

## Main results

* `finding_bound_quad`, `finding_bound_quad_std` (the planted finding bound at the parameters):
  every algorithm on the slots of the square host that outputs a vertex set, with `t` XOR
  (resp. value) queries, succeeds under the planted law `ν = posMix` (outputs the vertex set of a
  copy present in the input) with average probability `σ` satisfying
  `√σ ≤ (t + v²) √K_H/(κ n^r)`, resp. `√σ ≤ (2t + v²) √K_H/(κ n^r)`. This is `finding_bound`
  (resp. `finding_bound_std`, the library's `theorem_4_1` / `theorem_4_1_std` with the `v²`-query
  verifier `copyVerifier` and its completeness and soundness) with the full contract of section 4:
  the comparison map `Υ = upsilonS` maps `|μ⟩` to `|ν⟩` (`upsilonS_mulVec_ket`, `m ≥ 3`), its
  coefficients `α = alphaS`, `β = betaS` are nonnegative, `CompBound` holds on every finite
  workspace, in particular the verified one (`queryBound_closing`), and
  `sup_e α_e + ∑_e β_e ≤ K_H n^{−2} D^{−1/2}`.
* `promised_square_bound_quad` (the promised square bound): an algorithm that decides, with
  `t` XOR queries to the cross-edge bits and error at most `1/3` on every input of
  `PromisedCopies H n n` (at most one copy), whether `bipGraph x` contains a copy of `H` satisfies
  `(3/2)·2^{−v} ≤ (192(v + 2)t + v²) √K_H/(κ n^r)`: the masked finder of `Subgraph.Finder` at
  `96(v + 2)t` value queries (`promised_finding_bound_of_forall`), against the same contract.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The parameters -/

section Parameters

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The planting exponent** `θ = (v − 2)/(m − 1)` of the notes. -/
noncomputable def thetaS : ℝ := ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)

/-- **The exponent at `d = 2`**: `r(H, 2) = 1 + (1 − θ)/4`. -/
theorem expo_two_eq : expo H 2 = 1 + (1 - thetaS H) / 4 := by
  unfold expo thetaS
  push_cast
  ring

/-- **The constant of the closing condition on the square host**: `K_H = closingConst H c_M` at
`c_M = (2^v v!)^{−1}`, the copy-count constant of `Host.card_slotCopies_square_bounds`. -/
noncomputable def squareConst : ℝ :=
  closingConst H (2 ^ Fintype.card V * ((Fintype.card V).factorial : ℝ))⁻¹

theorem squareConst_eq : squareConst H
    = (3 * 10 ^ 7 + 10 ^ 9 * (Fintype.card V : ℝ) ^ 4) * 2 ^ H.edgeFinset.card
      * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6
      * (2 ^ Fintype.card V * ((Fintype.card V).factorial : ℝ)) := by
  unfold squareConst closingConst
  rw [div_inv_eq_mul]

theorem squareConst_nonneg : 0 ≤ squareConst H := by
  rw [squareConst_eq]
  positivity

/-- **The hypotheses on the parameters** at `d = 2` for the side length `n`, the constant `κ`
(the density is `p = κ⁴ n^{−θ}`) and the overlap gap `γ`; see the module docstring. -/
structure QuadParams (κ γ : ℝ) (n : ℕ) : Prop where
  /-- At least three edges (the local map at `d = 2 < m` and S4's families). -/
  edges : 3 ≤ H.edgeFinset.card
  /-- The overlap gap `γ` at `θ = (v − 2)/(m − 1)` (S2). -/
  gap : OverlapGap H (thetaS H) γ
  /-- `κ > 0`. -/
  pos : 0 < κ
  /-- The planting bound `2^{m+v+1} v^v κ⁴ ≤ 1` (S1). -/
  plant : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
    * κ ^ 4 ≤ 1
  /-- The moment constant `m² 2^{m+v} κ⁴ ≤ 1/10` (S2). -/
  moment_const : momentConst H (κ ^ 4) ≤ 1 / 10
  /-- The size `n ≥ 2v` (with a proper 2-colouring of `H` and no isolated vertex, a copy exists
  in the square host and `M ≥ n^v/(2^v v!)`). -/
  size : 2 * Fintype.card V ≤ n
  /-- The moment threshold of S2 at the tail `n^{−8}`: `(v · 11⌈log₂ n⌉)^v ≤ n^γ`. -/
  moment : ((Fintype.card V * momentOrder 8 n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ
  /-- The degree threshold of S2 at the tail `n^{−8}`: `9 log n + log 4 ≤ np = u⁴`, with
  `u = κ n^{(1−θ)/4}`. -/
  degree : 9 * Real.log n + Real.log 4 ≤ (κ * (n : ℝ) ^ ((1 - thetaS H) / 4)) ^ 4

variable {H}

/-- `v ≥ 4` and `θ ≥ 0` under the hypotheses (a triangle-free pattern with `m ≥ 3`). -/
theorem thetaS_nonneg (hH : InterpHyp H 2) (hm : 3 ≤ H.edgeFinset.card) : 0 ≤ thetaS H := by
  have hv := four_le_card_of_cliqueFree (hH.cliqueFree_three le_rfl) hm
  have hv' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv
  have hm' : (3 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hm
  unfold thetaS
  exact div_nonneg (by linarith) (by linarith)

/-- **A density at the parameters**: for `n ≥ 1`, `0 < κ`, `κ⁴ ≤ 1/2` and `θ ≥ 0`, there is a
`q : Density` with `q.p = κ⁴ n^{−θ}`. -/
theorem exists_density {κ θ : ℝ} (hκ : 0 < κ) (hκ2 : κ ^ 4 ≤ 1 / 2) (hθ : 0 ≤ θ) {n : ℕ}
    (hn : 1 ≤ n) : ∃ q : Density, q.p = κ ^ 4 * (n : ℝ) ^ (-θ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (n : ℝ) ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hr0 : 0 < (n : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
  exact ⟨⟨κ ^ 4 * (n : ℝ) ^ (-θ), by positivity,
    (mul_le_of_le_one_right (by positivity) hr).trans hκ2⟩, rfl⟩

/-- **The mean degree** `D = np = u⁴` with `u = κ n^{(1−θ)/4}`. -/
theorem n_mul_p_eq {κ θ : ℝ} {n : ℕ} (hn : 1 ≤ n) {q : Density}
    (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-θ)) :
    (n : ℝ) * q.p = (κ * (n : ℝ) ^ ((1 - θ) / 4)) ^ 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hq, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 - θ) / 4)) 4, ← Real.rpow_mul hn0.le,
    show (1 - θ) / 4 * ((4 : ℕ) : ℝ) = 1 + -θ by push_cast; ring, Real.rpow_add hn0,
    Real.rpow_one]
  ring

/-- **The radius** `R = D^{3/4} = u³`. -/
theorem radiusS_eq {κ θ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) {q : Density}
    (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-θ)) :
    radiusS n q = (κ * (n : ℝ) ^ ((1 - θ) / 4)) ^ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 ≤ κ * (n : ℝ) ^ ((1 - θ) / 4) := mul_nonneg hκ (Real.rpow_nonneg hn0.le _)
  unfold radiusS
  rw [n_mul_p_eq hn hq, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hu,
    show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `D^{−1/2} = u^{−2}`. -/
theorem n_mul_p_rpow_eq {κ θ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) {q : Density}
    (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-θ)) :
    ((n : ℝ) * q.p) ^ (-(1 : ℝ) / 2) = ((κ * (n : ℝ) ^ ((1 - θ) / 4)) ^ 2)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 ≤ κ * (n : ℝ) ^ ((1 - θ) / 4) := mul_nonneg hκ (Real.rpow_nonneg hn0.le _)
  rw [n_mul_p_eq hn hq, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hu,
    show ((4 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu,
    Real.rpow_natCast]

/-- `n u = κ n^{1 + (1−θ)/4}`. -/
theorem mul_scale_eq (κ θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (κ * (n : ℝ) ^ ((1 - θ) / 4)) = κ * (n : ℝ) ^ (1 + (1 - θ) / 4) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn0, Real.rpow_one]
  ring

/-- **The square root of the closing bound**: `√(K n^{−2} D^{−1/2}) = √K/(κ n^{1 + (1−θ)/4})`
for `K ≥ 0`. -/
theorem sqrt_closing_eq {K κ θ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {q : Density} (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-θ)) :
    Real.sqrt (K * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(1 : ℝ) / 2)))
      = Real.sqrt K / (κ * (n : ℝ) ^ (1 + (1 - θ) / 4)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 < κ * (n : ℝ) ^ ((1 - θ) / 4) := mul_pos hκ (Real.rpow_pos_of_pos hn0 _)
  rw [n_mul_p_rpow_eq hκ.le hn hq, ← mul_scale_eq κ θ hn,
    show ((n : ℝ) ^ 2)⁻¹ * ((κ * (n : ℝ) ^ ((1 - θ) / 4)) ^ 2)⁻¹
      = (((n : ℝ) * (κ * (n : ℝ) ^ ((1 - θ) / 4))) ^ 2)⁻¹ by rw [← mul_inv, ← mul_pow],
    Real.sqrt_mul hK, Real.sqrt_inv, Real.sqrt_sq (by positivity)]
  exact (div_eq_mul_inv _ _).symm

end Parameters

/-! ## The thresholds for all large `n` -/

section Thresholds

/-- `log 2 ≥ 1/2`. -/
private lemma half_le_log_two : 1 / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at this ⊢
  linarith

/-- `(k + 1)^e ≤ 2 k^e` for `2e ≤ k`: `(1 + 1/k)^e ≤ e^{e/k} ≤ e^{1/2} ≤ 2`. -/
theorem succ_pow_le_two_mul_pow {k e : ℕ} (hk : 0 < k) (he : 2 * e ≤ k) :
    (k + 1) ^ e ≤ 2 * k ^ e := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he' : (2 : ℝ) * e ≤ k := by exact_mod_cast he
  have h1 : ((k : ℝ) + 1) ^ e ≤ (k : ℝ) ^ e * Real.exp (e / k) := by
    have hsplit : (k : ℝ) + 1 = k * (1 + 1 / k) := by field_simp
    rw [hsplit, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (1 + 1 / (k : ℝ)) ^ e ≤ (Real.exp (1 / k)) ^ e := by
          refine pow_le_pow_left₀ (by positivity) ?_ e
          linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp (e / k) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp ((e : ℝ) / k) ≤ 2 := by
    calc Real.exp ((e : ℝ) / k) ≤ Real.exp (Real.log 2) := by
          refine Real.exp_le_exp.2 ?_
          rw [div_le_iff₀ hk']
          nlinarith [half_le_log_two]
      _ = 2 := Real.exp_log (by norm_num)
  have h3 : ((k : ℝ) + 1) ^ e ≤ 2 * (k : ℝ) ^ e := by
    have := pow_nonneg hk'.le e
    nlinarith
  exact_mod_cast h3

/-- **A polynomial in `⌈log₂ n⌉` against `n`, from one value**: if `(a k₀)^e ≤ 2^{k₀ − 1}`,
`k₀ ≥ 1` and `2e ≤ k₀`, then `(a ⌈log₂ n⌉)^e ≤ n` for every `n ≥ 2^{k₀}`. -/
theorem pow_mul_clog_le {a e k₀ n : ℕ} (hk₀ : 1 ≤ k₀) (he : 2 * e ≤ k₀)
    (h0 : (a * k₀) ^ e ≤ 2 ^ (k₀ - 1)) (hn : 2 ^ k₀ ≤ n) : (a * Nat.clog 2 n) ^ e ≤ n := by
  have hk : k₀ ≤ Nat.clog 2 n :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (hn.trans (Nat.le_pow_clog (by norm_num) n))
  have hind : ∀ k, k₀ ≤ k → (a * k) ^ e ≤ 2 ^ (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h0
    | succ k hk ih =>
      have hstep := succ_pow_le_two_mul_pow (k := k) (e := e) (by omega) (by omega)
      calc (a * (k + 1)) ^ e = a ^ e * (k + 1) ^ e := mul_pow _ _ _
        _ ≤ a ^ e * (2 * k ^ e) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (a * k) ^ e := by rw [mul_pow]; ring
        _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (k + 1 - 1) := by
            rw [← pow_succ']
            congr 1
            omega
  have h2 : 1 < n := lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) hn
  have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h2
  rw [Nat.pred_eq_sub_one] at hlt
  exact (hind _ hk).trans hlt.le

/-- `s ≤ x^{1/k}` from `s^k ≤ x`, for `s ≥ 0` and `k ≥ 1`. -/
theorem le_rpow_of_pow_le {s x : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k) (h : s ^ k ≤ x) :
    s ≤ x ^ ((1 : ℝ) / k) := by
  calc s = (s ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hs hk.ne').symm
    _ ≤ x ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = x ^ ((1 : ℝ) / k) := by rw [one_div]

/-- **The moment threshold** `(v · momentOrder 8 n)^v ≤ n^{1/g}` for all `n ≥ 2^{k₀}`, from
`(11 v k₀)^{vg} ≤ 2^{k₀ − 1}` and `2vg ≤ k₀` (`momentOrder 8 n = 11⌈log₂ n⌉`). -/
theorem moment_threshold {v g k₀ n : ℕ} (hg : 0 < g) (hk₀ : 1 ≤ k₀) (he : 2 * (v * g) ≤ k₀)
    (h0 : (v * 11 * k₀) ^ (v * g) ≤ 2 ^ (k₀ - 1)) (hn : 2 ^ k₀ ≤ n) :
    ((v * momentOrder 8 n : ℕ) : ℝ) ^ v ≤ (n : ℝ) ^ ((1 : ℝ) / g) := by
  have h := pow_mul_clog_le hk₀ he h0 hn
  have hmo : v * momentOrder 8 n = v * 11 * Nat.clog 2 n := by
    unfold momentOrder
    ring
  rw [hmo]
  set x : ℝ := ((v * 11 * Nat.clog 2 n : ℕ) : ℝ) ^ v with hx
  have hxg : x ^ g ≤ n := by
    rw [hx, ← pow_mul]
    exact_mod_cast h
  exact le_rpow_of_pow_le (by positivity) hg hxg

/-- **The degree threshold** `9 log n + log 4 ≤ (κ s)⁴` with `s = n^ρ`, from
`9/ρ + 3 ≤ κ⁴ s³`: `log n = log s/ρ ≤ s/ρ` and `log 4 ≤ 3 ≤ 3s`. -/
theorem degree_threshold {κ ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n)
    (h : 9 / ρ + 3 ≤ κ ^ 4 * ((n : ℝ) ^ ρ) ^ 3) :
    9 * Real.log n + Real.log 4 ≤ (κ * (n : ℝ) ^ ρ) ^ 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set s := (n : ℝ) ^ ρ with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hn1 hρ.le
  have hlogs : Real.log s = ρ * Real.log n := Real.log_rpow hn0 ρ
  have hlog : Real.log n ≤ s / ρ := by
    rw [le_div_iff₀ hρ, mul_comm, ← hlogs]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
    linarith
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  calc 9 * Real.log n + Real.log 4 ≤ 9 * (s / ρ) + 3 * s := by nlinarith
    _ = (9 / ρ + 3) * s := by ring
    _ ≤ κ ^ 4 * s ^ 3 * s := mul_le_mul_of_nonneg_right h (by linarith)
    _ = (κ * s) ^ 4 := by ring

end Thresholds

/-! ## The planted finding bound and the promised square bound -/

section Bounds

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **The closing step at the parameters**: under `InterpHyp H 2`, a proper 2-colouring of `H`
and `QuadParams`, for `q.p = κ⁴ n^{−θ}`, the
comparison map `upsilonS` at `R = D^{3/4}` maps `|μ⟩` to `|ν⟩`, has nonnegative coefficients,
satisfies `CompBound` on every finite workspace, and `√(sup α + ∑ β) ≤ √K_H/(κ n^r)`. -/
theorem quad_contract (hH : InterpHyp H 2) (col : H.Coloring Bool) {κ γ : ℝ} {n : ℕ}
    (hP : QuadParams H κ γ n) (hE : H.edgeFinset.Nonempty) [Nonempty ((Host.square n).Copy H)]
    (q : Density) (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-thetaS H)) :
    upsilonS (Host.square n) hE q (radiusS n q) *ᵥ (negDist (Host.square n) H hE q).ket
        = (posMix (Host.square n) H hE q).ket
      ∧ 0 ≤ alphaS (Host.square n) H q (radiusS n q)
      ∧ 0 ≤ betaS (Host.square n) H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹
      ∧ (∀ (Y : Type) [Fintype Y] [DecidableEq Y],
          CompBound (negDist (Host.square n) H hE q)
            (fun cy : (posMix (Host.square n) H hE q).Supp => cy.1.2) (fun x => x)
            (upsilonS (Host.square n) hE q (radiusS n q))
            (fun _ => alphaS (Host.square n) H q (radiusS n q))
            (fun _ => betaS (Host.square n) H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹) Y)
      ∧ Real.sqrt ((⨆ _e : Fin n × Fin n, alphaS (Host.square n) H q (radiusS n q))
          + ∑ _e : Fin n × Fin n,
            betaS (Host.square n) H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹)
        ≤ Real.sqrt (squareConst H) / (κ * (n : ℝ) ^ expo H 2) := by
  have hm := hP.edges
  have hT := hH.cliqueFree_three le_rfl
  have hv := four_le_card_of_cliqueFree hT hm
  have hn := hP.size
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hκ := hP.pos
  have hθ0 := thetaS_nonneg hH hm
  -- the planting bound gives `κ⁴ ≤ 1` and `m κ⁴ ≤ 1/2`
  have hm2 : (2 : ℝ) * H.edgeFinset.card
      ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V := by
    have h1 : (H.edgeFinset.card : ℝ) ≤ 2 ^ H.edgeFinset.card := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
    have h3 : (2 : ℝ) ^ (H.edgeFinset.card + 1) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) * H.edgeFinset.card ≤ 2 * 2 ^ H.edgeFinset.card := by linarith
      _ = 2 ^ (H.edgeFinset.card + 1) := by ring
      _ ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) := h3
      _ = 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hplant := hP.plant
  have hκ4 : κ ^ 4 ≤ 1 := by
    have h2 : (1 : ℝ) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1)
        * (Fintype.card V : ℝ) ^ Fintype.card V := by
      have := (show (2 : ℝ) * 1 ≤ 2 * H.edgeFinset.card by
        have : (1 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast (by omega : 1 ≤ H.edgeFinset.card)
        linarith)
      linarith
    nlinarith [pow_nonneg hκ.le 4]
  have hrp : (n : ℝ) ^ (-thetaS H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
  have hrp0 : 0 ≤ (n : ℝ) ^ (-thetaS H) := Real.rpow_nonneg (by linarith) _
  have hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2 := by
    rw [hq]
    have : (H.edgeFinset.card : ℝ) * κ ^ 4 ≤ 1 / 2 := by nlinarith [pow_nonneg hκ.le 4]
    calc (H.edgeFinset.card : ℝ) * (κ ^ 4 * (n : ℝ) ^ (-thetaS H))
        ≤ (H.edgeFinset.card : ℝ) * (κ ^ 4 * 1) := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one]; exact this
  -- the degree threshold in the form of `queryBound_closing`, and `R² ≥ 12`
  have hD : 9 * Real.log n + Real.log 4 ≤ n * q.p := by
    rw [n_mul_p_eq hn1 hq]
    exact hP.degree
  set u := κ * (n : ℝ) ^ ((1 - thetaS H) / 4) with hu_def
  have hu0 : 0 ≤ u := mul_nonneg hκ.le (Real.rpow_nonneg (by linarith) _)
  have hu4 : 12 ≤ u ^ 4 := by
    have hlog8 : 3 / 2 ≤ Real.log n := by
      have h8 : (8 : ℝ) ≤ n := by
        have : (8 : ℕ) ≤ n := by omega
        exact_mod_cast this
      have hl : Real.log 8 ≤ Real.log n := Real.log_le_log (by norm_num) h8
      have h82 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      linarith [half_le_log_two]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have := hP.degree
    rw [← hu_def] at this
    linarith
  have hu1 : 1 ≤ u := by
    by_contra h
    have : u ^ 4 ≤ 1 := pow_le_one₀ hu0 (not_le.mp h).le
    linarith
  have hR12 : 12 ≤ radiusS n q ^ 2 := by
    rw [radiusS_eq hκ.le hn1 hq, ← hu_def, ← pow_mul]
    calc (12 : ℝ) ≤ u ^ 4 := hu4
      _ ≤ u ^ (3 * 2) := pow_le_pow_right₀ hu1 (by norm_num)
  -- the copy count
  have hcount : (2 ^ Fintype.card V * ((Fintype.card V).factorial : ℝ))⁻¹
      * (n : ℝ) ^ Fintype.card V ≤ Fintype.card ((Host.square n).Copy H) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    unfold Host.Copy
    rw [Fintype.card_coe]
    exact_mod_cast (Host.card_slotCopies_square_bounds col hH.noIsolated hn).1
  have hcM : 0 < (2 ^ Fintype.card V * ((Fintype.card V).factorial : ℝ))⁻¹ := by positivity
  have aux := queryBound_closing hE q hH.overlapHyp hP.gap hT hm hn2 (pow_nonneg hκ.le 4) hκ4
    hplant hq.le hmp hP.moment_const hP.moment hD hR12 hcM hcount
  have hD0 : 0 < (n : ℝ) * q.p := mul_pos (by linarith) q.pos
  have hR : 0 < radiusS n q := Real.rpow_pos_of_pos hD0 _
  refine ⟨upsilonS_mulVec_ket hm hR, alphaS_nonneg q hR, betaS_nonneg _ (by positivity),
    fun Y _ _ => (aux Y).1, ?_⟩
  calc _ ≤ Real.sqrt (closingConst H (2 ^ Fintype.card V * ((Fintype.card V).factorial : ℝ))⁻¹
        * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(1 : ℝ) / 2))) :=
        Real.sqrt_le_sqrt (aux Unit).2
    _ = Real.sqrt (squareConst H) / (κ * (n : ℝ) ^ expo H 2) := by
        rw [expo_two_eq]
        exact sqrt_closing_eq (squareConst_nonneg H) hκ hn1 hq

/-- **The planted finding bound at the parameters, XOR model** (the plan's section 4 with S4's
query bound). Under `InterpHyp H 2`, a proper 2-colouring and `QuadParams H κ γ n`, let `q` be a
density with `q.p = κ⁴ n^{−θ}`. Every algorithm with `t` XOR queries to the slots of the square
host that outputs a vertex set succeeds under the planted law `ν` (outputs the vertex set of a
copy present in the input) with average probability `σ` satisfying
`√σ ≤ (t + v²) √K_H/(κ n^r)`, `r = expo H 2`. -/
theorem finding_bound_quad (hH : InterpHyp H 2) (col : H.Coloring Bool) {κ γ : ℝ} {n : ℕ}
    (hP : QuadParams H κ γ n) (hE : H.edgeFinset.Nonempty) [Nonempty ((Host.square n).Copy H)]
    (q : Density) (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-thetaS H)) {X : Type} [Fintype X]
    [DecidableEq X] (A : QAlg (Fin n × Fin n) Bool (Finset (Fin n ⊕ Fin n)) X) (t : ℕ) :
    Real.sqrt ((posMix (Host.square n) H hE q).avgXorSuccessProb A t (fun cy => cy.2)
        (fun cy o => (Host.square n).VertsOut H cy.2 o))
      ≤ ((t : ℝ) + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (squareConst H) / (κ * (n : ℝ) ^ expo H 2)) := by
  obtain ⟨hU, hα, hβ, h41, hS⟩ := quad_contract hH col hP hE q hq
  exact (finding_bound (Host.square n) H hE q _ hU (fun _ => hα) (fun _ => hβ) A t
    (h41 _)).trans
    (mul_le_mul_of_nonneg_left hS (by positivity))

/-- **The planted finding bound at the parameters, value-oracle model**: `t` value queries give
the factor `2t + v²` (the library's `theorem_4_1_std`, through `finding_bound_std`). -/
theorem finding_bound_quad_std (hH : InterpHyp H 2) (col : H.Coloring Bool) {κ γ : ℝ} {n : ℕ}
    (hP : QuadParams H κ γ n) (hE : H.edgeFinset.Nonempty) [Nonempty ((Host.square n).Copy H)]
    (q : Density) (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-thetaS H)) {X : Type} [Fintype X]
    [DecidableEq X] (A : QAlg (Fin n × Fin n) Bool (Finset (Fin n ⊕ Fin n)) X) (t : ℕ) :
    Real.sqrt ((posMix (Host.square n) H hE q).avgSuccessProb A t (fun cy => cy.2)
        (fun cy o => (Host.square n).VertsOut H cy.2 o))
      ≤ (2 * (t : ℝ) + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (squareConst H) / (κ * (n : ℝ) ^ expo H 2)) := by
  obtain ⟨hU, hα, hβ, h41, hS⟩ := quad_contract hH col hP hE q hq
  exact (finding_bound_std (Host.square n) H hE q _ hU (fun _ => hα) (fun _ => hβ) A t
    (h41 _)).trans
    (mul_le_mul_of_nonneg_left hS (by positivity))

/-- **The promised square bound** (the plan's S5). Under `InterpHyp H 2`, a proper 2-colouring
and `QuadParams H κ γ n`, an algorithm that decides with `t` XOR queries to the cross-edge bits
`x : Fin n × Fin n → Bool`, with error at most `1/3` on every input whose graph `bipGraph x` has
at most one copy of `H` (`PromisedCopies H n n`), whether `bipGraph x` contains a copy of `H`,
satisfies `(3/2)·2^{−v} ≤ (192(v + 2)t + v²) √K_H/(κ n^r)`, `r = expo H 2`. -/
theorem promised_square_bound_quad (hH : InterpHyp H 2) (col : H.Coloring Bool) {κ γ : ℝ}
    {n : ℕ} (hP : QuadParams H κ γ n) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg (Fin n × Fin n) Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (squareConst H) / (κ * (n : ℝ) ^ expo H 2)) := by
  have hm := hP.edges
  have hn := hP.size
  have hE : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
  have : Nonempty ((Host.square n).Copy H) := Host.nonempty_copy_square col hH.noIsolated hn
  have hθ0 := thetaS_nonneg hH hm
  have hκ := hP.pos
  have hv := four_le_card_of_cliqueFree (hH.cliqueFree_three le_rfl) hm
  have hκ2 : κ ^ 4 ≤ 1 / 2 := by
    have hv1 : 1 ≤ Fintype.card V := by omega
    have h2 : (2 : ℝ) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1)
        * (Fintype.card V : ℝ) ^ Fintype.card V := by
      have h1 : (2 : ℝ) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V :=
        one_le_pow₀ (by exact_mod_cast hv1)
      nlinarith
    nlinarith [hP.plant, pow_nonneg hκ.le 4]
  obtain ⟨q, hq⟩ := exists_density hκ hκ2 hθ0 (by omega : 1 ≤ n)
  obtain ⟨hU, hα, hβ, h41, hS⟩ := quad_contract hH col hP hE q hq
  exact (promised_finding_bound_of_forall (Host.square n) H hE q _ hU (fun _ => hα) (fun _ => hβ)
    h41 A t (Host.xorComputes_square hA)).trans (mul_le_mul_of_nonneg_left hS (by positivity))

end Bounds

end QuantumQueryProblems.FourCycle.Subgraph
