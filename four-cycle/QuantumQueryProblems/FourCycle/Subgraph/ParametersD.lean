import QuantumQueryProblems.FourCycle.Subgraph.QueryBoundD
import QuantumQueryProblems.FourCycle.Subgraph.Parameters

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the parameters at degree `d`

Milestone S8 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, the parameters of the degree-`d`
bound (the counterpart of S5's `Subgraph.Parameters`, which it does not change), shared by the
endpoints `Subgraph.Cycles`, `Subgraph.Heawood` (square host) and the general theorem
`Subgraph.General` (complete host).

**The parameters.** The resolvent power is `b = resPow d = ⌈d/2⌉` (so `d ≤ 2b`), the density
`p = κ^{d+2} n^{−θ}` with `θ = thetaS H = (v − 2)/(m − 1)`, so `D = np = u^{d+2}` with the scale
`u = κ n^{(1−θ)/(d+2)}` (`n_mul_p_eq_d`, `scaleD_eq_d`), the radius `R = D^{(d+1)/(d+2)} = u^{d+1}`
and the copy constant `c_M = copyConst v = (2^v v!)⁻¹` (for `n ≥ 2v`, the complete host has
`n^v ≤ 2^v v! M` when `H` has no isolated vertex, and the square host when moreover `H` has a
proper 2-colouring; without one it may have no copy at all, so the theorems take the copy count,
or the colouring, separately). Beside `InterpHyp H d`, which the theorems also take separately,
`DegParams H d κ γ n` collects the hypotheses of S8's `queryBoundD_closing` at these parameters:
`d + 2 ≤ v`, `d < m`, the overlap gap `γ`, the planting bound
`2^{m+v+1} v^v κ^{d+2} ≤ 1`, the moment constant `m² 2^{m+v} κ^{d+2} ≤ 1/10`, the size `n ≥ 2v`,
the moment threshold `(v q_A)^v ≤ n^γ` and the degree threshold `(A + 1) log n + log 4 ≤ u^{d+2}`
at `A = tailExp d = 11d + 8`, the scale `u ≥ scaleMin d v` and `n ≥ tailConstD H d b c_M`.

**The thresholds for all large `n`** (`moment_threshold_d`, `degree_threshold_d`): the forms of
S5's `moment_threshold` and `degree_threshold` for any tail exponent, any degree and any gap:
`(a⌈log₂ n⌉)^v ≤ n^γ` for `n ≥ 2^{k₀}` from `(a k₀)^e ≤ 2^{k₀−1}`, `2e ≤ k₀` and `v ≤ γ e`; and
`(A + 1) log n + log 4 ≤ (κ s)^e` from `(A + 1)/ρ + 3 ≤ κ^e s^{e−1}` with `s = n^ρ`, for
`ρ > 0` and `n ≥ 1` (`s ≥ 1` alone does not suffice).

**The bounds** (under `InterpHyp H d` and `DegParams`, on any host `T` with
`n^v ≤ 2^v v! M`): `deg_contract` (the map sends `|μ⟩` to
`|ν⟩`, nonnegative coefficients, `CompBound` on every finite workspace, and
`√(sup α + ∑ β) ≤ √K_H/(√(κ^d) n^r)` with `K_H = degConst H d` and `r = expo H d`),
`finding_bound_deg`, `finding_bound_deg_std` (the planted finding bound in the XOR and value
models, factors `t + v²` and `2t + v²`) and `promised_bound_deg` (the promised decision bound
`(3/2) 2^{−v} ≤ (192(v + 2)t + v²) √K_H/(√(κ^d) n^r)`), and on the square host
`promised_square_bound_deg` (inputs `PromisedCopies H n n`, a proper 2-colouring).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open scoped Matrix

/-! ## The parameters -/

section Parameters

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The resolvent power** `b = ⌈d/2⌉`. -/
def resPow (d : ℕ) : ℕ := (d + 1) / 2

theorem le_two_mul_resPow (d : ℕ) : d ≤ 2 * resPow d := by unfold resPow; omega

/-- **The copy constant** `c_M = (2^v v!)⁻¹`: the hosts here have `M ≥ c_M n^v` copies. -/
noncomputable def copyConst (v : ℕ) : ℝ := (2 ^ v * (v.factorial : ℝ))⁻¹

theorem copyConst_pos (v : ℕ) : 0 < copyConst v := by unfold copyConst; positivity

/-- **The constant of the closing condition at degree `d`**: `K_H = closingConstD + 1` at
`b = ⌈d/2⌉` and `c_M = (2^v v!)⁻¹`. -/
noncomputable def degConst (d : ℕ) : ℝ :=
  closingConstD H d (resPow d) (copyConst (Fintype.card V)) + 1

theorem degConst_nonneg (d : ℕ) : 0 ≤ degConst H d := by
  unfold degConst
  have := closingConstD_nonneg (H := H) d (resPow d) (copyConst_pos (Fintype.card V)).le
  linarith

/-- **The hypotheses on the parameters** at degree `d` for the side length `n`, the constant `κ`
(the density is `p = κ^{d+2} n^{−θ}`) and the overlap gap `γ`; see the module docstring. -/
structure DegParams (d : ℕ) (κ γ : ℝ) (n : ℕ) : Prop where
  /-- `d + 2 ≤ v` (the level counts of `Subgraph.QueryBoundD`). -/
  verts : d + 2 ≤ Fintype.card V
  /-- `d < m` (the local map at degree `d`). -/
  edges : d < H.edgeFinset.card
  /-- The overlap gap `γ` at `θ = (v − 2)/(m − 1)` (S2). -/
  gap : OverlapGap H (thetaS H) γ
  /-- `κ > 0`. -/
  pos : 0 < κ
  /-- The planting bound `2^{m+v+1} v^v κ^{d+2} ≤ 1` (S1). -/
  plant : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
    * κ ^ (d + 2) ≤ 1
  /-- The moment constant `m² 2^{m+v} κ^{d+2} ≤ 1/10` (S2). -/
  moment_const : momentConst H (κ ^ (d + 2)) ≤ 1 / 10
  /-- The size `n ≥ 2v` (with it, a copy exists and `M ≥ n^v/(2^v v!)` on the complete host
  for `H` without isolated vertices, and on the square host for such an `H` with a proper
  2-colouring; these host facts are hypotheses of the theorems, not consequences of this
  field). -/
  size : 2 * Fintype.card V ≤ n
  /-- The moment threshold of S2 at the tail `n^{−A}`, `A = 11d + 8`. -/
  moment : ((Fintype.card V * momentOrder (tailExp d) n : ℕ) : ℝ) ^ Fintype.card V
    ≤ (n : ℝ) ^ γ
  /-- The degree threshold of S2 at the tail `n^{−A}`: `(A + 1) log n + log 4 ≤ np = u^{d+2}`,
  with `u = κ n^{(1−θ)/(d+2)}`. -/
  degree : (tailExp d + 1) * Real.log n + Real.log 4
    ≤ (κ * (n : ℝ) ^ ((1 - thetaS H) / ((d : ℝ) + 2))) ^ (d + 2)
  /-- The scale `u ≥ scaleMin d v` (the absorption conditions of (14) and (15)). -/
  scale : scaleMin d (Fintype.card V) ≤ κ * (n : ℝ) ^ ((1 - thetaS H) / ((d : ℝ) + 2))
  /-- `n ≥ tailConstD H d b c_M` (the tails are absorbed). -/
  tail : tailConstD H d (resPow d) (copyConst (Fintype.card V)) ≤ n

variable {H}

/-- `θ ≥ 0` for `v ≥ 2` and `m ≥ 2`. -/
theorem thetaS_nonneg_of (hv : 2 ≤ Fintype.card V) (hm : 2 ≤ H.edgeFinset.card) :
    0 ≤ thetaS H := by
  have hv' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv
  have hm' : (2 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hm
  unfold thetaS
  exact div_nonneg (by linarith) (by linarith)

/-- `r(H, d) = 1 + (1 − θ) d/(2(d + 2))` with `θ = thetaS H`. -/
theorem expo_eq_thetaS (d : ℕ) :
    expo H d = 1 + (1 - thetaS H) * d / (2 * (d + 2)) := rfl

/-- **A density at the parameters**: for `n ≥ 1`, `0 < κ`, `κ^{d+2} ≤ 1/2` and `θ ≥ 0`, there is a
`q : Density` with `q.p = κ^{d+2} n^{−θ}`. -/
theorem exists_density_d {κ θ : ℝ} {d : ℕ} (hκ : 0 < κ) (hκ2 : κ ^ (d + 2) ≤ 1 / 2)
    (hθ : 0 ≤ θ) {n : ℕ} (hn : 1 ≤ n) : ∃ q : Density, q.p = κ ^ (d + 2) * (n : ℝ) ^ (-θ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (n : ℝ) ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hr0 : 0 < (n : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
  exact ⟨⟨κ ^ (d + 2) * (n : ℝ) ^ (-θ), by positivity,
    (mul_le_of_le_one_right (by positivity) hr).trans hκ2⟩, rfl⟩

/-- **The mean degree** `D = np = u^{d+2}` with `u = κ n^{(1−θ)/(d+2)}`. -/
theorem n_mul_p_eq_d {κ θ : ℝ} {d n : ℕ} (hn : 1 ≤ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-θ)) :
    (n : ℝ) * q.p = (κ * (n : ℝ) ^ ((1 - θ) / ((d : ℝ) + 2))) ^ (d + 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hq, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 - θ) / ((d : ℝ) + 2))) (d + 2),
    ← Real.rpow_mul hn0.le,
    show (1 - θ) / ((d : ℝ) + 2) * ((d + 2 : ℕ) : ℝ) = 1 + -θ by push_cast; field_simp; ring,
    Real.rpow_add hn0, Real.rpow_one]
  ring

/-- **The scale** `scaleD n q d = D^{1/(d+2)} = κ n^{(1−θ)/(d+2)}`. -/
theorem scaleD_eq_d {κ θ : ℝ} (hκ : 0 ≤ κ) {d n : ℕ} (hn : 1 ≤ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-θ)) :
    scaleD n q d = κ * (n : ℝ) ^ ((1 - θ) / ((d : ℝ) + 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 ≤ κ * (n : ℝ) ^ ((1 - θ) / ((d : ℝ) + 2)) :=
    mul_nonneg hκ (Real.rpow_nonneg hn0.le _)
  unfold scaleD
  rw [n_mul_p_eq_d hn hq, show (1 : ℝ) / ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ)⁻¹ by push_cast; ring,
    Real.pow_rpow_inv_natCast hu (by omega)]

/-- **The square root of the closing bound**:
`√(K n^{−2} D^{−d/(d+2)}) = √K/(√(κ^d) n^{1 + (1−θ)d/(2(d+2))})` for `K ≥ 0`. -/
theorem sqrt_closing_eq_d {K κ θ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) {d n : ℕ} (hn : 1 ≤ n)
    {q : Density} (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-θ)) :
    Real.sqrt (K * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2))))
      = Real.sqrt K / (Real.sqrt (κ ^ d) * (n : ℝ) ^ (1 + (1 - θ) * d / (2 * (d + 2)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : 0 < (n : ℝ) * q.p := mul_pos hn0 q.pos
  set ρ := (1 - θ) / ((d : ℝ) + 2) with hρ
  have hs0 : 0 < (n : ℝ) ^ ρ := Real.rpow_pos_of_pos hn0 _
  rw [rpow_neg_eq_scaleD q d hD0, scaleD_eq_d hκ.le hn hq, ← hρ, mul_pow]
  have h1 : ((n : ℝ) ^ ρ) ^ d = (n : ℝ) ^ (ρ * d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have h2 : Real.sqrt ((n : ℝ) ^ (ρ * d)) = (n : ℝ) ^ (ρ * d / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
    ring_nf
  have h3 : (n : ℝ) * (n : ℝ) ^ (ρ * d / 2) = (n : ℝ) ^ (1 + (1 - θ) * d / (2 * (d + 2))) := by
    rw [Real.rpow_add hn0, Real.rpow_one, hρ]
    congr 2
    field_simp
  rw [h1, show ((n : ℝ) ^ 2)⁻¹ * (κ ^ d * (n : ℝ) ^ (ρ * d))⁻¹
      = ((n : ℝ) ^ 2 * (κ ^ d * (n : ℝ) ^ (ρ * d)))⁻¹ from (mul_inv _ _).symm,
    Real.sqrt_mul hK, Real.sqrt_inv, Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le,
    Real.sqrt_mul (by positivity), h2, ← h3]
  rw [div_eq_mul_inv]
  ring

end Parameters

/-! ## The thresholds for all large `n` -/

section Thresholds

/-- **The moment threshold for any tail and gap**: `(a⌈log₂ n⌉)^v ≤ n^γ` for every `n ≥ 2^{k₀}`,
from `(a k₀)^e ≤ 2^{k₀ − 1}`, `k₀ ≥ 1`, `2e ≤ k₀`, `a ≥ 1`, `γ ≥ 0` and `v ≤ γ e`. -/
theorem moment_threshold_d {v a e k₀ n : ℕ} {γ : ℝ} (ha : 1 ≤ a) (hk₀ : 1 ≤ k₀)
    (he : 2 * e ≤ k₀) (h0 : (a * k₀) ^ e ≤ 2 ^ (k₀ - 1)) (hn : 2 ^ k₀ ≤ n) (hγ : 0 ≤ γ)
    (hve : (v : ℝ) ≤ γ * e) : ((a * Nat.clog 2 n : ℕ) : ℝ) ^ v ≤ (n : ℝ) ^ γ := by
  have h := pow_mul_clog_le hk₀ he h0 hn
  have hn2 : 2 ≤ n := le_trans (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀) hn
  have hc : 1 ≤ Nat.clog 2 n := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) hn2)
  set x : ℕ := a * Nat.clog 2 n with hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hxe : (x : ℝ) ^ e ≤ n := by exact_mod_cast h
  calc (x : ℝ) ^ v = (x : ℝ) ^ (v : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (x : ℝ) ^ (γ * e) := Real.rpow_le_rpow_of_exponent_le hx1 hve
    _ = ((x : ℝ) ^ e) ^ γ := by
        rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) hxe hγ

/-- **The moment threshold in the form of `DegParams`**: `(v · momentOrder A n)^v ≤ n^γ` for every
`n ≥ 2^{k₀}`, from `(v (A + 3) k₀)^e ≤ 2^{k₀ − 1}`, `2e ≤ k₀`, `v ≥ 1` and `v ≤ γ e`. -/
theorem moment_threshold_order {v A e k₀ n : ℕ} {γ : ℝ} (hv : 1 ≤ v) (hk₀ : 1 ≤ k₀)
    (he : 2 * e ≤ k₀) (h0 : (v * (A + 3) * k₀) ^ e ≤ 2 ^ (k₀ - 1)) (hn : 2 ^ k₀ ≤ n)
    (hγ : 0 ≤ γ) (hve : (v : ℝ) ≤ γ * e) :
    ((v * momentOrder A n : ℕ) : ℝ) ^ v ≤ (n : ℝ) ^ γ := by
  have hmo : v * momentOrder A n = v * (A + 3) * Nat.clog 2 n := by
    unfold momentOrder; ring
  rw [hmo]
  exact moment_threshold_d (Nat.one_le_iff_ne_zero.2 (by positivity)) hk₀ he h0 hn hγ hve

/-- **The degree threshold at degree `d`**: `(A + 1) log n + log 4 ≤ (κ s)^e` with `s = n^ρ`,
from `(A + 1)/ρ + 3 ≤ κ^e s^{e−1}`, `ρ > 0`, `n ≥ 1` and `e ≥ 1`: `s ≥ 1`,
`log n = log s/ρ ≤ s/ρ` (this needs `ρ > 0`; `s ≥ 1` alone does not suffice) and
`log 4 ≤ 3 ≤ 3s`. -/
theorem degree_threshold_d {κ ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) {A e : ℕ} (he : 1 ≤ e)
    (h : ((A : ℝ) + 1) / ρ + 3 ≤ κ ^ e * ((n : ℝ) ^ ρ) ^ (e - 1)) :
    ((A : ℝ) + 1) * Real.log n + Real.log 4 ≤ (κ * (n : ℝ) ^ ρ) ^ e := by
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
  have hA : (0 : ℝ) ≤ (A : ℝ) + 1 := by positivity
  have hpow : s ^ e = s ^ (e - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel he]
  calc ((A : ℝ) + 1) * Real.log n + Real.log 4 ≤ ((A : ℝ) + 1) * (s / ρ) + 3 * s := by
        have := mul_le_mul_of_nonneg_left hlog hA
        linarith
    _ = (((A : ℝ) + 1) / ρ + 3) * s := by ring
    _ ≤ κ ^ e * s ^ (e - 1) * s := mul_le_mul_of_nonneg_right h (by linarith)
    _ = (κ * s) ^ e := by rw [mul_pow, hpow]; ring

end Thresholds

/-! ## The bounds at the parameters -/

section Bounds

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The planting bound gives `2m ≤ 2^{m+v+1} v^v` times it: `κ^{d+2} ≤ 1/2` and
`m κ^{d+2} ≤ 1/2`. -/
theorem plant_consequences {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (hv : 1 ≤ Fintype.card V)
    (hm : 1 ≤ H.edgeFinset.card)
    (hplant : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * κ ^ (d + 2) ≤ 1) :
    κ ^ (d + 2) ≤ 1 / 2 ∧ (H.edgeFinset.card : ℝ) * κ ^ (d + 2) ≤ 1 / 2 := by
  have h1 : (H.edgeFinset.card : ℝ) ≤ 2 ^ H.edgeFinset.card := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V :=
    one_le_pow₀ (by exact_mod_cast hv)
  have h3 : (2 : ℝ) ^ (H.edgeFinset.card + 1) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hm1 : (1 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hm
  have hm2 : (2 : ℝ) * H.edgeFinset.card
      ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V := by
    calc (2 : ℝ) * H.edgeFinset.card ≤ 2 * 2 ^ H.edgeFinset.card := by linarith
      _ = 2 ^ (H.edgeFinset.card + 1) := by ring
      _ ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) := h3
      _ = 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hk0 : 0 ≤ κ ^ (d + 2) := by positivity
  have hmk : 2 * ((H.edgeFinset.card : ℝ) * κ ^ (d + 2)) ≤ 1 := by
    calc 2 * ((H.edgeFinset.card : ℝ) * κ ^ (d + 2)) = 2 * H.edgeFinset.card * κ ^ (d + 2) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm2 hk0
      _ ≤ 1 := hplant
  refine ⟨?_, by linarith⟩
  have : κ ^ (d + 2) ≤ (H.edgeFinset.card : ℝ) * κ ^ (d + 2) := le_mul_of_one_le_left hk0 hm1
  linarith

/-- **The closing step at the parameters**: under `InterpHyp H d` and `DegParams H d κ γ n`, on a
host with `M ≥ n^v/(2^v v!)` copies, for `q.p = κ^{d+2} n^{−θ}`, the comparison map `upsilonD`
at `R = D^{(d+1)/(d+2)}` and `b = ⌈d/2⌉` maps `|μ⟩` to `|ν⟩`, has nonnegative coefficients,
satisfies `CompBound` on every finite workspace, and `√(sup α + ∑ β) ≤ √K_H/(√(κ^d) n^r)` with
`K_H = degConst H d` and `r = expo H d`. -/
theorem deg_contract {d : ℕ} (hH : InterpHyp H d) {κ γ : ℝ} (hP : DegParams H d κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hE : H.edgeFinset.Nonempty) (q : Density)
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaS H)) :
    upsilonD T hE q (radiusD n q d) d (resPow d) *ᵥ (negDist T H hE q).ket
        = (posMix T H hE q).ket
      ∧ 0 ≤ alphaPar T H q d (resPow d)
      ∧ 0 ≤ betaPar T H q (κ ^ (d + 2)) d (resPow d)
      ∧ (∀ (Y : Type) [Fintype Y] [DecidableEq Y],
          CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
            (upsilonD T hE q (radiusD n q d) d (resPow d))
            (fun _ => alphaPar T H q d (resPow d))
            (fun _ => betaPar T H q (κ ^ (d + 2)) d (resPow d)) Y)
      ∧ Real.sqrt ((⨆ _e : ι, alphaPar T H q d (resPow d))
          + ∑ _e : ι, betaPar T H q (κ ^ (d + 2)) d (resPow d))
        ≤ Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d) := by
  have hv := hP.verts
  have hm := hP.edges
  have hn := hP.size
  have hd1 := hH.one_le
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hκ := hP.pos
  have hθ0 := thetaS_nonneg_of (H := H) (by omega) (by omega)
  obtain ⟨hκ2, hmκ⟩ := plant_consequences (H := H) (d := d) hκ (by omega) (by omega) hP.plant
  have hrp : (n : ℝ) ^ (-thetaS H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
  have hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2 := by
    rw [hq]
    calc (H.edgeFinset.card : ℝ) * (κ ^ (d + 2) * (n : ℝ) ^ (-thetaS H))
        ≤ (H.edgeFinset.card : ℝ) * (κ ^ (d + 2) * 1) := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one]; exact hmκ
  have hD : (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p := by
    rw [n_mul_p_eq_d hn1 hq]
    exact hP.degree
  have hu : scaleMin d (Fintype.card V) ≤ scaleD n q d := by
    rw [scaleD_eq_d hκ.le hn1 hq]
    exact hP.scale
  have aux := queryBoundD_closing hE q hH.overlapHyp hP.gap hH.acyclic hd1 hm hv
    (le_two_mul_resPow d) hn2 (pow_nonneg hκ.le _) (by linarith) hP.plant hq.le hmp
    hP.moment_const hP.moment hD hu (copyConst_pos _) hM hP.tail
  have hD0 : 0 < (n : ℝ) * q.p := mul_pos (by linarith) q.pos
  have hR0 : 0 < radiusD n q d := Real.rpow_pos_of_pos hD0 _
  have ha0 : 0 ≤ aD (Fintype.card V) n q := by unfold aD; have := q.pos; positivity
  have hν0 : 0 ≤ nuD (Fintype.card V) n q d := by unfold nuD; positivity
  have hK0 : 0 ≤ momentConst H (κ ^ (d + 2)) := by unfold momentConst; positivity
  have hp0 := q.pos
  refine ⟨upsilonD_mulVec_ket hm hR0 _, alphaD_nonneg q hR0 d _ ha0,
    betaD_nonneg q hR0.le d _ (by positivity) (by positivity) (by positivity)
      (le_min (by positivity) (by positivity)) (by positivity) hν0,
    fun Y _ _ => (aux Y).1, ?_⟩
  calc _ ≤ Real.sqrt (degConst H d
        * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2)))) :=
        Real.sqrt_le_sqrt (aux Unit).2
    _ = _ := by
        rw [expo_eq_thetaS]
        exact sqrt_closing_eq_d (degConst_nonneg H d) hκ hn1 hq

/-- **The planted finding bound at the parameters, XOR model** (the plan's section 4 with S8's
query bound): under `InterpHyp H d` and `DegParams H d κ γ n`, on a host with
`M ≥ n^v/(2^v v!)` copies, every algorithm with `t` XOR queries that outputs a vertex set succeeds
under the planted law `ν` with average probability `σ` satisfying
`√σ ≤ (t + v²) √K_H/(√(κ^d) n^r)`, `r = expo H d`. -/
theorem finding_bound_deg {d : ℕ} (hH : InterpHyp H d) {κ γ : ℝ} (hP : DegParams H d κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hE : H.edgeFinset.Nonempty) (q : Density)
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaS H)) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg ι Bool (Finset W) X) (t : ℕ) :
    Real.sqrt ((posMix T H hE q).avgXorSuccessProb A t (fun cy => cy.2)
        (fun cy o => T.VertsOut H cy.2 o))
      ≤ ((t : ℝ) + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d)) := by
  obtain ⟨hU, hα, hβ, h41, hS⟩ := deg_contract hH hP T hM hE q hq
  exact (finding_bound T H hE q _ hU (fun _ => hα) (fun _ => hβ) A t (h41 _)).trans
    (mul_le_mul_of_nonneg_left hS (by positivity))

/-- **The planted finding bound at the parameters, value-oracle model**: the factor `2t + v²`. -/
theorem finding_bound_deg_std {d : ℕ} (hH : InterpHyp H d) {κ γ : ℝ} (hP : DegParams H d κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hE : H.edgeFinset.Nonempty) (q : Density)
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaS H)) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg ι Bool (Finset W) X) (t : ℕ) :
    Real.sqrt ((posMix T H hE q).avgSuccessProb A t (fun cy => cy.2)
        (fun cy o => T.VertsOut H cy.2 o))
      ≤ (2 * (t : ℝ) + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d)) := by
  obtain ⟨hU, hα, hβ, h41, hS⟩ := deg_contract hH hP T hM hE q hq
  exact (finding_bound_std T H hE q _ hU (fun _ => hα) (fun _ => hβ) A t (h41 _)).trans
    (mul_le_mul_of_nonneg_left hS (by positivity))

/-- **The promised decision bound at the parameters** on any host with `M ≥ n^v/(2^v v!)`
copies: an algorithm that decides with `t` XOR queries to the slots, with error at most `1/3` on
every input whose host graph has at most one copy of `H` (`T.Promised H`), whether that graph
contains a copy of `H`, satisfies `(3/2)·2^{−v} ≤ (192(v + 2)t + v²) √K_H/(√(κ^d) n^r)`. -/
theorem promised_bound_deg {d : ℕ} (hH : InterpHyp H d) {κ γ : ℝ} (hP : DegParams H d κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    {X : Type} [Fintype X] [DecidableEq X] (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d)) := by
  have hm := hP.edges
  have hd1 := hH.one_le
  have hE : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hκ := hP.pos
  have hθ0 := thetaS_nonneg_of (H := H) (by have := hP.verts; omega) (by omega)
  obtain ⟨hκ2, -⟩ := plant_consequences (H := H) (d := d) hκ (by have := hP.verts; omega)
    (by omega) hP.plant
  obtain ⟨q, hq⟩ := exists_density_d (n := n) hκ hκ2 hθ0
    (by have := hP.size; have := hP.verts; omega)
  obtain ⟨hU, hα, hβ, h41, hS⟩ := deg_contract hH hP T hM hE q hq
  exact (promised_finding_bound_of_forall T H hE q _ hU (fun _ => hα) (fun _ => hβ)
    h41 A t hA).trans (mul_le_mul_of_nonneg_left hS (by positivity))

/-- **The promised square bound at degree `d`**: under `InterpHyp H d`, a proper 2-colouring and
`DegParams H d κ γ n`, an algorithm that decides with `t` XOR queries to the cross-edge bits
`x : Fin n × Fin n → Bool`, with error at most `1/3` on every input whose graph `bipGraph x` has
at most one copy of `H` (`PromisedCopies H n n`), whether `bipGraph x` contains a copy of `H`,
satisfies `(3/2)·2^{−v} ≤ (192(v + 2)t + v²) √K_H/(√(κ^d) n^r)`, `r = expo H d`. -/
theorem promised_square_bound_deg {d : ℕ} (hH : InterpHyp H d) (col : H.Coloring Bool)
    {κ γ : ℝ} (hP : DegParams H d κ γ n) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg (Fin n × Fin n) Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d)) := by
  have hn := hP.size
  have : Nonempty ((Host.square n).Copy H) := Host.nonempty_copy_square col hH.noIsolated hn
  have hcount : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V
      ≤ Fintype.card ((Host.square n).Copy H) := by
    unfold copyConst
    rw [inv_mul_le_iff₀ (by positivity)]
    unfold Host.Copy
    rw [Fintype.card_coe]
    exact_mod_cast (Host.card_slotCopies_square_bounds col hH.noIsolated hn).1
  exact promised_bound_deg hH hP (Host.square n) hcount A t (Host.xorComputes_square hA)

end Bounds

end QuantumQueryProblems.FourCycle.Subgraph
