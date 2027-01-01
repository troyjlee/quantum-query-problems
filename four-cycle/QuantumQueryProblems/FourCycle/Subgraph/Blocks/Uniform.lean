import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Affine
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Room
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Oracle
import QuantumQueryProblems.FourCycle.Subgraph.Complete

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: the uniform lower bound (A2, step 4)

Milestone A2 of `four-cycle/BLOCK_TRANSFER_PLAN.md` (section 5), closed on the complete host
`Host.complete N` (`Subgraph.Complete`, shared with S8): every connected pattern `H` of minimum
degree two on `v` vertices, in particular every two-connected one, needs
`Ω_H(N^{1 + 1/(6(v − 1))})` XOR queries to detect on `N`-vertex graphs (`min_degree_two_lower`,
`two_connected_lower`, and `two_connected_lower_cost` in the budget form `Cost` of B1). The
exponent is A1's `expo_uniform` at `d = 1`.

**Parameters** (for `N ≥ 1`): the uniform density `θ = uniformTheta v = (v − 2)/(v − 1)`,
`p = (c_B/2) N^{−θ}` (`uniformP`, with A1's constant `c_B = cB H`; the factor `1/2` makes
`p ≤ 1/2` for every `N`), the degree scale `D = N p = (c_B/2) N^{1/(v − 1)}` (`uniformD`; the
prior mean degree on the complete host is `(N − 1) p ≤ D`, since a vertex has `N − 1` slots), one
resolvent at `R = D^{2/3} = (D^{1/3})²` (`uniformR`), the weight bound `w_max = vN` and the tail
`b = N^{−8}` of S2's interaction bound at `A = 8` (`uniform_interactionBound`).

**The closing condition.** With `M ≥ N^v/(2^v v!)` copies (`card_slotCopies_complete_bounds`)
and `Λ = (2v)^v N^v`, `M⁻¹Λ ≤ copyRatio V = (2v)^v 2^v v!`; with `u = D^{1/3} ≥ 1`, `R = u²`,
`p = u³/N` and `u ≤ D ≤ N`, the four terms of `affine_promised_bound` are
`R/(pN³) = 1/(uN²)`, `1/(RN²) ≤ 1/(uN²)`, `p/(R²N) = 1/(uN²)` and
`N² w³_max b = v³/N³ ≤ v³/(uN²)` (`uniform_bracket_le`): so
`sup_e α_e + ∑_e β_e ≤ κ (2v)^v 2^v v! (3 + v³) N^{−2} D^{−1/3}`, the plan's
`K_B n^{−2} D^{−1/3}` (here the S2 tail power `A = 8` suffices since every error term is at most
`K' N^{v + 3} b / M`). The finder inequality then gives `192(v + 2)t + v² ≥ c N D^{1/6}`
(`uniform_complete_lower`), and `N D^{1/6} = (c_B/2)^{1/6} N^{1 + 1/(6(v − 1))}`.

**The thresholds** (`eventually_uniform_thresholds`) hold for all large `N`: `2v ≤ N`, the moment
threshold `(v · momentOrder 8 N)^v ≤ N^{1/(v − 1)}` of S2 (`momentOrder 8 N = 11⌈log₂ N⌉`,
`clog_le_four_mul_log`), the tail threshold `9 log N + log 4 ≤ D`, `D ≥ 1`, and the absorption of
the verification cost `v² ≤ (c/2) N^{1 + 1/(6(v − 1))}`; `m p ≤ 1/2` holds for every `N`
(`card_mul_uniformP_le`).

The graph hypotheses are only `H.Connected` and minimum degree two (`min_degree_two_lower`), or
`NoCut H` and `3 ≤ v` (`two_connected_lower`, through `NoCut.connected` and
`NoCut.two_le_degree` of B2).
-/

open QuantumQueryComplexity Finset Filter
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open Host

/-! ## Parameters -/

section Parameters

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

theorem uniformTheta_nonneg (v : ℕ) : 0 ≤ uniformTheta v := by
  unfold uniformTheta
  rcases Nat.lt_or_ge v 2 with h | h
  · interval_cases v <;> norm_num
  · have h2 : (2 : ℝ) ≤ v := by exact_mod_cast h
    exact div_nonneg (by linarith) (by linarith)

theorem one_sub_uniformTheta {v : ℕ} (hv : 2 ≤ v) : 1 - uniformTheta v = 1 / ((v : ℝ) - 1) := by
  unfold uniformTheta
  have h1 : (1 : ℝ) < v := by exact_mod_cast hv
  have h0 : (v : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **The uniform density** `p = (c_B/2) N^{−θ}` (with `max N 1` in place of `N`, so that it is a
density for every `N`). -/
noncomputable def uniformP (N : ℕ) : ℝ :=
  cB H / 2 * (max (N : ℝ) 1) ^ (-uniformTheta (Fintype.card V))

theorem uniformP_pos (N : ℕ) : 0 < uniformP H N := by
  unfold uniformP
  have := cB_pos H
  have : 0 < max (N : ℝ) 1 := lt_max_of_lt_right one_pos
  positivity

theorem uniformP_le (N : ℕ) : uniformP H N ≤ cB H / 2 := by
  unfold uniformP
  have := cB_pos H
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (neg_nonpos.2 (uniformTheta_nonneg _)))

theorem uniformP_le_half (N : ℕ) : uniformP H N ≤ 1 / 2 :=
  (uniformP_le H N).trans (by have := cB_le_one H; linarith)

/-- The uniform density as a `Density`. -/
noncomputable def uniformDensity (N : ℕ) : Density :=
  ⟨uniformP H N, uniformP_pos H N, uniformP_le_half H N⟩

theorem uniformDensity_p (N : ℕ) : (uniformDensity H N).p = uniformP H N := rfl

theorem uniformP_eq {N : ℕ} (hN : 1 ≤ N) :
    uniformP H N = cB H / 2 * (N : ℝ) ^ (-uniformTheta (Fintype.card V)) := by
  unfold uniformP
  rw [max_eq_left (by exact_mod_cast hN)]

/-- `p ≤ c_B N^{−θ}`, the density hypothesis of A1 and S2. -/
theorem uniformP_le_cB {N : ℕ} (hN : 1 ≤ N) :
    uniformP H N ≤ cB H * (N : ℝ) ^ (-uniformTheta (Fintype.card V)) := by
  rw [uniformP_eq H hN]
  have := cB_pos H
  have hx : 0 < (N : ℝ) ^ (-uniformTheta (Fintype.card V)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  exact mul_le_mul_of_nonneg_right (by linarith) hx.le

private theorem one_le_pow_self' (v : ℕ) : (1 : ℝ) ≤ (v : ℝ) ^ v := by
  rcases Nat.eq_zero_or_pos v with h0 | h0
  · simp [h0]
  · exact one_le_pow₀ (by exact_mod_cast h0)

/-- `m c_B ≤ 1`. -/
theorem card_mul_cB_le_one : (H.edgeFinset.card : ℝ) * cB H ≤ 1 := by
  have hv := one_le_pow_self' (Fintype.card V)
  have h2 : (1 : ℝ) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) := one_le_pow₀ (by norm_num)
  have hX : (1 : ℝ) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V := one_le_mul_of_one_le_of_one_le h2 hv
  unfold cB
  rw [mul_one_div, div_le_one (by positivity)]
  have hm : (H.edgeFinset.card : ℝ) ≤ (H.edgeFinset.card : ℝ) ^ 2 + 1 := by
    nlinarith [sq_nonneg ((H.edgeFinset.card : ℝ) - 1)]
  have hm1 : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) ^ 2 + 1 := by positivity
  calc (H.edgeFinset.card : ℝ) ≤ ((H.edgeFinset.card : ℝ) ^ 2 + 1) * 1 := by rw [mul_one]; exact hm
    _ ≤ ((H.edgeFinset.card : ℝ) ^ 2 + 1) * (10 * (2 ^ (H.edgeFinset.card + Fintype.card V + 1)
        * (Fintype.card V : ℝ) ^ Fintype.card V)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm1
    _ = _ := by ring

/-- `m p ≤ 1/2` for every `N`. -/
theorem card_mul_uniformP_le (N : ℕ) : (H.edgeFinset.card : ℝ) * uniformP H N ≤ 1 / 2 := by
  have h1 := card_mul_cB_le_one H
  have h2 := uniformP_le H N
  have h3 : (H.edgeFinset.card : ℝ) * uniformP H N ≤ (H.edgeFinset.card : ℝ) * (cB H / 2) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  linarith

/-- **The degree scale** `D = N p`: an upper bound on the prior mean degree `(N − 1) p` of the
complete host, whose vertices have `N − 1` slots each. -/
noncomputable def uniformD (N : ℕ) : ℝ := N * uniformP H N

theorem uniformD_eq (hv : 2 ≤ Fintype.card V) {N : ℕ} (hN : 1 ≤ N) :
    uniformD H N = cB H / 2 * (N : ℝ) ^ (1 / ((Fintype.card V : ℝ) - 1)) := by
  unfold uniformD
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [uniformP_eq H hN, ← one_sub_uniformTheta hv, sub_eq_add_neg, Real.rpow_add hN0,
    Real.rpow_one]
  ring

theorem uniformD_le (N : ℕ) : uniformD H N ≤ N := by
  unfold uniformD
  have h := uniformP_le_half H N
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- **The resolvent parameter** `R = (D^{1/3})² = D^{2/3}`. -/
noncomputable def uniformR (N : ℕ) : ℝ := (uniformD H N ^ ((1 : ℝ) / 3)) ^ 2

/-- The bound `(2v)^v 2^v v!` on `M⁻¹ (2v)^v N^v` on the complete host. -/
noncomputable def copyRatio (V : Type) [Fintype V] : ℝ :=
  (2 * Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * (Fintype.card V).factorial

/-- **The constant of the uniform bound**:
`c = (3/2) 2^{−v} (c_B/2)^{1/6} / √(κ (2v)^v 2^v v! (3 + v³))`. -/
noncomputable def uniformConst : ℝ :=
  3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V * (cB H / 2) ^ ((1 : ℝ) / 6)
    / Real.sqrt (affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3))

theorem copyRatio_pos : 0 < copyRatio V := by
  unfold copyRatio
  have := (Fintype.card V).factorial_pos
  have h := one_le_pow_self' (Fintype.card V)
  have h2 : (0 : ℝ) < (2 * Fintype.card V : ℝ) ^ Fintype.card V := by
    rw [mul_pow]
    have : (0 : ℝ) < (Fintype.card V : ℝ) ^ Fintype.card V := by linarith
    positivity
  positivity

theorem uniformConst_pos : 0 < uniformConst H := by
  unfold uniformConst
  have := cB_pos H
  have := affConst_pos (H := H)
  have := copyRatio_pos (V := V)
  have : 0 < affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3) := by positivity
  have : 0 < Real.sqrt (affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3)) :=
    Real.sqrt_pos.2 this
  positivity


/-- **The bracket of the affine estimate at the uniform parameters**: with `u ≥ 1`, `u ≤ N`,
`p = u³/N`, `R = u²`, `w_max = vN` and `b = N^{−8}`,
`R/(pN³) + 1/(RN²) + p/(R²N) + N² w³_max b ≤ (3 + v³)/(uN²)`. -/
theorem uniform_bracket_le {u N v : ℝ} (hu : 1 ≤ u) (huN : u ≤ N) (hv : 0 ≤ v) :
    u ^ 2 / (u ^ 3 / N * N ^ 3) + 1 / (u ^ 2 * N ^ 2) + u ^ 3 / N / ((u ^ 2) ^ 2 * N)
        + N ^ 2 * (v * N) ^ 3 * (N ^ 8)⁻¹
      ≤ (3 + v ^ 3) / (u * N ^ 2) := by
  have hu0 : 0 < u := by linarith
  have hN0 : 0 < N := by linarith
  have e : u ^ 2 / (u ^ 3 / N * N ^ 3) + 1 / (u ^ 2 * N ^ 2) + u ^ 3 / N / ((u ^ 2) ^ 2 * N)
        + N ^ 2 * (v * N) ^ 3 * (N ^ 8)⁻¹
      = 2 / (u * N ^ 2) + 1 / (u ^ 2 * N ^ 2) + v ^ 3 / N ^ 3 := by
    field_simp
    ring
  rw [e]
  have h1 : 1 / (u ^ 2 * N ^ 2) ≤ 1 / (u * N ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : u ≤ u ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h2 : v ^ 3 / N ^ 3 ≤ v ^ 3 / (u * N ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc u * N ^ 2 ≤ N * N ^ 2 := mul_le_mul_of_nonneg_right huN (by positivity)
      _ = N ^ 3 := by ring
  have e2 : (3 + v ^ 3) / (u * N ^ 2)
      = 2 / (u * N ^ 2) + 1 / (u * N ^ 2) + v ^ 3 / (u * N ^ 2) := by
    ring
  rw [e2]
  linarith

/-- `√(D^{1/3}) N = (c_B/2)^{1/6} N^{1 + 1/(6(v − 1))}`. -/
theorem sqrt_uniformD_mul (hv : 2 ≤ Fintype.card V) {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (uniformD H N ^ ((1 : ℝ) / 3)) * N
      = (cB H / 2) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := cB_pos H
  have hv1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast hv
  have hD0 : 0 ≤ uniformD H N := by
    rw [uniformD_eq H hv hN]
    positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD0, uniformD_eq H hv hN,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN0.le, mul_assoc]
  congr 1
  · norm_num
  · rw [← Real.rpow_add_one hN0.ne']
    congr 1
    field_simp
    ring

/-! ## The bound at each size -/

/-- **The uniform lower bound at one size `N`** (A2, step 4, before the thresholds are absorbed):
on the complete host at the uniform parameters, if `2v ≤ N`, S2's moment threshold at `A = 8`,
the tail threshold `9 log N + log 4 ≤ D` and `D ≥ 1` hold, every algorithm deciding detection of
`H` on the promised inputs with error at most `1/3` in `t` XOR queries satisfies
`c N^{1 + 1/(6(v − 1))} ≤ 192(v + 2)t + v²` with `c = uniformConst H`. -/
theorem uniform_complete_lower (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) {N : ℕ}
    (hN : 2 * Fintype.card V ≤ N)
    (hk : ((Fintype.card V * momentOrder 8 N : ℕ) : ℝ) ^ Fintype.card V
      ≤ (N : ℝ) ^ (1 / ((Fintype.card V : ℝ) - 1)))
    (hD : 9 * Real.log N + Real.log 4 ≤ uniformD H N) (hD1 : 1 ≤ uniformD H N)
    {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Plain.OffDiag N) Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : (complete N).Promised H => x.1)
      (fun x => answer H ((complete N).graph x.1)) (1 / 3)) :
    uniformConst H * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1)))
      ≤ 192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2 := by
  have hv3 := three_le_card_of_two_le_degree hc hd
  have hH : ∀ u, ∃ w, H.Adj u w := fun u =>
    (H.degree_pos_iff_exists_adj u).1 (by have := hd u; omega)
  have hm : 2 ≤ H.edgeFinset.card := by
    have h1 := H.sum_degrees_eq_twice_card_edges
    have h2 : ∑ _u : V, 2 ≤ ∑ u, H.degree u := sum_le_sum fun u _ => hd u
    rw [sum_const, card_univ, smul_eq_mul] at h2
    omega
  have hE : H.edgeFinset.Nonempty := card_pos.1 (by omega)
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have := nonempty_copy_complete hH hN
  have hp := uniformP_le_cB H hN1
  have hmp := card_mul_uniformP_le H N
  have hI := fun (U : Finset (Fin N)) (hU : U.card ≤ Fintype.card V) =>
    uniform_interactionBound (complete N) hE (uniformDensity H N) hc hd hN2 hp 8 hk
      (by rw [uniformDensity_p]; unfold uniformD at hD; push_cast; linarith) hU
  have hr := fun C => uniform_rC_le_four (complete N) hE (uniformDensity H N) hc hd hN1 hp hmp C
  have hD0 : 0 ≤ uniformD H N := by linarith
  have hu1 : 1 ≤ uniformD H N ^ ((1 : ℝ) / 3) := Real.one_le_rpow hD1 (by norm_num)
  have hu3 : (uniformD H N ^ ((1 : ℝ) / 3)) ^ 3 = uniformD H N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]
    norm_num
  have hR : 1 ≤ uniformR H N := one_le_pow₀ hu1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hw : (1 : ℝ) ≤ (Fintype.card V : ℝ) * N := by
    have h1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have key := affine_promised_bound (T := complete N) (q := uniformDensity H N) hm hN1 hR hw hI hr
    A t hA
  -- the number of copies
  have hMcard : Fintype.card ((complete N).Copy H) = ((complete N).slotCopies H).card :=
    Fintype.card_coe _
  have hcount := (card_slotCopies_complete_bounds hH hN).1
  have hM0 : (0 : ℝ) < Fintype.card ((complete N).Copy H) := Nat.cast_pos.2 Fintype.card_pos
  have hMΛ : (Fintype.card ((complete N).Copy H) : ℝ)⁻¹ * copyBound V N ≤ copyRatio V := by
    rw [inv_mul_le_iff₀ hM0]
    have h : (N : ℝ) ^ Fintype.card V ≤ 2 ^ Fintype.card V * ((Fintype.card V).factorial : ℝ)
        * Fintype.card ((complete N).Copy H) := by
      rw [hMcard]
      exact_mod_cast hcount
    unfold copyBound copyRatio
    calc (2 * Fintype.card V : ℝ) ^ Fintype.card V * (N : ℝ) ^ Fintype.card V
        ≤ (2 * Fintype.card V : ℝ) ^ Fintype.card V * (2 ^ Fintype.card V
          * ((Fintype.card V).factorial : ℝ) * Fintype.card ((complete N).Copy H)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  -- the bracket, with `u = D^{1/3}`
  have hpu : (uniformDensity H N).p = (uniformD H N ^ ((1 : ℝ) / 3)) ^ 3 / N := by
    rw [uniformDensity_p, hu3]
    unfold uniformD
    field_simp
  have huN : uniformD H N ^ ((1 : ℝ) / 3) ≤ N := by
    calc uniformD H N ^ ((1 : ℝ) / 3) ≤ (uniformD H N ^ ((1 : ℝ) / 3)) ^ 3 := by
          nlinarith [mul_le_mul hu1 hu1 zero_le_one (by linarith)]
      _ = uniformD H N := hu3
      _ ≤ N := uniformD_le H N
  have e2 := sqrt_uniformD_mul H (by omega) hN1
  unfold uniformR at key
  rw [hpu] at key
  generalize uniformD H N ^ ((1 : ℝ) / 3) = u at key hu1 huN e2
  have hbr := uniform_bracket_le hu1 huN (Nat.cast_nonneg (Fintype.card V))
  have hκ := affConst_pos (H := H)
  have hρ := copyRatio_pos (V := V)
  have hu0 : 0 < u := by linarith
  have hS0 : 0 ≤ u ^ 2 / (u ^ 3 / N * N ^ 3) + 1 / (u ^ 2 * N ^ 2) + u ^ 3 / N / ((u ^ 2) ^ 2 * N)
      + N ^ 2 * ((Fintype.card V : ℝ) * N) ^ 3 * ((N : ℝ) ^ 8)⁻¹ := by positivity
  have harg : (Fintype.card ((complete N).Copy H) : ℝ)⁻¹ * (affConst H * copyBound V N
        * (u ^ 2 / (u ^ 3 / N * N ^ 3) + 1 / (u ^ 2 * N ^ 2) + u ^ 3 / N / ((u ^ 2) ^ 2 * N)
          + N ^ 2 * ((Fintype.card V : ℝ) * N) ^ 3 * ((N : ℝ) ^ 8)⁻¹))
      ≤ affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3) / (u * N ^ 2) := by
    calc (Fintype.card ((complete N).Copy H) : ℝ)⁻¹ * (affConst H * copyBound V N
          * (u ^ 2 / (u ^ 3 / N * N ^ 3) + 1 / (u ^ 2 * N ^ 2) + u ^ 3 / N / ((u ^ 2) ^ 2 * N)
            + N ^ 2 * ((Fintype.card V : ℝ) * N) ^ 3 * ((N : ℝ) ^ 8)⁻¹))
        = affConst H * ((Fintype.card ((complete N).Copy H) : ℝ)⁻¹ * copyBound V N)
          * (u ^ 2 / (u ^ 3 / N * N ^ 3) + 1 / (u ^ 2 * N ^ 2) + u ^ 3 / N / ((u ^ 2) ^ 2 * N)
            + N ^ 2 * ((Fintype.card V : ℝ) * N) ^ 3 * ((N : ℝ) ^ 8)⁻¹) := by ring
      _ ≤ affConst H * copyRatio V * ((3 + (Fintype.card V : ℝ) ^ 3) / (u * N ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMΛ hκ.le) hbr hS0 (by positivity)
      _ = _ := by ring
  have hK0 : 0 ≤ affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3) := by positivity
  have hK : 0 < Real.sqrt (affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3)) :=
    Real.sqrt_pos.2 (by positivity)
  have hsu : 0 < Real.sqrt u * N := mul_pos (Real.sqrt_pos.2 hu0) hN0
  have hsq : Real.sqrt ((Fintype.card ((complete N).Copy H) : ℝ)⁻¹ * (affConst H * copyBound V N
        * (u ^ 2 / (u ^ 3 / N * N ^ 3) + 1 / (u ^ 2 * N ^ 2) + u ^ 3 / N / ((u ^ 2) ^ 2 * N)
          + N ^ 2 * ((Fintype.card V : ℝ) * N) ^ 3 * ((N : ℝ) ^ 8)⁻¹)))
      ≤ Real.sqrt (affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3))
        / (Real.sqrt u * N) := by
    refine (Real.sqrt_le_sqrt harg).trans (le_of_eq ?_)
    rw [Real.sqrt_div hK0, Real.sqrt_mul hu0.le, Real.sqrt_sq hN0.le]
  have hX0 : 0 ≤ 192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2 := by
    positivity
  have h1 := key.trans (mul_le_mul_of_nonneg_left hsq hX0)
  have e1 : uniformConst H * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1)))
      = 3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V * (Real.sqrt u * N)
        / Real.sqrt (affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3)) := by
    rw [e2]
    unfold uniformConst
    ring
  rw [e1, div_le_iff₀ hK]
  calc 3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V * (Real.sqrt u * N)
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3))
          / (Real.sqrt u * N)) * (Real.sqrt u * N) := mul_le_mul_of_nonneg_right h1 hsu.le
    _ = _ := by field_simp

end Parameters

/-! ## The thresholds -/

section Thresholds

/-- `⌈log₂ N⌉ ≤ 4 log N` for `N ≥ 2`. -/
theorem clog_le_four_mul_log {N : ℕ} (hN : 2 ≤ N) : (Nat.clog 2 N : ℝ) ≤ 4 * Real.log N := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
  have hpos : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have h' : (2 : ℝ) ^ (Nat.clog 2 N).pred < N := by exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow] at hlog
  have hpred : ((Nat.clog 2 N).pred : ℝ) = (Nat.clog 2 N : ℝ) - 1 := by
    rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos, Nat.cast_one]
  rw [hpred] at hlog
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hc1 : (0 : ℝ) ≤ (Nat.clog 2 N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Nat.clog 2 N := by exact_mod_cast hpos
    linarith
  nlinarith [mul_nonneg hc1 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]

/-- `b log x + c ≤ a x^s` for all large `x` (`a, s > 0`, `b ≥ 0`). -/
theorem eventually_mul_log_add_le {s a b : ℝ} (c : ℝ) (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b) :
    ∀ᶠ x : ℝ in atTop, b * Real.log x + c ≤ a * x ^ s := by
  have h1 := (isLittleO_log_rpow_atTop hs).bound (c := a / (2 * (b + 1))) (by positivity)
  have h2 := (tendsto_rpow_atTop hs).eventually_ge_atTop (2 * |c| / a)
  have h3 := eventually_ge_atTop (1 : ℝ)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg (by linarith) s
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx3),
    abs_of_nonneg hxs] at hx1
  have e1 : b * Real.log x ≤ a / 2 * x ^ s := by
    calc b * Real.log x ≤ b * (a / (2 * (b + 1)) * x ^ s) := mul_le_mul_of_nonneg_left hx1 hb
      _ = b / (b + 1) * (a / 2 * x ^ s) := by field_simp
      _ ≤ 1 * (a / 2 * x ^ s) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by linarith)]
          linarith
      _ = a / 2 * x ^ s := one_mul _
  have e2 : c ≤ a / 2 * x ^ s := by
    calc c ≤ |c| := le_abs_self c
      _ = a / 2 * (2 * |c| / a) := by field_simp
      _ ≤ a / 2 * x ^ s := mul_le_mul_of_nonneg_left hx2 (by positivity)
  linarith

/-- `(a log x)^k ≤ x^s` for all large `x` (`s > 0`, `k ≥ 1`). -/
theorem eventually_log_pow_le {s a : ℝ} {k : ℕ} (hs : 0 < s) (ha : 0 < a) (hk : 1 ≤ k) :
    ∀ᶠ x : ℝ in atTop, (a * Real.log x) ^ k ≤ x ^ s := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := (isLittleO_log_rpow_atTop (div_pos hs hk0)).bound (c := 1 / a) (by positivity)
  have h3 := eventually_ge_atTop (1 : ℝ)
  filter_upwards [h1, h3] with x hx1 hx3
  have hxs : 0 ≤ x ^ (s / k) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx3),
    abs_of_nonneg hxs] at hx1
  have e1 : a * Real.log x ≤ x ^ (s / k) := by
    calc a * Real.log x ≤ a * (1 / a * x ^ (s / k)) := mul_le_mul_of_nonneg_left hx1 ha.le
      _ = x ^ (s / k) := by field_simp
  calc (a * Real.log x) ^ k ≤ (x ^ (s / k)) ^ k :=
        pow_le_pow_left₀ (mul_nonneg ha.le (Real.log_nonneg hx3)) e1 k
    _ = x ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1
        field_simp

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The thresholds of the uniform bound hold for all large `N`**: `2v ≤ N`, S2's moment
threshold at `A = 8`, the tail threshold `9 log N + log 4 ≤ D`, `D ≥ 1`, and
`v² ≤ (c/2) N^{1 + 1/(6(v − 1))}` for a given `c > 0`. -/
theorem eventually_uniform_thresholds (hv : 3 ≤ Fintype.card V) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 2 * Fintype.card V ≤ N
      ∧ ((Fintype.card V * momentOrder 8 N : ℕ) : ℝ) ^ Fintype.card V
        ≤ (N : ℝ) ^ (1 / ((Fintype.card V : ℝ) - 1))
      ∧ 9 * Real.log N + Real.log 4 ≤ uniformD H N
      ∧ 1 ≤ uniformD H N
      ∧ (Fintype.card V : ℝ) ^ 2
        ≤ c / 2 * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) := by
  have hv1 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 2 ≤ Fintype.card V by omega)
  have hs : 0 < 1 / ((Fintype.card V : ℝ) - 1) := by
    apply div_pos one_pos
    linarith
  have he : 0 < 1 + 1 / (6 * ((Fintype.card V : ℝ) - 1)) := by
    have : 0 < 1 / (6 * ((Fintype.card V : ℝ) - 1)) := by
      apply div_pos one_pos
      linarith
    linarith
  have hcB := cB_pos H
  have r1 := eventually_mul_log_add_le (Real.log 4) hs (by positivity : 0 < cB H / 2)
    (by norm_num : (0 : ℝ) ≤ 9)
  have r2 : ∀ᶠ x : ℝ in atTop, 1 ≤ cB H / 2 * x ^ (1 / ((Fintype.card V : ℝ) - 1)) := by
    filter_upwards [(tendsto_rpow_atTop hs).eventually_ge_atTop (2 / cB H)] with x hx
    calc (1 : ℝ) = cB H / 2 * (2 / cB H) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  have r3 : ∀ᶠ x : ℝ in atTop, (Fintype.card V : ℝ) ^ 2
      ≤ c / 2 * x ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) := by
    filter_upwards [(tendsto_rpow_atTop he).eventually_ge_atTop
      (2 * (Fintype.card V : ℝ) ^ 2 / c)] with x hx
    calc (Fintype.card V : ℝ) ^ 2 = c / 2 * (2 * (Fintype.card V : ℝ) ^ 2 / c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  have r4 := eventually_log_pow_le (k := Fintype.card V) hs
    (by positivity : (0 : ℝ) < 44 * Fintype.card V) (by omega)
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hT.eventually r1, hT.eventually r2, hT.eventually r3, hT.eventually r4,
    eventually_ge_atTop (2 * Fintype.card V)] with N h1 h2 h3 h4 h5
  have hN1 : 1 ≤ N := by omega
  rw [uniformD_eq H (by omega) hN1]
  refine ⟨h5, ?_, h1, h2, h3⟩
  have hcl := clog_le_four_mul_log (show 2 ≤ N by omega)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  unfold momentOrder
  calc ((Fintype.card V * ((8 + 3) * Nat.clog 2 N) : ℕ) : ℝ) ^ Fintype.card V
      = ((Fintype.card V : ℝ) * (11 * (Nat.clog 2 N : ℝ))) ^ Fintype.card V := by
        push_cast
        ring
    _ ≤ (44 * Fintype.card V * Real.log N) ^ Fintype.card V := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have h0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
        nlinarith
    _ ≤ _ := h4

end Thresholds

/-! ## The lower bounds -/

section Lower

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The uniform lower bound for connected patterns of minimum degree two** (A2, the stronger
intermediate statement): there are `c > 0` and `N₀` such that for `N ≥ N₀` every algorithm that
decides, with error at most `1/3` on every `N`-vertex graph, whether the graph contains `H`, with
`t` XOR queries in the unordered adjacency model, satisfies `c N^{1 + 1/(6(v − 1))} ≤ t`. The
exponent is `expo_uniform` of A1. -/
theorem min_degree_two_lower (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Sym2 (Fin N)) Bool Bool X) (t : ℕ),
        XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => Lower.adjRead G)
          (fun G => answer H G) (1 / 3) →
        c * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) ≤ t := by
  have hv3 := three_le_card_of_two_le_degree hc hd
  have hC := uniformConst_pos H
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_uniform_thresholds H hv3 hC)
  have hv0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  refine ⟨uniformConst H / (384 * ((Fintype.card V : ℝ) + 2)), by positivity, N₀,
    fun N hN X _ _ A t hA => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ N hN
  have h := uniform_complete_lower H hc hd h1 h2 h3 h4 (A.restrictIdx Plain.offIdx) t
    (xorComputes_complete hA)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linear_combination 2 * h + 2 * h5

/-- **The uniform lower bound for two-connected patterns** (A2, `two_connected_lower`): for a
pattern `H` without a cut vertex (`NoCut H`) on `v ≥ 3` vertices, there are `c > 0` and `N₀` such
that for `N ≥ N₀` every algorithm deciding with error at most `1/3` whether an `N`-vertex graph
contains `H`, with `t` XOR queries, satisfies `c N^{1 + 1/(6(v − 1))} ≤ t`. -/
theorem two_connected_lower (hb : NoCut H) (h3 : 3 ≤ Fintype.card V) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Sym2 (Fin N)) Bool Bool X) (t : ℕ),
        XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => Lower.adjRead G)
          (fun G => answer H G) (1 / 3) →
        c * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) ≤ t := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact min_degree_two_lower H hb.connected (hb.two_le_degree h3)

/-- **The uniform lower bound in the budget form of B1** (`Cost H N t`: `t` XOR queries decide
`H`-containment on `N`-vertex graphs with error at most `1/3`). -/
theorem two_connected_lower_cost (hb : NoCut H) (h3 : 3 ≤ Fintype.card V) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N t : ℕ, N₀ ≤ N → Cost H N t →
      c * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) ≤ t := by
  obtain ⟨c, hc, N₀, h⟩ := two_connected_lower H hb h3
  refine ⟨c, hc, N₀, fun N t hN ht => ?_⟩
  obtain ⟨X, _, _, A, hA⟩ := ht
  exact h N hN A t hA

end Lower

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
