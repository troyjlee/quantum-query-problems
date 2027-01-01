import QuantumQueryProblems.FourCycle.Subgraph.Tails

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the interaction hypotheses

Milestone S2 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, second part: the good event of the
notes (`subgraph-interpolation.tex`, p. 3) and the hypotheses `Quadratic.InteractionBound` of
`Quadratic.SecondOrder` (Q1) for the star sums of the law of copies, from the tails of
`Subgraph.Tails`. `K = momentConst H c = m² 2^{m+v} c` is the moment constant there.

**Star weights.** For a set `U` of host vertices, `T.vertWeight U j` is the number of endpoints
of the slot `j` in `U`, so that a sum over the stars of `U`, `∑_{w ∈ U} ∑_{j ∈ star w} a_j`, is
`∑_j vertWeight U j · a_j`. It lies between `0` and `2` (`Host.vertWeight_le_two`), its total is
at most `|U| n` (`Host.sum_vertWeight_le`, as stars have at most `n` slots), and
`∑_j vertWeight U j · x_j = ∑_{w ∈ U} deg_x(w)` (`Host.sum_vertWeight_mul_eq`). This is
`Quadratic.vertWeight` (Q5) for a general host: on the square host the two agree
(`Host.square_vertWeight`).

**The good event** `Good T H y q x`: every interaction count `Y_i(x)` is at most `y` and every
degree at most `D = dThr n q = ⌈4np⌉`. At `y = 2K/p` its failure probability under `μ` is at most
`n²/2^k + 2n e^{−c₀ np}` (`negDist_probOf_not_good_le`, from `negDist_probOf_yCount_gt` and
`negDist_probOf_degIn_gt`). On it, `∑_j vertWeight U j · x_j ≤ |U| D`
(`sum_vertWeight_mul_le_of_good`); this is the degree event behind (6) of the notes.

**`InteractionBound`** (`interactionBound_vertWeight`). For every `U` with `|U| ≤ v`, the weights
`vertWeight U` satisfy `InteractionBound` with `w_max = v n`, the event `Good` at `y = 2K/p`, the
failure bound above and `d = min(4K/p, v n)`. On `Good`, `∑_{j ≠ i} w_j [A_ij] ≤ 2 Y_i ≤ 4K/p`
(`sum_weight_interact_le`), and always `≤ ∑_j w_j ≤ v n`; and `p d ≤ 4K ≤ 2/5` when `K ≤ 1/10`.
The plan's `d_int = 4K/p` is the first term of the minimum; the minimum only removes the
threshold `4K/p ≤ v n` that the field `d ≤ w_max` would otherwise need.

**Failure probability `n^{−A}`** (gap a of the plan). With `k = (A + 3)⌈log₂ n⌉` moments
(`momentOrder`), `n²/2^k ≤ n^{−A}/2` for `n ≥ 2` (`sq_div_two_pow_momentOrder_le`), and
`2n e^{−c₀ np} ≤ n^{−A}/2` once `(A + 1) log n + log 4 ≤ np` (`two_mul_exp_le_of_log_le`), so
`InteractionBound` holds with failure bound `n^{−A}` (`interactionBound_vertWeight_pow`). Its
hypotheses are the moment threshold `(vk)^v ≤ n^γ` and this degree threshold. For fixed `c > 0`,
`A` and a fixed positive gap `γ > 0` (such as the one `OverlapHyp.exists_overlapGap` supplies),
both hold for large `n` at `p = c n^{−θ}` with `θ < 1`. A positive gap is needed: `OverlapGap`
also admits `γ = 0` (`OverlapGap K23 (3/5) 0` holds), and then the moment threshold fails for
every `n ≥ 2` and every `A`, as `vk ≥ 3`. The thresholds are discharged when the parameters are
fixed (S4, S5, S8).

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). The failure
bound of the good event holds for the law with an extra forbidden family `Fc`
(`Extra.negDist_probOf_not_good_le`). The names above are the case `Fc = ∅`, made by `empty_family`
(`Subgraph.ExtraFamily`), with the statements they had before. `InteractionBound`
(`interactionBound_vertWeight`, `interactionBound_vertWeight_pow`) stays with the law of copies,
whose interactions it counts.
-/

open QuantumQueryComplexity Finset

namespace QuantumQueryProblems.FourCycle.Subgraph

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-! ## Star weights -/

namespace Host

variable (T : Host ι W n)

/-- **The weight of the stars of `U`** at a slot `j`: the number of endpoints of `j` in `U`. -/
def vertWeight (U : Finset W) (j : ι) : ℝ := ((U.filter fun w => w ∈ T.ends j).card : ℝ)

theorem vertWeight_nonneg (U : Finset W) (j : ι) : 0 ≤ T.vertWeight U j := Nat.cast_nonneg _

/-- A slot has at most two endpoints in `U`. -/
theorem vertWeight_le_two (U : Finset W) (j : ι) : T.vertWeight U j ≤ 2 := by
  unfold vertWeight
  have h : (U.filter fun w => w ∈ T.ends j) ⊆ univ.filter fun w => w ∈ T.ends j :=
    filter_subset_filter _ (subset_univ U)
  exact_mod_cast (card_le_card h).trans (T.card_filter_mem_ends_le j)

theorem vertWeight_mono {U U' : Finset W} (h : U ⊆ U') (j : ι) :
    T.vertWeight U j ≤ T.vertWeight U' j := by
  unfold vertWeight
  exact_mod_cast card_le_card (filter_subset_filter _ h)

/-- A slot of the star of a vertex of `U` has weight at least one. -/
theorem one_le_vertWeight {U : Finset W} {w : W} (hw : w ∈ U) {j : ι} (hj : j ∈ T.star w) :
    1 ≤ T.vertWeight U j := by
  unfold vertWeight
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, T.mem_star.1 hj⟩⟩)

/-- **Regression**: on the square host the star weights are those of `Quadratic.Smoothing`. -/
theorem square_vertWeight {n : ℕ} (U : Finset (Fin n ⊕ Fin n)) (j : Fin n × Fin n) :
    (square n).vertWeight U j = Quadratic.vertWeight U j := by
  rw [vertWeight, Quadratic.vertWeight]
  congr 2
  ext w
  rw [mem_filter, mem_filter, ← (square n).mem_star, square_star]

/-- The weight as a sum over `U`. -/
private lemma vertWeight_eq_sum (U : Finset W) (j : ι) :
    T.vertWeight U j = ∑ w ∈ U, if j ∈ T.star w then (1 : ℝ) else 0 := by
  rw [vertWeight, sum_boole]
  congr 2
  ext w
  simp [mem_star]

/-- **The total weight**: `∑_j vertWeight U j ≤ |U| n`, since each star has at most `n` slots. -/
theorem sum_vertWeight_le (U : Finset W) : ∑ j, T.vertWeight U j ≤ U.card * n := by
  simp_rw [T.vertWeight_eq_sum U]
  rw [sum_comm]
  have h2 : ∀ w : W, ∑ j : ι, (if j ∈ T.star w then (1 : ℝ) else 0) ≤ n := fun w => by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
    exact_mod_cast T.card_star w
  calc ∑ w ∈ U, ∑ j : ι, (if j ∈ T.star w then (1 : ℝ) else 0)
      ≤ ∑ _w ∈ U, (n : ℝ) := sum_le_sum fun w _ => h2 w
    _ = U.card * n := by rw [sum_const, nsmul_eq_mul]

/-- **The weighted occupancy is the sum of the degrees**:
`∑_j vertWeight U j · x_j = ∑_{w ∈ U} deg_x(w)`. -/
theorem sum_vertWeight_mul_eq (U : Finset W) (x : ι → Bool) :
    ∑ j, T.vertWeight U j * (if x j then 1 else 0) = ∑ w ∈ U, (T.degIn x w : ℝ) := by
  simp_rw [T.vertWeight_eq_sum U, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  have h : ∀ j, (if j ∈ T.star w then (1 : ℝ) else 0) * (if x j then 1 else 0)
      = if j ∈ (T.star w).filter (fun i => x i = true) then 1 else 0 := by
    intro j
    by_cases h1 : j ∈ T.star w <;> by_cases h2 : x j = true <;> simp [h1, h2]
  rw [sum_congr rfl fun j _ => h j, sum_boole, filter_mem_eq_inter, univ_inter, Host.degIn]

end Host

open Host

/-! ## The good event -/

section Good

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The good event** at interaction threshold `y`: every interaction count is at most `y` and
every vertex degree at most `D = dThr n q = ⌈4np⌉`. -/
def Good (y : ℝ) (q : Density) (x : ι → Bool) : Prop :=
  (∀ i, (yCount T H i x : ℝ) ≤ y) ∧ ∀ w, T.degIn x w ≤ dThr n q

noncomputable instance (y : ℝ) (q : Density) : DecidablePred (Good T H y q) :=
  Classical.decPred _

variable {T H}

/-- **The degree event behind (6)**: on the good event, `∑_j vertWeight U j · x_j ≤ |U| D`. -/
theorem sum_vertWeight_mul_le_of_good {y : ℝ} {q : Density} {x : ι → Bool}
    (hx : Good T H y q x) (U : Finset W) :
    ∑ j, T.vertWeight U j * (if x j then 1 else 0) ≤ U.card * dThr n q := by
  rw [T.sum_vertWeight_mul_eq U x]
  calc ∑ w ∈ U, (T.degIn x w : ℝ) ≤ ∑ _w ∈ U, (dThr n q : ℝ) :=
        sum_le_sum fun w _ => by exact_mod_cast hx.2 w
    _ = U.card * dThr n q := by rw [sum_const, nsmul_eq_mul]

/-- The union bound for two events. -/
private lemma probOf_or_le {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    ρ.probOf (fun x => A x ∨ B x) ≤ ρ.probOf A + ρ.probOf B := by
  unfold FinDist.probOf
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := ρ.mass_nonneg x
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]
  linarith

end Good

namespace Extra

section Good

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The failure probability of the good event** at `y = 2K/p`:
`μ(¬G) ≤ n²/2^k + 2n e^{−c₀ np}`, from the interaction tail and the degree tail. -/
theorem negDist_probOf_not_good_le {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ)
    (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) :
    (negDist T H hE Fc q).probOf (fun x => ¬ Good T H (2 * (momentConst H c / q.p)) q x)
      ≤ n ^ 2 / 2 ^ k + 2 * n * Real.exp (-(cTail * n * q.p)) := by
  have himp : ∀ x, 0 < (negDist T H hE Fc q).mass x →
      ¬ Good T H (2 * (momentConst H c / q.p)) q x →
        (∃ i, 2 * (momentConst H c / q.p) < yCount T H i x) ∨ ∃ w, dThr n q < T.degIn x w := by
    intro x _ hx
    by_cases h1 : ∀ i, (yCount T H i x : ℝ) ≤ 2 * (momentConst H c / q.p)
    · right
      by_contra h2
      exact hx ⟨h1, fun w => not_lt.1 fun h => h2 ⟨w, h⟩⟩
    · left
      obtain ⟨i, hi⟩ := not_forall.1 h1
      exact ⟨i, not_le.1 hi⟩
  calc (negDist T H hE Fc q).probOf (fun x => ¬ Good T H (2 * (momentConst H c / q.p)) q x)
      ≤ (negDist T H hE Fc q).probOf (fun x =>
          (∃ i, 2 * (momentConst H c / q.p) < yCount T H i x) ∨ ∃ w, dThr n q < T.degIn x w) :=
        FinDist.probOf_le_of_imp _ himp
    _ ≤ (negDist T H hE Fc q).probOf (fun x => ∃ i, 2 * (momentConst H c / q.p) < yCount T H i x)
          + (negDist T H hE Fc q).probOf (fun x => ∃ w, dThr n q < T.degIn x w) :=
        probOf_or_le _ _ _
    _ ≤ n ^ 2 / 2 ^ k + 2 * n * Real.exp (-(cTail * n * q.p)) :=
        add_le_add (negDist_probOf_yCount_gt hE Fc q hθ hγ hn hc0 hc1 hp k hk)
          (negDist_probOf_degIn_gt T H hE Fc q)

end Good

end Extra

empty_family negDist_probOf_not_good_le

section Good

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The interaction hypotheses for the star sums** ([notes, p. 3], the hypotheses of
`Quadratic.SecondOrder`). Under `OverlapHyp H θ`, `OverlapGap H θ γ`, `n ≥ 1`, `0 ≤ c ≤ 1`,
`p ≤ c n^{−θ}`, `K ≤ 1/10` and the moment threshold `(vk)^v ≤ n^γ`, for every set `U` of at most
`v` host vertices the star weights `vertWeight U` satisfy `InteractionBound` with `w_max = v n`,
the good event at `y = 2K/p`, failure bound `n²/2^k + 2n e^{−c₀ np}` and
`d = min(4K/p, v n)`. -/
theorem interactionBound_vertWeight {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ)
    (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) (Fintype.card V * n)
      (Good T H (2 * (momentConst H c / q.p)) q)
      (n ^ 2 / 2 ^ k + 2 * n * Real.exp (-(cTail * n * q.p)))
      (min (4 * (momentConst H c / q.p)) (Fintype.card V * n)) where
  weight_nonneg := T.vertWeight_nonneg U
  sum_weight_le := (T.sum_vertWeight_le U).trans (by gcongr)
  prob_le := by
    rw [FinDist.prob_filter_eq_probOf _
      (fun x => ¬ Good T H (2 * (momentConst H c / q.p)) q x)]
    exact negDist_probOf_not_good_le hE q hθ hγ hn hc0 hc1 hp k hk
  interact_le i x hx := by
    refine le_min ?_ ?_
    · calc ∑ j ∈ univ.erase i,
            T.vertWeight U j * (if (subCB T H hE q).Interact i j x.1 then 1 else 0)
          ≤ 2 * yCount T H i x.1 := sum_weight_interact_le hE q i x.1 (T.vertWeight_le_two U)
        _ ≤ 2 * (2 * (momentConst H c / q.p)) := by
          gcongr
          exact hx.1 i
        _ = 4 * (momentConst H c / q.p) := by ring
    · calc ∑ j ∈ univ.erase i,
            T.vertWeight U j * (if (subCB T H hE q).Interact i j x.1 then 1 else 0)
          ≤ ∑ j ∈ univ.erase i, T.vertWeight U j := sum_le_sum fun j _ => by
            have := T.vertWeight_nonneg U j
            split_ifs <;> linarith
        _ ≤ ∑ j, T.vertWeight U j :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => T.vertWeight_nonneg U j
        _ ≤ U.card * n := T.sum_vertWeight_le U
        _ ≤ Fintype.card V * n := by gcongr
  d_nonneg := by
    refine le_min ?_ (by positivity)
    have := q.pos
    unfold momentConst
    positivity
  d_le := min_le_right _ _
  p_mul_d_le := by
    have hp0 := q.pos
    change q.p * min (4 * (momentConst H c / q.p)) (Fintype.card V * n) ≤ 2 / 5
    calc q.p * min (4 * (momentConst H c / q.p)) (Fintype.card V * n)
        ≤ q.p * (4 * (momentConst H c / q.p)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hp0.le
      _ = 4 * momentConst H c := by field_simp
      _ ≤ 2 / 5 := by linarith

end Good

/-! ## Failure probability `n^{−A}` -/

section Power

/-- **The number of moments** `k = (A + 3)⌈log₂ n⌉` for a failure probability `n^{−A}`. -/
def momentOrder (A n : ℕ) : ℕ := (A + 3) * Nat.clog 2 n

/-- **The interaction part of the budget**: `n²/2^k ≤ n^{−A}/2` at `k = (A + 3)⌈log₂ n⌉`, for
`n ≥ 2`. -/
theorem sq_div_two_pow_momentOrder_le (A : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 2 ^ momentOrder A n ≤ ((n : ℝ) ^ A)⁻¹ / 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpow : (n : ℝ) ^ (A + 3) ≤ 2 ^ momentOrder A n := by
    have h' : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
    calc (n : ℝ) ^ (A + 3) ≤ (2 ^ Nat.clog 2 n) ^ (A + 3) := pow_le_pow_left₀ hn0.le h' _
      _ = 2 ^ momentOrder A n := by rw [← pow_mul, momentOrder, mul_comm]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  calc (n : ℝ) ^ 2 * 2 ≤ (n : ℝ) ^ 2 * n := by gcongr
    _ = ((n : ℝ) ^ A)⁻¹ * (n : ℝ) ^ (A + 3) := by
        field_simp
        ring
    _ ≤ ((n : ℝ) ^ A)⁻¹ * 2 ^ momentOrder A n := by gcongr

/-- **The degree part of the budget**: `2n e^{−c₀ np} ≤ n^{−A}/2` once
`(A + 1) log n + log 4 ≤ np`. -/
theorem two_mul_exp_le_of_log_le (A : ℕ) (hn : 1 ≤ n) {q : Density}
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    2 * n * Real.exp (-(cTail * n * q.p)) ≤ ((n : ℝ) ^ A)⁻¹ / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp : 0 ≤ (n : ℝ) * q.p := by
    have := q.pos
    positivity
  have h1 : Real.exp (-(cTail * n * q.p)) ≤ Real.exp (-((A + 1) * Real.log n + Real.log 4)) := by
    refine Real.exp_le_exp.2 ?_
    have := one_le_cTail
    nlinarith
  have h2 : Real.exp (-((A + 1) * Real.log n + Real.log 4)) = ((n : ℝ) ^ (A + 1) * 4)⁻¹ := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
    congr 2
    rw [show ((A : ℝ) + 1) = ((A + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
      Real.exp_log hn0]
  calc 2 * n * Real.exp (-(cTail * n * q.p)) ≤ 2 * n * ((n : ℝ) ^ (A + 1) * 4)⁻¹ := by
        rw [← h2]
        gcongr
    _ = ((n : ℝ) ^ A)⁻¹ / 2 := by
        field_simp
        ring

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The interaction hypotheses with failure probability `n^{−A}`** (gap a of the plan): with
`k = (A + 3)⌈log₂ n⌉` moments, for `n ≥ 2`, under the moment threshold `(vk)^v ≤ n^γ` and the
degree threshold `(A + 1) log n + log 4 ≤ np`, `InteractionBound` holds as in
`interactionBound_vertWeight` with failure bound `n^{−A}`. -/
theorem interactionBound_vertWeight_pow {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder A n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) (Fintype.card V * n)
      (Good T H (2 * (momentConst H c / q.p)) q) ((n : ℝ) ^ A)⁻¹
      (min (4 * (momentConst H c / q.p)) (Fintype.card V * n)) := by
  have h := interactionBound_vertWeight (T := T) hE q hθ hγ (by omega) hc0 hc1 hp hK
    (momentOrder A n) hk hU
  have h1 := sq_div_two_pow_momentOrder_le A hn
  have h2 := two_mul_exp_le_of_log_le A (by omega) hD
  exact { h with prob_le := h.prob_le.trans (by linarith) }

end Power

end QuantumQueryProblems.FourCycle.Subgraph
