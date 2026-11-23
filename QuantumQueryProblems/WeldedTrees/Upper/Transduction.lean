import QuantumQueryProblems.WeldedTrees.Upper.Layers

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees upper bounds: Belovs's transduction (statements of milestone UB4)

Belovs's discrete-time quantum walk on a welded trees graph transduces the entrance into the
exit with a catalyst of squared norm `O(n)` [Bel24, Theorems 6 and 8]: §3.2 of
`docs/welded-trees/UPPER_BOUND_PLAN.md`. This file states that identity exactly, on one valid
instance, together with the scalar facts it rests on.

## The extended graph and its walk

Fix `F` and `e` with the involutions `∀ l α, F (F l α) α = l` and a column function
`IsColumnFn n F 0 e col` (milestone UB3). The graph is bipartite: part `A` is the even columns
(`InA`), part `B` the odd columns (`InB`). All its edges have weight `1`. The extended graph adds
two dangling edges, `ss′` at the entrance `s = 0` with weight `W₀ = 1`, and `t′t` at the exit
`t = e` with weight `W_{2n+2} = exitWeight n`. Edges are oriented from `A` to `B`.

The space `ℂ^{E ∪ E′}` is realized inside the functions on the walk register
`WalkReg n = Option (Label n) × Option (Label n)`, the register of the query algorithm of UB5
([Bel24, §2.2], diffuse and shift):
* the edge `{u, w}` with `u ∈ A` is the basis state `|u, w⟩ = qBasis (some u, some w)`;
* the dangling edge `ss′` is `|s⟩ = |0, ⊥⟩ = srcVec n`, and `t′t` is `|t⟩ = |⊥, e⟩ = tgtVec e`.

The star state of a label `u` is `ψ_u = ∑_{e∼u} √w_e |e⟩` [Bel24, (2)] (`starVec`), and `R_A`,
`R_B` are the reflections of `span{ψ_u : u ∈ A}` and `span{ψ_u : u ∈ B}`: negation on the span,
the identity on its orthogonal complement (`reflA`, `reflB`). Stars of distinct labels of one part
have disjoint supports, so each reflection is `I − 2 ∑_u |ψ_u⟩⟨ψ_u| / ‖ψ_u‖²`. The reflection
property holds for every `F` and `col` (`reflA_mulVec_of_mem_span`,
`reflA_mulVec_of_orthogonal`, and the same for `B`). One step of the walk is `U = R_B R_A`
(`walkU`).

## The catalyst

The graph has `L = 2n + 1` layers: layer `k` is the edges between columns `k − 1` and `k`, and
has `W_k = |L_k| = 2^{min(k, 2n+2−k)}` edges (`layerWeight`, `card_edgeLayer`). Belovs's ratios
are `C_0 = 1`, `C_k = C_{k−1} · (W_{k−1}/W_k)^{(−1)^k}` (`ratioC`), with the values of the
plan's table (`ratioC_eq`) and `C_{2n+2} = 1` (`ratioC_two_mul_add_two`, the choice of
`W_{2n+2}`). With `|L_k⟩ = |L_k|^{−1/2} ∑_{e ∈ L_k} |e⟩`, the catalysts are

  `v₂ = ∑_k (−1)^{⌊k/2⌋} √C_k |L_k⟩`,  `v₃ = ∑_k (−1)^{⌈k/2⌉} (1/√C_k) |L_k⟩`,  `v = (v₂ + v₃)/2`

(`catalyst2`, `catalyst3`, `catalyst`). So `v₂` has the value `amp2 n k = (−1)^{⌊k/2⌋} √(C_k/W_k)`
on each edge of layer `k`, and `v₃` the value `amp3 n k = (−1)^{⌈k/2⌉} / √(C_k W_k)`.

## Main statements

* **The four facts** [Bel24, proof of Theorem 8], with `σ = (−1)^{n+1}` (`(L + 1)/2 = n + 1`):
  `|s⟩ + v₂ ∈ span{ψ_u : u ∈ A}` (`srcVec_add_catalyst2_mem_span`),
  `v₂ + σ|t⟩ ⊥ ψ_u` for `u ∈ B` (`catalyst2_add_tgtVec_orthogonal`),
  `|s⟩ + v₃ ⊥ ψ_u` for `u ∈ A` (`srcVec_add_catalyst3_orthogonal`), and
  `v₃ + σ|t⟩ ∈ span{ψ_u : u ∈ B}` (`catalyst3_add_tgtVec_mem_span`).
* **The transduction:** `−U (|s⟩ + v) = σ|t⟩ + v` exactly (`neg_walkU_mulVec_srcVec_add_catalyst`).
  In UB5 every register state containing `⊥` is public, `|s⟩` and `|t⟩` among them. The catalyst
  vanishes on all of them (`catalyst_eq_zero_of_none`): it is supported on the ordinary edge
  states, which are private.
* **The catalyst norm:** `‖v‖² = (1/4) ∑_{k=1}^{2n+1} W_k (amp2 n k + amp3 n k)²`
  (`qNormSq_catalyst`), and `‖v‖² ≤ 5(n + 1)` (`qNormSq_catalyst_le`).
* **The sign:** `⟨s|U|s⟩ = 1/3` (`qInner_srcVec_walkU_srcVec`). Negating both reflections leaves
  `U` unchanged. But the register walk of UB5 negates its diffusion only on the active rows and
  keeps the identity on the inactive ones; using Mathlib's `2P − I` on the active rows there gives
  `−1/3` and still satisfies the catalyst identity. So UB5 checks this value on `|s⟩`.

The instance-level statements assume positive height `1 ≤ n` (so `n ≥ 2`, since height `1` has no
valid instance): at height `0` a valid instance joins the roots by a double edge (both up-colors
of the entrance lead to the exit), which the neighbor sets collapse.

## The layer-level identities

Each of the four facts is one scalar identity per column, because every vertex of a column meets
the same numbers of edges of the two adjacent layers (`extDown`, `extUp`, counting the dangling
edges), and the coefficients are constant on each layer. With `amp2 n 0 = amp3 n 0 = 1` (the
coefficient of `|s⟩`) and `amp2 n (2n+2) = amp3 n (2n+2) = σ / √W_{2n+2}` (the coefficient `σ`
of `|t⟩` per unit weight), membership in the span at a column says that the coefficients per unit
weight on its two layers agree, and orthogonality says that the weighted sum of the coefficients
on its edges vanishes (`amp2_even`, `amp2_odd`, `amp3_even`, `amp3_odd`). These hold for every
`n`; they are the abstract identity that the examples driver checks at heights `1` and `2`.

## Status and proofs

Milestone UB4: all statements are proved.
* **The column identities** follow from Belovs's recursion read by parity
  (`ratioC_succ_of_even`, `ratioC_succ_of_odd`) and the degree balance
  `extDown · w_c · W_{c+1} = extUp · w_{c+1} · W_c` (`degree_balance`).
* **The reflection laws** hold because the stars of one part are pairwise orthogonal
  (`qInner_starVec_eq_zero`), so `starProj` fixes each selected star and kills the orthogonal
  complement of their span (`refl_mulVec`).
* **The four facts** evaluate the stars at register states (`starVec_some_some_of_inA`, …,
  `qInner_starVec_of_inB`) and sum over the neighbors of a vertex by their column
  (`sum_nbrSet_eq`, with the degrees of UB3). The transduction then follows from the four actions
  of the reflections (`neg_mul_mulVec_of_four`, [Bel24, (13)–(15)]).
* **The layer sizes** come from UB3's `card_layer`, swapping the endpoints of the layers that go
  down from an even column. The exact norm groups the catalyst's entries by layer, and the bound
  uses `‖a + b‖² ≤ 2(‖a‖² + ‖b‖²)` per layer with `C_k + 1/C_k ≤ 17/4`.

The proofs of the table, the reflection laws, the sign and the final assembly adapt the probes of
the UB4 statement review.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryProblems.WeldedTrees QuantumQueryComplexity Matrix

variable {n : ℕ}

/-! ### The layer coefficients -/

/-- **The weight `W_{2n+2}` of the exit's dangling edge `t′t`**: `1` for odd `n` and `4` for even
`n`, the value that makes `C_{2n+2} = 1` (`ratioC_two_mul_add_two`). -/
noncomputable def exitWeight (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 4

/-- **The weights `W_k` of Belovs's ratios** [Bel24, §5]: `W_0 = 1`, the weight of the entrance's
dangling edge `ss′`; `W_k = 2^{min(k, 2n+2−k)}` for `1 ≤ k ≤ 2n+1`, the number of edges of layer
`k` (`card_edgeLayer`); and `W_{2n+2} = exitWeight n`, the weight of `t′t`. Only `k ≤ 2n+2` is
used. -/
noncomputable def layerWeight (n k : ℕ) : ℝ :=
  if k = 0 then 1 else if k ≤ 2 * n + 1 then 2 ^ min k (2 * n + 2 - k) else exitWeight n

/-- **Belovs's ratios** `C_k = ∏_{i=1}^{k} (W_{i−1}/W_i)^{(−1)^i}` [Bel24, §5], by their recursion:
`C_0 = 1` and `C_{k+1} = C_k · (W_k / W_{k+1})^{(−1)^{k+1}}`. -/
noncomputable def ratioC (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ratioC n k * (layerWeight n k / layerWeight n (k + 1)) ^ ((-1 : ℤ) ^ (k + 1))

/-- `(−1)^k` as an integer, by the parity of `k`. -/
theorem neg_one_zpow_nat (k : ℕ) : (-1 : ℤ) ^ k = if k % 2 = 1 then -1 else 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_right (by omega), (Nat.even_iff.mpr h).neg_one_pow]
  · rw [ite_eq_left h, (Nat.odd_iff.mpr h).neg_one_pow]

/-- On the entrance side, `W_k = 2^k` (`k ≤ n + 1`). -/
theorem layerWeight_of_le {n k : ℕ} (h : k ≤ n + 1) : layerWeight n k = (2 : ℝ) ^ k := by
  by_cases hz : k = 0
  · simp [hz, layerWeight]
  · simp [layerWeight, hz, show k ≤ 2 * n + 1 by omega, min_eq_left (by omega : k ≤ 2 * n + 2 - k)]

/-- On the exit side, `W_k = 2^{2n+2−k}` (`n + 1 ≤ k ≤ 2n + 1`). -/
theorem layerWeight_of_ge {n k : ℕ} (h : n + 1 ≤ k) (hk : k ≤ 2 * n + 1) :
    layerWeight n k = (2 : ℝ) ^ (2 * n + 2 - k) := by
  simp [layerWeight, show k ≠ 0 by omega, hk, min_eq_right (by omega : 2 * n + 2 - k ≤ k)]

theorem layerWeight_div_succ_of_le {n k : ℕ} (h : k + 1 ≤ n + 1) :
    layerWeight n k / layerWeight n (k + 1) = 1 / 2 := by
  rw [layerWeight_of_le (by omega : k ≤ n + 1), layerWeight_of_le h, pow_succ]
  field_simp

theorem layerWeight_div_succ_of_ge {n k : ℕ} (h : n + 1 ≤ k) (hk : k + 1 ≤ 2 * n + 1) :
    layerWeight n k / layerWeight n (k + 1) = 2 := by
  rw [layerWeight_of_ge h (by omega), layerWeight_of_ge (by omega) hk,
    show 2 * n + 2 - k = (2 * n + 2 - (k + 1)) + 1 by omega, pow_succ]
  field_simp

/-- **The table of `C_k`** (plan §3.2): `C_k` is `2, 1, 2, 1, …` for `1 ≤ k ≤ n + 1` (`2` at odd
`k`); beyond, `1/2, 1, 1/2, …` for odd `n` and `4, 2, 4, …` for even `n`, ending with
`C_{2n+1} = 1/2` or `2`. -/
theorem ratioC_eq (n : ℕ) {k : ℕ} (hk : k ≤ 2 * n + 1) :
    ratioC n k =
      if k = 0 then 1
      else if k ≤ n + 1 then (if k % 2 = 1 then 2 else 1)
      else if n % 2 = 1 then (if k % 2 = 1 then 1 / 2 else 1)
      else (if k % 2 = 1 then 2 else 4) := by
  induction k with
  | zero => simp [ratioC]
  | succ k ih =>
    rw [ratioC, ih (by omega), neg_one_zpow_nat]
    by_cases up : k + 1 ≤ n + 1
    · rw [layerWeight_div_succ_of_le up]
      split_ifs <;> norm_num at * <;> omega
    · rw [layerWeight_div_succ_of_ge (by omega) hk]
      split_ifs <;> norm_num at * <;> omega

/-- **`C_{2n+2} = 1`**: the exit weight `W_{2n+2} = exitWeight n` balances the ratios, as
[Bel24, Theorem 8] requires. -/
theorem ratioC_two_mul_add_two (n : ℕ) : ratioC n (2 * n + 2) = 1 := by
  change ratioC n (2 * n + 1) * (layerWeight n (2 * n + 1) / layerWeight n (2 * n + 2)) ^
    ((-1 : ℤ) ^ (2 * n + 2)) = 1
  rw [ratioC_eq n le_rfl, neg_one_zpow_nat, layerWeight_of_ge (by omega) le_rfl,
    show 2 * n + 2 - (2 * n + 1) = 1 by omega, pow_one]
  simp only [layerWeight, exitWeight, show 2 * n + 2 ≠ 0 by omega,
    show ¬ (2 * n + 2 ≤ 2 * n + 1) by omega, show (2 * n + 2) % 2 = 0 by omega,
    show 2 * n + 1 ≠ 0 by omega, show (2 * n + 1) % 2 = 1 by omega]
  split_ifs <;> norm_num at *
  all_goals omega

/-- **The amplitude of `v₂` on layer `k`**, per unit weight: `(−1)^{⌊k/2⌋} √(C_k / W_k)`. For
`1 ≤ k ≤ 2n+1` this is the value of `v₂ = ∑_k (−1)^{⌊k/2⌋} √C_k |L_k⟩` on each edge of layer `k`.
At `k = 0` it is `1`, the coefficient of `|s⟩` (weight `W₀ = 1`); at `k = 2n+2` it is
`(−1)^{n+1} / √W_{2n+2}`, the coefficient `(−1)^{n+1}` of `|t⟩` divided by `√W_{2n+2}`. -/
noncomputable def amp2 (n k : ℕ) : ℝ :=
  (-1) ^ (k / 2) * Real.sqrt (ratioC n k / layerWeight n k)

/-- **The amplitude of `v₃` on layer `k`**, per unit weight: `(−1)^{⌈k/2⌉} / √(C_k W_k)`. For
`1 ≤ k ≤ 2n+1` this is the value of `v₃ = ∑_k (−1)^{⌈k/2⌉} (1/√C_k) |L_k⟩` on each edge of layer
`k`; at `k = 0` it is `1` and at `k = 2n+2` it is `(−1)^{n+1} / √W_{2n+2}`, as for `amp2`. -/
noncomputable def amp3 (n k : ℕ) : ℝ :=
  (-1) ^ ((k + 1) / 2) / Real.sqrt (ratioC n k * layerWeight n k)

/-- **Degree toward the previous column in the extended graph**: a vertex of column `c` has
`downDeg n c` edges in layer `c`, and the entrance (`c = 0`) has the dangling edge `ss′`. -/
def extDown (n c : ℕ) : ℕ := if c = 0 then 1 else downDeg n c

/-- **Degree toward the next column in the extended graph**: a vertex of column `c` has
`upDeg n c` edges in layer `c + 1`, and the exit (`c = 2n + 1`) has the dangling edge `t′t`. -/
def extUp (n c : ℕ) : ℕ := if c = 2 * n + 1 then 1 else upDeg n c

/-- **The weight of each edge of layer `k` in the extended graph**: `1`, except the exit's
dangling edge `t′t` (`k = 2n + 2`) with weight `exitWeight n`. (The entrance's `ss′`, `k = 0`, has
weight `W₀ = 1`.) This is the weight `w_e` of the star states, not the layer size `W_k`. -/
noncomputable def edgeWeight (n k : ℕ) : ℝ := if k = 2 * n + 2 then exitWeight n else 1

/-! #### Positivity, the recursion by parity, and the degree balance -/

theorem layerWeight_pos (n k : ℕ) : 0 < layerWeight n k := by
  unfold layerWeight exitWeight
  split_ifs <;> positivity

theorem ratioC_pos (n k : ℕ) : 0 < ratioC n k := by
  induction k with
  | zero => simp [ratioC]
  | succ k ih =>
    rw [ratioC]
    exact mul_pos ih (zpow_pos (div_pos (layerWeight_pos n k) (layerWeight_pos n (k + 1))) _)

/-- The recursion of `C_k` from an even index: `C_{k+1} = C_k · W_{k+1} / W_k`. -/
theorem ratioC_succ_of_even (n : ℕ) {k : ℕ} (hk : k % 2 = 0) :
    ratioC n (k + 1) = ratioC n k * (layerWeight n (k + 1) / layerWeight n k) := by
  rw [ratioC, neg_one_zpow_nat, ite_eq_left (show (k + 1) % 2 = 1 by omega), _root_.zpow_neg_one,
    inv_div]

/-- The recursion of `C_k` from an odd index: `C_{k+1} = C_k · W_k / W_{k+1}`. -/
theorem ratioC_succ_of_odd (n : ℕ) {k : ℕ} (hk : k % 2 = 1) :
    ratioC n (k + 1) = ratioC n k * (layerWeight n k / layerWeight n (k + 1)) := by
  rw [ratioC, neg_one_zpow_nat, ite_eq_right (show ¬ (k + 1) % 2 = 1 by omega), zpow_one]

/-- **Degree balance**: a vertex of column `c` meets `extDown n c` edges of layer `c` and
`extUp n c` of layer `c + 1`, and the column has
`W_c / (extDown · w_c) = W_{c+1} / (extUp · w_{c+1})` vertices, with the edge weights
`w_k = edgeWeight n k` (`1` except at the exit's dangling edge). -/
theorem degree_balance (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n + 1) :
    (extDown n c : ℝ) * edgeWeight n c * layerWeight n (c + 1) =
      extUp n c * edgeWeight n (c + 1) * layerWeight n c := by
  have e1 : edgeWeight n c = 1 := ite_eq_right (by omega)
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · have e2 : edgeWeight n 1 = 1 := ite_eq_right (by omega)
    simp only [extDown, extUp, e1, e2, upDeg, show (0 : ℕ) ≠ 2 * n + 1 by omega,
      ite_false, show (0 : ℕ) ≤ n by omega, zero_add, layerWeight_of_le (show 1 ≤ n + 1 by omega),
      layerWeight_of_le (show 0 ≤ n + 1 by omega)]
    norm_num
  by_cases hl : c ≤ n
  · have e2 : edgeWeight n (c + 1) = 1 := ite_eq_right (by omega)
    simp only [extDown, extUp, e1, e2, downDeg, upDeg, show c ≠ 0 by omega,
      show c ≠ 2 * n + 1 by omega, hl, ite_true, ite_false,
      layerWeight_of_le (show c + 1 ≤ n + 1 by omega), layerWeight_of_le (show c ≤ n + 1 by omega),
      pow_succ]
    push_cast
    ring
  by_cases hr : c ≤ 2 * n
  · have e2 : edgeWeight n (c + 1) = 1 := ite_eq_right (by omega)
    simp only [extDown, extUp, e1, e2, downDeg, upDeg, show c ≠ 0 by omega,
      show c ≠ 2 * n + 1 by omega, hl, hr, ite_true, ite_false,
      layerWeight_of_ge (show n + 1 ≤ c + 1 by omega) (show c + 1 ≤ 2 * n + 1 by omega),
      layerWeight_of_ge (show n + 1 ≤ c by omega) hc,
      show 2 * n + 2 - c = (2 * n + 2 - (c + 1)) + 1 by omega, pow_succ]
    push_cast
    ring
  · obtain rfl : c = 2 * n + 1 := by omega
    have e2 : edgeWeight n (2 * n + 1 + 1) = exitWeight n := ite_eq_left (by omega)
    have w2 : layerWeight n (2 * n + 1 + 1) = exitWeight n := by
      simp [layerWeight, show ¬ (2 * n + 1 + 1 ≤ 2 * n + 1) by omega]
    simp only [extDown, extUp, e1, e2, w2, downDeg, show 2 * n + 1 ≠ 0 by omega, hl, ite_true,
      ite_false, layerWeight_of_ge (show n + 1 ≤ 2 * n + 1 by omega) le_rfl,
      show 2 * n + 2 - (2 * n + 1) = 1 by omega]
    push_cast
    ring

/-- **`|s⟩ + v₂` at a vertex of `A`** (even column `c`): its two layers carry the same amplitude
per unit weight, so `|s⟩ + v₂` is a multiple of `ψ_u` on the edges at `u`. -/
theorem amp2_even (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n) (he : c % 2 = 0) :
    amp2 n c = amp2 n (c + 1) := by
  -- The bound `c ≤ 2n` only says that `c + 1` is a layer; the identity holds for every even `c`.
  have _ := hc
  have hW := layerWeight_pos n c
  have hW' := layerWeight_pos n (c + 1)
  rw [amp2, amp2, ratioC_succ_of_even n he, show (c + 1) / 2 = c / 2 by omega]
  congr 2
  field_simp

/-- **`v₂ + (−1)^{n+1}|t⟩` at a vertex of `B`** (odd column `c`): the weighted sum of its
amplitudes on the edges at `u` vanishes, so it is orthogonal to `ψ_u`. -/
theorem amp2_odd (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n + 1) (ho : c % 2 = 1) :
    extDown n c * edgeWeight n c * amp2 n c +
      extUp n c * edgeWeight n (c + 1) * amp2 n (c + 1) = 0 := by
  have hW := layerWeight_pos n c
  have hW' := layerWeight_pos n (c + 1)
  have hC := ratioC_pos n c
  have hsq : Real.sqrt (ratioC n (c + 1) / layerWeight n (c + 1)) =
      Real.sqrt (ratioC n c / layerWeight n c) * (layerWeight n c / layerWeight n (c + 1)) := by
    rw [ratioC_succ_of_odd n ho, show ratioC n c * (layerWeight n c / layerWeight n (c + 1)) /
        layerWeight n (c + 1) =
        ratioC n c / layerWeight n c * (layerWeight n c / layerWeight n (c + 1)) ^ 2 by
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [amp2, amp2, hsq, show (c + 1) / 2 = c / 2 + 1 by omega, pow_succ]
  have hbal := degree_balance n hc
  field_simp
  linear_combination
    ((-1 : ℝ) ^ (c / 2) * Real.sqrt (ratioC n c / layerWeight n c)) * hbal

/-- **`|s⟩ + v₃` at a vertex of `A`** (even column `c`): orthogonal to `ψ_u`. -/
theorem amp3_even (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n) (he : c % 2 = 0) :
    extDown n c * edgeWeight n c * amp3 n c +
      extUp n c * edgeWeight n (c + 1) * amp3 n (c + 1) = 0 := by
  have hW := layerWeight_pos n c
  have hW' := layerWeight_pos n (c + 1)
  have hC := ratioC_pos n c
  have hsq : Real.sqrt (ratioC n (c + 1) * layerWeight n (c + 1)) =
      Real.sqrt (ratioC n c * layerWeight n c) * (layerWeight n (c + 1) / layerWeight n c) := by
    rw [ratioC_succ_of_even n he, show ratioC n c * (layerWeight n (c + 1) / layerWeight n c) *
        layerWeight n (c + 1) =
        ratioC n c * layerWeight n c * (layerWeight n (c + 1) / layerWeight n c) ^ 2 by
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hs : 0 < Real.sqrt (ratioC n c * layerWeight n c) := Real.sqrt_pos.mpr (by positivity)
  rw [amp3, amp3, hsq, show (c + 1) / 2 = c / 2 by omega, show (c + 1 + 1) / 2 = c / 2 + 1 by omega,
    pow_succ]
  have hbal := degree_balance n (show c ≤ 2 * n + 1 by omega)
  field_simp
  linear_combination ((-1 : ℝ) ^ (c / 2)) * hbal

/-- **`v₃ + (−1)^{n+1}|t⟩` at a vertex of `B`** (odd column `c`): a multiple of `ψ_u` on the
edges at `u`. -/
theorem amp3_odd (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n + 1) (ho : c % 2 = 1) :
    amp3 n c = amp3 n (c + 1) := by
  -- As for `amp2_even`, the bound is not needed.
  have _ := hc
  have hW := layerWeight_pos n c
  have hW' := layerWeight_pos n (c + 1)
  rw [amp3, amp3, ratioC_succ_of_odd n ho, show (c + 1 + 1) / 2 = (c + 1) / 2 by omega]
  congr 2
  field_simp

/-! ### The extended graph on the walk register -/

/-- **The walk register** of [Bel24, §2.2]: a pair of optional labels. The edge `{u, w}` with
`u ∈ A` is `(some u, some w)`; the dangling edges are `(some 0, none)` and `(none, some e)`. -/
abbrev WalkReg (n : ℕ) : Type := Option (Label n) × Option (Label n)

/-- **Part `A`**: the labels in even columns. -/
def InA (col : Label n → Option ℕ) (u : Label n) : Prop := ∃ c ∈ col u, c % 2 = 0

/-- **Part `B`**: the labels in odd columns. -/
def InB (col : Label n → Option ℕ) (u : Label n) : Prop := ∃ c ∈ col u, c % 2 = 1

instance (col : Label n → Option ℕ) : DecidablePred (InA col) := fun u => by
  unfold InA; infer_instance

instance (col : Label n → Option ℕ) : DecidablePred (InB col) := fun u => by
  unfold InB; infer_instance

/-- **The layer of the edge `{u, w}`**: the larger of the two columns (an edge joins columns
`k − 1` and `k`). -/
def edgeLayer (col : Label n → Option ℕ) (u w : Label n) : ℕ :=
  max ((col u).getD 0) ((col w).getD 0)

/-- **The entrance's dangling edge** `|s⟩ = |ss′⟩ = |0, ⊥⟩`. -/
noncomputable def srcVec (n : ℕ) : WalkReg n → ℂ := qBasis (some 0, none)

/-- **The exit's dangling edge** `|t⟩ = |t′t⟩ = |⊥, e⟩`. -/
noncomputable def tgtVec (e : Label n) : WalkReg n → ℂ := qBasis (none, some e)

/-- **The star state** `ψ_u = ∑_{e∼u} √w_e |e⟩` of a label `u` [Bel24, (2)], for edges oriented
from `A` to `B`:
* for `u ∈ A`, `∑_{w ∈ nbrSet F u} |u, w⟩`, plus `|s⟩` (weight `W₀ = 1`) if `u = 0`;
* for `u ∈ B`, `∑_{w ∈ nbrSet F u} |w, u⟩`, plus `√W_{2n+2} |t⟩` if `u = e`;
* `0` for a label outside the columns. -/
noncomputable def starVec (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e u : Label n) : WalkReg n → ℂ :=
  if InA col u then
    (∑ w ∈ nbrSet F u, qBasis (some u, some w)) + if u = 0 then srcVec n else 0
  else if InB col u then
    (∑ w ∈ nbrSet F u, qBasis (some w, some u)) +
      if u = e then ((Real.sqrt (exitWeight n) : ℝ) : ℂ) • tgtVec e else 0
  else 0

/-- **The sum of the star projectors of the labels in `X`**, `∑_{u ∈ X} |ψ_u⟩⟨ψ_u| / ‖ψ_u‖²`
(a zero star contributes nothing). For `X = InA col` or `InB col` the stars have disjoint supports,
so this is the orthogonal projection onto their span. For a set meeting both parts it need not be
a projection: stars of the two parts share edges. -/
noncomputable def starProj (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e : Label n) (X : Label n → Prop) [DecidablePred X] : Matrix (WalkReg n) (WalkReg n) ℂ :=
  ∑ u ∈ Finset.univ.filter X,
    ((qNormSq (starVec F col e u) : ℂ)⁻¹) • vecMulVec (starVec F col e u) (star (starVec F col e u))

/-- **`R_A`**, the reflection of `span{ψ_u : u ∈ A}`: `I − 2 P_A` [Bel24, Definition 4]. -/
noncomputable def reflA (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e : Label n) : Matrix (WalkReg n) (WalkReg n) ℂ :=
  1 - (2 : ℂ) • starProj F col e (InA col)

/-- **`R_B`**, the reflection of `span{ψ_u : u ∈ B}`: `I − 2 P_B`. -/
noncomputable def reflB (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e : Label n) : Matrix (WalkReg n) (WalkReg n) ℂ :=
  1 - (2 : ℂ) • starProj F col e (InB col)

/-- **One step of Belovs's walk**, `U = R_B R_A` [Bel24, Definition 4]. -/
noncomputable def walkU (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e : Label n) : Matrix (WalkReg n) (WalkReg n) ℂ :=
  reflB F col e * reflA F col e

/-! ### The reflections

These hold for every `F` and `col`: stars of distinct labels of one part have disjoint supports
(the first label for `A`, the second for `B`). -/

section Reflections

variable (F : Label n → Color → Label n) (col : Label n → Option ℕ) (e : Label n)

/-- A label is not in both parts. -/
theorem not_inA_of_inB {u : Label n} (hb : InB col u) : ¬ InA col u := by
  obtain ⟨d, hd, hd1⟩ := hb
  rintro ⟨c, hc, hc0⟩
  have h : d = c := Option.some.inj ((Option.mem_def.mp hd).symm.trans (Option.mem_def.mp hc))
  omega

/-- The star of a label `u` of `A` vanishes off the states with first register `u`. -/
theorem starVec_eq_zero_of_inA {u : Label n} (ha : InA col u) (p : WalkReg n)
    (hp : p.1 ≠ some u) : starVec F col e u p = 0 := by
  obtain ⟨a, b⟩ := p
  change a ≠ some u at hp
  by_cases hu : u = 0
  · subst u
    simp [starVec, ha, hp, Finset.sum_apply, srcVec]
  · simp [starVec, ha, hu, hp, Finset.sum_apply]

/-- The star of a label `u` of `B` vanishes off the states with second register `u`. -/
theorem starVec_eq_zero_of_inB {u : Label n} (hb : InB col u) (p : WalkReg n)
    (hp : p.2 ≠ some u) : starVec F col e u p = 0 := by
  obtain ⟨a, b⟩ := p
  change b ≠ some u at hp
  have ha := not_inA_of_inB col hb
  by_cases hu : u = e
  · subst u
    simp [starVec, ha, hb, hp, Finset.sum_apply, tgtVec]
  · simp [starVec, ha, hb, hp, hu, Finset.sum_apply]

/-- Stars with disjoint supports (read off one coordinate) are orthogonal. -/
theorem qInner_starVec_eq_zero (part : Label n → Prop) (coord : WalkReg n → Option (Label n))
    (support : ∀ u, part u → ∀ p, coord p ≠ some u → starVec F col e u p = 0)
    {u v : Label n} (hu : part u) (hv : part v) (huv : u ≠ v) :
    qInner (starVec F col e u) (starVec F col e v) = 0 := by
  rw [qInner_def]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : coord p = some u
  · have hpv : coord p ≠ some v := fun h => huv (Option.some.inj (hp.symm.trans h))
    simp [support v hv p hpv]
  · simp [support u hu p hp]

/-- A rank-one term `|v⟩⟨v| / ‖v‖²` applied to a vector. -/
theorem rankOne_mulVec {H : Type} [Fintype H] (v x : H → ℂ) :
    ((qNormSq v : ℂ)⁻¹ • vecMulVec v (star v)) *ᵥ x = ((qNormSq v : ℂ)⁻¹ * qInner v x) • v := by
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  funext h
  change (qNormSq v : ℂ)⁻¹ * (v h * qInner v x) = ((qNormSq v : ℂ)⁻¹ * qInner v x) * v h
  ring

/-- `starProj` applied to a vector. -/
theorem starProj_mulVec (part : Label n → Prop) [DecidablePred part] (x : WalkReg n → ℂ) :
    starProj F col e part *ᵥ x = ∑ u ∈ Finset.univ.filter part,
      ((qNormSq (starVec F col e u) : ℂ)⁻¹ * qInner (starVec F col e u) x) • starVec F col e u := by
  rw [starProj, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun _ _ => rankOne_mulVec _ x

/-- `I − 2 P` for pairwise orthogonal stars: negation on their span, the identity on its
orthogonal complement. -/
theorem refl_mulVec (part : Label n → Prop) [DecidablePred part]
    (orth : ∀ u v, part u → part v → u ≠ v →
      qInner (starVec F col e u) (starVec F col e v) = 0) :
    (∀ x ∈ Submodule.span ℂ (starVec F col e '' {u | part u}),
      (1 - (2 : ℂ) • starProj F col e part) *ᵥ x = -x) ∧
    (∀ x, (∀ u, part u → qInner (starVec F col e u) x = 0) →
      (1 - (2 : ℂ) • starProj F col e part) *ᵥ x = x) := by
  constructor
  · intro x hx
    have fixes : starProj F col e part *ᵥ x = x := by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, hu, rfl⟩ := hy
        rw [starProj_mulVec, Finset.sum_eq_single u]
        · rw [qInner_self]
          by_cases hz : qNormSq (starVec F col e u) = 0
          · simp [qNormSq_eq_zero_iff.mp hz]
          · have hcast : (qNormSq (starVec F col e u) : ℂ) ≠ 0 := by exact_mod_cast hz
            simp [hcast]
        · intro v hv hvu
          simp [orth v u (Finset.mem_filter.mp hv).2 hu hvu]
        · exact fun h => False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
      | zero => simp
      | add a b _ _ ha hb => rw [Matrix.mulVec_add, ha, hb]
      | smul a z _ hz => rw [Matrix.mulVec_smul, hz]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, fixes, two_smul]
    abel
  · intro x h
    have killed : starProj F col e part *ᵥ x = 0 := by
      rw [starProj_mulVec]
      apply Finset.sum_eq_zero
      intro u hu
      simp [h u (Finset.mem_filter.mp hu).2]
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, killed]

theorem refl_mulVec_A :
    (∀ x ∈ Submodule.span ℂ (starVec F col e '' {u | InA col u}), reflA F col e *ᵥ x = -x) ∧
    (∀ x, (∀ u, InA col u → qInner (starVec F col e u) x = 0) → reflA F col e *ᵥ x = x) :=
  refl_mulVec F col e (InA col) fun _ _ hu hv huv =>
    qInner_starVec_eq_zero F col e _ Prod.fst (fun _ => starVec_eq_zero_of_inA F col e) hu hv huv

theorem refl_mulVec_B :
    (∀ x ∈ Submodule.span ℂ (starVec F col e '' {u | InB col u}), reflB F col e *ᵥ x = -x) ∧
    (∀ x, (∀ u, InB col u → qInner (starVec F col e u) x = 0) → reflB F col e *ᵥ x = x) :=
  refl_mulVec F col e (InB col) fun _ _ hu hv huv =>
    qInner_starVec_eq_zero F col e _ Prod.snd (fun _ => starVec_eq_zero_of_inB F col e) hu hv huv

/-- `R_A` negates `span{ψ_u : u ∈ A}`. -/
theorem reflA_mulVec_of_mem_span {x : WalkReg n → ℂ}
    (hx : x ∈ Submodule.span ℂ (starVec F col e '' {u | InA col u})) :
    reflA F col e *ᵥ x = -x :=
  (refl_mulVec_A F col e).1 x hx

/-- `R_A` fixes the vectors orthogonal to every `ψ_u`, `u ∈ A`. -/
theorem reflA_mulVec_of_orthogonal {x : WalkReg n → ℂ}
    (hx : ∀ u, InA col u → qInner (starVec F col e u) x = 0) :
    reflA F col e *ᵥ x = x :=
  (refl_mulVec_A F col e).2 x hx

/-- `R_B` negates `span{ψ_u : u ∈ B}`. -/
theorem reflB_mulVec_of_mem_span {x : WalkReg n → ℂ}
    (hx : x ∈ Submodule.span ℂ (starVec F col e '' {u | InB col u})) :
    reflB F col e *ᵥ x = -x :=
  (refl_mulVec_B F col e).1 x hx

/-- `R_B` fixes the vectors orthogonal to every `ψ_u`, `u ∈ B`. -/
theorem reflB_mulVec_of_orthogonal {x : WalkReg n → ℂ}
    (hx : ∀ u, InB col u → qInner (starVec F col e u) x = 0) :
    reflB F col e *ᵥ x = x :=
  (refl_mulVec_B F col e).2 x hx

end Reflections

/-! ### The catalysts -/

/-- **The catalyst `v₂`** `= ∑_k (−1)^{⌊k/2⌋} √C_k |L_k⟩`: the value `amp2 n k` on each edge
`(some u, some w)` of layer `k` (`u ∈ A`, `w ∈ nbrSet F u`), and `0` elsewhere. -/
noncomputable def catalyst2 (F : Label n → Color → Label n) (col : Label n → Option ℕ) :
    WalkReg n → ℂ
  | (some u, some w) => if InA col u ∧ w ∈ nbrSet F u then (amp2 n (edgeLayer col u w) : ℂ) else 0
  | _ => 0

/-- **The catalyst `v₃`** `= ∑_k (−1)^{⌈k/2⌉} (1/√C_k) |L_k⟩`: the value `amp3 n k` on each edge
of layer `k`, and `0` elsewhere. -/
noncomputable def catalyst3 (F : Label n → Color → Label n) (col : Label n → Option ℕ) :
    WalkReg n → ℂ
  | (some u, some w) => if InA col u ∧ w ∈ nbrSet F u then (amp3 n (edgeLayer col u w) : ℂ) else 0
  | _ => 0

/-- **The catalyst** `v = (v₂ + v₃)/2` of [Bel24, (15)]. -/
noncomputable def catalyst (F : Label n → Color → Label n) (col : Label n → Option ℕ) :
    WalkReg n → ℂ :=
  (1 / 2 : ℂ) • (catalyst2 F col + catalyst3 F col)

/-- **The catalyst is private**: it vanishes on every register state with a `⊥`, in particular on
`|s⟩` and `|t⟩`. -/
theorem catalyst_eq_zero_of_none (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    {a b : Option (Label n)} (h : a = none ∨ b = none) : catalyst F col (a, b) = 0 := by
  rcases h with rfl | rfl
  · cases b <;> simp [catalyst, catalyst2, catalyst3]
  · cases a <;> simp [catalyst, catalyst2, catalyst3]

/-! ### Evaluations of the stars and the catalysts -/

section Evaluations

variable (F : Label n → Color → Label n) (col : Label n → Option ℕ) (e : Label n)

theorem qInner_qBasis_walkReg (p : WalkReg n) (ψ : WalkReg n → ℂ) : qInner (qBasis p) ψ = ψ p := by
  rw [qInner_def, Finset.sum_eq_single p]
  · simp
  · intro h _ hh
    simp [qBasis_apply, hh]
  · simp

/-- The star of a label of `A`, paired with a vector: the sum over its edges, plus the entrance's
dangling edge. -/
theorem qInner_starVec_of_inA {u : Label n} (ha : InA col u) (x : WalkReg n → ℂ) :
    qInner (starVec F col e u) x =
      ∑ w ∈ nbrSet F u, x (some u, some w) + if u = 0 then x (some 0, none) else 0 := by
  rw [starVec, ite_eq_left ha, qInner_add_left, qInner_sum_left]
  simp only [qInner_qBasis_walkReg]
  split_ifs <;> simp [srcVec, qInner_qBasis_walkReg]

/-- The star of a label of `B`, paired with a vector: the sum over its edges, plus the exit's
dangling edge with weight `√W_{2n+2}`. -/
theorem qInner_starVec_of_inB {u : Label n} (hb : InB col u) (x : WalkReg n → ℂ) :
    qInner (starVec F col e u) x =
      ∑ w ∈ nbrSet F u, x (some w, some u) +
        if u = e then (Real.sqrt (exitWeight n) : ℂ) * x (none, some e) else 0 := by
  rw [starVec, ite_eq_right (not_inA_of_inB col hb), ite_eq_left hb, qInner_add_left,
    qInner_sum_left]
  simp only [qInner_qBasis_walkReg]
  split_ifs
  · rw [tgtVec, qInner_smul_left, qInner_qBasis_walkReg, Complex.star_def, Complex.conj_ofReal]
  · simp

theorem starVec_some_some_of_inA {u : Label n} (ha : InA col u) (a w : Label n) :
    starVec F col e u (some a, some w) = if a = u ∧ w ∈ nbrSet F u then 1 else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [starVec, ha, Finset.sum_apply, qBasis_apply, srcVec, ite_and, eq_comm]
  · simp [starVec, ha, hu, Finset.sum_apply, qBasis_apply, ite_and, eq_comm]

theorem starVec_some_none_of_inA {u : Label n} (ha : InA col u) (a : Label n) :
    starVec F col e u (some a, none) = if a = u ∧ u = 0 then 1 else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [starVec, ha, Finset.sum_apply, qBasis_apply, srcVec]
  · simp [starVec, ha, hu, Finset.sum_apply, qBasis_apply, eq_comm]

theorem starVec_some_some_of_inB {u : Label n} (hb : InB col u) (a w : Label n) :
    starVec F col e u (some a, some w) = if w = u ∧ a ∈ nbrSet F u then 1 else 0 := by
  have ha := not_inA_of_inB col hb
  have hs : (∑ x ∈ nbrSet F u, qBasis ((some x, some u) : WalkReg n)) (some a, some w) =
      if w = u ∧ a ∈ nbrSet F u then 1 else 0 := by
    rw [Finset.sum_apply]
    by_cases h1 : w = u
    · subst h1
      by_cases h2 : a ∈ nbrSet F w
      · rw [Finset.sum_eq_single a (fun b _ hb => by simp [qBasis_apply, Ne.symm hb])
          (fun h => absurd h2 h)]
        simp [qBasis_apply, h2]
      · rw [Finset.sum_eq_zero (fun b hb => by
          have hab : a ≠ b := fun h => h2 (h ▸ hb)
          simp [qBasis_apply, hab])]
        simp [h2]
    · rw [Finset.sum_eq_zero (fun b _ => by simp [qBasis_apply, h1])]
      simp [h1]
  by_cases hu : u = e
  · subst hu
    simp only [starVec, ha, hb, ite_true, ite_false, Pi.add_apply, hs, tgtVec, Pi.smul_apply,
      qBasis_apply, Prod.mk.injEq, reduceCtorEq, false_and, smul_eq_mul, mul_zero, add_zero]
  · simp only [starVec, ha, hb, hu, ite_true, ite_false, hs, add_zero]

theorem starVec_none_some_of_inB {u : Label n} (hb : InB col u) (w : Label n) :
    starVec F col e u (none, some w) =
      if w = u ∧ u = e then (Real.sqrt (exitWeight n) : ℂ) else 0 := by
  have ha := not_inA_of_inB col hb
  by_cases hu : u = e
  · subst hu
    simp [starVec, ha, hb, Finset.sum_apply, qBasis_apply, tgtVec, eq_comm]
  · simp [starVec, ha, hb, hu, Finset.sum_apply, qBasis_apply, eq_comm]

theorem catalyst_some_some (u w : Label n) :
    catalyst F col (some u, some w) =
      if InA col u ∧ w ∈ nbrSet F u then
        (((amp2 n (edgeLayer col u w) + amp3 n (edgeLayer col u w)) / 2 : ℝ) : ℂ)
      else 0 := by
  by_cases h : InA col u ∧ w ∈ nbrSet F u
  · simp only [catalyst, catalyst2, catalyst3, h, and_self, ite_true, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    push_cast
    ring
  · simp [catalyst, catalyst2, catalyst3, h]

end Evaluations

/-! ### Valid instances -/

section Instance

variable {F : Label n → Color → Label n} {e : Label n} {col : Label n → Option ℕ}

/-! #### Helpers: parts, neighbors, sums over neighbors -/

theorem inA_iff_of_col {u : Label n} {c : ℕ} (hu : col u = some c) : InA col u ↔ c % 2 = 0 := by
  constructor
  · rintro ⟨d, hd, h⟩
    rw [Option.mem_def, hu] at hd
    cases hd
    exact h
  · exact fun h => ⟨c, hu, h⟩

theorem inB_iff_of_col {u : Label n} {c : ℕ} (hu : col u = some c) : InB col u ↔ c % 2 = 1 := by
  constructor
  · rintro ⟨d, hd, h⟩
    rw [Option.mem_def, hu] at hd
    cases hd
    exact h
  · exact fun h => ⟨c, hu, h⟩

/-- A neighbor of a vertex of column `c` is in column `c + 1` (the edge in layer `c + 1`) or in
column `c − 1` (the edge in layer `c`). -/
theorem col_edgeLayer_of_mem_nbrSet (hcol : IsColumnFn n F 0 e col) {u w : Label n} {c : ℕ}
    (hu : col u = some c) (hw : w ∈ nbrSet F u) :
    (col w = some (c + 1) ∧ edgeLayer col u w = c + 1) ∨
      (1 ≤ c ∧ col w = some (c - 1) ∧ edgeLayer col u w = c) := by
  rcases col_of_mem_nbrSet hcol hu hw with h | ⟨h1, h⟩
  · exact Or.inl ⟨h, by simp [edgeLayer, hu, h]⟩
  · exact Or.inr ⟨h1, h, by simp [edgeLayer, hu, h]⟩

theorem edgeLayer_comm (u w : Label n) : edgeLayer col u w = edgeLayer col w u :=
  max_comm _ _

/-- **A sum over the neighbors** of a vertex of column `c`, of a function of the neighbor's
column: `downDeg n c` neighbors in column `c − 1` and `upDeg n c` in column `c + 1`. -/
theorem sum_nbrSet_eq (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {u : Label n} {c : ℕ} (hu : col u = some c)
    (g : Label n → ℂ) (f : ℕ → ℂ) (hg : ∀ w ∈ nbrSet F u, ∀ d, col w = some d → g w = f d) :
    ∑ w ∈ nbrSet F u, g w = (downDeg n c : ℂ) * f (c - 1) + (upDeg n c : ℂ) * f (c + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (nbrSet F u) (fun w => col w = some (c + 1))]
  have hup : ∑ w ∈ (nbrSet F u).filter (fun w => col w = some (c + 1)), g w =
      (upDeg n c : ℂ) * f (c + 1) := by
    rw [Finset.sum_congr rfl (fun w hw =>
        hg w (Finset.mem_filter.mp hw).1 _ (Finset.mem_filter.mp hw).2),
      Finset.sum_const, card_nbrSet_up hn hinv hcol hu, nsmul_eq_mul]
  have hdown : ∑ w ∈ (nbrSet F u).filter (fun w => ¬ col w = some (c + 1)), g w =
      (downDeg n c : ℂ) * f (c - 1) := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [Finset.filter_false_of_mem, Finset.sum_empty]
      · simp [downDeg]
      · intro w hw
        rcases col_of_mem_nbrSet hcol hu hw with h | ⟨h, _⟩
        · simpa using h
        · omega
    · have hset : (nbrSet F u).filter (fun w => ¬ col w = some (c + 1)) =
          (nbrSet F u).filter (fun w => col w = some (c - 1)) := by
        ext w
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hw, h⟩
          exact ⟨hw, ((col_of_mem_nbrSet hcol hu hw).resolve_left h).2⟩
        · rintro ⟨hw, h⟩
          refine ⟨hw, ?_⟩
          rw [h]
          simp only [Option.some.injEq]
          omega
      rw [hset, Finset.sum_congr rfl (fun w hw =>
          hg w (Finset.mem_filter.mp hw).1 _ (Finset.mem_filter.mp hw).2),
        Finset.sum_const, card_nbrSet_down hn hinv hcol hu hc, nsmul_eq_mul]
  rw [hup, hdown]
  ring

/-- A sum over the labels of a part, of indicator terms at one label. -/
theorem sum_filter_mul_ite (X Q : Label n → Prop) [DecidablePred X] [DecidablePred Q]
    (c : Label n → ℂ) (a : Label n) (r : ℂ) :
    ∑ u ∈ Finset.univ.filter X, c u * (if a = u ∧ Q u then r else 0) =
      if X a ∧ Q a then c a * r else 0 := by
  by_cases hX : X a
  · rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
      (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩) h)]
    by_cases hQ : Q a <;> simp [hX, hQ]
  · rw [Finset.sum_eq_zero (fun b hb => ?_)]
    · simp [hX]
    · have hb' : a ≠ b := fun h => hX (h ▸ (Finset.mem_filter.mp hb).2)
      simp [hb']

/-- `amp2` and `amp3` at the entrance's dangling edge: the coefficient `1` of `|s⟩`. -/
theorem amp2_zero (n : ℕ) : amp2 n 0 = 1 := by
  simp [amp2, ratioC, layerWeight]

theorem amp3_zero (n : ℕ) : amp3 n 0 = 1 := by
  simp [amp3, ratioC, layerWeight]

theorem layerWeight_top (n : ℕ) : layerWeight n (2 * n + 2) = exitWeight n := by
  simp [layerWeight, show ¬ (2 * n + 2 ≤ 2 * n + 1) by omega]

/-- `amp2` and `amp3` at the exit's dangling edge: `(−1)^{n+1} / √W_{2n+2}`. -/
theorem amp2_top (n : ℕ) : amp2 n (2 * n + 2) = (-1) ^ (n + 1) / Real.sqrt (exitWeight n) := by
  rw [amp2, ratioC_two_mul_add_two, layerWeight_top, show (2 * n + 2) / 2 = n + 1 by omega,
    Real.sqrt_div' _ (le_of_lt (by unfold exitWeight; split_ifs <;> norm_num)), Real.sqrt_one]
  ring

theorem amp3_top (n : ℕ) : amp3 n (2 * n + 2) = (-1) ^ (n + 1) / Real.sqrt (exitWeight n) := by
  rw [amp3, ratioC_two_mul_add_two, layerWeight_top, one_mul,
    show (2 * n + 2 + 1) / 2 = n + 1 by omega]

theorem exitWeight_pos (n : ℕ) : 0 < exitWeight n := by
  unfold exitWeight
  split_ifs <;> norm_num

/-- **Layer sizes on the walk register**: for `1 ≤ k ≤ 2n + 1`, the edges `(u, w)` with `u ∈ A`,
`w ∈ nbrSet F u` in layer `k` number `W_k = layerWeight n k`. -/
theorem card_edgeLayer (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 * n + 1) :
    ((Finset.univ.filter fun p : Label n × Label n =>
      InA col p.1 ∧ p.2 ∈ nbrSet F p.1 ∧ edgeLayer col p.1 p.2 = k).card : ℝ) =
      layerWeight n k := by
  have hW : layerWeight n k = 2 ^ min k (2 * n + 2 - k) := by
    simp [layerWeight, show k ≠ 0 by omega, hk]
  have hL := card_layer hn hinv hcol (c := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, show 2 * n + 1 - (k - 1) = 2 * n + 2 - k by omega] at hL
  rw [hW]
  suffices hcard : (Finset.univ.filter fun p : Label n × Label n =>
      InA col p.1 ∧ p.2 ∈ nbrSet F p.1 ∧ edgeLayer col p.1 p.2 = k).card =
      (Finset.univ.filter fun p : Label n × Label n =>
        col p.1 = some (k - 1) ∧ col p.2 = some k ∧ p.2 ∈ nbrSet F p.1).card by
    rw [hcard, hL]
    push_cast
    rfl
  rcases Nat.mod_two_eq_zero_or_one (k - 1) with hpar | hpar
  · -- `k − 1` even: the edges of layer `k` go up from column `k − 1`, as `card_layer` counts.
    congr 1
    ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨c, hc, hc0⟩, hw, hk'⟩
      rcases col_edgeLayer_of_mem_nbrSet hcol hc hw with ⟨h, hl⟩ | ⟨_, h, hl⟩
      · obtain rfl : c = k - 1 := by omega
        exact ⟨hc, by rw [h, show k - 1 + 1 = k by omega], hw⟩
      · omega
    · rintro ⟨hu, hw', hw⟩
      refine ⟨⟨k - 1, hu, hpar⟩, hw, ?_⟩
      simp [edgeLayer, hu, hw']
  · -- `k − 1` odd: the edges of layer `k` go down from column `k`; swap the endpoints.
    refine Finset.card_equiv (Equiv.prodComm _ _) (fun ⟨u, w⟩ => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨⟨c, hc, hc0⟩, hw, hk'⟩
      rcases col_edgeLayer_of_mem_nbrSet hcol hc hw with ⟨h, hl⟩ | ⟨_, h, hl⟩
      · omega
      · obtain rfl : c = k := by omega
        exact ⟨h, hc, (mem_nbrSet_comm hinv).mp hw⟩
    · rintro ⟨hw', hu, hw⟩
      refine ⟨⟨k, hu, by omega⟩, (mem_nbrSet_comm hinv).mp hw, ?_⟩
      simp [edgeLayer, hu, hw', show k - 1 ≤ k by omega]

/-- **`|s⟩ + v₂ ∈ span{ψ_u : u ∈ A}`** [Bel24, proof of Theorem 8]. -/
theorem srcVec_add_catalyst2_mem_span (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    srcVec n + catalyst2 F col ∈ Submodule.span ℂ (starVec F col e '' {u | InA col u}) := by
  -- Membership needs neither positive height nor the involutions: the stars of `A` sit on the
  -- same oriented edges as `v₂`.
  have _ := hn
  have _ := hinv
  have h0 : col 0 = some 0 := (hcol.1 0).mpr rfl
  have hA0 : InA col 0 := ⟨0, h0, rfl⟩
  have heq : srcVec n + catalyst2 F col = ∑ u ∈ Finset.univ.filter (InA col),
      (amp2 n ((col u).getD 0) : ℂ) • starVec F col e u := by
    funext ⟨a, b⟩
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rcases a with _ | a
    · rw [Finset.sum_eq_zero (fun u hu => by
        rw [starVec_eq_zero_of_inA F col e (Finset.mem_filter.mp hu).2 _ (by simp), mul_zero])]
      simp [srcVec, catalyst2, qBasis_apply]
    rcases b with _ | b
    · rw [Finset.sum_congr rfl (fun u hu => by
        rw [starVec_some_none_of_inA F col e (Finset.mem_filter.mp hu).2]),
        sum_filter_mul_ite]
      by_cases ha : a = 0
      · subst ha
        simp [srcVec, catalyst2, hA0, h0, amp2_zero]
      · simp [srcVec, catalyst2, qBasis_apply, ha]
    · rw [Finset.sum_congr rfl (fun u hu => by
        rw [starVec_some_some_of_inA F col e (Finset.mem_filter.mp hu).2]),
        sum_filter_mul_ite]
      simp only [srcVec, qBasis_apply, Prod.mk.injEq, reduceCtorEq, and_false, ite_false,
        zero_add, catalyst2, mul_one]
      by_cases h : InA col a ∧ b ∈ nbrSet F a
      · rw [ite_eq_left h, ite_eq_left h]
        obtain ⟨⟨c, hc, hc0⟩, hb⟩ := h
        have hc2 : c ≤ 2 * n := by have := hcol.2.2.1 a c hc; omega
        rw [show (col a).getD 0 = c by simp [Option.mem_def.mp hc]]
        rcases col_edgeLayer_of_mem_nbrSet hcol hc hb with ⟨_, hl⟩ | ⟨_, _, hl⟩
        · rw [hl, ← amp2_even n hc2 hc0]
        · rw [hl]
      · rw [ite_eq_right h, ite_eq_right h]
  rw [heq]
  exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩)

/-- **`v₂ + (−1)^{n+1} |t⟩ ⊥ span{ψ_u : u ∈ B}`** [Bel24, proof of Theorem 8]. -/
theorem catalyst2_add_tgtVec_orthogonal (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {u : Label n} (hu : InB col u) :
    qInner (starVec F col e u) (catalyst2 F col + ((-1 : ℂ) ^ (n + 1)) • tgtVec e) = 0 := by
  obtain ⟨c, hc, hc1⟩ := hu
  have hcu : col u = some c := hc
  have hc' : c ≤ 2 * n + 1 := hcol.2.2.1 u c hcu
  rw [qInner_starVec_of_inB F col e ⟨c, hc, hc1⟩]
  have hsum : ∑ w ∈ nbrSet F u,
      (catalyst2 F col + ((-1 : ℂ) ^ (n + 1)) • tgtVec e) (some w, some u) =
      (downDeg n c : ℂ) * (amp2 n c : ℂ) + (upDeg n c : ℂ) * (amp2 n (c + 1) : ℂ) := by
    rw [sum_nbrSet_eq hn hinv hcol hcu _ (fun d => (amp2 n (max d c) : ℂ))]
    · rw [show max (c - 1) c = c by omega, show max (c + 1) c = c + 1 by omega]
    · intro w hw d hd
      have hwA : InA col w := by
        rw [inA_iff_of_col hd]
        rcases col_of_mem_nbrSet hcol hcu hw with h | ⟨_, h⟩ <;>
          · rw [hd] at h
            cases h
            omega
      simp [catalyst2, tgtVec, qBasis_apply, hwA, (mem_nbrSet_comm hinv).mp hw, edgeLayer, hd, hcu]
  rw [hsum]
  have hodd := amp2_odd n hc' hc1
  by_cases hue : u = e
  · subst hue
    have hct : c = 2 * n + 1 := by
      have := (hcol.2.1 u).mpr rfl
      rw [hcu] at this
      exact Option.some.inj this
    subst hct
    rw [ite_eq_left rfl]
    simp only [extDown, extUp, edgeWeight, show 2 * n + 1 ≠ 0 by omega, ite_false, ite_true,
      show 2 * n + 1 ≠ 2 * n + 2 by omega, show 2 * n + 1 + 1 = 2 * n + 2 by omega, amp2_top]
      at hodd
    have hup : upDeg n (2 * n + 1) = 0 := by
      unfold upDeg
      split_ifs <;> omega
    have key : exitWeight n * ((-1 : ℝ) ^ (n + 1) / Real.sqrt (exitWeight n)) =
        Real.sqrt (exitWeight n) * (-1) ^ (n + 1) := by
      rw [mul_div_assoc', mul_comm (exitWeight n), mul_div_assoc, Real.div_sqrt, mul_comm]
    simp only [Nat.cast_one, one_mul, mul_one, key] at hodd
    simp only [hup, Nat.cast_zero, zero_mul, add_zero, Pi.add_apply, catalyst2, Pi.smul_apply,
      tgtVec, qBasis_apply, ite_true, smul_eq_mul, mul_one, zero_add]
    have hR : (downDeg n (2 * n + 1) : ℝ) * amp2 n (2 * n + 1) +
        Real.sqrt (exitWeight n) * (-1) ^ (n + 1) = 0 := hodd
    have := congrArg (fun r : ℝ => (r : ℂ)) hR
    push_cast at this
    linear_combination this
  · rw [ite_eq_right hue, add_zero]
    have hne : c ≠ 2 * n + 1 := fun h => hue ((hcol.2.1 u).mp (h ▸ hcu))
    simp only [extDown, extUp, edgeWeight, show c ≠ 0 by omega, hne, ite_false,
      show c ≠ 2 * n + 2 by omega, show c + 1 ≠ 2 * n + 2 by omega, mul_one] at hodd
    have := congrArg (fun r : ℝ => (r : ℂ)) hodd
    push_cast at this
    linear_combination this

/-- **`|s⟩ + v₃ ⊥ span{ψ_u : u ∈ A}`** [Bel24, proof of Theorem 8]. -/
theorem srcVec_add_catalyst3_orthogonal (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {u : Label n} (hu : InA col u) :
    qInner (starVec F col e u) (srcVec n + catalyst3 F col) = 0 := by
  have huA := hu
  obtain ⟨c, hc, hc0⟩ := hu
  have hcu : col u = some c := hc
  have hc' : c ≤ 2 * n := by have := hcol.2.2.1 u c hcu; omega
  rw [qInner_starVec_of_inA F col e huA]
  have hsum : ∑ w ∈ nbrSet F u, (srcVec n + catalyst3 F col) (some u, some w) =
      (downDeg n c : ℂ) * (amp3 n c : ℂ) + (upDeg n c : ℂ) * (amp3 n (c + 1) : ℂ) := by
    rw [sum_nbrSet_eq hn hinv hcol hcu _ (fun d => (amp3 n (max c d) : ℂ))]
    · rw [show max c (c - 1) = c by omega, show max c (c + 1) = c + 1 by omega]
    · intro w hw d hd
      simp [catalyst3, srcVec, qBasis_apply, huA, hw, edgeLayer, hd, hcu]
  rw [hsum]
  have hev := amp3_even n hc' hc0
  by_cases hu0 : u = 0
  · subst hu0
    have hc00 : c = 0 := by
      have := (hcol.1 0).mpr rfl
      rw [hcu] at this
      exact Option.some.inj this
    subst hc00
    simp only [extDown, extUp, edgeWeight, ite_true, show (0 : ℕ) ≠ 2 * n + 1 by omega,
      show (0 : ℕ) ≠ 2 * n + 2 by omega, show 0 + 1 ≠ 2 * n + 2 by omega, ite_false, amp3_zero,
      mul_one, Nat.cast_one] at hev
    simp only [downDeg, ite_true, Nat.cast_zero, zero_mul, zero_add, Pi.add_apply, srcVec,
      qBasis_apply, catalyst3, add_zero]
    have := congrArg (fun r : ℝ => (r : ℂ)) hev
    push_cast at this
    linear_combination this
  · rw [ite_eq_right hu0, add_zero]
    have hne : c ≠ 0 := fun h => hu0 ((hcol.1 u).mp (h ▸ hcu))
    simp only [extDown, extUp, edgeWeight, hne, show c ≠ 2 * n + 1 by omega, ite_false,
      show c ≠ 2 * n + 2 by omega, show c + 1 ≠ 2 * n + 2 by omega, mul_one] at hev
    have := congrArg (fun r : ℝ => (r : ℂ)) hev
    push_cast at this
    linear_combination this

/-- **`v₃ + (−1)^{n+1} |t⟩ ∈ span{ψ_u : u ∈ B}`** [Bel24, proof of Theorem 8]. -/
theorem catalyst3_add_tgtVec_mem_span (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    catalyst3 F col + ((-1 : ℂ) ^ (n + 1)) • tgtVec e ∈
      Submodule.span ℂ (starVec F col e '' {u | InB col u}) := by
  -- Positive height is not needed here: the parity argument works at every height.
  have _ := hn
  have he : col e = some (2 * n + 1) := (hcol.2.1 e).mpr rfl
  have hBe : InB col e := ⟨2 * n + 1, he, by omega⟩
  have htop : (amp3 n (2 * n + 1) : ℂ) * (Real.sqrt (exitWeight n) : ℂ) = (-1) ^ (n + 1) := by
    have h := amp3_odd n (c := 2 * n + 1) le_rfl (by omega)
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, amp3_top] at h
    have hs : Real.sqrt (exitWeight n) ≠ 0 := (Real.sqrt_pos.mpr (exitWeight_pos n)).ne'
    have hR : amp3 n (2 * n + 1) * Real.sqrt (exitWeight n) = (-1) ^ (n + 1) := by
      rw [h]
      field_simp
    exact_mod_cast hR
  have heq : catalyst3 F col + ((-1 : ℂ) ^ (n + 1)) • tgtVec e =
      ∑ u ∈ Finset.univ.filter (InB col), (amp3 n ((col u).getD 0) : ℂ) • starVec F col e u := by
    funext ⟨a, b⟩
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rcases b with _ | b
    · rw [Finset.sum_eq_zero (fun u hu => by
        rw [starVec_eq_zero_of_inB F col e (Finset.mem_filter.mp hu).2 _ (by simp), mul_zero])]
      rcases a with _ | a <;> simp [catalyst3, tgtVec, qBasis_apply]
    rcases a with _ | a
    · rw [Finset.sum_congr rfl (fun u hu => by
        rw [starVec_none_some_of_inB F col e (Finset.mem_filter.mp hu).2]),
        sum_filter_mul_ite]
      by_cases hb : b = e
      · subst hb
        simp [catalyst3, tgtVec, hBe, he, htop]
      · simp [catalyst3, tgtVec, qBasis_apply, hb]
    · rw [Finset.sum_congr rfl (fun u hu => by
        rw [starVec_some_some_of_inB F col e (Finset.mem_filter.mp hu).2]),
        sum_filter_mul_ite]
      simp only [tgtVec, qBasis_apply, Prod.mk.injEq, reduceCtorEq, false_and, ite_false,
        mul_zero, add_zero, catalyst3, mul_one]
      have hiff : (InA col a ∧ b ∈ nbrSet F a) ↔ (InB col b ∧ a ∈ nbrSet F b) := by
        constructor
        · rintro ⟨⟨c, hc, hc0⟩, hb⟩
          refine ⟨?_, (mem_nbrSet_comm hinv).mp hb⟩
          rcases col_of_mem_nbrSet hcol hc hb with h | ⟨_, h⟩
          · exact ⟨c + 1, h, by omega⟩
          · exact ⟨c - 1, h, by omega⟩
        · rintro ⟨⟨d, hd, hd1⟩, ha⟩
          refine ⟨?_, (mem_nbrSet_comm hinv).mp ha⟩
          rcases col_of_mem_nbrSet hcol hd ha with h | ⟨_, h⟩
          · exact ⟨d + 1, h, by omega⟩
          · exact ⟨d - 1, h, by omega⟩
      by_cases h : InB col b ∧ a ∈ nbrSet F b
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        obtain ⟨⟨d, hd, hd1⟩, ha⟩ := h
        have hd' : d ≤ 2 * n + 1 := hcol.2.2.1 b d hd
        rw [show (col b).getD 0 = d by simp [Option.mem_def.mp hd], edgeLayer_comm]
        rcases col_edgeLayer_of_mem_nbrSet hcol hd ha with ⟨_, hl⟩ | ⟨_, _, hl⟩
        · rw [hl, ← amp3_odd n hd' hd1]
        · rw [hl]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  rw [heq]
  exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩)

/-- The algebra of [Bel24, (13)–(15)]: from the four actions of the reflections, `−BA` maps
`s + (v₂ + v₃)/2` to `t + (v₂ + v₃)/2`. -/
theorem neg_mul_mulVec_of_four {H : Type} [Fintype H] (A B : Matrix H H ℂ) (s t v₂ v₃ : H → ℂ)
    (ha₂ : A *ᵥ (s + v₂) = -(s + v₂)) (ha₃ : A *ᵥ (s + v₃) = s + v₃)
    (hb₂ : B *ᵥ (v₂ + t) = v₂ + t) (hb₃ : B *ᵥ (v₃ + t) = -(v₃ + t)) :
    (-(B * A)) *ᵥ (s + (1 / 2 : ℂ) • (v₂ + v₃)) = t + (1 / 2 : ℂ) • (v₂ + v₃) := by
  have start : s + (1 / 2 : ℂ) • (v₂ + v₃) = (1 / 2 : ℂ) • ((s + v₂) + (s + v₃)) := by
    module
  have regroup : -(s + v₂) + (s + v₃) = (v₃ + t) - (v₂ + t) := by abel
  rw [start, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
    ha₂, ha₃, regroup, Matrix.mulVec_smul, Matrix.mulVec_sub, hb₂, hb₃]
  module

/-- **Belovs's transduction** [Bel24, Theorem 8, (15)]: `−U (|s⟩ + v) = (−1)^{n+1} |t⟩ + v`
exactly, for the walk `U = R_B R_A` of the extended graph of a valid instance of positive height. -/
theorem neg_walkU_mulVec_srcVec_add_catalyst (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    (-walkU F col e) *ᵥ (srcVec n + catalyst F col) =
      ((-1 : ℂ) ^ (n + 1)) • tgtVec e + catalyst F col :=
  neg_mul_mulVec_of_four (reflA F col e) (reflB F col e) _ _ _ _
    (reflA_mulVec_of_mem_span F col e (srcVec_add_catalyst2_mem_span hn hinv hcol))
    (reflA_mulVec_of_orthogonal F col e fun _ h => srcVec_add_catalyst3_orthogonal hn hinv hcol h)
    (reflB_mulVec_of_orthogonal F col e fun _ h => catalyst2_add_tgtVec_orthogonal hn hinv hcol h)
    (reflB_mulVec_of_mem_span F col e (catalyst3_add_tgtVec_mem_span hn hinv hcol))

/-- **The catalyst norm, exactly**: `‖v‖² = (1/4) ∑_{k=1}^{2n+1} W_k (amp2 n k + amp3 n k)²`
(layer `k` has `W_k` edges, each with the value `(amp2 n k + amp3 n k)/2`). -/
theorem qNormSq_catalyst (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    qNormSq (catalyst F col) =
      (1 / 4) * ∑ k ∈ Finset.Icc 1 (2 * n + 1), layerWeight n k * (amp2 n k + amp3 n k) ^ 2 := by
  set g : ℕ → ℝ := fun k => ((amp2 n k + amp3 n k) / 2) ^ 2 with hg
  set E : Finset (Label n × Label n) := Finset.univ.filter fun p => InA col p.1 ∧ p.2 ∈ nbrSet F p.1
  have hsum : qNormSq (catalyst F col) = ∑ p ∈ E, g (edgeLayer col p.1 p.2) := by
    rw [qNormSq, Fintype.sum_prod_type, Fintype.sum_option]
    simp only [catalyst_eq_zero_of_none F col (Or.inl rfl), map_zero, Finset.sum_const_zero,
      zero_add]
    rw [Finset.sum_congr rfl (fun u _ => by
      rw [Fintype.sum_option, catalyst_eq_zero_of_none F col (Or.inr rfl), map_zero, zero_add]),
      ← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [catalyst_some_some]
    split_ifs
    · rw [Complex.normSq_ofReal, hg]
      ring
    · simp
  have hmaps : ∀ p ∈ E, edgeLayer col p.1 p.2 ∈ Finset.Icc 1 (2 * n + 1) := by
    intro p hp
    obtain ⟨⟨c, hc, _⟩, hw⟩ := (Finset.mem_filter.mp hp).2
    have hc' := hcol.2.2.1 p.1 c hc
    rcases col_edgeLayer_of_mem_nbrSet hcol hc hw with ⟨h, hl⟩ | ⟨h1, _, hl⟩
    · have := hcol.2.2.1 p.2 (c + 1) h
      rw [hl, Finset.mem_Icc]
      omega
    · rw [hl, Finset.mem_Icc]
      omega
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  obtain ⟨hk1, hk⟩ := Finset.mem_Icc.mp hk
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
    nsmul_eq_mul, Finset.filter_filter]
  have hc := card_edgeLayer hn hinv hcol hk1 hk
  simp only [and_assoc] at hc ⊢
  rw [hc, hg]
  ring

/-- **The catalyst norm bound** `‖v‖² ≤ 5(n + 1)`: `‖v‖² ≤ (‖v₂‖² + ‖v₃‖²)/2 =
(1/2) ∑_k (C_k + 1/C_k) ≤ (17/8)(2n + 1)`, since `C_k ∈ {1/2, 1, 2}` or `{1, 2, 4}`. -/
theorem qNormSq_catalyst_le (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    qNormSq (catalyst F col) ≤ 5 * (n + 1) := by
  rw [qNormSq_catalyst hn hinv hcol]
  have hterm : ∀ k ∈ Finset.Icc 1 (2 * n + 1),
      layerWeight n k * (amp2 n k + amp3 n k) ^ 2 ≤ 17 / 2 := by
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).2
    have hW := layerWeight_pos n k
    have hC := ratioC_pos n k
    have hsign : ∀ j : ℕ, ((-1 : ℝ) ^ j) ^ 2 = 1 := fun j => by rw [← pow_mul, pow_mul']; simp
    have h2 : (amp2 n k) ^ 2 = ratioC n k / layerWeight n k := by
      rw [amp2, mul_pow, hsign, Real.sq_sqrt (div_pos hC hW).le, one_mul]
    have h3 : (amp3 n k) ^ 2 = 1 / (ratioC n k * layerWeight n k) := by
      rw [amp3, div_pow, hsign, Real.sq_sqrt (mul_pos hC hW).le]
    have hsum : layerWeight n k * ((amp2 n k) ^ 2 + (amp3 n k) ^ 2) =
        ratioC n k + 1 / ratioC n k := by
      rw [h2, h3]
      field_simp
    have hbound : ratioC n k + 1 / ratioC n k ≤ 17 / 4 := by
      rw [ratioC_eq n hk']
      split_ifs <;> norm_num
    calc layerWeight n k * (amp2 n k + amp3 n k) ^ 2
        ≤ layerWeight n k * (2 * ((amp2 n k) ^ 2 + (amp3 n k) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hW.le
          nlinarith [sq_nonneg (amp2 n k - amp3 n k)]
      _ = 2 * (layerWeight n k * ((amp2 n k) ^ 2 + (amp3 n k) ^ 2)) := by ring
      _ ≤ 17 / 2 := by rw [hsum]; linarith
  have h := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show 2 * n + 1 + 1 - 1 = 2 * n + 1 by omega]
    at h
  push_cast at h
  linarith

/-- **The sign of the walk**: `⟨s|U|s⟩ = 1/3`. `R_A` maps `|s⟩` to `|s⟩ − (2/3) ψ_0` (the
entrance has two neighbors and the dangling edge), and `R_B` fixes `|s⟩`. -/
theorem qInner_srcVec_walkU_srcVec (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    qInner (srcVec n) (walkU F col e *ᵥ srcVec n) = 1 / 3 := by
  let p : WalkReg n := (some 0, none)
  have h0 : col 0 = some 0 := (hcol.1 0).mpr rfl
  have ha : InA col 0 := ⟨0, h0, rfl⟩
  have hcard : (nbrSet F 0).card = 2 := by
    simpa [upDeg, downDeg] using card_nbrSet_gen
      (fun _ _ _ h h' => eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h') hcol h0
  obtain ⟨u, w, hd, hs⟩ := Finset.card_eq_two.mp hcard
  have hstar : starVec F col e 0 =
      qBasis (some 0, some u) + qBasis (some 0, some w) + srcVec n := by
    simp [starVec, ha, hs, hd]
  have norm0 : qNormSq (starVec F col e 0) = 3 := by
    apply Complex.ofReal_injective
    rw [← qInner_self, hstar]
    simp only [qInner_add_left, qInner_add_right, srcVec, qInner_qBasis_walkReg, qBasis_apply]
    norm_num [hd, hd.symm]
  have rb (x : WalkReg n → ℂ) : (reflB F col e *ᵥ x) p = x p := by
    have zero : (starProj F col e (InB col) *ᵥ x) p = 0 := by
      rw [starProj_mulVec, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro z hz
      simp [starVec_eq_zero_of_inB F col e (Finset.mem_filter.mp hz).2 p (by simp [p])]
    simp [reflB, Matrix.sub_mulVec, Matrix.smul_mulVec, zero]
  have pa : (starProj F col e (InA col) *ᵥ srcVec n) p = 1 / 3 := by
    rw [starProj_mulVec, Finset.sum_apply, Finset.sum_eq_single 0]
    · have val0 : starVec F col e 0 p = 1 := by simp [hstar, srcVec, p]
      have inner0 : qInner (starVec F col e 0) (srcVec n) = 1 := by
        simp [hstar, srcVec, qInner_add_left, qInner_qBasis_walkReg]
      norm_num [inner0, norm0, val0]
    · intro z hz hne
      have val := starVec_eq_zero_of_inA F col e (Finset.mem_filter.mp hz).2 p
        (by simpa [p] using hne.symm)
      simp [val]
    · simp [ha]
  change qInner (qBasis p) _ = _
  rw [qInner_qBasis_walkReg, walkU, ← Matrix.mulVec_mulVec, rb]
  simp only [reflA, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, pa]
  norm_num [srcVec, p]

end Instance

end QuantumQueryProblems.WeldedTrees.Upper
