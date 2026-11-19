import QuantumQueryProblems.WeldedTrees.Good.EdgeBlock
import QuantumQueryProblems.WeldedTrees.Good.LabelOps
import QuantumQueryProblems.WeldedTrees.Good.EdgeInsert
import QuantumQueryProblems.WeldedTrees.Good.EdgeDelete

/-!
# Ordinary compressed queries preserve goodness (WT5)

[WT26, Section 4.2]: each factor of the ordinary compressed oracle
`cpWT = pC^{inv}_{lab} · pC_{edge}† · pC^{for}_{lab}† · P · pC^{for}_{lab} · pC_{edge} ·
pC^{inv}_{lab}†` ([WT26, (40)], `Compressed.cpWT`) moves a good state only slightly outside the good
space, so `cpWT` maps `G(t)` into `G(t + 6)` up to `O(η^{step}_t)` (Theorem 4.9).

Throughout, `Π^{good}_t = Π^{good}_t(V_bd) ⊗ 1` is `goodProjW (QB n W) ℓ (bdPts n ℓ) t`: the good
projector with the standard boundary `V_bd`, acting on the database register, tensored with the
identity on the query register `QB n W` (query input, answer and workspace `W`). The statements
hold for every finite workspace `W`. Each recording operator is a self-adjoint involution
(`isSelfAdjoint_edgeComp`, `isSelfAdjoint_invLabelComp`, `isSelfAdjoint_forLabelComp`,
`answerXor_answerXor`), so the same statements cover insertion and deletion, and the adjoints
(uncomputation) in `cpWT`.

**Parameters.** With `N = 2^n`, `N_ℓ = 2^{n−ℓ}`, `ε_ℓ = 2^{−ℓ}` and `M = labelMax n = 2^{2n}`:
* `Eq49 n ℓ q` is [WT26, (49)] with the explicit constant `C₀ = 100000`:
  `N_ℓ ≥ C₀ (q + 1)` and `C₀ ((q + 1) ε_ℓ + (n + 1)(q + 1)³/N) ≤ 1/2`, written in natural
  numbers (`ε_ℓ = N_ℓ/N` for `ℓ ≤ n`).
* `StepSmall n ℓ t` collects what the coefficient estimates of WT4 and the class sizes need for
  databases with at most `t + 1` records (at most `2(t + 1)` abstract vertices,
  `AbsForest.card_le_two_mul_records`): the endpoint range `16 ≤ n`, `2 ≤ ℓ ≤ n − 4`; the class
  sizes `8 (t + 1) ≤ N_ℓ` (so `|E_b| ≥ N_ℓ/4 ≥ 2(t + 1)` by `card_edgeSet_ge`, and an edge
  register with at most `t + 1` records has at least half of its values free); (56) for
  `m = 2(t + 1)` vertices and `B = V_bd`, `8 · 2(t + 1) · |V_bd| ≤ N`; and the lifting condition
  of Lemma 4.5 for `m = 2(t + 1)`, `64 (n + 1) (2(t + 1))³ ≤ N`. It is antitone in `t`
  (`StepSmall.mono`), and `Eq49 n ℓ q` gives it at every record count `t ≤ 6q + 6`
  (`stepSmall_of_eq49`), i.e. at every step of the query (`t + 6 ≤ 6q + 6` for `t ≤ 6q`), and one
  record ahead of every input record count `t ≤ 6q + 6`, as Lemmas 4.6 and 4.7 assume
  (`stepSmall_succ_of_eq49`).
* `etaStep n ℓ t = η^{step}_t = √(ε_ℓ + n (t + 1)/N)` [WT26, (61)].

## Main statements

* `lemma_4_6` [WT26, Lemma 4.6]: `‖(1 − Π^{good}_{t+1}) pC_{edge} Π^{good}_t‖ ≤ 10⁴ η^{step}_t`
  under `StepSmall n ℓ (t + 1)`.
* `lemma_4_7` [WT26, Lemma 4.7]: `‖(1 − Π^{good}_{t+1}) pC^{inv}_{lab} Π^{good}_t‖ ≤ 8 √(t/M)`
  under `StepSmall n ℓ (t + 1)`.
* `lemma_4_8_forLabel`, `lemma_4_8_answer` [WT26, Lemma 4.8]:
  `(1 − Π^{good}_{t+1}) pC^{for}_{lab} Π^{good}_t = 0` and `(1 − Π^{good}_t) P Π^{good}_t = 0`, in
  the endpoint range.
* `theorem_4_9` [WT26, Theorem 4.9]: `‖(1 − Π^{good}_{t+6}) cpWT Π^{good}_t‖ ≤ 40000 η^{step}_t`
  under `StepSmall n ℓ (t + 6)`; `theorem_4_9_of_eq49`: the same for `t ≤ 6q` under (49).

The constant of Theorem 4.9 follows from those of the lemmas: along the factors of (40) the record
counts are `t, t + 1, …, t + 6`, the errors are `8 √(t/M)`, `10⁴ η_{t+1}`, `0`, `0`, `0`,
`10⁴ η_{t+4}`, `8 √((t + 5)/M)`, and `η_{t+1} ≤ √2 η_t`, `η_{t+4} ≤ √5 η_t`,
`√((t + 5)/M) ≤ √5 η_t`, so the sum is at most `(10⁴ (√2 + √5) + 8 (1 + √5)) η_t < 40000 η_t`.

## Proofs

The proofs reduce each statement to one algorithm basis state and one shape of forest
(`Good/Sectors`, `Good/Transfer`). Lemma 4.6: `pC_edge` is the block operator
`[[0, V†], [V, 1 − VV†]]` on `H₀ ⊕ H₁` with `V = J (J†J)^{-1/2}` and `1/2 ≤ J†J ≤ 1`, so Lemma 2.4
and [WT26, (64)] give `12√2 ε` from the insertion and deletion estimates (63) for `J` with
`ε = 500 η_t` (`Good/EdgeBlock`, `Good/EdgeInsert`, `Good/EdgeDelete`); the estimates follow
the paper with the root split (65), the free-vertex bounds of Lemma 4.3 and, for the deletion of a
leaf, a per-vertex collision bound. Lemma 4.7: `V` and `V†` on the edge part are exact, and the
deletion of an isolated vertex is approximated by averaging its location (`Good/LabelOps`).
Lemma 4.8: the
compressions and the answer are constant on the supports of the canonical good vectors up to
relabelling and adding or removing isolated vertices (`Good/LabelOps`). Theorem 4.9 telescopes.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! ### The small-parameter assumptions -/

/-- **[WT26, (49)]** with the constant `C₀ = 100000`: `N_ℓ ≥ C₀ (q + 1)` and
`C₀ ((q + 1) ε_ℓ + (n + 1)(q + 1)³/N) ≤ 1/2`, multiplied out by `2N` (with `ε_ℓ = N_ℓ/N`). -/
def Eq49 (n ℓ q : ℕ) : Prop :=
  100000 * (q + 1) ≤ 2 ^ (n - ℓ) ∧
    200000 * ((q + 1) * 2 ^ (n - ℓ) + (n + 1) * (q + 1) ^ 3) ≤ 2 ^ n

/-- **The small-parameter assumptions at record count `t`**: the endpoint range, class sizes
`8 (t + 1) ≤ N_ℓ`, (56) for `2 (t + 1)` abstract vertices and `B = V_bd`, and the lifting condition
of Lemma 4.5 for `2 (t + 1)` abstract vertices. The coefficient estimates are applied to forests
with at most `t + 1` records. -/
def StepSmall (n ℓ t : ℕ) : Prop :=
  16 ≤ n ∧ 2 ≤ ℓ ∧ ℓ ≤ n - 4 ∧ 8 * (t + 1) ≤ 2 ^ (n - ℓ) ∧
    16 * (t + 1) * (bdPts n ℓ).card ≤ 2 ^ n ∧ 512 * (n + 1) * (t + 1) ^ 3 ≤ 2 ^ n

/-! Helpers (worker PARAM). -/

section

variable {n ℓ : ℕ}

/-- A column of the welded-trees graph (other than the entrance column) has
`2 ^ min c (2n + 1 − c)` points. -/
private theorem param_colPts_singleton_card (hn : 2 ≤ n) {c : ℕ} (hc : 0 < c)
    (hcn : c ≤ 2 * n + 1) : (colPts n {c}).card = 2 ^ min c (2 * n + 1 - c) := by
  rw [← SVert.card_col c hcn]
  have get (x : Pt n) (hx : x ∈ colPts n {c}) : ∃ v, ptVert x = some v ∧ v.col = c := by
    simpa [colPts] using hx
  apply Finset.card_bij (fun x hx => (get x hx).choose)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (get x hx).choose_spec.2⟩
  · intro x hx y hy e
    exact ptVert_inj ((get x hx).choose_spec.1.trans (congrArg some e)) (get y hy).choose_spec.1
  · intro v hv
    have hcol := (Finset.mem_filter.mp hv).2
    have hpos : 0 < (v : ℕ) := by
      by_contra! hz
      have he : v = SVert.entrance := Fin.ext (show (v : ℕ) = 0 by omega)
      rw [he, SVert.col_entrance] at hcol
      omega
    have hsize : (v : ℕ) < labelMax n := by
      have h := v.isLt
      have hp : 2 ^ (n + 2) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      have he : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
      unfold treeSize at h
      unfold labelMax
      omega
    let x : Pt n := ⟨v.val - 1, by omega⟩
    have hx : ptVert x = some v := ptVert_eq_some_iff_val.mpr (by dsimp [x]; omega)
    have hmem : x ∈ colPts n {c} := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, v, hx, Finset.mem_singleton.mpr hcol⟩
    exact ⟨x, hmem, Option.some.inj ((get x hmem).choose_spec.1.symm.trans hx)⟩

/-- Column point sets are additive over a new column. -/
private theorem param_colPts_insert_card (c : ℕ) (S : Finset ℕ) (hc : c ∉ S) :
    (colPts n (insert c S)).card = (colPts n {c}).card + (colPts n S).card := by
  have he : colPts n (insert c S) = colPts n {c} ∪ colPts n S := by
    ext x
    simp only [colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union]
    aesop
  rw [he]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨u, hu, he⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨v, hv, hvS⟩ := (Finset.mem_filter.mp hx').2
  obtain rfl := Option.some.inj (hu.symm.trans hv)
  exact hc ((Finset.mem_singleton.mp he) ▸ hvS)

/-- `|V_bd| = 9 · 2^(n − ℓ − 1)`. -/
private theorem param_bdPts_card (hn : 16 ≤ n) (hl : 2 ≤ ℓ) (hu : ℓ ≤ n - 4) :
    (bdPts n ℓ).card = 9 * 2 ^ (n - ℓ - 1) := by
  unfold bdPts
  rw [param_colPts_insert_card _ _ (by simp; omega),
    param_colPts_insert_card _ _ (by simp; omega), param_colPts_insert_card _ _ (by simp)]
  rw [param_colPts_singleton_card (by omega) (by omega) (by omega),
    param_colPts_singleton_card (by omega) (by omega) (by omega),
    param_colPts_singleton_card (by omega) (by omega) (by omega),
    param_colPts_singleton_card (by omega) (by omega) (by omega)]
  rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_right (by omega),
    min_eq_right (by omega)]
  have h1 : 2 ^ (n - ℓ) = 2 ^ (n - ℓ - 1) * 2 := by
    conv_lhs => rw [show n - ℓ = (n - ℓ - 1) + 1 by omega, pow_succ]
  have h2 : 2 ^ (2 * n + 1 - (n + ℓ)) = 2 ^ (n - ℓ) * 2 := by
    rw [show 2 * n + 1 - (n + ℓ) = (n - ℓ) + 1 by omega, pow_succ]
  rw [show 2 * n + 1 - (n + ℓ + 1) = n - ℓ by omega, h2, h1]
  omega

/-- `2^18 (n + 1) ≤ 2^n` for `n ≥ 23`. -/
private theorem param_pow_ge_linear (n : ℕ) (hn : 23 ≤ n) : 262144 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

end

/-- The assumptions at a record count give them at every smaller record count. -/
theorem StepSmall.mono {t t' : ℕ} (h : StepSmall n ℓ t') (ht : t ≤ t') : StepSmall n ℓ t := by
  obtain ⟨hn, hl, hu, h1, h2, h3⟩ := h
  exact ⟨hn, hl, hu, le_trans (by gcongr) h1, le_trans (by gcongr) h2,
    le_trans (by gcongr) h3⟩

/-! Helpers (worker PARAM). -/

section

variable {n ℓ : ℕ}

/-- (49) gives the small-parameter assumptions at every record count `t` with
`t + 1 ≤ 7 (q + 1)`. -/
private theorem param_stepSmall_of_eq49_of_le {q t : ℕ} (hn : 16 ≤ n) (hl : 2 ≤ ℓ)
    (hu : ℓ ≤ n - 4) (h : Eq49 n ℓ q) (hk : t + 1 ≤ 7 * (q + 1)) : StepSmall n ℓ t := by
  obtain ⟨h1, h2⟩ := h
  have hp : 2 ^ (n - ℓ) = 2 ^ (n - ℓ - 1) * 2 := by
    conv_lhs => rw [show n - ℓ = (n - ℓ - 1) + 1 by omega, pow_succ]
  have hb : 200000 * ((q + 1) * 2 ^ (n - ℓ)) ≤ 2 ^ n := by omega
  have hc : 200000 * ((n + 1) * (q + 1) ^ 3) ≤ 2 ^ n := by omega
  refine ⟨hn, hl, hu, by omega, ?_, ?_⟩
  · rw [param_bdPts_card hn hl hu]
    calc
      _ ≤ 16 * (7 * (q + 1)) * (9 * 2 ^ (n - ℓ - 1)) := by gcongr
      _ = 504 * ((q + 1) * 2 ^ (n - ℓ)) := by rw [hp]; ring
      _ ≤ _ := by omega
  · calc
      _ ≤ 512 * (n + 1) * (7 * (q + 1)) ^ 3 := by gcongr
      _ = 175616 * ((n + 1) * (q + 1) ^ 3) := by ring
      _ ≤ _ := by omega

end

/-- **(49) covers every step of the query**: it gives the small-parameter assumptions at every
record count `t ≤ 6q + 6`. -/
theorem stepSmall_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h49 : Eq49 n ℓ q) (ht : t ≤ 6 * q + 6) : StepSmall n ℓ t :=
  param_stepSmall_of_eq49_of_le hn hℓ2 hℓn h49 (by omega)

/-- **(49) covers the factor lemmas at every input record count `t ≤ 6q + 6`**: Lemmas 4.6 and 4.7
assume the small-parameter assumptions one record ahead, and (49) gives them there too (for
`q = 0` through the room in (49), since `t + 2 ≤ 7 (q + 1)` fails at `t = 6`). -/
theorem stepSmall_succ_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h49 : Eq49 n ℓ q) (ht : t ≤ 6 * q + 6) : StepSmall n ℓ (t + 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · apply StepSmall.mono (t' := 7) _ (by omega)
    obtain ⟨h1, h2⟩ := h49
    norm_num at h1 h2
    have hn' : 23 ≤ n := by
      by_contra! hsmall
      have hp : 2 ^ n ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpow : 2 ^ (n - ℓ - 1) ≤ 2 ^ (n - ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨hn, hℓ2, hℓn, by omega, ?_, ?_⟩
    · rw [param_bdPts_card hn hℓ2 hℓn]
      omega
    · calc _ = 262144 * (n + 1) := by ring
        _ ≤ _ := param_pow_ge_linear n hn'
  · exact param_stepSmall_of_eq49_of_le hn hℓ2 hℓn h49 (by omega)

/-- **The one-step error** `η^{step}_t = √(ε_ℓ + n (t + 1)/N)` [WT26, (61)]. -/
def etaStep (n ℓ t : ℕ) : ℝ :=
  Real.sqrt (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n)

/-! ### The recording operators -/

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **[WT26, Lemma 4.6]**: the controlled edge compression moves `G(t)` into `G(t + 1)` up to
`10⁴ η^{step}_t`. -/
theorem lemma_4_6 {t : ℕ} (h : StepSmall n ℓ (t + 1)) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 1)) ∘L edgeComp n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 10000 * etaStep n ℓ t := by
  obtain ⟨hn, hℓ2, hℓn, h8, h16, h512⟩ := h
  have hη : 0 ≤ etaStep n ℓ t := Real.sqrt_nonneg _
  have hb := norm_edgeComp_goodProjW_le_of_estimates (W := W) hn hℓ2 hℓn
    (by omega : 8 * t ≤ 2 ^ (n - ℓ)) (by positivity : (0 : ℝ) ≤ 500 * etaStep n ℓ t)
    (fun ψ hψ hs => edge_insert_estimate hn hℓ2 hℓn h8 h16 h512 hψ hs)
    (fun ψ hψ hs => edge_delete_estimate hn hℓ2 hℓn h8 h16 h512 hψ hs)
  refine hb.trans ?_
  have hsq : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  nlinarith

/-- **[WT26, Lemma 4.7]**: the inverse-label compression moves `G(t)` into `G(t + 1)` up to
`8 √(t/M)`. -/
theorem lemma_4_7 {t : ℕ} (h : StepSmall n ℓ (t + 1)) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 1)) ∘L invLabelComp n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 8 * Real.sqrt ((t : ℝ) / labelMax n) := by
  obtain ⟨hn, hℓ2, hℓn, -, h16, h512⟩ := h
  exact norm_sub_comp_starProjection_le _ _ _ (by positivity)
    (invLabelComp_approx_goodSpaceW hn hℓ2 hℓn h16 h512)

/-- **[WT26, Lemma 4.8], forward labels**: the forward-label compression maps `G(t)` into
`G(t + 1)`. -/
theorem lemma_4_8_forLabel (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (t : ℕ) :
    (1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 1)) ∘L forLabelComp n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t = 0 := by
  exact sub_comp_starProjection_eq_zero (goodSpaceW (QB n W) ℓ (bdPts n ℓ) t)
    (goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1)) (forLabelComp n ℓ W)
    fun _ hz => forLabelComp_mem_goodSpaceW hn hℓ2 hℓn hz

/-- **[WT26, Lemma 4.8], the answer**: `P` maps `G(t)` into itself. -/
theorem lemma_4_8_answer (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (t : ℕ) :
    (1 - goodProjW (QB n W) ℓ (bdPts n ℓ) t) ∘L
        ((answerXor n ℓ W).toContinuousLinearEquiv :
          EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ] _) ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t = 0 := by
  exact sub_comp_starProjection_eq_zero _ _ _ fun _ hz => answerXor_mem_goodSpaceW hn hℓ2 hℓn hz

/-! Helpers (worker PARAM). -/

section

variable {n ℓ : ℕ}

/-- `η_{t+k} ≤ √(k + 1) η_t`. -/
private theorem param_etaStep_add_le (t k : ℕ) :
    etaStep n ℓ (t + k) ≤ Real.sqrt ((k : ℝ) + 1) * etaStep n ℓ t := by
  unfold etaStep
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  push_cast
  have h1 : 0 ≤ (k : ℝ) * (1 / 2 ^ ℓ) := by positivity
  have h2 : 0 ≤ (n : ℝ) * t * k / 2 ^ n := by positivity
  linear_combination h1 + h2

/-- `√((t + k)/M) ≤ √(max 1 k) η_t` for `M = 2^{2n}` and `n ≥ 1`. -/
private theorem param_sqrt_div_labelMax_le (hn : 1 ≤ n) (t k : ℕ) :
    Real.sqrt (((t + k : ℕ) : ℝ) / labelMax n) ≤
      Real.sqrt (max 1 k : ℕ) * etaStep n ℓ t := by
  unfold etaStep
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hN : (2 : ℝ) ^ n ≤ labelMax n := by
    unfold labelMax
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 2 * n))
  have ht : (t : ℝ) + k ≤ ((max 1 k : ℕ) : ℝ) * (n : ℝ) * (t + 1) := by
    have ha : (1 : ℝ) ≤ (max 1 k : ℕ) := by exact_mod_cast le_max_left 1 k
    have hb : (k : ℝ) ≤ (max 1 k : ℕ) := by exact_mod_cast le_max_right 1 k
    have hc : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ (max 1 k : ℕ) * (t : ℝ) + (max 1 k : ℕ) := by
        gcongr
        simpa using mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg t)
      _ = (max 1 k : ℕ) * 1 * ((t : ℝ) + 1) := by ring
      _ ≤ _ := by gcongr
  rw [Nat.cast_add]
  calc
    _ ≤ ((t : ℝ) + k) / 2 ^ n := by gcongr
    _ ≤ ((max 1 k : ℕ) : ℝ) * n * (t + 1) / 2 ^ n := by gcongr
    _ ≤ _ := by
      have h : (0 : ℝ) ≤ (max 1 k : ℕ) * (1 / 2 ^ ℓ) := by positivity
      linear_combination h

/-- The constant of Theorem 4.9: `10⁴ (√2 + √5) + 8 (1 + √5) < 40000`. -/
private theorem param_telescoping_constant :
    10000 * (Real.sqrt 2 + Real.sqrt 5) + 8 * (1 + Real.sqrt 5) < 40000 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h2' : Real.sqrt 2 ≤ 1.42 := by nlinarith [sq_nonneg (Real.sqrt 2 - 1.42)]
  have h5' : Real.sqrt 5 ≤ 2.24 := by nlinarith [sq_nonneg (Real.sqrt 5 - 2.24)]
  linarith

/-- One factor of a telescope: if `‖(1 − Π_R) A Π_Q‖ ≤ e` and `A` is an isometry, then
`‖(1 − Π_R) A x‖ ≤ e ‖x‖ + ‖(1 − Π_Q) x‖`. -/
private theorem param_one_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q R : Submodule ℂ E) [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    (A : E →L[ℂ] E) (hA : ∀ x, ‖A x‖ = ‖x‖) {e : ℝ}
    (he : ‖(1 - R.starProjection) ∘L A ∘L Q.starProjection‖ ≤ e) (x : E) :
    ‖(1 - R.starProjection) (A x)‖ ≤ e * ‖x‖ + ‖(1 - Q.starProjection) x‖ := by
  have hR : ‖1 - R.starProjection‖ ≤ 1 := by
    rw [← R.starProjection_orthogonal']
    exact Rᗮ.starProjection_norm_le
  have hx : Q.starProjection x + (1 - Q.starProjection) x = x := by
    simp
  calc
    _ = ‖(1 - R.starProjection) (A (Q.starProjection x)) +
        (1 - R.starProjection) (A ((1 - Q.starProjection) x))‖ := by
      rw [← map_add, ← map_add, hx]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · exact (((1 - R.starProjection) ∘L A ∘L Q.starProjection).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right he (norm_nonneg x))
      · refine ((1 - R.starProjection).le_opNorm _).trans ?_
        rw [hA]
        simpa using mul_le_mul_of_nonneg_right hR (norm_nonneg ((1 - Q.starProjection) x))

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The seven-factor telescope for `cpWT`: the errors of the factors add up. -/
private theorem param_compose {t : ℕ} {e₀ e₁ e₄ e₅ : ℝ}
    (hi : ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 1)) ∘L invLabelComp n ℓ W ∘L
      goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ e₀)
    (he : ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 2)) ∘L edgeComp n ℓ W ∘L
      goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 1)‖ ≤ e₁)
    (hf : (1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 3)) ∘L forLabelComp n ℓ W ∘L
      goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 2) = 0)
    (hx : (1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 3)) ∘L
      ((answerXor n ℓ W).toContinuousLinearEquiv :
        EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ] _) ∘L
      goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 3) = 0)
    (hf' : (1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 4)) ∘L forLabelComp n ℓ W ∘L
      goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 3) = 0)
    (he' : ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 5)) ∘L edgeComp n ℓ W ∘L
      goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 4)‖ ≤ e₄)
    (hi' : ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L invLabelComp n ℓ W ∘L
      goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 5)‖ ≤ e₅) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L cpWT n ℓ W ∘L
      goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ e₀ + e₁ + e₄ + e₅ := by
  let S := goodSpaceW (QB n W) ℓ (bdPts n ℓ)
  let P := goodProjW (QB n W) ℓ (bdPts n ℓ)
  let Iₗ := invLabelComp n ℓ W
  let Fₗ := forLabelComp n ℓ W
  let Aₑ := edgeComp n ℓ W
  let Aₓ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
    ((answerXor n ℓ W).toContinuousLinearEquiv :
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ] _)
  have epos := add_nonneg (add_nonneg (add_nonneg ((norm_nonneg _).trans hi)
    ((norm_nonneg _).trans he)) ((norm_nonneg _).trans he')) ((norm_nonneg _).trans hi')
  apply ContinuousLinearMap.opNorm_le_bound _ epos
  intro ψ
  let v₀ := P t ψ
  let v₁ := Iₗ v₀
  let v₂ := Aₑ v₁
  let v₃ := Fₗ v₂
  let vy := Aₓ v₃
  let v₄ := Fₗ vy
  let v₅ := Aₑ v₄
  have b0 := param_one_step (S t) (S (t + 1)) Iₗ norm_invLabelComp hi v₀
  have b1 := param_one_step (S (t + 1)) (S (t + 2)) Aₑ norm_edgeComp he v₁
  have b2 := param_one_step (S (t + 2)) (S (t + 3)) Fₗ norm_forLabelComp
    (e := 0) (by
      change ‖(1 - P (t + 3)) ∘L Fₗ ∘L P (t + 2)‖ ≤ 0
      rw [hf, norm_zero]) v₂
  have b3 := param_one_step (S (t + 3)) (S (t + 3)) Aₓ (fun x => (answerXor n ℓ W).norm_map x)
    (e := 0) (by
      change ‖(1 - P (t + 3)) ∘L Aₓ ∘L P (t + 3)‖ ≤ 0
      rw [hx, norm_zero]) v₃
  have b4 := param_one_step (S (t + 3)) (S (t + 4)) Fₗ norm_forLabelComp
    (e := 0) (by
      change ‖(1 - P (t + 4)) ∘L Fₗ ∘L P (t + 3)‖ ≤ 0
      rw [hf', norm_zero]) vy
  have b5 := param_one_step (S (t + 4)) (S (t + 5)) Aₑ norm_edgeComp he' v₄
  have b6 := param_one_step (S (t + 5)) (S (t + 6)) Iₗ norm_invLabelComp hi' v₅
  have start : (1 - P t) v₀ = 0 := by
    change v₀ - (S t).starProjection v₀ = 0
    exact sub_eq_zero.mpr ((S t).starProjection_eq_self_iff.mpr
      ((S t).starProjection_apply_mem ψ)).symm
  have hnorm : ‖v₀‖ ≤ ‖ψ‖ := by
    apply ((P t).le_opNorm ψ).trans
    simpa [P, goodProjW] using
      mul_le_mul_of_nonneg_right (S t).starProjection_norm_le (norm_nonneg ψ)
  have telescope : ‖(1 - P (t + 6)) (cpWT n ℓ W v₀)‖ ≤ (e₀ + e₁ + e₄ + e₅) * ‖v₀‖ := by
    rw [cpWT_apply]
    change (1 - (S t).starProjection) v₀ = 0 at start
    rw [start, norm_zero, add_zero] at b0
    simp only [zero_mul, zero_add] at b2 b3 b4
    dsimp only [v₁, v₂, v₃, vy, v₄, v₅] at b1 b2 b3 b4 b5 b6
    simp only [Iₗ, Aₑ, Fₗ, Aₓ, norm_invLabelComp, norm_edgeComp, norm_forLabelComp,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.norm_map] at b1 b2 b3 b4 b5 b6
    simp only [P, goodProjW]
    linarith
  exact telescope.trans (mul_le_mul_of_nonneg_left hnorm epos)

end

/-! ### The ordinary compressed oracle -/

/-- **[WT26, Theorem 4.9]**: `cpWT` moves `G(t)` into `G(t + 6)` up to `40000 η^{step}_t`. -/
theorem theorem_4_9 {t : ℕ} (h : StepSmall n ℓ (t + 6)) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L cpWT n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 40000 * etaStep n ℓ t := by
  obtain ⟨hn, hℓ2, hℓn, -⟩ := id h
  have hc := param_compose (W := W) (t := t)
    (lemma_4_7 (StepSmall.mono h (by omega)))
    (lemma_4_6 (StepSmall.mono h (by omega)))
    (lemma_4_8_forLabel hn hℓ2 hℓn (t + 2))
    (lemma_4_8_answer hn hℓ2 hℓn (t + 3))
    (lemma_4_8_forLabel hn hℓ2 hℓn (t + 3))
    (lemma_4_6 (StepSmall.mono h (by omega)))
    (lemma_4_7 (StepSmall.mono h (by omega)))
  have hη0 : 0 ≤ etaStep n ℓ t := Real.sqrt_nonneg _
  have h1 : etaStep n ℓ (t + 1) ≤ Real.sqrt 2 * etaStep n ℓ t := by
    have := param_etaStep_add_le (n := n) (ℓ := ℓ) t 1
    norm_num at this
    exact this
  have h4 : etaStep n ℓ (t + 4) ≤ Real.sqrt 5 * etaStep n ℓ t := by
    have := param_etaStep_add_le (n := n) (ℓ := ℓ) t 4
    norm_num at this
    exact this
  have i0 : Real.sqrt ((t : ℝ) / labelMax n) ≤ etaStep n ℓ t := by
    have := param_sqrt_div_labelMax_le (ℓ := ℓ) (by omega : 1 ≤ n) t 0
    simpa using this
  have i5 : Real.sqrt (((t + 5 : ℕ) : ℝ) / labelMax n) ≤ Real.sqrt 5 * etaStep n ℓ t := by
    have := param_sqrt_div_labelMax_le (ℓ := ℓ) (by omega : 1 ≤ n) t 5
    rwa [show max 1 5 = 5 from rfl, Nat.cast_ofNat] at this
  have hC := param_telescoping_constant
  refine hc.trans ?_
  nlinarith

/-- **[WT26, Theorem 4.9] under (49)**: for `t ≤ 6q`, `cpWT` moves `G(t)` into `G(t + 6)` up to
`40000 η^{step}_t`. -/
theorem theorem_4_9_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h49 : Eq49 n ℓ q) (ht : t ≤ 6 * q) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L cpWT n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 40000 * etaStep n ℓ t :=
  theorem_4_9 (stepSmall_of_eq49 hn hℓ2 hℓn h49 (by omega))

end QuantumQueryProblems.WeldedTrees.Good
