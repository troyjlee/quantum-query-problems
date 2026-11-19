import QuantumQueryProblems.WeldedTrees.Good.Coefficients
import QuantumQueryProblems.WeldedTrees.Operator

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

/-- The assumptions at a record count give them at every smaller record count. -/
theorem StepSmall.mono {t t' : ℕ} (h : StepSmall n ℓ t') (ht : t ≤ t') : StepSmall n ℓ t := by
  sorry

/-- **(49) covers every step of the query**: it gives the small-parameter assumptions at every
record count `t ≤ 6q + 6`. -/
theorem stepSmall_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h49 : Eq49 n ℓ q) (ht : t ≤ 6 * q + 6) : StepSmall n ℓ t := by
  sorry

/-- **(49) covers the factor lemmas at every input record count `t ≤ 6q + 6`**: Lemmas 4.6 and 4.7
assume the small-parameter assumptions one record ahead, and (49) gives them there too (for
`q = 0` through the room in (49), since `t + 2 ≤ 7 (q + 1)` fails at `t = 6`). -/
theorem stepSmall_succ_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h49 : Eq49 n ℓ q) (ht : t ≤ 6 * q + 6) : StepSmall n ℓ (t + 1) := by
  sorry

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
  sorry

/-- **[WT26, Lemma 4.7]**: the inverse-label compression moves `G(t)` into `G(t + 1)` up to
`8 √(t/M)`. -/
theorem lemma_4_7 {t : ℕ} (h : StepSmall n ℓ (t + 1)) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 1)) ∘L invLabelComp n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 8 * Real.sqrt ((t : ℝ) / labelMax n) := by
  sorry

/-- **[WT26, Lemma 4.8], forward labels**: the forward-label compression maps `G(t)` into
`G(t + 1)`. -/
theorem lemma_4_8_forLabel (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (t : ℕ) :
    (1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 1)) ∘L forLabelComp n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t = 0 := by
  sorry

/-- **[WT26, Lemma 4.8], the answer**: `P` maps `G(t)` into itself. -/
theorem lemma_4_8_answer (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (t : ℕ) :
    (1 - goodProjW (QB n W) ℓ (bdPts n ℓ) t) ∘L
        ((answerXor n ℓ W).toContinuousLinearEquiv :
          EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ] _) ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t = 0 := by
  sorry

/-! ### The ordinary compressed oracle -/

/-- **[WT26, Theorem 4.9]**: `cpWT` moves `G(t)` into `G(t + 6)` up to `40000 η^{step}_t`. -/
theorem theorem_4_9 {t : ℕ} (h : StepSmall n ℓ (t + 6)) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L cpWT n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 40000 * etaStep n ℓ t := by
  sorry

/-- **[WT26, Theorem 4.9] under (49)**: for `t ≤ 6q`, `cpWT` moves `G(t)` into `G(t + 6)` up to
`40000 η^{step}_t`. -/
theorem theorem_4_9_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h49 : Eq49 n ℓ q) (ht : t ≤ 6 * q) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L cpWT n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 40000 * etaStep n ℓ t := by
  sorry

end QuantumQueryProblems.WeldedTrees.Good
