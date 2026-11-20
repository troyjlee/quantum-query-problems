import QuantumQueryComplexity.Quantum.Postcomp
import QuantumQueryProblems.WeldedTrees.Good.ExactQuery
import QuantumQueryProblems.WeldedTrees.Lower.SingleCycle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Putting it all together (WT8)

[WT26, Section 4.5, proof of Theorem 4.1]: the estimates of milestones WT3, WT6 and WT7 composed
into the success bound of Theorem 4.1, with explicit constants. With `N = 2^n`, `N_ℓ = 2^{n−ℓ}`,
`ε_ℓ = 2^{−ℓ}`, `η^{step}_t = etaStep n ℓ t = √(ε_ℓ + n (t + 1)/N)`, `Π^{good}_t` the good
projector `goodProjW (QB n W) ℓ (bdPts n ℓ) t` (WT4) and `|ψ^{cpWT^}_{A,q}⟩ = exactRun A q` the run
of `A` with `q` queries to the exact compressed oracle from the empty databases (WT2):

1. **Leakage (75).** The run starts good (`exactRun_zero_mem_goodSpaceW`, the empty database is
   good, WT4's `empty_mem_goodSpace`); algorithm unitaries preserve goodness
   (`algStep_mem_goodSpaceW`) and the exact oracle is a contraction (`norm_exactWT_le`), so
   Proposition 4.12 telescopes (`norm_leak_exactRun_succ_le`): under (49),
   `‖(1 − Π^{good}_{6q}) |ψ^{cpWT^}_{A,q}⟩‖ ≤ 10⁵ ∑_{k<q} η_{6k} ≤ 10⁵ (q √ε_ℓ + √(6 n q³/N))`
   (`norm_leak_exactRun_le_sum`, `sum_etaStep_le`, `eq_75`).
2. **Crossings.** Good vectors do not cross (WT4's (53), `crossProj_comp_goodProjW`), so
   `p_cross ≤ ‖(1 − Π^{good}_{6q}) |ψ⟩‖² ≤ 2 · 10¹⁰ (q² ε_ℓ + 6 n q³/N)` (`crossProb_le_of_eq49`).
3. **Color-annotated outputs.** Loop erasure and the one-sided Algorithm 3.9 (WT3), the verifier
   as an algorithm with `7q + 3` queries and Lemma 4.13 (WT7):
   `Pr_{D_sing}[success] ≤ 2 p_wt + 32 n (7q + 3)²/N` (`coloredSuccess_le_verAccept`), where `p_wt`
   is the acceptance probability of Algorithm 3.9 under `D_prod` for the loop-erased algorithm; by
   Theorem 3.12 (WT3), `p_wt ≤ 2 p_cross + 1200 (2q + 1)/N_ℓ`; with item 2,
   `coloredSuccess_le_of_eq49`.
4. **The complementary regime.** If (49) fails, `10¹² (q/N_ℓ + q² ε_ℓ + n q³/N) ≥ 1`
   (`one_le_bound_of_not_eq49`), and a probability is at most `1` (`avgWordSuccessProb_le_one`).
   So (49) is a proof condition, not a hypothesis of the endpoints.
5. **Label-only outputs** [plan, WT3]. After loop erasure, a successful label-only output is a
   short walk (`m ≤ 2q + 1`) or passes the relaxed long-output test (`labelSuccess_le_split`).
   Short walks are recolored with `6q + 3` further queries (`labelSuccess_short_le`), and the
   color-annotated bound applies at `7q + 3` queries. Long outputs pass the relaxed verifier,
   an algorithm with `7q + 3` queries, so Lemma 4.13 and WT3's `longAccept_le` give
   `800 (2q + 1)/N + 32 n (7q + 3)²/N` (`labelSuccess_long_le`), without paying for the colors of
   an arbitrarily long output.
6. **Theorem 1.1 and the query bound** (arithmetic). For `ℓ = ⌊2n/3⌋`, the bound of Theorem 4.1 is
   at most `3 (q/2^{n/3} + n q³/N)` (`bound_4_1_le_bound_1_1`); and
   `2/3 ≤ C (q/2^{n/3} + n q³/N)` with `3C ≥ 1` forces `q ≥ (2^n/(n + 1))^{1/3}/(3C)`
   (`queries_ge_of_two_thirds_le`). The worst case reduces to the average over `D_sing`, whose
   support consists of valid instances (`twoThirds_le_avg_of_worstCase`).

The endpoints with their explicit constants are in `Lower/Main.lean`.

## Constants

Under (49) and `q ≥ 1`, item 3 gives
`4 · 2 · 10¹⁰ (q² ε_ℓ + 6 n q³/N) + 2400 (2q + 1)/N_ℓ + 32 n (7q + 3)²/N
≤ 7200 q/N_ℓ + 8 · 10¹⁰ q² ε_ℓ + (4.8 · 10¹¹ + 3200) n q³/N ≤ 10¹² (q/N_ℓ + q² ε_ℓ + n q³/N)`.
If (49) fails, either `N_ℓ < 10⁵ (q + 1) ≤ 2 · 10⁵ q`, so `10¹² q/N_ℓ > 1`, or
`N < 2 · 10⁵ ((q + 1) N_ℓ + (n + 1)(q + 1)³) ≤ 3.2 · 10⁶ (q² N_ℓ + n q³)`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity Compressed Good

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] {O : Type}

/-! ### Leakage from the good space -/

/-- **The run starts good** [WT26, (52)]: after the first algorithm unitary and before any query,
the run is in `Ran(Π^{good}_0 ⊗ 1)`. -/
theorem exactRun_zero_mem_goodSpaceW (A : QAlg (Query n) (Word n) O W) :
    exactRun (ℓ := ℓ) A 0 ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) 0 := by
  sorry

/-- The exact run is a unit vector. -/
theorem norm_exactRun (A : QAlg (Query n) (Word n) O W) (t : ℕ) :
    ‖exactRun (ℓ := ℓ) A t‖ = 1 := by
  sorry

/-- **One step of the telescope** [WT26, proof of Theorem 4.1]: under (49), for `k < q`, the
`(k + 1)`-st query (Proposition 4.12 at `t = 6k ≤ 6q`) and the following algorithm unitary add at
most `10⁵ η^{step}_{6k}` to the distance from the good space. -/
theorem norm_leak_exactRun_succ_le (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q k : ℕ}
    (h49 : Eq49 n ℓ q) (hk : k < q) (A : QAlg (Query n) (Word n) O W) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * (k + 1))) (exactRun (ℓ := ℓ) A (k + 1))‖ ≤
      ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * k)) (exactRun (ℓ := ℓ) A k)‖ +
        100000 * etaStep n ℓ (6 * k) := by
  sorry

/-- **[WT26, (75)], telescoped**: under (49), after `q` queries the exact run is within
`10⁵ ∑_{k<q} η^{step}_{6k}` of `Ran(Π^{good}_{6q} ⊗ 1)`. -/
theorem norm_leak_exactRun_le_sum (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ}
    (h49 : Eq49 n ℓ q) (A : QAlg (Query n) (Word n) O W) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * q)) (exactRun (ℓ := ℓ) A q)‖ ≤
      100000 * ∑ k ∈ Finset.range q, etaStep n ℓ (6 * k) := by
  sorry

/-- **The sum of the one-step errors**: `∑_{k<q} η^{step}_{6k} ≤ q √ε_ℓ + √(6 n q³/N)`. -/
theorem sum_etaStep_le (n ℓ q : ℕ) :
    ∑ k ∈ Finset.range q, etaStep n ℓ (6 * k) ≤
      (q : ℝ) * Real.sqrt (1 / 2 ^ ℓ) + Real.sqrt (6 * n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-- **[WT26, (75)]**: under (49),
`‖(1 − Π^{good}_{6q}) |ψ^{cpWT^}_{A,q}⟩‖ ≤ 10⁵ (q √ε_ℓ + √(6 n q³/N))`. -/
theorem eq_75 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ} (h49 : Eq49 n ℓ q)
    (A : QAlg (Query n) (Word n) O W) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * q)) (exactRun (ℓ := ℓ) A q)‖ ≤
      100000 * ((q : ℝ) * Real.sqrt (1 / 2 ^ ℓ) + Real.sqrt (6 * n * (q : ℝ) ^ 3 / 2 ^ n)) := by
  sorry

/-- **The crossing probability under (49)** [WT26, (53) and (75)]: the success probability of
Algorithm 3.10 is at most `2 · 10¹⁰ (q² ε_ℓ + 6 n q³/N)`. -/
theorem crossProb_le_of_eq49 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ}
    (h49 : Eq49 n ℓ q) (A : QAlg (Query n) (Word n) O W) :
    crossProb ℓ A q ≤
      20000000000 * ((q : ℝ) ^ 2 / 2 ^ ℓ + 6 * n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-! ### Success probabilities -/

/-- A success probability averaged over a distribution is at most `1`. -/
theorem avgWordSuccessProb_le_one {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ : FinDist Ω) (A : QAlg ι (Hot κ) O W) (q : ℕ)
    (read : Ω → ι → Hot κ) (Good : Ω → O → Prop) [∀ ω, DecidablePred (Good ω)] :
    avgWordSuccessProb ρ A q read Good ≤ 1 := by
  sorry

/-- **[WT26, proof of Theorem 4.1], Algorithm 3.9 and Lemma 4.13**: the probability that a
color-annotated output is an entrance–exit walk under `D_sing` is at most twice the acceptance
probability `p_wt` of Algorithm 3.9 under `D_prod` for the loop-erased algorithm, plus
`32 n (7q + 3)²/N` (the verifier makes `7q + 3` queries in all). -/
theorem coloredSuccess_le_verAccept (hn : 2 ≤ n) {q : ℕ} (hq : 1 ≤ q)
    (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput
        (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      2 * avgWordSuccessProb (Dprod n ℓ) (A.postcomp loopErase) q oracleInput
          (fun σ p => VerAccept (nbLabel σ) q p) +
        32 * (n : ℝ) * (7 * (q : ℝ) + 3) ^ 2 / 2 ^ n := by
  sorry

/-- **Theorem 4.1 under (49)** [WT26, proof of Theorem 4.1]: `coloredSuccess_le_verAccept`,
Theorem 3.12 and `crossProb_le_of_eq49`. -/
theorem coloredSuccess_le_of_eq49 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ}
    (hq : 1 ≤ q) (h49 : Eq49 n ℓ q) (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput
        (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      4 * (20000000000 * ((q : ℝ) ^ 2 / 2 ^ ℓ + 6 * n * (q : ℝ) ^ 3 / 2 ^ n)) +
        2400 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ) + 32 * (n : ℝ) * (7 * (q : ℝ) + 3) ^ 2 / 2 ^ n := by
  sorry

/-- **The complementary regime** [WT26, proof of Theorem 4.1: "We may assume Eq. (49) as otherwise
the statement is trivial"]: if (49) fails, the bound of Theorem 4.1 with `C = 10¹²` is at least
`1`. -/
theorem one_le_bound_of_not_eq49 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ}
    (hq : 1 ≤ q) (h : ¬ Eq49 n ℓ q) :
    1 ≤ 10 ^ 12 * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-! ### Label-only outputs -/

/-- **Splitting label-only outputs** [plan, WT3]: after loop erasure, a successful label-only
output is a walk with at most `2q + 1` steps or passes the relaxed long-output test, for every
distribution of inputs. -/
theorem labelSuccess_le_split (hn : 2 ≤ n) (ρ : FinDist (WTInput n ℓ)) {q : ℕ}
    (A : QAlg (Query n) (Word n) (List (Label n)) W) :
    avgWordSuccessProb ρ A q oracleInput (fun σ zs => IsWalk (nbLabel σ) 0 zs (exitLabel σ)) ≤
      avgWordSuccessProb ρ (A.postcomp loopEraseL) q oracleInput
          (fun σ zs => IsWalk (nbLabel σ) 0 zs (exitLabel σ) ∧ zs.length ≤ 2 * q + 1) +
        avgWordSuccessProb ρ (A.postcomp loopEraseL) q oracleInput
          (fun σ zs => LongAccept (nbLabel σ) q zs) := by
  sorry

/-- **Short label-only walks** [plan, WT3]: recovering the colors of a walk with at most `2q + 1`
steps (`exists_colorRecovery`) gives a color-annotated algorithm with `7q + 3` queries that
succeeds at least as often, for every distribution of inputs. -/
theorem labelSuccess_short_le (ρ : FinDist (WTInput n ℓ)) {q : ℕ}
    (A : QAlg (Query n) (Word n) (List (Label n)) W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W')
      (A' : QAlg (Query n) (Word n) (List (Color × Label n)) W'),
      avgWordSuccessProb ρ A q oracleInput
          (fun σ zs => IsWalk (nbLabel σ) 0 zs (exitLabel σ) ∧ zs.length ≤ 2 * q + 1) ≤
        avgWordSuccessProb ρ A' (7 * q + 3) oracleInput
          (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) := by
  sorry

/-- **Long label-only outputs** [plan, WT3]: the relaxed long-output test, run as an algorithm with
`7q + 3` queries (`exists_longVerifier`), transferred from `D_prod` (`longAccept_le`) to `D_sing`
by Lemma 4.13. -/
theorem labelSuccess_long_le (hn : 2 ≤ n) {q : ℕ} (hM : 4 * (4 * q + 5) ≤ labelMax n)
    (A : QAlg (Query n) (Word n) (List (Label n)) W) :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput (fun σ zs => LongAccept (nbLabel σ) q zs) ≤
      800 * (2 * (q : ℝ) + 1) / 2 ^ n + 32 * (n : ℝ) * (7 * (q : ℝ) + 3) ^ 2 / 2 ^ n := by
  sorry

/-! ### Theorem 1.1, the query bound and the worst case -/

/-- **The choice `ℓ = ⌊2n/3⌋`** [WT26, after the proof of Theorem 4.1]: the bound of Theorem 4.1
is at most three times the bound of Theorem 1.1. -/
theorem bound_4_1_le_bound_1_1 (hn : 1 ≤ n) (q : ℕ) :
    (q : ℝ) / 2 ^ (n - 2 * n / 3) + (q : ℝ) ^ 2 / 2 ^ (2 * n / 3) + n * (q : ℝ) ^ 3 / 2 ^ n ≤
      3 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  sorry

/-- **Constant success needs many queries** (arithmetic): if
`2/3 ≤ C (q/2^{n/3} + n q³/2^n)` with `3C ≥ 1`, then `q ≥ (2^n/(n + 1))^{1/3}/(3C)`. -/
theorem queries_ge_of_two_thirds_le {q : ℕ} {C : ℝ} (hC : 1 ≤ 3 * C)
    (h : 2 / 3 ≤ C * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n)) :
    1 / (3 * C) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  sorry

/-- **The worst case bounds the average** [WT26, after Theorem 4.1]: an algorithm that finds an
entrance–exit walk with probability at least `2/3` on every valid labelled welded trees graph of
height `n` with entrance `0` does so with average probability at least `2/3` over `D_sing n ℓ`,
whose support consists of valid instances (`isWeldedTrees_of_mass_pos`). -/
theorem twoThirds_le_avg_of_worstCase (hn : 2 ≤ n) {q : ℕ}
    (A : QAlg (Query n) (Word n) (List (Label n)) W)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) :
    2 / 3 ≤ avgWordSuccessProb (Dsing n ℓ) A q oracleInput
      (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) := by
  sorry

end QuantumQueryProblems.WeldedTrees
