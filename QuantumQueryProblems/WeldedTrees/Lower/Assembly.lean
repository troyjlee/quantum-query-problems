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

open QuantumQueryComplexity Compressed Good PermOracle

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] {O : Type}

/-! ### Helpers -/

/-- An algorithm unitary on the algorithm register preserves norms. -/
private theorem norm_algStep_of_mem_unitaryGroup {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] {U : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ)
    (ψ : EuclideanSpace ℂ (X × R)) : ‖algStep U ψ‖ = ‖ψ‖ := by
  have hs : ‖algStep U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := calc
    _ = ∑ r, ∑ x, ‖algStep U ψ (x, r)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ r, ∑ x, ‖ψ (x, r)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro r _
      change ∑ x, ‖U.mulVec (fun y => ψ (y, r)) x‖ ^ 2 = _
      simpa only [qNormSq, ← Complex.sq_norm] using qNormSq_mulVec hU (fun x => ψ (x, r))
    _ = _ := by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  nlinarith [norm_nonneg (algStep U ψ), norm_nonneg ψ]

/-- The good projector acts slice by slice, so its complement commutes with every matrix on the
algorithm register. -/
private theorem one_sub_goodProjW_algStep {X : Type} [Fintype X] {B : Finset (Pt n)} (t : ℕ)
    (U : Matrix X X ℂ) (ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :
    (1 - goodProjW X ℓ B t) (algStep U ψ) = algStep U ((1 - goodProjW X ℓ B t) ψ) := by
  have hc : goodProjW X ℓ B t (algStep U ψ) = algStep U (goodProjW X ℓ B t ψ) := by
    ext ⟨x, I⟩
    have hs : slice x (goodProjW X ℓ B t (algStep U ψ)) =
        slice x (algStep U (goodProjW X ℓ B t ψ)) := by
      simp only [goodProjW_slice, slice_algStep, map_sum, map_smul]
    exact congrArg (fun v : EuclideanSpace ℂ (DbReg (regSize n ℓ)) => v I) hs
  simp only [sub_apply, one_apply_eq_self, map_sub, hc]

/-- Post-composing the readout does not change the state before the readout. -/
private theorem wordState_postcomp {ι κ O' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : QAlg ι (Hot κ) O W) (f : O → O')
    (x : ι → Hot κ) (t : ℕ) : wordState (A.postcomp f) x t = wordState A x t := by
  induction t with
  | zero => rfl
  | succ k ih => simp only [wordState, QAlg.postcomp_step, ih]

/-- Success of a post-composed algorithm is success of the original for the pulled-back
predicate. -/
private theorem wordSuccessProb_postcomp {ι κ O' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : QAlg ι (Hot κ) O W) (f : O → O') (q : ℕ)
    (x : ι → Hot κ) (G : O' → Prop) [DecidablePred G] :
    wordSuccessProb (A.postcomp f) q x G = wordSuccessProb A q x (fun o => G (f o)) := by
  simp only [wordSuccessProb, goodProb_eq_sum_ite, wordState_postcomp, QAlg.postcomp_readout]

/-- A Boolean algorithm whose acceptance probability equals the success probability of `A` for
every oracle function `F` has the same average under every input distribution. -/
private theorem avg_eq_of_forall_oracle {W' : Type} [Fintype W'] [DecidableEq W'] {q : ℕ}
    (V : QAlg (Query n) (Word n) Bool W') (A : QAlg (Query n) (Word n) O W)
    (G : (Label n → Color → Label n) → O → Prop) [∀ F, DecidablePred (G F)]
    (h : ∀ F, wordSuccessProb V (7 * q + 3) (oracleOf F) (fun b => b = true) =
        wordSuccessProb A q (oracleOf F) (G F)) (ρ : FinDist (WTInput n ℓ)) :
    avgWordSuccessProb ρ V (7 * q + 3) oracleInput (fun _ b => b = true) =
      avgWordSuccessProb ρ A q oracleInput (fun σ => G (nbLabel σ)) :=
  Finset.sum_congr rfl fun σ _ => congrArg (ρ.mass σ * ·) (h (nbLabel σ))

/-- `(2^{n/3})³ = 2^n`. -/
private theorem rpow_div_three_pow_three (n : ℕ) : ((2 : ℝ) ^ ((n : ℝ) / 3)) ^ 3 = 2 ^ n := by
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

/-! ### Leakage from the good space -/

/-- **The run starts good** [WT26, (52)]: after the first algorithm unitary and before any query,
the run is in `Ran(Π^{good}_0 ⊗ 1)`. -/
theorem exactRun_zero_mem_goodSpaceW (A : QAlg (Query n) (Word n) O W) :
    exactRun (ℓ := ℓ) A 0 ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) 0 := by
  rw [exactRun]
  apply algStep_mem_goodSpaceW (bdPts n ℓ) 0 (A.step 0)
  apply mem_goodSpaceW_iff.mpr
  intro x
  let e := EuclideanSpace.single (emptyD (regSize n ℓ)) (1 : ℂ)
  have he : e ∈ goodSpace ℓ (bdPts n ℓ) 0 := empty_mem_goodSpace _
  have hs : slice x (QuantumOracle.WorkspaceKnowledge.productState (WithLp.toLp 2 A.init) e) =
      (A.init x) • e := by ext I; rfl
  rw [hs]
  exact (goodSpace ℓ (bdPts n ℓ) 0).smul_mem _ he

/-- The exact run is a unit vector. -/
theorem norm_exactRun (A : QAlg (Query n) (Word n) O W) (t : ℕ) :
    ‖exactRun (ℓ := ℓ) A t‖ = 1 := by
  rw [exactRun_eq, LinearIsometry.norm_map, norm_stdRun]

set_option maxRecDepth 4096 in
/-- **One step of the telescope** [WT26, proof of Theorem 4.1]: under (49), for `k < q`, the
`(k + 1)`-st query (Proposition 4.12 at `t = 6k ≤ 6q`) and the following algorithm unitary add at
most `10⁵ η^{step}_{6k}` to the distance from the good space. -/
theorem norm_leak_exactRun_succ_le (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q k : ℕ}
    (h49 : Eq49 n ℓ q) (hk : k < q) (A : QAlg (Query n) (Word n) O W) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * (k + 1))) (exactRun (ℓ := ℓ) A (k + 1))‖ ≤
      ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * k)) (exactRun (ℓ := ℓ) A k)‖ +
        100000 * etaStep n ℓ (6 * k) := by
  let ψ := exactRun (ℓ := ℓ) A k
  let P := goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * k)
  let Q := goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * k + 6)
  let T := exactWT n ℓ W
  -- The good part: Proposition 4.12 at `t = 6k ≤ 6q`.
  have hp : ‖(1 - Q) (T (P ψ))‖ ≤ 100000 * etaStep n ℓ (6 * k) := calc
    _ ≤ ‖(1 - Q) ∘L T ∘L P‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
      rw [show ‖ψ‖ = 1 from norm_exactRun A k, mul_one]
      exact proposition_4_12_of_eq49 hn hℓ2 hℓn h49 (by omega)
  -- The bad part: `1 − Q` is a projection and `cpWT^` a contraction.
  have hb : ‖(1 - Q) (T ((1 - P) ψ))‖ ≤ ‖(1 - P) ψ‖ := by
    dsimp only [Q, goodProjW]
    rw [← Submodule.starProjection_orthogonal']
    exact (Submodule.norm_starProjection_apply_le _ _).trans (norm_exactWT_le _)
  have decomp : ψ = (1 - P) ψ + P ψ := by simp
  rw [exactRun, show 6 * (k + 1) = 6 * k + 6 by omega, one_sub_goodProjW_algStep,
    norm_algStep_of_mem_unitaryGroup (A.step_unitary _)]
  change ‖(1 - Q) (T ψ)‖ ≤ _
  calc
    _ = ‖(1 - Q) (T ((1 - P) ψ)) + (1 - Q) (T (P ψ))‖ := by
      conv_lhs => rw [decomp]
      rw [map_add, map_add]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hb hp)

/-- **[WT26, (75)], telescoped**: under (49), after `q` queries the exact run is within
`10⁵ ∑_{k<q} η^{step}_{6k}` of `Ran(Π^{good}_{6q} ⊗ 1)`. -/
theorem norm_leak_exactRun_le_sum (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ}
    (h49 : Eq49 n ℓ q) (A : QAlg (Query n) (Word n) O W) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * q)) (exactRun (ℓ := ℓ) A q)‖ ≤
      100000 * ∑ k ∈ Finset.range q, etaStep n ℓ (6 * k) := by
  suffices h : ∀ s ≤ q,
      ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * s)) (exactRun (ℓ := ℓ) A s)‖ ≤
        100000 * ∑ k ∈ Finset.range s, etaStep n ℓ (6 * k) from h q le_rfl
  intro s
  induction s with
  | zero =>
    intro _
    simp [goodProjW, Submodule.starProjection_eq_self_iff.mpr (exactRun_zero_mem_goodSpaceW A)]
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, mul_add 100000]
    exact (norm_leak_exactRun_succ_le hn hℓ2 hℓn h49 (by omega) A).trans
      (add_le_add (ih (by omega)) le_rfl)

/-- **The sum of the one-step errors**: `∑_{k<q} η^{step}_{6k} ≤ q √ε_ℓ + √(6 n q³/N)`. -/
theorem sum_etaStep_le (n ℓ q : ℕ) :
    ∑ k ∈ Finset.range q, etaStep n ℓ (6 * k) ≤
      (q : ℝ) * Real.sqrt (1 / 2 ^ ℓ) + Real.sqrt (6 * n * (q : ℝ) ^ 3 / 2 ^ n) := by
  let a := (1 : ℝ) / 2 ^ ℓ
  let b := 6 * (n : ℝ) * q / 2 ^ n
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  calc
    _ ≤ ∑ _k ∈ Finset.range q, (Real.sqrt a + Real.sqrt b) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : ((6 * k : ℕ) : ℝ) + 1 ≤ 6 * (q : ℝ) := by
        exact_mod_cast (show 6 * k + 1 ≤ 6 * q by have := Finset.mem_range.mp hk; omega)
      have hterm : (n : ℝ) * (((6 * k : ℕ) : ℝ) + 1) / 2 ^ n ≤ b := by
        dsimp [b]
        rw [show 6 * (n : ℝ) * q = n * (6 * (q : ℝ)) by ring]
        gcongr
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      change a + _ ≤ _
      nlinarith [hterm, Real.sq_sqrt ha, Real.sq_sqrt hb,
        mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    _ = q * Real.sqrt a + q * Real.sqrt b := by simp
    _ = _ := by
      congr 1
      rw [show (6 * (n : ℝ) * (q : ℝ) ^ 3 / 2 ^ n) = (q : ℝ) ^ 2 * b by dsimp [b]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- **[WT26, (75)]**: under (49),
`‖(1 − Π^{good}_{6q}) |ψ^{cpWT^}_{A,q}⟩‖ ≤ 10⁵ (q √ε_ℓ + √(6 n q³/N))`. -/
theorem eq_75 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ} (h49 : Eq49 n ℓ q)
    (A : QAlg (Query n) (Word n) O W) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * q)) (exactRun (ℓ := ℓ) A q)‖ ≤
      100000 * ((q : ℝ) * Real.sqrt (1 / 2 ^ ℓ) + Real.sqrt (6 * n * (q : ℝ) ^ 3 / 2 ^ n)) := by
  exact (norm_leak_exactRun_le_sum hn hℓ2 hℓn h49 A).trans
    (by gcongr; exact sum_etaStep_le n ℓ q)

/-- **The crossing probability under (49)** [WT26, (53) and (75)]: the success probability of
Algorithm 3.10 is at most `2 · 10¹⁰ (q² ε_ℓ + 6 n q³/N)`. -/
theorem crossProb_le_of_eq49 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ}
    (h49 : Eq49 n ℓ q) (A : QAlg (Query n) (Word n) O W) :
    crossProb ℓ A q ≤
      20000000000 * ((q : ℝ) ^ 2 / 2 ^ ℓ + 6 * n * (q : ℝ) ^ 3 / 2 ^ n) := by
  let ψ := exactRun (ℓ := ℓ) A q
  let P := goodProjW (QB n W) ℓ (bdPts n ℓ) (6 * q)
  let X := crossProj n ℓ W
  -- (53): good vectors do not cross.
  have hz : X (P ψ) = 0 := DFunLike.congr_fun
    (crossProj_comp_goodProjW (W := W) (Finset.Subset.refl (bdPts n ℓ)) (6 * q)) ψ
  have hX : X ((1 - P) ψ) = X ψ := by simp [map_sub, hz]
  have h1 : ‖X ψ‖ ≤ ‖(1 - P) ψ‖ := hX ▸ norm_diagProj_le _ ((1 - P) ψ)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (eq_75 hn hℓ2 hℓn h49 A)) 2
  let a := Real.sqrt (1 / (2 : ℝ) ^ ℓ)
  let b := Real.sqrt (6 * n * (q : ℝ) ^ 3 / 2 ^ n)
  have ha : a ^ 2 = 1 / (2 : ℝ) ^ ℓ := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = 6 * n * (q : ℝ) ^ 3 / 2 ^ n := Real.sq_sqrt (by positivity)
  change ‖X ψ‖ ^ 2 ≤ _
  calc
    _ ≤ (100000 * ((q : ℝ) * a + b)) ^ 2 := h2
    _ ≤ 20000000000 * (((q : ℝ) * a) ^ 2 + b ^ 2) := by nlinarith [sq_nonneg ((q : ℝ) * a - b)]
    _ = _ := by rw [mul_pow, ha, hb]; ring

/-! ### Success probabilities -/

/-- A success probability averaged over a distribution is at most `1`. -/
theorem avgWordSuccessProb_le_one {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ : FinDist Ω) (A : QAlg ι (Hot κ) O W) (q : ℕ)
    (read : Ω → ι → Hot κ) (Good : Ω → O → Prop) [∀ ω, DecidablePred (Good ω)] :
    avgWordSuccessProb ρ A q read Good ≤ 1 := by
  calc
    _ ≤ ∑ ω, ρ.mass ω * 1 := by
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (ρ.mass_nonneg ω)
      apply goodProb_le_one
      simpa only [IsQState, qNormSq, Complex.sq_norm] using sum_norm_sq_wordState A (read ω) q
    _ = 1 := by simpa using ρ.sum_mass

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
  obtain ⟨W', instF, instD, V, hV⟩ := exists_verifier W (A.postcomp loopErase) q hq
  have htransfer := lemma_4_13 (ℓ := ℓ) hn W' V (7 * q + 3) (· = true)
  have havg := avg_eq_of_forall_oracle (ℓ := ℓ) V (A.postcomp loopErase)
    (fun F => VerAccept F q) hV
  rw [havg (Dsing n ℓ), havg (Dprod n ℓ)] at htransfer
  push_cast at htransfer
  apply le_trans _ htransfer
  apply Finset.sum_le_sum
  intro σ _
  apply mul_le_mul_of_nonneg_left _ ((Dsing n ℓ).mass_nonneg σ)
  rw [wordSuccessProb_postcomp]
  -- The one-sided guarantee of Algorithm 3.9 on loop-erased walks.
  apply wordSuccessProb_mono_pred
  intro p hp
  obtain ⟨hw, hd⟩ := isColoredWalk_loopErase hp
  exact verAccept_of_isColoredWalk hn σ q hw hd

/-- **Theorem 4.1 under (49)** [WT26, proof of Theorem 4.1]: `coloredSuccess_le_verAccept`,
Theorem 3.12 and `crossProb_le_of_eq49`. -/
theorem coloredSuccess_le_of_eq49 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ}
    (hq : 1 ≤ q) (h49 : Eq49 n ℓ q) (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput
        (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      4 * (20000000000 * ((q : ℝ) ^ 2 / 2 ^ ℓ + 6 * n * (q : ℝ) ^ 3 / 2 ^ n)) +
        2400 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ) + 32 * (n : ℝ) * (7 * (q : ℝ) + 3) ^ 2 / 2 ^ n := by
  have hm : 80 * (q + 1) ≤ 2 ^ (n - ℓ) := by have := h49.1; omega
  have hw := theorem_3_12 hn hℓ2 hℓn (A.postcomp loopErase) q hm
  have hx := crossProb_le_of_eq49 hn hℓ2 hℓn h49 (A.postcomp loopErase)
  apply (coloredSuccess_le_verAccept (ℓ := ℓ) (by omega) hq A).trans
  calc
    _ ≤ 2 * (2 * (20000000000 * ((q : ℝ) ^ 2 / 2 ^ ℓ + 6 * n * (q : ℝ) ^ 3 / 2 ^ n)) +
        1200 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ)) + 32 * (n : ℝ) * (7 * q + 3) ^ 2 / 2 ^ n := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hw.trans
        (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) le_rfl)) (by norm_num)) le_rfl
    _ = _ := by ring

/-- **The complementary regime** [WT26, proof of Theorem 4.1: "We may assume Eq. (49) as otherwise
the statement is trivial"]: if (49) fails, the bound of Theorem 4.1 with `C = 10¹²` is at least
`1`. -/
theorem one_le_bound_of_not_eq49 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {q : ℕ}
    (hq : 1 ≤ q) (h : ¬ Eq49 n ℓ q) :
    1 ≤ 10 ^ 12 * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  have _ := hℓ2
  have hexp : (n - ℓ) + ℓ = n := by omega
  have hpow : (2 : ℕ) ^ n = 2 ^ (n - ℓ) * 2 ^ ℓ := by rw [← pow_add, hexp]
  have hq2 : q + 1 ≤ 2 * q := by omega
  have hq22 : q + 1 ≤ 2 * q ^ 2 := by nlinarith [Nat.le_mul_self q]
  have hn2 : n + 1 ≤ 2 * n := by omega
  -- Either conjunct of (49) fails.
  have hnum : 2 ^ n ≤ 10 ^ 12 * (q * 2 ^ ℓ + q ^ 2 * 2 ^ (n - ℓ) + n * q ^ 3) := by
    by_cases h1 : 100000 * (q + 1) ≤ 2 ^ (n - ℓ)
    · have h2 : 2 ^ n < 200000 * ((q + 1) * 2 ^ (n - ℓ) + (n + 1) * (q + 1) ^ 3) :=
        Nat.lt_of_not_ge (fun hh => h ⟨h1, hh⟩)
      calc
        _ ≤ _ := h2.le
        _ ≤ 200000 * (2 * q ^ 2 * 2 ^ (n - ℓ) + (2 * n) * (2 * q) ^ 3) := by gcongr
        _ ≤ _ := by ring_nf; omega
    · calc
        _ = _ := hpow
        _ ≤ (100000 * (q + 1)) * 2 ^ ℓ := by gcongr; omega
        _ ≤ (100000 * (2 * q)) * 2 ^ ℓ := by gcongr
        _ ≤ _ := by ring_nf; omega
  have hreal : (2 : ℝ) ^ n ≤ 10 ^ 12 * ((q : ℝ) * 2 ^ ℓ +
      q ^ 2 * 2 ^ (n - ℓ) + n * (q : ℝ) ^ 3) := by exact_mod_cast hnum
  calc
    1 ≤ (10 ^ 12 * ((q : ℝ) * 2 ^ ℓ + q ^ 2 * 2 ^ (n - ℓ) + n * (q : ℝ) ^ 3)) / 2 ^ n := by
      apply (le_div_iff₀ (by positivity)).mpr
      simpa using hreal
    _ = _ := by
      rw [show (2 : ℝ) ^ n = 2 ^ (n - ℓ) * 2 ^ ℓ by exact_mod_cast hpow]
      field_simp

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
  unfold avgWordSuccessProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (ρ.mass_nonneg σ)
  simp only [wordSuccessProb, goodProb_eq_sum_ite, wordState_postcomp, QAlg.postcomp_readout]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  by_cases h : IsWalk (nbLabel σ) 0 (A.readout b) (exitLabel σ)
  · obtain ⟨hw, hd⟩ := isWalk_loopEraseL h
    by_cases hl : (loopEraseL (A.readout b)).length ≤ 2 * q + 1
    · simp only [h, hw, hl, and_self, ite_true]
      split_ifs <;> linarith [Complex.normSq_nonneg (wordState A (oracleInput σ) q b)]
    · have ha := longAccept_of_isWalk hn σ q hw hd (lt_of_not_ge hl)
      simp [h, hl, ha]
  · simp only [h, ite_false]
    split_ifs <;> linarith [Complex.normSq_nonneg (wordState A (oracleInput σ) q b)]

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
  obtain ⟨W', instF, instD, A', h⟩ := exists_colorRecovery W A q
  exact ⟨W', instF, instD, A', Finset.sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left (h (nbLabel σ) (exitLabel σ)) (ρ.mass_nonneg σ)⟩

/-- **Long label-only outputs** [plan, WT3]: the relaxed long-output test, run as an algorithm with
`7q + 3` queries (`exists_longVerifier`), transferred from `D_prod` (`longAccept_le`) to `D_sing`
by Lemma 4.13. -/
theorem labelSuccess_long_le (hn : 2 ≤ n) {q : ℕ} (hM : 4 * (4 * q + 5) ≤ labelMax n)
    (A : QAlg (Query n) (Word n) (List (Label n)) W) :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput (fun σ zs => LongAccept (nbLabel σ) q zs) ≤
      800 * (2 * (q : ℝ) + 1) / 2 ^ n + 32 * (n : ℝ) * (7 * (q : ℝ) + 3) ^ 2 / 2 ^ n := by
  obtain ⟨W', instF, instD, V, hV⟩ := exists_longVerifier W A q
  have htransfer := lemma_4_13 (ℓ := ℓ) hn W' V (7 * q + 3) (· = true)
  have havg := avg_eq_of_forall_oracle (ℓ := ℓ) V A (fun F => LongAccept F q) hV
  rw [havg (Dsing n ℓ), havg (Dprod n ℓ)] at htransfer
  push_cast at htransfer
  apply htransfer.trans
  calc
    _ ≤ 2 * (400 * (2 * (q : ℝ) + 1) / 2 ^ n) +
          32 * (n : ℝ) * (7 * (q : ℝ) + 3) ^ 2 / 2 ^ n :=
      add_le_add (mul_le_mul_of_nonneg_left (longAccept_le hn A q hM) (by norm_num)) le_rfl
    _ = _ := by ring

/-! ### Theorem 1.1, the query bound and the worst case -/

/-- **The choice `ℓ = ⌊2n/3⌋`** [WT26, after the proof of Theorem 4.1]: the bound of Theorem 4.1
is at most three times the bound of Theorem 1.1. -/
theorem bound_4_1_le_bound_1_1 (hn : 1 ≤ n) (q : ℕ) :
    (q : ℝ) / 2 ^ (n - 2 * n / 3) + (q : ℝ) ^ 2 / 2 ^ (2 * n / 3) + n * (q : ℝ) ^ 3 / 2 ^ n ≤
      3 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  let r := (2 : ℝ) ^ ((n : ℝ) / 3)
  let x := (q : ℝ) / r
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hr.le
  have hr3 : r ^ 3 = 2 ^ n := rpow_div_three_pow_three n
  -- `n − ⌊2n/3⌋ ≥ n/3` and `2 ⌊2n/3⌋ + 2 ≥ 2 n/3 · 2`, up to one factor `2`.
  have hceil : (n : ℝ) / 3 ≤ ((n - 2 * n / 3 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (show n ≤ (n - 2 * n / 3) * 3 by omega)
  have hfloor : (n : ℝ) / 3 * 2 ≤ ((2 * n / 3 + 1 : ℕ) : ℝ) := by
    have hh : (n : ℝ) * 2 ≤ ((2 * n / 3 + 1 : ℕ) : ℝ) * 3 := by
      exact_mod_cast (show n * 2 ≤ (2 * n / 3 + 1) * 3 by omega)
    linarith
  have hD : r ≤ 2 ^ (n - 2 * n / 3) := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2) hceil
  have hE : r ^ 2 ≤ (2 : ℝ) ^ (2 * n / 3) * 2 := calc
    _ = (2 : ℝ) ^ ((n : ℝ) / 3 * (2 : ℝ)) := (Real.rpow_mul_natCast (by norm_num) _ 2).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2) hfloor
    _ = _ := by rw [Real.rpow_natCast, pow_succ]
  have h1 : (q : ℝ) / 2 ^ (n - 2 * n / 3) ≤ x := div_le_div_of_nonneg_left (by positivity) hr hD
  have h2 : (q : ℝ) ^ 2 / 2 ^ (2 * n / 3) ≤ 2 * x ^ 2 := by
    dsimp [x]
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (q : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * n / 3) * 2) := by gcongr
      _ = _ := by ring
  have h3 : x ^ 3 ≤ n * (q : ℝ) ^ 3 / 2 ^ n := by
    dsimp [x]
    rw [div_pow, hr3]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc (q : ℝ) ^ 3 = 1 * (q : ℝ) ^ 3 := (one_mul _).symm
         _ ≤ _ := by gcongr; exact_mod_cast hn
  -- `2 x² ≤ x + x³`.
  change _ ≤ 3 * (x + _)
  nlinarith only [h1, h2, h3, mul_nonneg hx (sq_nonneg (x - 1)), sq_nonneg x]

/-- **Constant success needs many queries** (arithmetic): if
`2/3 ≤ C (q/2^{n/3} + n q³/2^n)` with `3C ≥ 1`, then `q ≥ (2^n/(n + 1))^{1/3}/(3C)`. -/
theorem queries_ge_of_two_thirds_le {q : ℕ} {C : ℝ} (hC : 1 ≤ 3 * C)
    (h : 2 / 3 ≤ C * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n)) :
    1 / (3 * C) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  let r := (2 : ℝ) ^ ((n : ℝ) / 3)
  let t := ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3)
  let c := 3 * C
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one hC
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hc3 : c ≤ c ^ 3 := le_self_pow₀ hC (by norm_num)
  have ht3 : t ^ 3 = (2 : ℝ) ^ n / (n + 1) := by
    simpa only [t, one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (2 : ℝ) ^ n / (n + 1)) (n := 3) (by positivity) (by decide)
  have htr : t ≤ r := by
    apply (pow_le_pow_iff_left₀ ht.le hr.le (by decide : (3 : ℕ) ≠ 0)).mp
    rw [ht3, show r ^ 3 = 2 ^ n from rpow_div_three_pow_three n]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  -- If `c q < t`, both terms of the bound are below `1/c`.
  by_contra! hsmall
  change (q : ℝ) < 1 / c * t at hsmall
  have hs : c * q < t := by
    have h' : (q : ℝ) < t / c := by simpa only [one_div, div_eq_inv_mul, mul_one] using hsmall
    simpa only [mul_comm] using (lt_div_iff₀ hc).mp h'
  have hlin : c * ((q : ℝ) / r) < 1 := by
    rw [← mul_div_assoc, div_lt_one hr]
    exact hs.trans_le htr
  have hcub := pow_lt_pow_left₀ hs (mul_nonneg hc.le (Nat.cast_nonneg _)) (by decide : (3 : ℕ) ≠ 0)
  rw [ht3, lt_div_iff₀ (by positivity)] at hcub
  have hmon : c * ((n : ℝ) * (q : ℝ) ^ 3) ≤ (c * q) ^ 3 * (n + 1) := by
    calc
      _ = c * (q : ℝ) ^ 3 * n := by ring
      _ ≤ (c ^ 3 * (q : ℝ) ^ 3) * (n + 1) := by gcongr; linarith
      _ = _ := by rw [mul_pow c (q : ℝ) 3]
  have hnonlin : c * (n * (q : ℝ) ^ 3 / 2 ^ n) < 1 := by
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    exact hmon.trans_lt hcub
  dsimp only [c, r] at hlin hnonlin
  nlinarith only [h, hlin, hnonlin]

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
  calc
    (2 / 3 : ℝ) = ∑ σ, (Dsing n ℓ).mass σ * (2 / 3) := by
      rw [← Finset.sum_mul, (Dsing n ℓ).sum_mass, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro σ _
      rcases ((Dsing n ℓ).mass_nonneg σ).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left
          (hA _ _ (isWeldedTrees_of_mass_pos hn σ h)) h.le

end QuantumQueryProblems.WeldedTrees
