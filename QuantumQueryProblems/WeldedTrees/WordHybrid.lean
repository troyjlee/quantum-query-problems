import QuantumQueryProblems.WeldedTrees.WordOracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The hybrid argument for word-XOR queries, averaged over a coupling

[BBBV97]; [WT26, proof of Lemma 4.13]. Let `π` be a coupling of two distributions on inputs:
its first coordinate `ω` has law `ρ` and its second `ω'` has law `ρ'` (`IsCoupling π ρ ρ'`).
Suppose that for every `ω'` and every query `i`, the inputs `read ω` and `read ω'` disagree at `i`
with probability at most `ε` *conditioned on `ω'`*. Then the states after `q` word-XOR queries
are close on average, and the probability of an acceptance event under `ρ'` is at most twice
the probability of the same event under `ρ`, plus `8 q² ε`.

**The conditioning direction.** The hybrid argument writes `ψ_q(ω') − ψ_q(ω)` as a sum, over the
queries `j < q`, of a unitary applied to `(O_ω' − O_ω) ψ_j(ω')`, where `ψ_j(ω')` is the state of
the run on `ω'` before query `j + 1`. That state may depend on `ω'` in any way, so the
disagreement must be small at every query for every fixed `ω'`; an average over `ω'` would not
suffice. The hypothesis is therefore conditioned on the second coordinate, the distribution
whose acceptance probability is bounded. It is stated without division, as
`∑_ω π(ω, ω') [read ω i ≠ read ω' i] ≤ ε ρ'(ω')`, so it needs no positivity side condition.
The sign `0 ≤ ε` is a separate hypothesis: for an empty query type the disagreement hypothesis
is vacuous, and the conclusions would fail for negative `ε`.

**Acceptance.** The acceptance event `Acc` is a predicate on outputs that does not depend on the
input, so the bound compares one event under two input distributions. A success relation that
depends on the input, such as "the output is a path in the hidden graph", is transferred
through a verifier: an algorithm that checks its output with further queries and then accepts
or rejects ([WT26, Algorithm 3.9 and Section 4.5]).

**The constants.** For inputs `x`, `x'` and a state `φ`,
`‖(O_x − O_x')φ‖² ≤ 4 ∑_{i : x i ≠ x' i} ‖Π_i φ‖²`, where `Π_i` projects onto query index `i`.
Cauchy–Schwarz over the `q` hybrid steps gives the factor `q²`, and
`‖Πψ'‖² ≤ 2‖Πψ‖² + 2‖ψ − ψ'‖²` gives the factor `2`.

This file is generic: it says nothing about welded trees. It belongs with the word-oracle
prototype (`WordOracle.lean`) that milestone P1 of `docs/welded-trees/FORMALIZATION_PLAN.md`
moves to the library.

## Main definitions

* `IsCoupling π ρ ρ'`: `π` is a distribution on pairs with marginals `ρ` and `ρ'`.

## Main statements

* `sum_mass_qNormSq_wordState_sub_le`: `E_π ‖ψ_q(ω) − ψ_q(ω')‖² ≤ 4 q² ε`.
* `avgWordSuccessProb_le_of_coupling`: `p_ρ'(Acc) ≤ 2 p_ρ(Acc) + 8 q² ε`.
-/

namespace QuantumQueryProblems.WeldedTrees

open Matrix QuantumQueryComplexity

variable {ι κ W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype W] [DecidableEq W] {O Ω : Type} [Fintype Ω]

/-- **A coupling** of `ρ` and `ρ'`: a distribution on pairs whose first marginal is `ρ` and whose
second marginal is `ρ'`. -/
def IsCoupling (π : FinDist (Ω × Ω)) (ρ ρ' : FinDist Ω) : Prop :=
  (∀ ω, ∑ ω', π.mass (ω, ω') = ρ.mass ω) ∧ ∀ ω', ∑ ω, π.mass (ω, ω') = ρ'.mass ω'

section HybridProof
/-- `|a − b|² ≤ 2|a|² + 2|b|²`. -/
private lemma hy_normSq_sub_le (a b : ℂ) :
    Complex.normSq (a - b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
  have h1 := Complex.normSq_add a b
  have h2 := Complex.normSq_sub a b
  linarith [Complex.normSq_nonneg (a + b)]

/-- The state after `t` word-XOR queries is a unit vector. -/
private lemma hy_wordState_isQState (A : QAlg ι (Hot κ) O W) (x : ι → Hot κ) (t : ℕ) :
    IsQState (wordState A x t) := by
  induction t with
  | zero => exact IsQState.mulVec (A.step_unitary 0) A.init_isQState
  | succ t ih =>
      exact IsQState.mulVec (A.step_unitary (t + 1))
        (IsQState.mulVec (wordOracleMat_mem_unitaryGroup x) ih)

/-- The word-XOR oracle acts on amplitudes by precomposition with `wordOracleMap`. -/
private lemma hy_wordOracleMat_mulVec_apply (x : ι → Hot κ) (φ : QBasis ι (Hot κ) W → ℂ)
    (b : QBasis ι (Hot κ) W) : (wordOracleMat x *ᵥ φ) b = φ (wordOracleMap x b) := by
  rw [wordOracleMat, qPerm_mulVec_apply]
  rfl

/-- The word-XOR oracle does not change the query index. -/
private lemma hy_wordOracleMap_fst (x : ι → Hot κ) (b : QBasis ι (Hot κ) W) :
    (wordOracleMap x b).1 = b.1 := by
  rcases b with ⟨_ | i, t, w⟩ <;> rfl

/-- The squared mass of `φ` on the basis states with query index `some i`. -/
private noncomputable def hy_mass (φ : QBasis ι (Hot κ) W → ℂ) (i : ι) : ℝ :=
  ∑ b, if b.1 = some i then Complex.normSq (φ b) else 0

/-- The mass at a query index is nonnegative. -/
private lemma hy_mass_nonneg (φ : QBasis ι (Hot κ) W → ℂ) (i : ι) : 0 ≤ hy_mass φ i :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (Complex.normSq_nonneg _) le_rfl

/-- The masses at the query indices sum to at most the squared norm. -/
private lemma hy_sum_mass_le (φ : QBasis ι (Hot κ) W → ℂ) :
    ∑ i, hy_mass φ i ≤ qNormSq φ := by
  unfold hy_mass
  rw [Finset.sum_comm, qNormSq_def]
  refine Finset.sum_le_sum fun b _ => ?_
  rcases b with ⟨_ | j, t, w⟩
  · simp [Complex.normSq_nonneg]
  · simp

/-- Reindexing the mass at `i` along the word-XOR oracle. -/
private lemma hy_sum_reindex (x : ι → Hot κ) (φ : QBasis ι (Hot κ) W → ℂ) (i : ι) :
    ∑ b : QBasis ι (Hot κ) W,
      (if b.1 = some i then Complex.normSq (φ (wordOracleMap x b)) else 0) = hy_mass φ i := by
  rw [hy_mass]
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (Equiv.sum_comp (wordOraclePerm (W := W) x)
    (fun b => if b.1 = some i then Complex.normSq (φ b) else 0))
  simp only [wordOraclePerm, Function.Involutive.coe_toPerm, hy_wordOracleMap_fst]

/-- **The oracle difference** `‖(O_x − O_x')φ‖² ≤ 4 ∑_{i : x i ≠ x' i} ‖Π_i φ‖²`. -/
private lemma hy_qNormSq_oracle_sub_le (x x' : ι → Hot κ) (φ : QBasis ι (Hot κ) W → ℂ) :
    qNormSq (wordOracleMat x *ᵥ φ - wordOracleMat x' *ᵥ φ) ≤
      4 * ∑ i, if x i = x' i then 0 else hy_mass φ i := by
  have hpt : ∀ b : QBasis ι (Hot κ) W,
      Complex.normSq (φ (wordOracleMap x b) - φ (wordOracleMap x' b)) ≤
        ∑ i, if x i = x' i then 0 else
          2 * ((if b.1 = some i then Complex.normSq (φ (wordOracleMap x b)) else 0) +
            (if b.1 = some i then Complex.normSq (φ (wordOracleMap x' b)) else 0)) := by
    rintro ⟨_ | j, t, w⟩
    · simp [wordOracleMap]
    · by_cases hj : x j = x' j
      · have hz : φ (wordOracleMap x (some j, t, w)) - φ (wordOracleMap x' (some j, t, w)) = 0 := by
          simp [wordOracleMap, hj]
        rw [hz, Complex.normSq_zero]
        exact Finset.sum_nonneg fun _ _ => ite_nonneg le_rfl (mul_nonneg zero_le_two
          (add_nonneg (ite_nonneg (Complex.normSq_nonneg _) le_rfl)
            (ite_nonneg (Complex.normSq_nonneg _) le_rfl)))
      · rw [Finset.sum_eq_single j]
        · simp only [hj, ↓reduceIte]
          have := hy_normSq_sub_le (φ (wordOracleMap x (some j, t, w)))
            (φ (wordOracleMap x' (some j, t, w)))
          linarith
        · intro i _ hij
          have : ¬ (some j = some i) := fun h => hij (Option.some_injective _ h).symm
          simp [this]
        · simp
  have hlhs : qNormSq (wordOracleMat x *ᵥ φ - wordOracleMat x' *ᵥ φ) =
      ∑ b, Complex.normSq (φ (wordOracleMap x b) - φ (wordOracleMap x' b)) := by
    rw [qNormSq_def]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.sub_apply, hy_wordOracleMat_mulVec_apply, hy_wordOracleMat_mulVec_apply]
  rw [hlhs]
  refine (Finset.sum_le_sum fun b _ => hpt b).trans_eq ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x i = x' i
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hy_sum_reindex, hy_sum_reindex]
    ring

/-- **One hybrid step at a time**: `‖ψ_t(x) − ψ_t(x')‖ ≤ ∑_{j<t} ‖(O_x − O_x') ψ_j(x')‖`. -/
private lemma hy_sqrt_qNormSq_wordState_sub_le (A : QAlg ι (Hot κ) O W) (x x' : ι → Hot κ)
    (t : ℕ) :
    Real.sqrt (qNormSq (wordState A x t - wordState A x' t)) ≤
      ∑ j ∈ Finset.range t, Real.sqrt (qNormSq
        (wordOracleMat x *ᵥ wordState A x' j - wordOracleMat x' *ᵥ wordState A x' j)) := by
  induction t with
  | zero => simp [wordState]
  | succ t ih =>
      rw [Finset.sum_range_succ]
      have key : wordState A x (t + 1) - wordState A x' (t + 1) =
          A.step (t + 1) *ᵥ (wordOracleMat x *ᵥ (wordState A x t - wordState A x' t) +
            (wordOracleMat x *ᵥ wordState A x' t - wordOracleMat x' *ᵥ wordState A x' t)) := by
        simp only [wordState, Matrix.mulVec_add, Matrix.mulVec_sub]
        abel
      rw [key, qNormSq_mulVec (A.step_unitary _)]
      refine (sqrt_qNormSq_add_le _ _).trans ?_
      rw [qNormSq_mulVec (wordOracleMat_mem_unitaryGroup x)]
      linarith

/-- **The hybrid bound for two fixed inputs**, after Cauchy–Schwarz over the `t` steps. -/
private lemma hy_qNormSq_wordState_sub_le (A : QAlg ι (Hot κ) O W) (x x' : ι → Hot κ)
    (t : ℕ) :
    qNormSq (wordState A x t - wordState A x' t) ≤
      4 * t * ∑ j ∈ Finset.range t,
        ∑ i, if x i = x' i then 0 else hy_mass (wordState A x' j) i := by
  have h1 := hy_sqrt_qNormSq_wordState_sub_le A x x' t
  calc qNormSq (wordState A x t - wordState A x' t)
      = Real.sqrt (qNormSq (wordState A x t - wordState A x' t)) ^ 2 :=
        (Real.sq_sqrt (qNormSq_nonneg _)).symm
    _ ≤ (∑ j ∈ Finset.range t, Real.sqrt (qNormSq
          (wordOracleMat x *ᵥ wordState A x' j - wordOracleMat x' *ᵥ wordState A x' j))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ ≤ (Finset.range t).card * ∑ j ∈ Finset.range t, Real.sqrt (qNormSq
          (wordOracleMat x *ᵥ wordState A x' j - wordOracleMat x' *ᵥ wordState A x' j)) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t) (fun _ => (1 : ℝ))
          (fun j => Real.sqrt (qNormSq
            (wordOracleMat x *ᵥ wordState A x' j - wordOracleMat x' *ᵥ wordState A x' j)))
        simpa using hcs
    _ = t * ∑ j ∈ Finset.range t, qNormSq
          (wordOracleMat x *ᵥ wordState A x' j - wordOracleMat x' *ᵥ wordState A x' j) := by
        rw [Finset.card_range]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (qNormSq_nonneg _)
    _ ≤ t * ∑ j ∈ Finset.range t,
          4 * ∑ i, if x i = x' i then 0 else hy_mass (wordState A x' j) i := by
        gcongr with j _
        exact hy_qNormSq_oracle_sub_le x x' _
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

/-- **The averaged hybrid bound** [BBBV97]: if, conditioned on the second coordinate, the inputs
of a coupling disagree at each query with probability at most `ε`, then the states after `q`
word-XOR queries are at mean squared distance at most `4 q² ε`. -/
private theorem hy_sum_mass_qNormSq_wordState_sub_le {π : FinDist (Ω × Ω)} {ρ ρ' : FinDist Ω}
    (_hπ : IsCoupling π ρ ρ') (read : Ω → ι → Hot κ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ ω' i, ∑ ω, (if read ω i = read ω' i then 0 else π.mass (ω, ω')) ≤ ε * ρ'.mass ω')
    (A : QAlg ι (Hot κ) O W) (q : ℕ) :
    ∑ p, π.mass p * qNormSq (wordState A (read p.1) q - wordState A (read p.2) q) ≤
      4 * (q : ℝ) ^ 2 * ε := by
  have hS : ∀ j, ∑ p : Ω × Ω, π.mass p * ∑ i, (if read p.1 i = read p.2 i then 0 else
      hy_mass (wordState A (read p.2) j) i) ≤ ε := by
    intro j
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ ω', ∑ ω, π.mass (ω, ω') * ∑ i, (if read ω i = read ω' i then 0 else
          hy_mass (wordState A (read ω') j) i)
        = ∑ ω', ∑ i, (∑ ω, if read ω i = read ω' i then 0 else π.mass (ω, ω')) *
            hy_mass (wordState A (read ω') j) i := by
          refine Finset.sum_congr rfl fun ω' _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ ω', ∑ i, ε * ρ'.mass ω' * hy_mass (wordState A (read ω') j) i := by
          gcongr with ω' _ i _
          · exact hy_mass_nonneg _ _
          · exact hε ω' i
      _ ≤ ∑ ω', ε * ρ'.mass ω' * qNormSq (wordState A (read ω') j) := by
          gcongr with ω' _
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hy_sum_mass_le _)
            (mul_nonneg hε0 (ρ'.mass_nonneg ω'))
      _ = ε := by
          simp_rw [show ∀ ω', qNormSq (wordState A (read ω') j) = 1 from
            fun ω' => hy_wordState_isQState A (read ω') j]
          rw [← Finset.sum_mul, ← Finset.mul_sum, ρ'.sum_mass]
          ring
  calc ∑ p, π.mass p * qNormSq (wordState A (read p.1) q - wordState A (read p.2) q)
      ≤ ∑ p : Ω × Ω, π.mass p * (4 * q * ∑ j ∈ Finset.range q, ∑ i,
          (if read p.1 i = read p.2 i then 0 else hy_mass (wordState A (read p.2) j) i)) := by
        gcongr with p _
        · exact π.mass_nonneg p
        · exact hy_qNormSq_wordState_sub_le A _ _ q
    _ = 4 * q * ∑ j ∈ Finset.range q, ∑ p : Ω × Ω, π.mass p * ∑ i,
          (if read p.1 i = read p.2 i then 0 else hy_mass (wordState A (read p.2) j) i) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 4 * q * ∑ _j ∈ Finset.range q, ε := by
        gcongr with j _
        exact hS j
    _ = 4 * (q : ℝ) ^ 2 * ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- On an event, `‖Πψ'‖² ≤ 2‖Πψ‖² + 2‖ψ − ψ'‖²`. -/
private lemma hy_goodProb_le {H : Type} [Fintype H] [DecidableEq H] (rd : H → O) (G : O → Prop)
    [DecidablePred G] (ψ ψ' : H → ℂ) :
    goodProb rd G ψ' ≤ 2 * goodProb rd G ψ + 2 * qNormSq (ψ - ψ') := by
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite, qNormSq_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h _ => ?_
  have h1 := hy_normSq_sub_le (ψ h) (ψ h - ψ' h)
  rw [sub_sub_cancel] at h1
  have h2 := Complex.normSq_nonneg (ψ h - ψ' h)
  rw [Pi.sub_apply]
  split_ifs
  · exact h1
  · linarith

/-- **Acceptance transfers along the coupling**: under the hypothesis of
`sum_mass_qNormSq_wordState_sub_le`, the probability that the output satisfies an
input-independent acceptance predicate `Acc` is, under `ρ'`, at most twice that under `ρ` plus
`8 q² ε`. -/
private theorem hy_avgWordSuccessProb_le_of_coupling {π : FinDist (Ω × Ω)} {ρ ρ' : FinDist Ω}
    (hπ : IsCoupling π ρ ρ') (read : Ω → ι → Hot κ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ ω' i, ∑ ω, (if read ω i = read ω' i then 0 else π.mass (ω, ω')) ≤ ε * ρ'.mass ω')
    (A : QAlg ι (Hot κ) O W) (q : ℕ) (Acc : O → Prop) [DecidablePred Acc] :
    avgWordSuccessProb ρ' A q read (fun _ => Acc) ≤
      2 * avgWordSuccessProb ρ A q read (fun _ => Acc) + 8 * (q : ℝ) ^ 2 * ε := by
  have h1 : avgWordSuccessProb ρ' A q read (fun _ => Acc) =
      ∑ p : Ω × Ω, π.mass p * goodProb A.readout Acc (wordState A (read p.2) q) := by
    rw [avgWordSuccessProb, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [← hπ.2 ω', Finset.sum_mul]
    rfl
  have h2 : avgWordSuccessProb ρ A q read (fun _ => Acc) =
      ∑ p : Ω × Ω, π.mass p * goodProb A.readout Acc (wordState A (read p.1) q) := by
    rw [avgWordSuccessProb, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hπ.1 ω, Finset.sum_mul]
    rfl
  have h3 := hy_sum_mass_qNormSq_wordState_sub_le hπ read hε0 hε A q
  rw [h1, h2]
  calc ∑ p : Ω × Ω, π.mass p * goodProb A.readout Acc (wordState A (read p.2) q)
      ≤ ∑ p : Ω × Ω, π.mass p * (2 * goodProb A.readout Acc (wordState A (read p.1) q) +
          2 * qNormSq (wordState A (read p.1) q - wordState A (read p.2) q)) := by
        gcongr with p _
        · exact π.mass_nonneg p
        · exact hy_goodProb_le _ _ _ _
    _ = 2 * ∑ p : Ω × Ω, π.mass p * goodProb A.readout Acc (wordState A (read p.1) q) +
          2 * ∑ p : Ω × Ω, π.mass p *
            qNormSq (wordState A (read p.1) q - wordState A (read p.2) q) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ _ := by linarith

end HybridProof

/-- **The averaged hybrid bound** [BBBV97]: if, conditioned on the second coordinate, the inputs
of a coupling disagree at each query with probability at most `ε`, then the states after `q`
word-XOR queries are at mean squared distance at most `4 q² ε`. -/
theorem sum_mass_qNormSq_wordState_sub_le {π : FinDist (Ω × Ω)} {ρ ρ' : FinDist Ω}
    (hπ : IsCoupling π ρ ρ') (read : Ω → ι → Hot κ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ ω' i, ∑ ω, (if read ω i = read ω' i then 0 else π.mass (ω, ω')) ≤ ε * ρ'.mass ω')
    (A : QAlg ι (Hot κ) O W) (q : ℕ) :
    ∑ p, π.mass p * qNormSq (wordState A (read p.1) q - wordState A (read p.2) q) ≤
      4 * (q : ℝ) ^ 2 * ε := by
  exact hy_sum_mass_qNormSq_wordState_sub_le hπ read hε0 hε A q

/-- **Acceptance transfers along the coupling**: under the hypothesis of
`sum_mass_qNormSq_wordState_sub_le`, the probability that the output satisfies an
input-independent acceptance predicate `Acc` is, under `ρ'`, at most twice that under `ρ` plus
`8 q² ε`. -/
theorem avgWordSuccessProb_le_of_coupling {π : FinDist (Ω × Ω)} {ρ ρ' : FinDist Ω}
    (hπ : IsCoupling π ρ ρ') (read : Ω → ι → Hot κ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ ω' i, ∑ ω, (if read ω i = read ω' i then 0 else π.mass (ω, ω')) ≤ ε * ρ'.mass ω')
    (A : QAlg ι (Hot κ) O W) (q : ℕ) (Acc : O → Prop) [DecidablePred Acc] :
    avgWordSuccessProb ρ' A q read (fun _ => Acc) ≤
      2 * avgWordSuccessProb ρ A q read (fun _ => Acc) + 8 * (q : ℝ) ^ 2 * ε := by
  exact hy_avgWordSuccessProb_le_of_coupling hπ read hε0 hε A q Acc

end QuantumQueryProblems.WeldedTrees
