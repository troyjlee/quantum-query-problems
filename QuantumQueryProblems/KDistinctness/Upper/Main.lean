import QuantumQueryProblems.KDistinctness.Upper.CostBound
import QuantumQueryComplexity.Promise.HasDual
import QuantumQueryComplexity.Quantum.UniformHasDual
import QuantumQueryComplexity.Quantum.DualAlgorithm
import QuantumQueryComplexity.HasDual

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the promise dual and the promise decision algorithm

[Bel12, Theorem 8, Section 6]. On the promise `KBounded k` (every value at most `k` times),
k-distinctness on `n` elements over any finite alphabet has a dual adversary solution of cost at
most `C_k n^β` (`hasDualOn_kBounded`), hence one algorithm with `⌊8192(1 + C_k n^β)⌋` value
queries and error at most `1/16` (`theorem_8_kBounded`), where

    β = β_k = (3·2^{k−2} − 1)/(2^k − 1),    C_k = dualConst k = (4k)^{4k²}.

**Constant.** The constant is explicit and generous. The proof uses the capped parameters
`r_i = min(⌈n^{ρ_i}⌉, ⌊n/B⌋)` with the threshold `B = thresh k = 4k(Λ + 1)`, `Λ` the number of
labels (the plan's outline had `B = 4k ∑_i L_i = 4kΛ`), and the restriction of the cost-`2n` dual
below `B`. The stage bounds add up to `stageConst k ≤ 2^{2k²+5k+2} k^{k²+3k+1} ≤ (4k)^{4k²}`
(`stageConst_le`), and `2B ≤ (4k)^{4k²}`. `(4k)^{4k²}` is `2^{O(k² log k)}`, as the plan requires
(the stage-II branch count is already `2^{Θ(k²)}`). The bound holds for every `n`, including
`n < B` and `n = 0`.

**Proof** (milestone KU3). For `n < B = thresh k` the library's cost-`2n` dual of any function,
restricted to the promise, costs `2n ≤ 2B n^β ≤ C_k n^β`. For `n ≥ B` the arc system of
`Construction.lean` with the parts `r_i = rPar k n i` and the weights
`powWeights n (eExp k) (fExp k)` is feasible by `feasible` (KU2), and every input of the promise
has cost at most `stageConst k · n^β ≤ C_k n^β` (`CostBound.lean`, `Parameters.lean`); the library's
`ArcSystem.hasDualOn` turns it into the dual. The algorithm is `exists_alg_of_hasDualOn`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

/-- **The exponent** `β_k = (3·2^{k−2} − 1)/(2^k − 1)`, in the form of the lower bound
`Lower.theorem_6_16_std`. -/
noncomputable def beta (k : ℕ) : ℝ := (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)

/-- **The constant of the promise dual**, `C_k = (4k)^{4k²}`. -/
noncomputable def dualConst (k : ℕ) : ℝ := (4 * k : ℝ) ^ (4 * k ^ 2)

/-- **The query budget of the promise decision algorithm**, `⌊8192 (1 + C_k n^β)⌋`. -/
noncomputable def promiseBudget (k n : ℕ) : ℕ :=
  ⌊8192 * (1 + dualConst k * (n : ℝ) ^ beta k)⌋₊

/-- **The promise dual** [Bel12, Section 6]: for `k ≥ 2`, every `n` and every finite alphabet,
k-distinctness on the inputs where every value occurs at most `k` times has a dual adversary
solution of cost at most `C_k n^β`. -/
theorem hasDualOn_kBounded {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    HasDualOn (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ)
      (fun x => kdFun k x.1) (dualConst k * (n : ℝ) ^ beta k) := by
  have hβ : beta k = betaExp k := rfl
  have hC := stageConst_le hk
  have hCR : (stageConst k : ℝ) ≤ dualConst k := by unfold dualConst; exact_mod_cast hC.1
  by_cases hn : thresh k ≤ n
  · -- The arc system of the construction.
    obtain ⟨-, hr, -, hn1⟩ := rPar_conditions hk hn
    let S : ArcSystem (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ)
        (fun x => kdFun k x.1) (Arc n k) (Fin n → Option (Option σ)) (Fin 2) :=
      ⟨Arc.load, fun e x => state x.1 e,
        fun e x => amp k (rPar k n) (powWeights n (eExp k) (fExp k)) x.1 e⟩
    have hfeas : S.Feasible := fun x y hx hy =>
      feasible hk (rPar k n) hr _ (powWeights_pos hn1 _ _) x.2 hx hy
    refine (S.hasDualOn hfeas (b := stageConst k * (n : ℝ) ^ betaExp k) fun x => ?_).mono ?_
    · cases hx : kdFun k x.1
      · exact cost_le_stageConst_neg hk hn x.2 hx
      · exact cost_le_stageConst_pos hk hn x.2 hx
    · rw [hβ]
      exact mul_le_mul_of_nonneg_right hCR (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · -- Small `n`: the cost-`2n` dual of any function, restricted to the promise.
    push Not at hn
    refine ((hasDual_two_mul_card (kdFun (ι := Fin n) (σ := σ) k)).restrictToOn
      Subtype.val).mono ?_
    rw [Fintype.card_fin]
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp only [Nat.cast_zero, mul_zero]
      exact mul_nonneg (by unfold dualConst; positivity) (Real.rpow_nonneg le_rfl _)
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hb0 : 0 ≤ betaExp k := (betaExp_pos hk).le
      have hb1 := betaExp_le_one hk
      have hB1 : (1 : ℝ) ≤ thresh k := by exact_mod_cast thresh_pos (by omega : 1 ≤ k)
      have hnB : (n : ℝ) ≤ thresh k := by exact_mod_cast hn.le
      have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - betaExp k) * (n : ℝ) ^ betaExp k := by
        rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one]
      have h1 : (n : ℝ) ^ (1 - betaExp k) ≤ thresh k :=
        calc (n : ℝ) ^ (1 - betaExp k) ≤ (thresh k : ℝ) ^ (1 - betaExp k) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hnB (by linarith)
          _ ≤ (thresh k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
          _ = thresh k := Real.rpow_one _
      have h2B : (2 * thresh k : ℝ) ≤ dualConst k := by unfold dualConst; exact_mod_cast hC.2
      rw [hβ]
      calc 2 * (n : ℝ) = 2 * ((n : ℝ) ^ (1 - betaExp k) * (n : ℝ) ^ betaExp k) := by
            rw [← hsplit]
        _ ≤ 2 * (thresh k * (n : ℝ) ^ betaExp k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity))
              (by norm_num)
        _ = (2 * thresh k : ℝ) * (n : ℝ) ^ betaExp k := by ring
        _ ≤ dualConst k * (n : ℝ) ^ betaExp k :=
            mul_le_mul_of_nonneg_right h2B (by positivity)

/-- **Theorem 8 on the promise** [Bel12]: one algorithm on a finite workspace, chosen before the
input, decides k-distinctness with error at most `1/16` on every input where every value occurs at
most `k` times, with `⌊8192 (1 + C_k n^β)⌋` value queries. -/
theorem theorem_8_kBounded {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ]
    [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) σ Bool W),
      ComputesWithErrorOn A (promiseBudget k n)
        (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ) (fun x => kdFun k x.1)
        (1 / 16) :=
  exists_alg_of_hasDualOn (hasDualOn_kBounded hk n σ)
    (mul_nonneg (by unfold dualConst; positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- **Theorem 8 on the promise**, query complexity at error `1/3`:
`Q_{1/3} ≤ 8192 (1 + C_k n^β)`. -/
theorem qQueryOn_kBounded_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ]
    [DecidableEq σ] :
    (qQueryOn (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ)
        (fun x => kdFun k x.1) (1 / 3) : ℝ)
      ≤ 8192 * (1 + dualConst k * (n : ℝ) ^ beta k) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_8_kBounded hk n σ
  have hle := qQueryOn_le (hA.mono (by norm_num : (1 / 16 : ℝ) ≤ 1 / 3))
  have hc : 0 ≤ 8192 * (1 + dualConst k * (n : ℝ) ^ beta k) := by
    have : 0 ≤ dualConst k * (n : ℝ) ^ beta k :=
      mul_nonneg (by unfold dualConst; positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  calc (qQueryOn (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ)
        (fun x => kdFun k x.1) (1 / 3) : ℝ) ≤ promiseBudget k n := by exact_mod_cast hle
    _ ≤ _ := Nat.floor_le hc

end QuantumQueryProblems.KDistinctness.Upper
