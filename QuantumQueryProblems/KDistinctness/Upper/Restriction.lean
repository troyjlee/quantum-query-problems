import QuantumQueryProblems.KDistinctness.Upper.TotalProg

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the total function (Theorem 8)

[Bel12, Theorem 8 and the opening of Section 5]: k-distinctness on `n` elements, with no promise,
has bounded-error quantum query complexity `O(n^β)`. The paper reduces to a unique `k`-tuple by
random restriction, after Ambainis, with an unproved (and false) constant `1/2`; any constant
suffices. The formal route (formalization plan, "The total function", with the constants
implemented in `Sampling.lean` and `TotalProg.lean`):

* `J = 2^{3k+5}` sweeps over the scales `p_i = 2^{−i}`, `0 ≤ i ≤ n`. At each scale a zero-query
  call samples `T ⊆ [n]` keeping every index independently with probability `p_i`; if `T` is
  nonempty and `|T| ≤ 8^{k+1} p_i n`, the promise decision algorithm (`theorem_8_kBounded`, through
  the KU4 test law) runs on `x|_T` at error `2^{−(4k+2i+6)}`; the program accepts at the first
  acceptance and rejects after the last sweep. No special case for `n < k`: such inputs are
  negative.
* A negative `x` has only negative `KBounded k` restrictions: false positives add up to at most
  `2^{−k} ≤ 1/4` (`totalProg_true_le`).
* A positive `x`: at the scale where `μ(p) = ∑_v C(c_v, k) p^k ∈ (2^{−k−1}, 1/2]`, the restriction
  is a positive `KBounded k` input with probability at least `½ 4^{−k} μ > 2^{−3k−2}` (an exact
  product formula for independent sampling across the classes of equal values), and the size cap
  fails with probability at most `8^{−k−1}` (Markov), so both hold with probability at least
  `2^{−3k−3}`; `J` fresh sweeps all reach their end with probability at most
  `(1 − 2^{−3k−4})^J ≤ 1/3` (`totalProg_false_le`).
* The cost is at most `2^{7k+30} C_k n^β ≤ C'_k n^β` (`totalProg_budget_le`); the program is
  compiled and padded to exactly `⌈C'_k n^β⌉` (`theorem_8_fin`).

    totalBudget k n = ⌈C'_k n^β⌉,    C'_k = totalConst k = 2^60 · 128^k · C_k.

The index type is any finite type: the algorithm on `Fin n` is moved along an enumeration
`ι ≃ Fin n` (`Realizes.reindex`; `kdFun` is invariant under reindexing, `kdFun_comp_equiv`).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

/-- **The constant of the total-function algorithm**, `C'_k = 2^60 · 128^k · C_k`. -/
noncomputable def totalConst (k : ℕ) : ℝ := 2 ^ 60 * 128 ^ k * dualConst k

/-- **The query budget of the total-function algorithm**, `⌈C'_k n^β⌉`. -/
noncomputable def totalBudget (k n : ℕ) : ℕ := ⌈totalConst k * (n : ℝ) ^ beta k⌉₊

/-- **Theorem 8 on `Fin n`**: one algorithm decides k-distinctness with error at most `1/3` on
every input, with exactly `⌈C'_k n^β⌉` value queries. -/
theorem theorem_8_fin {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) σ Bool W),
      ComputesWithErrorOn A (totalBudget k n) (id : (Fin n → σ) → Fin n → σ) (kdFun k)
        (1 / 3) := by
  let p := totalProg (n := n) (σ := σ) hk (numSweeps k)
  have hbud : p.budget ≤ totalBudget k n := by
    have h : (p.budget : ℝ) ≤ totalConst k * (n : ℝ) ^ beta k := by
      unfold totalConst
      exact totalProg_budget_le (n := n) (σ := σ) hk
    exact_mod_cast h.trans (Nat.le_ceil _)
  obtain ⟨W, hW, hW', A, hA⟩ := p.realizes
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hbud
  refine ⟨CtrlWork (Fin n) W, inferInstance, inferInstance, padAlg A p.budget d, fun x => ?_⟩
  rw [hd, padAlg_prob, hA]
  have := totalProg_correct (n := n) (σ := σ) hk x
  linarith

/-- `kdFun` is invariant under reindexing by an equivalence. -/
theorem kdFun_comp_equiv {k : ℕ} {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [DecidableEq σ] (x : ι → σ) (e : κ ≃ ι) : kdFun k (x ∘ e) = kdFun k x := by
  have h : kdFun k (x ∘ e) = true ↔ kdFun k x = true := by
    rw [kdFun_eq_true_iff, kdFun_eq_true_iff]
    constructor
    · rintro ⟨a, ha, hc⟩
      exact ⟨e ∘ a, e.injective.comp ha, fun i j => hc i j⟩
    · rintro ⟨a, ha, hc⟩
      refine ⟨e.symm ∘ a, e.symm.injective.comp ha, fun i j => ?_⟩
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      exact hc i j
  by_cases hx : kdFun k x = true
  · rw [hx]; exact h.mpr hx
  · have h' : kdFun k (x ∘ e) ≠ true := fun h' => hx (h.mp h')
    simp only [Bool.not_eq_true] at hx h'
    rw [hx, h']

/-- **Theorem 8** [Bel12]: for `k ≥ 2`, every finite index type with `n` elements and every finite
alphabet, one algorithm on a finite workspace decides k-distinctness with error at most `1/3` on
every input, with `⌈C'_k n^β⌉` value queries. -/
theorem theorem_8 {k : ℕ} (hk : 2 ≤ k) (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ Bool W),
      ComputesWithErrorOn A (totalBudget k (Fintype.card ι)) (id : (ι → σ) → ι → σ) (kdFun k)
        (1 / 3) := by
  -- The algorithm on `Fin n`, moved to `ι` along an enumeration.
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_8_fin hk (Fintype.card ι) σ
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hR : Realizes (id : (Fin (Fintype.card ι) → σ) → Fin (Fintype.card ι) → σ)
      (totalBudget k (Fintype.card ι)) fun y o => A.prob y (totalBudget k (Fintype.card ι)) o :=
    ⟨W, hW, hW', A, fun _ _ => rfl⟩
  obtain ⟨W', hW1, hW2, A', hA'⟩ := hR.reindex (ι := ι) e.symm
  refine ⟨W', hW1, hW2, A', fun x => ?_⟩
  have h1 := hA (x ∘ e.symm)
  rw [kdFun_comp_equiv x e.symm] at h1
  rw [hA' x (kdFun k x)]
  exact h1

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **Theorem 8** [Bel12], query complexity: `Q_{1/3}(kdFun k) ≤ ⌈C'_k n^β⌉`. -/
theorem theorem_8_boundedErrorQQuery {k : ℕ} (hk : 2 ≤ k) :
    boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) ≤ totalBudget k (Fintype.card ι) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_8 hk ι σ
  exact qQueryOn_le hA

/-- **Theorem 8** [Bel12], query complexity with the ceiling absorbed: for `n ≥ 1`,
`Q_{1/3}(kdFun k) ≤ 2 C'_k n^β`. -/
theorem theorem_8_real {k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ Fintype.card ι) :
    (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ)
      ≤ 2 * totalConst k * (Fintype.card ι : ℝ) ^ beta k := by
  have hb := theorem_8_boundedErrorQQuery (ι := ι) (σ := σ) hk
  have hC : 1 ≤ totalConst k := by
    unfold totalConst dualConst
    have h1 : (1 : ℝ) ≤ (4 * k : ℝ) ^ (4 * k ^ 2) :=
      one_le_pow₀ (by nlinarith [show (2 : ℝ) ≤ k from by exact_mod_cast hk])
    have h2 : (1 : ℝ) ≤ 128 ^ k := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ 2 ^ 60 := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h3 h2 (by norm_num) (by positivity)) h1 (by norm_num)
          (by positivity)
  have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ beta k :=
    Real.one_le_rpow (by exact_mod_cast hn) (betaExp_pos hk).le
  set y := totalConst k * (Fintype.card ι : ℝ) ^ beta k with hy
  have hy1 : 1 ≤ y := by nlinarith
  have hceil : (totalBudget k (Fintype.card ι) : ℝ) ≤ 2 * y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    change ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y
    linarith
  calc (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ)
      ≤ totalBudget k (Fintype.card ι) := by exact_mod_cast hb
    _ ≤ 2 * y := hceil
    _ = 2 * totalConst k * (Fintype.card ι : ℝ) ^ beta k := by rw [hy]; ring

end QuantumQueryProblems.KDistinctness.Upper
