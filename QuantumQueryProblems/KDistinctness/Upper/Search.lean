import QuantumQueryProblems.KDistinctness.Upper.SearchProg
import QuantumQueryComplexity.Quantum.Relation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the search version

Finding `k` equal elements on the promise `KBounded k`, by deleting one of `k + 1` deterministic
parts at a time (formalization plan, "Search on the promise"; the program is `SearchProg.lean`):
keep an index set `I` on which the restriction is positive; while `|I| > k`, split `I` into `k + 1`
parts by rank modulo `k + 1`; the `k` equal elements miss one of them, so deleting some part keeps
the restriction positive; test the `k + 1` deletions in order with the promise decision algorithm of
`theorem_8_kBounded` on the restriction (`Realizes.reindex`), amplified to error `2^{−s_t}`,
`s_t = 2k + 2t + 4`, in round `t`; recurse on the first accepted one; when `|I| ≤ k`, return `I`
(a positive restriction to at most `k` indices is a set of `k` equal elements). Every branch
returns an output (the empty set on failure). Round `t` errs with probability at most
`(k+1) 2^{−s_t} ≤ 1/(3(t+1)(t+2))`, so the errors sum to at most `1/3`. While `|I| > k`, every
branch leaves at most `(1 − 1/(2(k+1)))|I|` elements, so the cost is a geometric sum, at most
`2^{16} · 40 (k+1)^3 C_k n^β ≤ C''_k n^β`; the compiled program is padded to exactly that budget.

    searchBudget k n = ⌈C''_k n^β⌉,    C''_k = searchConst k = 2^40 (k + 1)^4 C_k.

The specialization `search_uniqueKEqual` has exactly the success notion of the lower bound
`Lower.theorem_6_16_std` (inputs over `Z_q` with exactly one `k`-subset of equal elements, output
valid when it is such a subset); it needs no `q ≥ n²`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

/-- **The constant of the search algorithm**, `C''_k = 2^40 (k + 1)^4 C_k`. -/
noncomputable def searchConst (k : ℕ) : ℝ := 2 ^ 40 * (k + 1 : ℝ) ^ 4 * dualConst k

/-- **The query budget of the search algorithm**, `⌈C''_k n^β⌉`. -/
noncomputable def searchBudget (k n : ℕ) : ℕ := ⌈searchConst k * (n : ℝ) ^ beta k⌉₊

/-- **Search on the promise**: for `k ≥ 2`, every `n` and every finite alphabet, one algorithm on a
finite workspace outputs `k` equal elements with probability at least `2/3` on every positive input
where every value occurs at most `k` times, with `⌈C''_k n^β⌉` value queries. -/
theorem search_kBounded {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) σ (Finset (Fin n)) W),
      ∀ x : Fin n → σ, KBounded k x → kdFun k x = true →
        2 / 3 ≤ successProbOn A (searchBudget k n) id (KEqualSet k) x := by
  classical
  let p := searchProg (σ := σ) hk n 0 (univ : Finset (Fin n))
  have hβ0 : 0 ≤ beta k := (betaExp_pos hk).le
  -- The budget: `c g_0 n^β = 2621440 (k+1)^3 C_k n^β ≤ C''_k n^β`.
  have hbud : p.budget ≤ searchBudget k n := by
    have h := searchProg_budget (σ := σ) (n := n) hk n 0 univ
    rw [card_univ, Fintype.card_fin] at h
    have hconst : costFactor k * gPot k 0 ≤ searchConst k := by
      unfold costFactor gPot searchConst
      have hC : 0 ≤ dualConst k := by unfold dualConst; positivity
      have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h3 : ((k : ℝ) + 1) ^ 3 ≤ (k + 1) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
      push_cast
      have heq : 4 * ((k : ℝ) + 1) * (16384 * dualConst k) * (40 * (k + 1) ^ 2 + 8 * (k + 1) * 0)
          = 2621440 * ((k + 1) ^ 3 * dualConst k) := by ring
      rw [heq, mul_assoc]
      exact mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right h3 hC) (by positivity)
        (by norm_num)
    have hR : (p.budget : ℝ) ≤ searchConst k * (n : ℝ) ^ beta k :=
      h.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
    exact_mod_cast hR.trans (Nat.le_ceil _)
  obtain ⟨W, hW, hW', A, hA⟩ := p.realizes
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hbud
  refine ⟨CtrlWork (Fin n) W, inferInstance, inferInstance, padAlg A p.budget d,
    fun x hx hxp => ?_⟩
  rw [hd]
  unfold successProbOn
  rw [goodProb_eq_sum]
  have hprob : ∀ o, qProb (padAlg A p.budget d).readout
      ((padAlg A p.budget d).state (id x) (p.budget + d)) o = p.law x o := fun o => by
    rw [← QAlg.prob, padAlg_prob, hA]
  simp only [hprob]
  have hpos : PosOn k x univ := by
    obtain ⟨a, ha, hc⟩ := kdFun_eq_true_iff.mp hxp
    refine ⟨univ.image a, subset_univ _, ?_, fun i hi j hj => ?_⟩
    · rw [card_image_of_injective _ ha, card_univ, Fintype.card_fin]
    · obtain ⟨l, -, rfl⟩ := mem_image.mp hi
      obtain ⟨l', -, rfl⟩ := mem_image.mp hj
      exact hc l l'
  have hbad := searchProg_bad hk hx n 0 univ hpos (by rw [card_univ, Fintype.card_fin]; omega)
  unfold badMass at hbad
  have hsum := Prog.sum_law x p
  have hsplit : ∑ o, (if KEqualSet k x o then p.law x o else 0)
      + ∑ o, (if KEqualSet k x o then 0 else p.law x o) = 1 := by
    rw [← sum_add_distrib, ← hsum]
    exact sum_congr rfl fun o _ => by split_ifs <;> simp
  norm_num at hbad
  linarith

/-- **Search for the unique `k`-subset over `Z_q`**: for `k ≥ 2`, every `n` and every `q ≥ 1`, one
algorithm finds the `k`-subset of equal elements with probability at least `2/3` on every input
with exactly one such subset, with `⌈C''_k n^β⌉` value queries. -/
theorem search_uniqueKEqual {k : ℕ} (hk : 2 ≤ k) (n q : ℕ) [NeZero q] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, Lower.IsUniqueKEqual k x →
        2 / 3 ≤ successProbOn A (searchBudget k n) id (Lower.IsKEqual k) x := by
  obtain ⟨W, hW, hW', A, hA⟩ := search_kBounded hk n (ZMod q)
  refine ⟨W, hW, hW', A, fun x hx => ?_⟩
  have h := hA x (IsUniqueKEqual.kBounded (by omega) hx) (IsUniqueKEqual.kdFun_eq_true hx)
  refine h.trans (le_of_eq ?_)
  unfold successProbOn
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  refine sum_congr rfl fun h _ => ?_
  by_cases hg : KEqualSet k x (A.readout h)
  · rw [ite_eq_left hg, ite_eq_left ((isKEqual_iff x _).mpr hg)]
  · rw [ite_eq_right hg, ite_eq_right fun h' => hg ((isKEqual_iff x _).mp h')]

end QuantumQueryProblems.KDistinctness.Upper
