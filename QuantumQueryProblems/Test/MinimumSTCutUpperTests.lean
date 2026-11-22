import QuantumQueryProblems.MinimumSTCut.Upper.DenseBounds

/-! Signature and boundary-case checks for the weighted terminal-cut upper bound. -/
namespace QuantumQueryProblems.Test.MinimumSTCutUpper

open QuantumQueryComplexity MinimumCut MinimumSTCut MinimumSTCut.Upper

open scoped Classical in
example {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) (dec : C → ℚ) (s t : Fin n) (hst : s ≠ t)
    (m : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n),
        IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → Lower.HasWeightCap τ G →
        (2 / 3 : ℝ) ≤ ∑ o, if IsMinSTShore G s t o.1 ∧ decodeCutValue dec o.2 = stMinCut G s t
          then A.prob (arrayRead code G nb) (weightedSTQueryBudget n m τ) o else 0 := by
  obtain ⟨W, hW, hEq, A, hA⟩ := orderedOrUnorderedArray_stMinCut_upper code dec s t hst m τ hτ
  refine ⟨W, hW, hEq, A, fun G nb hnb hm hc hw => (hA G nb hnb hm hc hw).trans_eq ?_⟩
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : SweepAnswerGood dec G s t o
  · have h' : IsMinSTShore G s t o.1 ∧ decodeCutValue dec o.2 = stMinCut G s t := h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ (IsMinSTShore G s t o.1 ∧ decodeCutValue dec o.2 = stMinCut G s t) := h
    rw [ite_eq_right h, ite_eq_right h']

example (n : ℕ) (τ : ℝ) : weightedSTQueryBudget n 0 τ = n := by
  simp [weightedSTQueryBudget]

example {n m : ℕ} {τ : ℝ} (hτ : (n : ℝ) < τ) :
    weightedSTQueryBudget n m τ = n + min (2 * m) (n ^ 2) := by
  simp [weightedSTQueryBudget, hτ.not_ge]

example {n m : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 1 ≤ τ) :
    (weightedSTQueryBudget n m τ : ℝ) ≤ (n : ℝ) + min (2 * (m : ℝ))
      (48000000000000 * n * Real.sqrt ((n : ℝ) * τ) * ((Nat.clog 2 n : ℝ) + 1) ^ 6) := by
  simpa [sweepLog, bandCountBase] using weightedSTQueryBudget_le n m hn hτ

end QuantumQueryProblems.Test.MinimumSTCutUpper
