import QuantumQueryProblems.StockTrading.Cardinality

/-!
# Optimality of a single augmentation
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

/-- Given optima at consecutive trade counts, one block of disagreement
is enough to move from the first optimum to the second optimum value. -/
theorem exists_optimal_block {market : Fin n → Quote} {k : ℕ} {h g : Holdings n}
    (hh : OptimalAt market k h) (hg : OptimalAt market (k + 1) g) :
    ∃ a, blockDelta h g a = 1 ∧ OptimalAt market (k + 1) (mix h g {a}) := by
  classical
  have htotal := changes_mix_delta hh.1 hg.1 Finset.univ
  rw [mix_univ, hg.2.1, hh.2.1] at htotal
  have hsum : ∑ a : Fin (n + 1), blockDelta h g a = 1 := by omega
  have zero_gain (s : Finset (Fin (n + 1))) (hs : ∑ a ∈ s, blockDelta h g a = 0) :
      ∑ a ∈ s, blockGain market h g a ≤ 0 := by
    have hc := changes_mix_delta hh.1 hg.1 s
    rw [hs, hh.2.1] at hc
    have hw := hh.2.2 _ (legal_mix hh.1 hg.1 s) (by omega)
    have hgain := gain_mix market h g s
    omega
  obtain ⟨a, _, ha, hprofit⟩ :=
    exists_augmenting_component Finset.univ (blockDelta h g) (blockGain market h g)
      (fun b _ => blockDelta_cases hh.1 hg.1 b) hsum
      (fun b _ hb => by simpa using zero_gain {b} (by simp [hb]))
      (fun b _ c _ hb hc => by
        have hbc : b ≠ c := fun he => by rw [he] at hb; omega
        simpa [hbc] using zero_gain {b, c} (by simp [hbc, hb, hc]))
  have hcount := changes_mix_delta hh.1 hg.1 {a}
  rw [Finset.sum_singleton, ha, hh.2.1] at hcount
  have huniv := gain_mix market h g Finset.univ
  rw [mix_univ] at huniv
  have hsingle := gain_mix market h g {a}
  rw [Finset.sum_singleton] at hsingle
  refine ⟨a, ha, legal_mix hh.1 hg.1 {a}, by omega, ?_⟩
  intro other ho hco
  have hb := hg.2.2 other ho hco
  omega

end QuantumQueryProblems.StockTrading
