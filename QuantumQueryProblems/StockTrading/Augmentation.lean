import QuantumQueryProblems.StockTrading.Basic

/-!
# The numerical exchange argument

Agreement blocks of two schedules give independent moves with count changes
in `{-1, 0, 1}`. This file proves the numerical step of the argument:
every net-zero move is nonimproving, so when the total count change is one
some single positive-count move attains the entire gain.
-/

namespace QuantumQueryProblems.StockTrading

/-- If the joint move gains one unit of cardinality, a best positive-count move
gains at least as much as the joint move. This does not require nonnegative gains. -/
theorem exists_augmenting_component {ι : Type*} (s : Finset ι)
    (delta profit : ι → ℤ)
    (hdelta : ∀ i ∈ s, delta i = -1 ∨ delta i = 0 ∨ delta i = 1)
    (htotal : ∑ i ∈ s, delta i = 1)
    (hzero : ∀ i ∈ s, delta i = 0 → profit i ≤ 0)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, delta i = -1 → delta j = 1 → profit i + profit j ≤ 0) :
    ∃ j ∈ s, delta j = 1 ∧ (∑ i ∈ s, profit i) ≤ profit j := by
  classical
  let positives := s.filter fun j => delta j = 1
  have hnonempty : positives.Nonempty := by
    by_contra! h
    have hle : ∑ i ∈ s, delta i ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      rcases hdelta i hi with hd | hd | hd
      · omega
      · omega
      · have hmem : i ∈ positives := Finset.mem_filter.mpr ⟨hi, hd⟩
        simp [h] at hmem
    omega
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image positives profit hnonempty
  have hj' := Finset.mem_filter.mp hj
  refine ⟨j, hj'.1, hj'.2, ?_⟩
  calc
    (∑ i ∈ s, profit i) ≤ ∑ i ∈ s, delta i * profit j := by
      apply Finset.sum_le_sum
      intro i hi
      rcases hdelta i hi with hd | hd | hd
      · have hp := hpair i hi j hj'.1 hd hj'.2
        simpa [hd] using (show profit i ≤ -profit j by omega)
      · simpa [hd] using hzero i hi hd
      · simpa [hd] using hmax i (Finset.mem_filter.mpr ⟨hi, hd⟩)
    _ = profit j := by rw [← Finset.sum_mul, htotal, one_mul]

end QuantumQueryProblems.StockTrading
