import QuantumQueryProblems.StockTrading.ScanSpec

/-!
# Worst-case cost of the two-endpoint ledger

A revealed endpoint can expose its ancestor and that ancestor's sibling at
each depth. This statement counts distinct materializations. It uses a
simple levelwise bound (one extra log factor is harmless for the soft-O
target).
-/

namespace QuantumQueryProblems.StockTrading

section Counting

variable {E P : Type*} [DecidableEq P]

/-- The nodes touched at a level by a finite collection of update endpoints. -/
def exposedAt (ends : Finset E) (ancestor sibling : E → P) : Finset P :=
  ends.biUnion fun i => {ancestor i, sibling i}

theorem exposedAt_card (ends : Finset E) (ancestor sibling : E → P) :
    (exposedAt ends ancestor sibling).card ≤ 2 * ends.card := by
  classical
  unfold exposedAt
  calc
    _ ≤ ∑ i ∈ ends, ({ancestor i, sibling i} : Finset P).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ ends, 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_insert_le _ _
    _ = _ := by simp [Nat.mul_comm]

theorem exposedAt_card_bound {d t : ℕ} (ends : Finset E) (he : ends.card ≤ 2 * t)
    (ancestor sibling : E → Fin (2 ^ d)) :
    (exposedAt ends ancestor sibling).card ≤ min (2 ^ d) (4 * t) := by
  apply le_min
  · simpa using Finset.card_le_univ (exposedAt ends ancestor sibling)
  · have h := exposedAt_card ends ancestor sibling
    omega

end Counting

private theorem level_charge {count width t N : ℝ} (hwidth : 0 < width)
    (hc : 0 ≤ count) (hN : 0 ≤ N) (ht : 0 ≤ t)
    (h₁ : count ≤ width) (h₂ : count ≤ 4 * t) :
    count * Real.sqrt (N / width) ≤ 2 * Real.sqrt (N * t) := by
  have hratio : 0 ≤ N / width := div_nonneg hN hwidth.le
  have hroot := Real.sq_sqrt hratio
  have htroot := Real.sq_sqrt (mul_nonneg hN ht)
  have hmul : count * count ≤ width * (4 * t) :=
    mul_le_mul h₁ h₂ hc hwidth.le
  have hbound := mul_le_mul_of_nonneg_right hmul hratio
  have heq : width * (4 * t) * (N / width) = 4 * (N * t) := by
    field_simp
  rw [heq] at hbound
  have hs : (count * Real.sqrt (N / width)) ^ 2 ≤ (2 * Real.sqrt (N * t)) ^ 2 := by
    rw [mul_pow, mul_pow, hroot, htroot]
    nlinarith only [hbound]
  have hnon : 0 ≤ count * Real.sqrt (N / width) := mul_nonneg hc (Real.sqrt_nonneg _)
  have hnon' : 0 ≤ 2 * Real.sqrt (N * t) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  nlinarith only [hs, hnon, hnon']

/-- Sum the square-root node size over all charged nodes and levels. For
a binary dyadic tree the width is 2^d and node size is N / 2^d. -/
theorem total_charge {δ : Type*} (levels : Finset δ) (count width : δ → ℝ) {t N : ℝ}
    (hN : 0 ≤ N) (ht : 0 ≤ t)
    (hw : ∀ d ∈ levels, 0 < width d) (hc : ∀ d ∈ levels, 0 ≤ count d)
    (hb₁ : ∀ d ∈ levels, count d ≤ width d) (hb₂ : ∀ d ∈ levels, count d ≤ 4 * t) :
    (∑ d ∈ levels, count d * Real.sqrt (N / width d)) ≤
      2 * levels.card * Real.sqrt (N * t) := by
  calc
    _ ≤ ∑ _d ∈ levels, 2 * Real.sqrt (N * t) :=
      Finset.sum_le_sum fun d hd => level_charge (hw d hd) (hc d hd) hN ht (hb₁ d hd) (hb₂ d hd)
    _ = _ := by simp; ring

end QuantumQueryProblems.StockTrading
