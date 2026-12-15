import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.FromBucket
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketMethod
import QuantumQueryComplexity.Quantum.Simulation

set_option linter.style.header false

/-!
# Graph collision in Õ(n^(13/21)) queries

The statements here fix the overhead parameter to 4100 for all sizes.
The algorithm works on every marking of the known graph, including
inputs with multiple marked edges. The logarithm uses the total size
of the ambient vertex type, also in the rectangular theorem.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

noncomputable section

open QuantumQueryComplexity ThirteenTwentyFirsts

def thirteenTwentyFirstsBudget (n : ℕ) : ℕ := ThirteenTwentyFirsts.budget 4100 n

def thirteenTwentyFirstsConstant : ℝ := ThirteenTwentyFirsts.constant 4100

theorem thirteenTwentyFirstsBudget_le (n : ℕ) :
    (thirteenTwentyFirstsBudget n : ℝ) ≤
      thirteenTwentyFirstsConstant * (n : ℝ) ^ ((13 : ℝ) / 21) *
        (1 + Real.log (n + 1)) ^ 14102 :=
  ThirteenTwentyFirsts.budget_le 4100 n

section
open FiveEighths

def thirteenTwentyFirstsErrorBudget (n : ℕ) (ε : ℝ) : ℕ :=
  4 * (⌈2 * Real.log (1 / ε)⌉₊ + 1) * thirteenTwentyFirstsBudget n

theorem thirteenTwentyFirstsErrorBudget_le (n : ℕ) {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) :
    (thirteenTwentyFirstsErrorBudget n ε : ℝ) ≤
      8 * (1 + Real.log (1 / ε)) * (thirteenTwentyFirstsConstant * (n : ℝ) ^ ((13 : ℝ) / 21) *
        (1 + Real.log (n + 1)) ^ 14102) := by
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using h1))
  have hc : 4 * ((⌈2 * Real.log (1 / ε)⌉₊ : ℝ) + 1) ≤ 8 * (1 + Real.log (1 / ε)) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log (1 / ε))]
  unfold thirteenTwentyFirstsErrorBudget
  push_cast
  exact mul_le_mul hc (thirteenTwentyFirstsBudget_le n) (by positivity) (by positivity)

/-- Budget for error at most `(n + 1) ^ (-a)`. -/
def thirteenTwentyFirstsHighBudget (n a : ℕ) : ℕ :=
  4 * ((a + 1) * levelN n) * thirteenTwentyFirstsBudget n

/-- The high probability version costs one more logarithm. -/
theorem thirteenTwentyFirstsHighBudget_le (n a : ℕ) :
    (thirteenTwentyFirstsHighBudget n a : ℝ) ≤
      8 * thirteenTwentyFirstsConstant * (a + 1 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 21) *
        (1 + Real.log (n + 1)) ^ 14103 := by
  have h := thirteenTwentyFirstsBudget_le n
  have hL := levelN_le n
  have hL' : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  unfold thirteenTwentyFirstsHighBudget
  push_cast
  calc
    _ ≤ 4 * ((a + 1 : ℝ) * (2 * (1 + Real.log (n + 1)))) *
        (thirteenTwentyFirstsConstant * (n : ℝ) ^ ((13 : ℝ) / 21) *
          (1 + Real.log (n + 1)) ^ 14102) := by gcongr
    _ = _ := by
      rw [pow_succ _ 14102, show (8 : ℝ) = 4 * 2 by norm_num]
      ac_rfl

end

variable {V : Type} [Fintype V] [DecidableEq V]

section

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One finite workspace and one algorithm for all assignments of marks. -/
theorem exists_thirteenTwentyFirsts :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
      ComputesWithErrorOn alg (thirteenTwentyFirstsBudget (Fintype.card V))
        id (graphCollision G) (1 / 16) :=
  exists_alg_of_dense (BucketMethod.dense (bucketMethod le_rfl) le_rfl) le_rfl G

theorem thirteenTwentyFirsts_boundedErrorQQuery :
    boundedErrorQQuery (graphCollision G) ≤ thirteenTwentyFirstsBudget (Fintype.card V) := by
  obtain ⟨_,_,_,_,h⟩ := exists_thirteenTwentyFirsts G
  exact qQueryOn_le (h.mono (by norm_num : (1 : ℝ) / 16 ≤ 1 / 3))

/-- Explicit bound on the value-query complexity, valid for every graph. -/
theorem thirteenTwentyFirsts_real :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      thirteenTwentyFirstsConstant * (Fintype.card V : ℝ) ^ ((13 : ℝ) / 21) *
        (1 + Real.log (Fintype.card V + 1)) ^ 14102 :=
  (Nat.cast_le.mpr (thirteenTwentyFirsts_boundedErrorQQuery G)).trans
    (thirteenTwentyFirstsBudget_le _)

/-- The XOR simulation uses at most twice the value-query budget. -/
theorem thirteenTwentyFirsts_xor :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
      XorComputesWithErrorOn alg (2 * thirteenTwentyFirstsBudget (Fintype.card V))
        id (graphCollision G) (1 / 16) := by
  obtain ⟨_,_,_,_,h⟩ := exists_thirteenTwentyFirsts G
  exact two_mul_mem_xorQueryCounts_of_std (mem_queryCounts h)

theorem thirteenTwentyFirsts_xor_real :
    (xorQQueryOn id (graphCollision G) (1 / 3) : ℝ) ≤
      2 * thirteenTwentyFirstsConstant * (Fintype.card V : ℝ) ^ ((13 : ℝ) / 21) *
        (1 + Real.log (Fintype.card V + 1)) ^ 14102 := by
  obtain ⟨_,_,_,_,h⟩ := exists_thirteenTwentyFirsts G
  have hh : xorQQueryOn id (graphCollision G) (1 / 3) ≤
      2 * thirteenTwentyFirstsBudget (Fintype.card V) :=
    Nat.sInf_le (two_mul_mem_xorQueryCounts_of_std
      (mem_queryCounts (h.mono (by norm_num : (1 : ℝ) / 16 ≤ 1 / 3))))
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc 2,mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (thirteenTwentyFirstsBudget_le _) (by norm_num)

/-- Amplification for every positive error parameter. -/
theorem thirteenTwentyFirsts_error {ε : ℝ} (he : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
      ComputesWithErrorOn alg
        (thirteenTwentyFirstsErrorBudget (Fintype.card V) ε)
        id (graphCollision G) ε := by
  obtain ⟨W,fw,dw,alg,h⟩ := exists_alg_amplify (exists_thirteenTwentyFirsts G)
    (Nat.succ_pos ⌈2 * Real.log (1 / ε)⌉₊)
  exact ⟨W,fw,dw,alg,h.mono (FiveEighths.amplification_error he)⟩

/-- Error at most an inverse polynomial in the number of vertices plus one. -/
theorem thirteenTwentyFirsts_high_probability (a : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
      ComputesWithErrorOn alg (thirteenTwentyFirstsHighBudget (Fintype.card V) a)
        id (graphCollision G) ((Fintype.card V + 1 : ℝ) ^ (-(a : ℝ))) := by
  have hs : 1 ≤ (a + 1) * FiveEighths.levelN (Fintype.card V) :=
    Nat.mul_pos (Nat.succ_pos _) (FiveEighths.levelN_pos _)
  obtain ⟨W,fw,dw,alg,h⟩ := exists_alg_amplify (exists_thirteenTwentyFirsts G) hs
  exact ⟨W,fw,dw,alg,h.mono (FiveEighths.amplification_error_le _ _)⟩

end

def thirteenTwentyFirstsRectBudget (n : ℕ) (X Y : ℝ) : ℕ :=
  unrestrictedBudget n 4100 (rectTarget X Y)

theorem exists_thirteenTwentyFirsts_rectangular {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {X Y : ℝ} (s : FiveEighths.Sides G A B)
    (hs : FiveEighths.FitsSides A B X Y) (hy : 1 ≤ Y) (hxy : Y ≤ X) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
      ComputesWithErrorOn alg (thirteenTwentyFirstsRectBudget (Fintype.card V) X Y)
        id (graphCollision G) (1 / 16) :=
  exists_rect_of_buckets (bucketMethod le_rfl) le_rfl s hs hy hxy

/-- Either orientation is allowed. Vertices outside both sides can be isolated. -/
theorem thirteenTwentyFirsts_rectangular {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {X Y : ℝ} (s : FiveEighths.Sides G A B)
    (hs : FiveEighths.FitsSides A B X Y) (hy : 1 ≤ Y) (hxy : Y ≤ X) :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      thirteenTwentyFirstsConstant *
        max (Real.sqrt X) (X ^ ((8 : ℝ) / 21) * Y ^ ((5 : ℝ) / 21)) *
        (1 + Real.log (Fintype.card V + 1)) ^ 14102 :=
  rect_of_buckets (bucketMethod le_rfl) le_rfl s hs hy hxy

end
end QuantumQueryProblems.GraphCollision.Upper
