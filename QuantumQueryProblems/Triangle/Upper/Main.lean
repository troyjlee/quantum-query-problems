import QuantumQueryProblems.Triangle.Upper.Parameters
import QuantumQueryProblems.Triangle.Lower.Detection
import QuantumQueryComplexity.Quantum.UniformExtraction

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The log-free triangle upper bound

Carette–Laurière–Magniez, *Extended learning graphs for triangle finding*, Theorem 5.1: triangle
detection, and triangle finding, in `O(N^{5/4})` bounded-error adjacency queries, with no
logarithmic factor.

* `detCost_pow_four_le`: the dual certificate `hasDualOn_triDetect` of cost `32 L⁵` becomes, by
  the library's uniform extraction (`exists_algorithm_of_dualPairOn_uniform`), a value-oracle
  algorithm with error `1/16` and at most `8192 (1 + 32 L⁵)` queries; relaxing the error to `1/3`
  and simulating it with twice as many XOR queries gives `detCost (L⁴) ≤ 2·8192·(1 + 32 L⁵)`.
* `detCost_upper`: for every `N`, `detCost N ≤ K_D N^{5/4}` with `K_D = 2·8192·1025`
  (`detUpperConst`). For `N ≥ 1` take `L = max(2, ⌈N^{1/4}⌉)`, so that `N ≤ L⁴` and
  `L⁵ ≤ 32 N^{5/4}`, and transfer the bound with `detCost_mono` (padding with isolated vertices).
  For `N = 0` a constant answer makes no query.
* `detection_upper`: an XOR-model algorithm on a finite workspace that decides, on every graph,
  whether it has a triangle, with error at most `1/3` and at most `K_D N^{5/4}` queries
  (`detCost_mem`, `triDetect_adjRead`).
* `finding_upper`: for `N ≥ 1`, a value-oracle algorithm on a finite workspace that returns the
  three vertices of a triangle with probability at least `2/3` on every graph containing one, with
  at most `K_F N^{5/4}` queries, `K_F = 10¹¹ K_D + 1200` (`findUpperConst`): the finder of
  `Lower.exists_finder` uses at most `10¹¹ detCost N + 1200` queries.
-/

namespace QuantumQueryProblems.Triangle.Upper

open QuantumQueryComplexity Finset Lower

/-- **The detection constant** `K_D = 2·8192·1025`. -/
def detUpperConst : ℝ := 16793600

/-- **The finding constant** `K_F = 10¹¹ K_D + 1200`. -/
def findUpperConst : ℝ := 100000000000 * detUpperConst + 1200

/-- With no vertices there is no triangle. -/
private lemma triDetect_zero (x : Sym2 (Fin 0) → Bool) : triDetect 0 x = false := by
  have h : (graphOf x).CliqueFree 3 :=
    SimpleGraph.cliqueFree_of_card_lt (by simp)
  simp [triDetect, h]

/-- Equivalent predicates have the same good mass. -/
private lemma goodProb_congr_pred {H O : Type} [Fintype H] (rd : H → O)
    (G G' : O → Prop) [DecidablePred G] [DecidablePred G'] (h : ∀ y, G y ↔ G' y)
    (ψ : H → ℂ) : goodProb rd G ψ = goodProb rd G' ψ := by
  classical
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  exact Finset.sum_congr rfl fun x _ => by simp only [h]

/-- On adjacency bits, a detection output is correct exactly when it equals `triDetect`. -/
private lemma isDetectOut_iff {N : ℕ} (G : SimpleGraph (Fin N)) (b : Bool) :
    IsDetectOut G b ↔ b = triDetect N (adjRead G) := by
  unfold IsDetectOut
  rw [← triDetect_adjRead]
  cases b <;> cases triDetect N (adjRead G) <;> simp

/-- **The detection cost on `L⁴` vertices**: `detCost (L⁴) ≤ 2·8192·(1 + 32 L⁵)` for `L ≥ 2`. -/
theorem detCost_pow_four_le {L : ℕ} (hL : 2 ≤ L) :
    (detCost (L ^ 4) : ℝ) ≤ 2 * 8192 * (1 + 32 * (L : ℝ) ^ 5) := by
  obtain ⟨K, hK, P, hP⟩ := hasDualOn_triDetect hL
  let _ := hK
  let _ := Classical.decEq K
  obtain ⟨q, hq, hqle⟩ := exists_algorithm_of_dualPairOn_uniform P hP (by positivity)
  have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.sInf_le (two_mul_mem_xorQueryCounts_of_std
    (queryCounts_mono (by norm_num : (1 : ℝ) / 16 ≤ 1 / 3) hq)))
  push_cast at h
  rw [uniformExtractionConstant] at hqle
  unfold detCost xorQQueryOn
  linarith

/-- **CLM Theorem 5.1, the detection cost.** For every `N`, the bounded-error (error `1/3`) XOR
query complexity of triangle detection on `N` vertices, on all pair-bit strings, is at most
`K_D N^{5/4}`, `K_D = 16793600`. -/
theorem detCost_upper (N : ℕ) :
    (detCost N : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : detCost 0 = 0 := by
      have hmem := two_mul_mem_xorQueryCounts_of_std (mem_queryCounts
        (computesWithErrorOn_const (id : (Sym2 (Fin 0) → Bool) → Sym2 (Fin 0) → Bool) false
          (f := triDetect 0) (fun x => triDetect_zero x) (by norm_num : (0 : ℝ) ≤ 1 / 3)))
      exact Nat.le_zero.mp (Nat.sInf_le hmem)
    rw [h0, detUpperConst, Nat.cast_zero]
    positivity
  set t : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4) with ht
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht1 : 1 ≤ t := Real.one_le_rpow hN1 (by norm_num)
  have ht4 : t ^ 4 = N := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  have ht5 : t ^ 5 = (N : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  set L : ℕ := max 2 ⌈t⌉₊ with hLdef
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLcast : (L : ℝ) = max 2 (⌈t⌉₊ : ℝ) := by
    rw [hLdef, Nat.cast_max]
    norm_num
  have htL : t ≤ L := by
    rw [hLcast]
    exact (Nat.le_ceil t).trans (le_max_right _ _)
  have hLt : (L : ℝ) ≤ 2 * t := by
    rw [hLcast]
    refine max_le (by linarith) ?_
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ t)
    linarith
  have hNL : N ≤ L ^ 4 := by
    have h : (N : ℝ) ≤ (L : ℝ) ^ 4 := by
      rw [← ht4]
      exact pow_le_pow_left₀ (by linarith) htL 4
    exact_mod_cast h
  have hL5 : (L : ℝ) ^ 5 ≤ 32 * t ^ 5 := by
    have := pow_le_pow_left₀ (by positivity) hLt 5
    linarith [show (2 * t) ^ 5 = 32 * t ^ 5 by ring]
  have hmono : (detCost N : ℝ) ≤ detCost (L ^ 4) := by exact_mod_cast detCost_mono hNL
  have hpow := detCost_pow_four_le hL2
  have ht5' : 1 ≤ t ^ 5 := one_le_pow₀ ht1
  rw [← ht5, detUpperConst]
  linarith

/-- **CLM Theorem 5.1, the detector.** Some algorithm on a finite workspace decides, on every
`N`-vertex graph, whether it contains a triangle, correctly with probability at least `2/3`,
using at most `K_D N^{5/4}` XOR queries in the unordered adjacency model. -/
theorem detection_upper (N : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W)
      (t : ℕ), (t : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G := by
  obtain ⟨W, hW, hW', A, hA⟩ := detCost_mem N
  refine ⟨W, hW, hW', A, detCost N, detCost_upper N, fun G => ?_⟩
  have h := hA (adjRead G)
  rw [xorSuccessProbOn, goodProb_congr_pred _ _ (fun b => b = triDetect N (adjRead G))
    (fun b => isDetectOut_iff G b), goodProb_eq]
  simp only [id] at h
  linarith

/-- **CLM Theorem 5.1, the finder.** For `N ≥ 1`, some value-oracle algorithm on a finite
workspace returns three pairwise adjacent vertices with probability at least `2/3` on every
`N`-vertex graph containing a triangle, using at most `K_F N^{5/4}` queries,
`K_F = 10¹¹ K_D + 1200`. -/
theorem finding_upper {N : ℕ} (hN : 1 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (q : ℕ),
      (q : ℝ) ≤ findUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ successProbOn A q adjRead (fun G o => IsTriangleOut G o) G := by
  obtain ⟨W, hW, hW', A, q, hq, hA⟩ := exists_finder (N := N) (by omega)
  refine ⟨W, hW, hW', A, q, ?_, hA⟩
  have hD := detCost_upper N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP : 1 ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
  rw [findUpperConst]
  nlinarith

end QuantumQueryProblems.Triangle.Upper
