import QuantumQueryProblems.FourCycle.Upper.WitnessCosts
import QuantumQueryProblems.FourCycle.Upper.DegreeMoment
import QuantumQueryComplexity.Quantum.UniformExtraction
import QuantumQueryComplexity.Quantum.Simulation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 2: a log-free `O(N^{5/4})` upper bound for four-cycle detection

**Theorem 2** of *A Superlinear Quantum Query Lower Bound and a Log-Free Upper Bound for
Four-Cycle Detection* (draft, December 2026), with the explicit constant
`K = upperConst = 8192(1 + √55)`. The input is a
graph `G` on `Fin N` read in the unordered adjacency model (`Lower.adjRead`, the read of the lower
bound), and the answer is `Lower.fourCycleAnswer G` (`true` iff `G` contains a four-cycle). The
bounds are on the library's bounded-error query complexities at error `1/3`: `qQueryOn` for the
value oracle and `xorQQueryOn` for the XOR oracle. Both quantify over a single algorithm and
finite workspace chosen before the input.

* `detection_upper_rms`: for every promise `P` on graphs and every real `D ≥ 1` such that every
  promised graph **without** a four-cycle has `∑_v deg(v)² ≤ N D²`, the XOR complexity on
  `{G // P G}` is at most `2K·N·√D`; positive inputs may have arbitrary degrees and any number of
  four-cycles. `detection_upper_rms_std`: value oracle, `K·N·√D`.
* `detection_upper`: on all graphs, the XOR complexity is at most `2K·2^{1/4}·N^{5/4}`;
  `detection_upper_std`: value oracle, `K·2^{1/4}·N^{5/4}`.

**Proof.** For `N ≥ 4` and a family `g : X → SimpleGraph (Fin N)` satisfying the moment bound,
the witnesses of `Upper.Dual` with `t = D` have sizes at most `A = 11N²D` on negative and `B = 5`
on positive inputs (`negCost_le_rms`, `posCost_le`), so the family has a promise dual of cost
`√A·√B = √55·N·√D` (`hasDualOn_upper`). The library's extraction
(`exists_algorithm_of_dualPairOn_uniform`) gives an algorithm with error `1/16` and at most
`8192(1 + √55·N·√D) ≤ K·N·√D` value queries (`N√D ≥ 1`); `queryCounts_mono` relaxes the error to
`1/3`, and `two_mul_mem_xorQueryCounts_of_std` simulates it with twice as many XOR queries. Graphs
on fewer than four vertices have no four-cycle, so the constant answer `false` needs no queries
(`not_hasFourCycle_of_lt_four`). On all graphs, a four-cycle-free graph has
`∑_v deg(v)² ≤ 2N(N − 1) ≤ N·(√(2N))²` (`sum_degree_sq_le`), and `D = √(2N)` gives
`N√D = 2^{1/4} N^{5/4}`.
-/

namespace QuantumQueryProblems.FourCycle.Upper

open QuantumQueryComplexity Finset Lower

/-- **The constant of the upper bound**, `K = 8192(1 + √55)`: the library's extraction constant
`8192` times `1` plus the dual cost per unit of `N√D`. -/
noncomputable def upperConst : ℝ := 8192 * (1 + Real.sqrt 55)

theorem upperConst_pos : 0 < upperConst := by
  unfold upperConst
  positivity

/-- A graph on fewer than four vertices has no four-cycle. -/
theorem not_hasFourCycle_of_lt_four {N : ℕ} (hN : N < 4) (G : SimpleGraph (Fin N)) :
    ¬ HasFourCycle G := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, -⟩
  have h4 : #({a, b, c, d} : Finset (Fin N)) = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_insert_of_notMem (by simp [hcd]),
      card_singleton]
  have := card_le_univ ({a, b, c, d} : Finset (Fin N))
  rw [h4, Fintype.card_fin] at this
  omega

/-- **The bound for a family of graphs.** For `D ≥ 1` and a family `g : X → SimpleGraph (Fin N)`
whose members without a four-cycle satisfy `∑_v d_v² ≤ N D²` (degrees read from the rows), some
algorithm decides `fourCycleAnswer ∘ g` with error `1/3` using at most `K·N·√D` value queries. -/
theorem exists_queryCount_family {N : ℕ} {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N))
    {D : ℝ} (hD : 1 ≤ D)
    (hdeg : ∀ x, ¬ HasFourCycle (g x) → ∑ v, (#(nbrs (g x) v) : ℝ) ^ 2 ≤ N * D ^ 2) :
    ∃ q ∈ QueryCounts (fun x => adjRead (g x)) (fun x => fourCycleAnswer (g x)) (1 / 3),
      (q : ℝ) ≤ upperConst * N * Real.sqrt D := by
  rcases lt_or_ge N 4 with hN | hN
  · refine ⟨0, mem_queryCounts (computesWithErrorOn_const _ false (fun x => ?_) (by norm_num)),
      ?_⟩
    · cases h : fourCycleAnswer (g x)
      · rfl
      · exact absurd ((fourCycleAnswer_eq_true_iff _).mp h) (not_hasFourCycle_of_lt_four hN _)
    · have := upperConst_pos
      push_cast
      positivity
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hD0 : (0 : ℝ) < D := by linarith
    have hA0 : 0 < 11 * (N : ℝ) ^ 2 * D := by positivity
    obtain ⟨K, hK, P, hP⟩ := hasDualOn_upper g hD0 hA0 (by norm_num : (0 : ℝ) < 5)
      (fun x hx => negCost_le_rms hD hx (hdeg x hx))
      (fun x h => posCost_le hD (g x) (posPair h).1 (posPair h).2)
    let _ := hK
    let _ := Classical.decEq K
    obtain ⟨q, hq, hqle⟩ := exists_algorithm_of_dualPairOn_uniform P hP (by positivity)
    refine ⟨q, queryCounts_mono (by norm_num) hq, ?_⟩
    have hcost : Real.sqrt (11 * (N : ℝ) ^ 2 * D) * Real.sqrt 5
        = Real.sqrt 55 * N * Real.sqrt D := by
      rw [← Real.sqrt_mul (by positivity) 5,
        show 11 * (N : ℝ) ^ 2 * D * 5 = (N : ℝ) ^ 2 * (55 * D) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by norm_num) D]
      ring
    have hsD : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD
    have hND : 1 ≤ (N : ℝ) * Real.sqrt D := by nlinarith
    have h55 : 0 ≤ Real.sqrt 55 := Real.sqrt_nonneg _
    rw [hcost, uniformExtractionConstant] at hqle
    unfold upperConst
    nlinarith

/-- `#(nbrs G v)` is the degree; restated for the classical instance used in the statements. -/
lemma sum_card_nbrs_sq {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∑ v, (#(nbrs G v) : ℝ) ^ 2 = ∑ v, ((by classical exact G.degree v : ℕ) : ℝ) ^ 2 := by
  classical
  refine sum_congr rfl fun v _ => ?_
  rw [card_nbrs]

open Classical in
/-- **Theorem 2 under a degree promise (value oracle).** For every promise `P` on graphs on
`Fin N` and every `D ≥ 1` such that each promised graph without a four-cycle has
`∑_v deg(v)² ≤ N D²`, four-cycle detection on `{G // P G}` has bounded-error value-oracle query
complexity at most `K·N·√D`, `K = 8192(1 + √55)`. -/
theorem detection_upper_rms_std {N : ℕ} (P : SimpleGraph (Fin N) → Prop) [DecidablePred P]
    {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    (qQueryOn (fun x : {G // P G} => adjRead x.val) (fun x => fourCycleAnswer x.val) (1 / 3) : ℝ)
      ≤ upperConst * N * Real.sqrt D := by
  obtain ⟨q, hq, hle⟩ := exists_queryCount_family (fun x : {G // P G} => x.val) hD
    fun x hx => (sum_card_nbrs_sq x.val).trans_le (hP x.val x.2 hx)
  exact (Nat.cast_le.mpr (Nat.sInf_le hq)).trans hle

open Classical in
/-- **Theorem 2 under a degree promise (XOR oracle)**: at most `2K·N·√D`. -/
theorem detection_upper_rms {N : ℕ} (P : SimpleGraph (Fin N) → Prop) [DecidablePred P]
    {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    (xorQQueryOn (fun x : {G // P G} => adjRead x.val) (fun x => fourCycleAnswer x.val)
      (1 / 3) : ℝ) ≤ 2 * upperConst * N * Real.sqrt D := by
  obtain ⟨q, hq, hle⟩ := exists_queryCount_family (fun x : {G // P G} => x.val) hD
    fun x hx => (sum_card_nbrs_sq x.val).trans_le (hP x.val x.2 hx)
  have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.sInf_le (two_mul_mem_xorQueryCounts_of_std hq))
  push_cast at h
  unfold xorQQueryOn
  linarith

/-- On all graphs: `N·√(√(2N)) = 2^{1/4} N^{5/4}`. -/
private lemma mul_sqrt_sqrt_two_mul (N : ℕ) :
    (N : ℝ) * Real.sqrt (Real.sqrt (2 * N)) = 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    Real.mul_rpow (by norm_num) hN0.le, show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num,
    Real.rpow_add hN0, Real.rpow_one]
  norm_num
  ring

/-- **The algorithm on all graphs**: some algorithm on a finite workspace decides four-cycle
detection on every graph on `Fin N` with error `1/3` using at most `K·2^{1/4}·N^{5/4}` value
queries. (The complexity bounds below are its consequences; this is the witness itself.) -/
theorem exists_queryCount_upper (N : ℕ) :
    ∃ q ∈ QueryCounts (fun G : SimpleGraph (Fin N) => adjRead G)
        (fun G => fourCycleAnswer G) (1 / 3),
      (q : ℝ) ≤ upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨q, hq, hle⟩ := exists_queryCount_family (fun G : SimpleGraph (Fin 0) => G)
      (le_refl 1) fun G _ => by simp
    refine ⟨q, hq, ?_⟩
    simpa using hle
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 1 ≤ Real.sqrt (2 * N) := Real.one_le_sqrt.mpr (by linarith)
  obtain ⟨q, hq, hle⟩ := exists_queryCount_family (fun G : SimpleGraph (Fin N) => G) hD
    fun G hG => by
      classical
      rw [Real.sq_sqrt (by positivity), sum_card_nbrs_sq]
      have h := sum_degree_sq_le G hG
      have h' : ∑ v, G.degree v ^ 2 ≤ 2 * N * N :=
        h.trans (Nat.mul_le_mul_left _ (Nat.sub_le N 1))
      have h'' : ((∑ v, G.degree v ^ 2 : ℕ) : ℝ) ≤ ((2 * N * N : ℕ) : ℝ) := by exact_mod_cast h'
      push_cast at h''
      convert h''.trans_eq (show 2 * (N : ℝ) * N = N * (2 * N) by ring) using 3
  refine ⟨q, hq, hle.trans_eq ?_⟩
  rw [mul_assoc, mul_sqrt_sqrt_two_mul, ← mul_assoc]

/-- **Theorem 2 (value oracle).** Four-cycle detection on all graphs on `Fin N` has bounded-error
value-oracle query complexity at most `K·2^{1/4}·N^{5/4}`, `K = 8192(1 + √55)`. -/
theorem detection_upper_std (N : ℕ) :
    (qQueryOn (fun G : SimpleGraph (Fin N) => adjRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  obtain ⟨q, hq, hle⟩ := exists_queryCount_upper N
  exact (Nat.cast_le.mpr (Nat.sInf_le hq)).trans hle

/-- **Theorem 2 (XOR oracle)**: at most `2K·2^{1/4}·N^{5/4}`. -/
theorem detection_upper (N : ℕ) :
    (xorQQueryOn (fun G : SimpleGraph (Fin N) => adjRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  obtain ⟨q, hq, hle⟩ := exists_queryCount_upper N
  have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.sInf_le (two_mul_mem_xorQueryCounts_of_std hq))
  push_cast at h
  unfold xorQQueryOn
  linarith

end QuantumQueryProblems.FourCycle.Upper
