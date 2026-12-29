import QuantumQueryProblems.FourCycle.Improved.SquareI
import QuantumQueryProblems.FourCycle.Lower.Main
import QuantumQueryProblems.FourCycle.PlainEndpoints

/-!
# The four-cycle lower bound with exponent `13/12`

The endpoint chain of the improved comparison bound, mirroring `Lower.Main` at the exponent
`13/12`. The promised square bound `promised_square_boundI` (`7/64 ≤ (1344t + 4)·√finalConstI·
n^{-13/12}` for `n ≥ 10⁶`) is transferred to the public bipartition (`promised_of_bip`, reused),
where `N/2 ≤ N - N/2` and `N ≤ 3(N/2)` absorb the padding and `3^{13/12} ≤ 4` (`three_rpow_le`);
with `√finalConstI ≤ 5·10⁴²` (`sqrt_finalConstI_le`) this gives, for `N ≥ 10⁴⁵`,

  `N^{13/12}/10⁴⁸ ≤ t`

for XOR-oracle deciders on the promised bipartite inputs (`unique_bipartite_detection_lowerI`)
and on all `N`-vertex graphs read through `Sym2 (Fin N)` (`detection_lowerI`, via `bip_of_graphI`).

The two unconditional endpoints (`promised_13_12`, `detection_13_12`) are stated in the standard
XOR model of `PlainEndpoints.lean`: the query register ranges over the pairs of distinct vertices
`OffDiag N`, read through `offRead`. A standard-model decider is a library decider with the same
query count (`xorComputes_toXor`); restricting it to the cross pairs (`crossIdx`) or to all of
`Sym2 (Fin N)` (a diagonal pair is a known zero) and applying the XOR-model bound gives the
endpoints with the constants `c = 10⁻⁴⁸` and `N₀ = 10⁴⁵`:

  `c · N^{13/12} ≤ t`.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryComplexity.Plain QuantumQueryProblems.FourCycle
  QuantumQueryProblems.FourCycle.Plain QuantumQueryProblems.FourCycle.Lower

/-! ## The endpoint chain in the library's XOR model -/

/-- **Value oracle to XOR oracle** for deciders: `2t` XOR queries simulate `t` value queries. -/
private lemma xorComputes_simToXor {ι O X W : Type} [Fintype ι] [DecidableEq ι] [Fintype W]
    [DecidableEq W] [DecidableEq O] [Fintype X] {A : QAlg ι Bool O W} {t : ℕ}
    {read : X → ι → Bool} {f : X → O} {ε : ℝ} (hA : ComputesWithErrorOn A t read f ε) :
    XorComputesWithErrorOn (A.simToXor t) (2 * t) read f ε := by
  intro x
  have h := xorSuccessProbOn_simToXor A t read (fun x o => o = f x) x
  rw [xorSuccessProbOn, successProbOn, goodProb_eq, goodProb_eq] at h
  rw [h]
  exact hA x

/-- `3^{13/12} ≤ 4`. -/
private lemma three_rpow_le : (3 : ℝ) ^ ((13 : ℝ) / 12) ≤ 4 := by
  have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ ((13 : ℝ) / 12) := Real.rpow_nonneg (by norm_num) _
  have h12 : ((3 : ℝ) ^ ((13 : ℝ) / 12)) ^ (12 : ℕ) = 3 ^ (13 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : (12 : ℕ) ≠ 0), h12]
  norm_num

/-- **The improved lower bound, public bipartition and at most one four-cycle (XOR oracle).** For
`N ≥ 10⁴⁵`, an algorithm that decides whether a graph on the public parts `Fin (N / 2)` and
`Fin (N - N / 2)` contains a four-cycle, with `t` XOR queries to the cross-edge bits and error at
most `1/3` on every such graph with at most one four-cycle, satisfies `N^{13/12}/10⁴⁸ ≤ t`. -/
theorem unique_bipartite_detection_lowerI {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 48 ≤ t := by
  have hN' : 1000000000000000000000000000000000000000000000 ≤ N := by norm_num at hN; exact hN
  have hnm : N / 2 ≤ N - N / 2 := by omega
  have hn5 : 500000000000000000000000000000000000000000000 ≤ N / 2 := by omega
  have h3 : N ≤ 3 * (N / 2) := by omega
  have key := promised_square_boundI (by omega) (A.restrictIdx padIdx) t (promised_of_bip hnm hA)
  set n := N / 2 with hn_def
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn5' : (5 * 10 ^ 44 : ℝ) ≤ n := by
    have : ((500000000000000000000000000000000000000000000 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn5
    norm_num at this ⊢
    exact this
  set Y := (n : ℝ) ^ ((13 : ℝ) / 12) with hY_def
  have hY : 0 < Y := Real.rpow_pos_of_pos hn0 _
  rw [Real.rpow_neg hn0.le, ← hY_def, ← div_eq_mul_inv, le_div_iff₀ hY] at key
  have hS0 : 0 ≤ Real.sqrt finalConstI := Real.sqrt_nonneg _
  have hS : (1344 * (t : ℝ) + 4) * Real.sqrt finalConstI
      ≤ (1344 * (t : ℝ) + 4) * (5 * 10 ^ 42) :=
    mul_le_mul_of_nonneg_left sqrt_finalConstI_le (by positivity)
  have hYn : (n : ℝ) ≤ Y := Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hX : (N : ℝ) ^ ((13 : ℝ) / 12) ≤ 4 * Y := by
    calc (N : ℝ) ^ ((13 : ℝ) / 12) ≤ (3 * (n : ℝ)) ^ ((13 : ℝ) / 12) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h3) (by norm_num)
      _ = (3 : ℝ) ^ ((13 : ℝ) / 12) * Y := Real.mul_rpow (by norm_num) hn0.le
      _ ≤ 4 * Y := mul_le_mul_of_nonneg_right three_rpow_le hY.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **The improved lower bound, public bipartition and at most one four-cycle (value oracle)**:
`N^{13/12}/(2·10⁴⁸) ≤ t`. -/
theorem unique_bipartite_detection_lowerI_std {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / (2 * 10 ^ 48) ≤ t := by
  have h := unique_bipartite_detection_lowerI hN (A.simToXor t) (2 * t) (xorComputes_simToXor hA)
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith

/-! ## Arbitrary graphs -/

variable {N : ℕ}

/-- A decider for all `N`-vertex graphs restricts to a decider for the public bipartition. -/
private lemma bip_of_graphI {W : Type} [Fintype W] [DecidableEq W]
    {A : QAlg (Sym2 (Fin N)) Bool Bool W} {t : ℕ}
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    XorComputesWithErrorOn (A.restrictIdx (crossIdx (show N / 2 + (N - N / 2) = N by omega))) t
      (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3) := by
  refine xorComputes_restrictIdx A _ t hA fun y =>
    ⟨liftBip (show N / 2 + (N - N / 2) = N by omega) y.1, adjRead_liftBip _ y.1, ?_⟩
  rw [Bool.eq_iff_iff, fourCycleAnswer_eq_true_iff, fourCycleAnswer_eq_true_iff, liftBip,
    hasFourCycle_map_iff]

/-- **The improved lower bound, four-cycle detection (XOR oracle on `Sym2 (Fin N)`).** For
`N ≥ 10⁴⁵`, an algorithm that decides whether an `N`-vertex graph contains a four-cycle, with `t`
XOR queries in the unordered adjacency model and error at most `1/3` on every `N`-vertex graph,
satisfies `N^{13/12}/10⁴⁸ ≤ t`. -/
theorem detection_lowerI (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 48 ≤ t :=
  unique_bipartite_detection_lowerI hN _ t (bip_of_graphI hA)

/-- **The improved lower bound, four-cycle detection (value oracle)**:
`N^{13/12}/(2·10⁴⁸) ≤ t`. -/
theorem detection_lowerI_std (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / (2 * 10 ^ 48) ≤ t := by
  have h := detection_lowerI hN (A.simToXor t) (2 * t) (xorComputes_simToXor hA)
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith

/-! ## The endpoints in the standard XOR model -/

/-- The library read, restricted along the inclusion of the distinct pairs, is the standard read. -/
private lemma padRead_some_val {N : ℕ} (G : SimpleGraph (Fin N)) :
    padRead (fun e : OffDiag N => some e.1) (adjRead G) = offRead G :=
  funext fun _ => rfl

/-- **The improved lower bound in the standard model, public bipartition and at most one
four-cycle, with the full adjacency oracle.** For `N ≥ 10⁴⁵`, an algorithm making `t` standard XOR
queries to the pairs of distinct vertices of `Fin N`, on any finite workspace, that decides whether
the graph contains a four-cycle with error at most `1/3` on every graph with at most one
four-cycle whose edges all join the public parts `{0, …, N/2 − 1}` and `{N/2, …, N − 1}`, has
`N^{13/12}/10⁴⁸ ≤ t`. -/
theorem unique_bipartite_detection_lowerI_plain_offDiag {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedBip (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 48 ≤ t := by
  have h : N / 2 + (N - N / 2) = N := Nat.add_sub_of_le (Nat.div_le_self N 2)
  refine unique_bipartite_detection_lowerI hN _ t
    (xorComputes_restrictIdx A.toXor (fun e : OffDiag N => crossIdx h e.1) t
      (xorComputes_toXor hA) fun y => ⟨y, ?_, ?_⟩)
  · funext e
    change adjRead (liftBip h y.1) e.1 = _
    rw [adjRead_liftBip]
    rfl
  · change fourCycleAnswer (liftBip h y.1) = fourCycleAnswer (bipGraph y.1)
    rw [Bool.eq_iff_iff, fourCycleAnswer_eq_true_iff, fourCycleAnswer_eq_true_iff, liftBip,
      hasFourCycle_map_iff]

/-- **The improved lower bound in the standard model.** For `N ≥ 10⁴⁵`, an algorithm making `t`
standard XOR queries to the pairs of distinct vertices, on any finite workspace, that decides
whether an `N`-vertex graph contains a four-cycle with error at most `1/3` on every graph, has
`N^{13/12}/10⁴⁸ ≤ t`. -/
theorem detection_lowerI_plain {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 48 ≤ t :=
  detection_lowerI hN _ t (xorComputes_restrictIdx A.toXor (fun e : OffDiag N => some e.1) t
    (xorComputes_toXor hA) fun G => ⟨G, padRead_some_val G, rfl⟩)

/-- **The promised endpoint of the improved four-cycle lower bound.** There are constants
`c > 0` and `N₀ ≥ 2` (namely `c = 10⁻⁴⁸` and `N₀ = 10⁴⁵`) such that every algorithm making `t`
standard XOR queries to the pairs of distinct vertices of `Fin N`, on any finite workspace `W`,
that decides whether the graph contains a four-cycle with error at most `1/3` on every graph with
at most one four-cycle whose edges all join the public parts `{0, …, N/2 − 1}` and
`{N/2, …, N − 1}`, has `c · N^{13/12} ≤ t`. -/
theorem promised_13_12 :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : PAlg (OffDiag N) Bool W) (t : ℕ),
        PlainComputesWithErrorOn A t
          (fun x : PromisedBip (N / 2) (N - N / 2) =>
            offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
          (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
          (1 / 3) →
        c * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ (t : ℝ) := by
  refine ⟨1 / 10 ^ 48, 10 ^ 45, by positivity, by norm_num, ?_⟩
  intro N hN W _ _ A t hA
  have h := unique_bipartite_detection_lowerI_plain_offDiag hN A t hA
  linarith

/-- **The detection endpoint of the improved four-cycle lower bound.** There are constants
`c > 0` and `N₀ ≥ 2` (namely `c = 10⁻⁴⁸` and `N₀ = 10⁴⁵`) such that every algorithm making `t`
standard XOR queries to the pairs of distinct vertices of `Fin N`, on any finite workspace `W`,
that decides whether an `N`-vertex graph contains a four-cycle with error at most `1/3` on every
graph, has `c · N^{13/12} ≤ t`. -/
theorem detection_13_12 :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : PAlg (OffDiag N) Bool W) (t : ℕ),
        PlainComputesWithErrorOn A t offRead
          (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3) →
        c * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ (t : ℝ) := by
  refine ⟨1 / 10 ^ 48, 10 ^ 45, by positivity, by norm_num, ?_⟩
  intro N hN W _ _ A t hA
  have h := detection_lowerI_plain hN A t hA
  linarith

end QuantumQueryProblems.FourCycle.Improved
