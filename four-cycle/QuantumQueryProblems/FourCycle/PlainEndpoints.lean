import QuantumQueryComplexity.Quantum.PlainSimulation
import QuantumQueryProblems.FourCycle.Basic
import QuantumQueryProblems.FourCycle.Lower.Main
import QuantumQueryProblems.FourCycle.Upper.Main

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Both bounds in the standard XOR model

The endpoints of `Lower.Main` and `Upper.Main` are stated in the library's oracle model: an
`N`-vertex graph is read through the index type `Sym2 (Fin N)`, which contains the diagonal pairs
(they read `0`), and the XOR oracle has an idle query index and a blank answer
(`QuantumQueryComplexity.Quantum.XorOracle`). This file restates both bounds in the library's
standard model (`QuantumQueryComplexity.Quantum.PlainOracle`): the query register ranges over
the **pairs of distinct vertices** (`OffDiag N`), the answer register is a bit, and a query maps
`|e, b, w⟩` to `|e, b ⊕ [e ∈ E(G)], w⟩`.
The constants are those of the XOR-model endpoints. Theorems 1 and 2 are those of [4C],
*A Superlinear Quantum Query Lower Bound and a Log-Free Upper Bound for Four-Cycle Detection*
(draft, December 2026).

* **Lower bounds** (`detection_lower_plain`, `unique_bipartite_detection_lower_plain`). A
  standard-model decider is a library decider with the same query count (`xorComputes_toXor`).
  For general graphs, the library's index restriction then extends it from the distinct pairs to
  all of `Sym2 (Fin N)` (a diagonal pair is never queried), and `Lower.detection_lower` applies.
  On the promised bipartite graphs it restricts instead to the cross pairs, the other pairs
  being known zeros (`unique_bipartite_detection_lower_plain_offDiag`).
* **Upper bounds** (`exists_plain_upper`, `detection_upper_plain`,
  `detection_upper_rms_plain`). The XOR-model algorithm of `Upper.Main` is restricted from
  `Sym2 (Fin N)` to the distinct pairs (diagonal pairs are known zeros) and simulated in the
  standard model with the same query count (`plainComputes_toPlain`). The distinct pairs form a
  nonempty index type once `N ≥ 2`, which the simulation needs to park its query register; for
  `N ≤ 1` the standard model has no basis states at all.
-/

namespace QuantumQueryProblems.FourCycle.Plain

open QuantumQueryComplexity QuantumQueryComplexity.Plain Finset Lower Upper

/-- **The pairs of distinct vertices** of `Fin N`: the index type of the standard adjacency
oracle. -/
abbrev OffDiag (N : ℕ) : Type := {e : Sym2 (Fin N) // ¬ e.IsDiag}

/-- **The standard adjacency read**: the bit of the pair `{u, v}` of distinct vertices is `1` iff
`uv` is an edge. -/
noncomputable def offRead {N : ℕ} (G : SimpleGraph (Fin N)) : OffDiag N → Bool :=
  fun e => adjRead G e.1

/-- A pair of distinct vertices, for `N ≥ 2`. -/
def offDiagPoint {N : ℕ} (hN : 2 ≤ N) : OffDiag N :=
  ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Sym2.mk_isDiag_iff, Fin.ext_iff]⟩

/-- The library read, restricted along the inclusion of the distinct pairs, is the standard read.
(The converse direction, padding the standard read with diagonal zeros, is `padRead_offIdx`.) -/
private lemma padRead_some_val {N : ℕ} (G : SimpleGraph (Fin N)) :
    padRead (fun e : OffDiag N => some e.1) (adjRead G) = offRead G :=
  funext fun _ => rfl

/-- **The restriction to the distinct pairs**: a diagonal pair is a known zero. -/
noncomputable def offIdx {N : ℕ} (e : Sym2 (Fin N)) : Option (OffDiag N) :=
  if h : e.IsDiag then none else some ⟨e, h⟩

/-- The library read is the standard read padded with zeros on the diagonal. -/
private lemma padRead_offIdx {N : ℕ} (G : SimpleGraph (Fin N)) :
    padRead offIdx (offRead G) = adjRead G := by
  funext e
  by_cases h : e.IsDiag
  · have he : e ∉ G.edgeSet := fun he => G.not_isDiag_of_mem_edgeSet he h
    simp [padRead, offIdx, h, adjRead, he]
  · simp [padRead, offIdx, h, offRead]

/-! ## Lower bounds -/

/-- **[4C] Theorem 1 in the standard model.** For `N ≥ 10⁴⁵`, an algorithm making `t` standard XOR
queries to the pairs of distinct vertices, on any finite workspace, that decides whether an
`N`-vertex graph contains a four-cycle with error at most `1/3` on every graph, has
`N^{19/18}/10⁴⁸ ≤ t`. -/
theorem detection_lower_plain {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  detection_lower hN _ t (xorComputes_restrictIdx A.toXor (fun e : OffDiag N => some e.1) t
    (xorComputes_toXor hA) fun G => ⟨G, padRead_some_val G, rfl⟩)

/-- **[4C] Theorem 1 in the standard model, public bipartition and at most one four-cycle.** For
`N ≥ 10⁴⁵`, an algorithm making `t` standard XOR queries to the cross-edge bits of a graph on the
public parts `Fin (N / 2)` and `Fin (N - N / 2)`, that decides whether the graph contains a
four-cycle with error at most `1/3` on every such graph with at most one four-cycle, has
`N^{19/18}/10⁴⁸ ≤ t`. -/
theorem unique_bipartite_detection_lower_plain {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  unique_bipartite_detection_lower hN A.toXor t (xorComputes_toXor hA)

/-- **[4C] Theorem 1 in the standard model, public bipartition and at most one four-cycle, with
the full adjacency oracle.** For `N ≥ 10⁴⁵`, an algorithm making `t` standard XOR queries to the
pairs of distinct vertices of `Fin N`, on any finite workspace, that decides whether the graph
contains a four-cycle with error at most `1/3` on every graph with at most one four-cycle whose
edges all join the public parts `{0, …, N/2 − 1}` and `{N/2, …, N − 1}`, has
`N^{19/18}/10⁴⁸ ≤ t`. The promised graphs are those of `unique_bipartite_detection_lower_plain`,
placed on `Fin N` by `liftBip`. Every pair inside a part is a known zero, so restricting the
algorithm to the cross pairs (`crossIdx`) gives a decider for `unique_bipartite_detection_lower`
with the same query count. -/
theorem unique_bipartite_detection_lower_plain_offDiag {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedBip (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t := by
  have h : N / 2 + (N - N / 2) = N := Nat.add_sub_of_le (Nat.div_le_self N 2)
  refine unique_bipartite_detection_lower hN _ t
    (xorComputes_restrictIdx A.toXor (fun e : OffDiag N => crossIdx h e.1) t
      (xorComputes_toXor hA) fun y => ⟨y, ?_, ?_⟩)
  · funext e
    change adjRead (liftBip h y.1) e.1 = _
    rw [adjRead_liftBip]
    rfl
  · change fourCycleAnswer (liftBip h y.1) = fourCycleAnswer (bipGraph y.1)
    rw [Bool.eq_iff_iff, fourCycleAnswer_eq_true_iff, fourCycleAnswer_eq_true_iff, liftBip,
      hasFourCycle_map_iff]

/-! ## Upper bounds -/

/-- A library XOR-model decider for graphs read through `Sym2 (Fin N)` gives a standard-model
decider through the distinct pairs, with the same query count, for `N ≥ 2`. -/
private lemma plain_of_xorQueryCounts {N : ℕ} (hN : 2 ≤ N) {X : Type} [Fintype X]
    (g : X → SimpleGraph (Fin N)) {q : ℕ}
    (hq : q ∈ XorQueryCounts (fun x => adjRead (g x)) (fun x => fourCycleAnswer (g x)) (1 / 3)) :
    q ∈ PlainQueryCounts (fun x => offRead (g x)) (fun x => fourCycleAnswer (g x)) (1 / 3) := by
  obtain ⟨V, _, _, C, hC⟩ := hq
  have hD := xorComputes_restrictIdx C offIdx q hC fun x => ⟨x, (padRead_offIdx (g x)).symm, rfl⟩
  -- The workspace and its instances are read off the simulation's type.
  exact ⟨_, _, _, (C.restrictIdx offIdx).toPlain (offDiagPoint hN),
    plainComputes_toPlain (offDiagPoint hN) hD⟩

/-- **[4C] Theorem 2 in the standard model, the algorithm.** For `N ≥ 2`, some algorithm on a
finite workspace decides four-cycle detection on every graph on `Fin N` with error at most `1/3`,
using at most `2K·2^{1/4}·N^{5/4}` standard XOR queries to the pairs of distinct vertices,
`K = 8192(1 + √55)`. -/
theorem exists_plain_upper {N : ℕ} (hN : 2 ≤ N) :
    ∃ q ∈ PlainQueryCounts (fun G : SimpleGraph (Fin N) => offRead G)
        (fun G => fourCycleAnswer G) (1 / 3),
      (q : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  obtain ⟨q, hq, hle⟩ := exists_queryCount_upper N
  refine ⟨2 * q, plain_of_xorQueryCounts hN id (two_mul_mem_xorQueryCounts_of_std hq), ?_⟩
  push_cast
  linarith

/-- **[4C] Theorem 2 in the standard model.** For `N ≥ 2`, four-cycle detection on all graphs on
`Fin N` has bounded-error query complexity at most `2K·2^{1/4}·N^{5/4}` in the standard XOR model
with the pairs of distinct vertices as indices, `K = 8192(1 + √55)`. -/
theorem detection_upper_plain {N : ℕ} (hN : 2 ≤ N) :
    (plainQQueryOn (fun G : SimpleGraph (Fin N) => offRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  obtain ⟨q, hq, hle⟩ := exists_plain_upper hN
  exact (Nat.cast_le.mpr (Nat.sInf_le hq)).trans hle

open Classical in
/-- **[4C] Theorem 2 under a degree promise, in the standard model.** For `N ≥ 2`, every promise
`P` on graphs on `Fin N` and every `D ≥ 1` such that each promised graph without a four-cycle has
`∑_v deg(v)² ≤ N D²`, four-cycle detection on `{G // P G}` has bounded-error query complexity at
most `2K·N·√D` in the standard XOR model with the pairs of distinct vertices as indices. Positive
inputs may have any degrees. -/
theorem detection_upper_rms_plain {N : ℕ} (hN : 2 ≤ N) (P : SimpleGraph (Fin N) → Prop)
    [DecidablePred P] {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    (plainQQueryOn (fun x : {G // P G} => offRead x.val) (fun x => fourCycleAnswer x.val)
      (1 / 3) : ℝ) ≤ 2 * upperConst * N * Real.sqrt D := by
  obtain ⟨q, hq, hle⟩ := exists_queryCount_family (fun x : {G // P G} => x.val) hD
    fun x hx => (sum_card_nbrs_sq x.val).trans_le (hP x.val x.2 hx)
  have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.sInf_le
    (plain_of_xorQueryCounts hN (fun x : {G // P G} => x.val)
      (two_mul_mem_xorQueryCounts_of_std hq)))
  push_cast at h
  unfold plainQQueryOn
  linarith

end QuantumQueryProblems.FourCycle.Plain
