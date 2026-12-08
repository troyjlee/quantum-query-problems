import QuantumQueryProblems.FourCycle.PlainEndpoints

/-! # Four-cycle detection: checking the headline theorem statements

Each `check_…` theorem below restates a theorem shown in `README.md` in this folder, word for
word, and proves it by citing the library. If this file compiles, the library proves exactly
these statements. After every theorem, `#print axioms`, guarded by `#guard_msgs`, confirms that
the proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
no `sorry` and no extra assumption. Compiling fails if any of these checks fails.

The other theorems prove the small facts the page relies on: the unfolded forms of the library
definitions that the page quotes, facts about the inputs (the adjacency read, the placement of
the bipartite graphs on `Fin N`, the number of their four-cycles), that the hypotheses of the
lower bounds can be met, the paper's own form of the bipartite lower bound, the numbers the page
gives for the lower bound, the paper's rounded constants for the upper bound, and the existence
of the algorithm behind the upper bound under a degree promise. The `example`s are the page's
examples.

Run from the root of the repository, after building the import (see `README.md` in this
folder):

    lake env lean papers/four-cycle/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace FourCycleHeadlineVerification

/-! ## The standard query model: unfolded definitions -/

section Model

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open scoped Matrix

variable {ι W O : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] in
/-- A query flips the answer bit by the queried input bit and changes nothing else. -/
theorem plainOracleMap_unfold (a : ι → Bool) (i : ι) (b : Bool) (w : W) :
    plainOracleMap a ((i, b, w) : PBasis ι W) = (i, xor b (a i), w) :=
  rfl

/-- info: 'FourCycleHeadlineVerification.plainOracleMap_unfold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.plainOracleMap_unfold

/-- The oracle matrix permutes the basis by `plainOracleMap`. -/
theorem plainOracleMat_mulVec_unfold (a : ι → Bool) (ψ : PBasis ι W → ℂ) (p : PBasis ι W) :
    (plainOracleMat a *ᵥ ψ) p = ψ (plainOracleMap a p) :=
  plainOracleMat_mulVec_apply a ψ p

/-- info: 'FourCycleHeadlineVerification.plainOracleMat_mulVec_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.plainOracleMat_mulVec_unfold

/-- The state before any query: the first unitary applied to the initial vector. -/
theorem plainState_zero_unfold (A : PAlg ι O W) (a : ι → Bool) :
    A.state a 0 = A.step 0 *ᵥ A.init :=
  rfl

/-- info: 'FourCycleHeadlineVerification.plainState_zero_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.plainState_zero_unfold

/-- The state after `t + 1` queries: a query, then the next input-independent unitary. -/
theorem plainState_succ_unfold (A : PAlg ι O W) (a : ι → Bool) (t : ℕ) :
    A.state a (t + 1) = A.step (t + 1) *ᵥ (plainOracleMat a *ᵥ A.state a t) :=
  rfl

/-- info: 'FourCycleHeadlineVerification.plainState_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.plainState_succ_unfold

/-- A state is a unit vector. -/
theorem isQState_unfold {H : Type} [Fintype H] (ψ : H → ℂ) :
    IsQState ψ ↔ ∑ h, Complex.normSq (ψ h) = 1 :=
  Iff.rfl

/-- info: 'FourCycleHeadlineVerification.isQState_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.isQState_unfold

/-- The probability of output `o`: the squared amplitude on the basis states read out as `o`. -/
theorem qProb_unfold {H : Type} [Fintype H] [DecidableEq O] (p : H → O) (ψ : H → ℂ) (o : O) :
    qProb p ψ o = ∑ h, if p h = o then Complex.normSq (ψ h) else 0 :=
  rfl

/-- info: 'FourCycleHeadlineVerification.qProb_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.qProb_unfold

/-- Error at most `ε`: the right output with probability at least `1 − ε` on every input. -/
theorem plainComputesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : PAlg ι O W) (q : ℕ)
    (read : X → ι → Bool) (f : X → O) (ε : ℝ) :
    PlainComputesWithErrorOn A q read f ε
      ↔ ∀ x : X, 1 - ε ≤ qProb A.readout (A.state (read x) q) (f x) :=
  Iff.rfl

/-- info: 'FourCycleHeadlineVerification.plainComputesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.plainComputesWithErrorOn_unfold

/-- The query complexity is the least achievable query count, and `0` if there is none. -/
theorem plainQQueryOn_unfold {X : Type} [DecidableEq O] (read : X → ι → Bool) (f : X → O)
    (ε : ℝ) :
    plainQQueryOn read f ε
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg ι O W),
          PlainComputesWithErrorOn A q read f ε} :=
  rfl

/-- info: 'FourCycleHeadlineVerification.plainQQueryOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.plainQQueryOn_unfold

end Model

/-! ## The library's own XOR oracle -/

section LibraryModel

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open scoped Matrix

variable {ι W O : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] in
/-- On a query index, the library's XOR oracle XORs the input bit into a nonblank answer. -/
theorem xorOracleMap_some_unfold (a : ι → Bool) (i : ι) (b : Bool) (w : W) :
    xorOracleMap a ((some i, some b, w) : QBasis ι Bool W) = (some i, some (xor b (a i)), w) :=
  rfl

/-- info: 'FourCycleHeadlineVerification.xorOracleMap_some_unfold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.xorOracleMap_some_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] in
/-- It acts as the identity on a blank answer. -/
theorem xorOracleMap_blank_unfold (a : ι → Bool) (i : ι) (w : W) :
    xorOracleMap a ((some i, none, w) : QBasis ι Bool W) = (some i, none, w) :=
  rfl

/-- info: 'FourCycleHeadlineVerification.xorOracleMap_blank_unfold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.xorOracleMap_blank_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] in
/-- It acts as the identity when no query is made. -/
theorem xorOracleMap_idle_unfold (a : ι → Bool) (t : Option Bool) (w : W) :
    xorOracleMap a ((none, t, w) : QBasis ι Bool W) = (none, t, w) :=
  rfl

/-- info: 'FourCycleHeadlineVerification.xorOracleMap_idle_unfold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.xorOracleMap_idle_unfold

/-- Error at most `ε` with the library's XOR oracle. -/
theorem xorComputesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : QAlg ι Bool O W) (q : ℕ)
    (read : X → ι → Bool) (f : X → O) (ε : ℝ) :
    XorComputesWithErrorOn A q read f ε
      ↔ ∀ x : X, 1 - ε ≤ qProb A.readout (xorState A (read x) q) (f x) :=
  Iff.rfl

/-- info: 'FourCycleHeadlineVerification.xorComputesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.xorComputesWithErrorOn_unfold

/-- The XOR state before any query. -/
theorem xorState_zero_unfold (A : QAlg ι Bool O W) (a : ι → Bool) :
    xorState A a 0 = A.step 0 *ᵥ A.init :=
  rfl

/-- info: 'FourCycleHeadlineVerification.xorState_zero_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.xorState_zero_unfold

/-- The XOR state after `t + 1` queries. -/
theorem xorState_succ_unfold (A : QAlg ι Bool O W) (a : ι → Bool) (t : ℕ) :
    xorState A a (t + 1) = A.step (t + 1) *ᵥ (xorOracleMat a *ᵥ xorState A a t) :=
  rfl

/-- info: 'FourCycleHeadlineVerification.xorState_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.xorState_succ_unfold

/-- The XOR-model query complexity, like the standard one, is an infimum. -/
theorem xorQQueryOn_unfold {X : Type} [DecidableEq O] (read : X → ι → Bool) (f : X → O)
    (ε : ℝ) :
    xorQQueryOn read f ε
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι Bool O W),
          XorComputesWithErrorOn A q read f ε} :=
  rfl

/-- info: 'FourCycleHeadlineVerification.xorQQueryOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.xorQQueryOn_unfold

theorem check_plainQueryCounts_eq {X : Type} [Nonempty ι] [DecidableEq O] (read : X → ι → Bool)
    (f : X → O) (ε : ℝ) : PlainQueryCounts read f ε = XorQueryCounts read f ε :=
  QuantumQueryComplexity.Plain.plainQueryCounts_eq read f ε

/-- info: 'FourCycleHeadlineVerification.check_plainQueryCounts_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_plainQueryCounts_eq

end LibraryModel

/-! ## Graphs, the adjacency read and the bipartite inputs -/

section Graphs

open QuantumQueryComplexity QuantumQueryComplexity.Plain Finset
open QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Lower
open QuantumQueryProblems.FourCycle.Plain

/-- The answer is `true` exactly when `G` has four distinct vertices `a, b, c, d` with the edges
`ab, bc, cd, da`; the chords may or may not be edges. -/
theorem fourCycleAnswer_unfold {V : Type} (G : SimpleGraph V) :
    fourCycleAnswer G = true ↔ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a :=
  fourCycleAnswer_eq_true_iff G

/-- info: 'FourCycleHeadlineVerification.fourCycleAnswer_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.fourCycleAnswer_unfold

/-- The bit of a pair `{u, v}` of distinct vertices is `1` exactly when `uv` is an edge. -/
theorem offRead_adj {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) (h : u ≠ v) :
    offRead G ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ↔ G.Adj u v := by
  simp [offRead, adjRead]

/-- info: 'FourCycleHeadlineVerification.offRead_adj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.offRead_adj

/-- Diagonal pairs read `0` in the library's read through `Sym2 (Fin N)`. -/
theorem adjRead_diag {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    adjRead G s(v, v) = false := by
  simp [adjRead]

/-- info: 'FourCycleHeadlineVerification.adjRead_diag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.adjRead_diag

/-- For `N ≤ 1` there is no pair of distinct vertices. -/
theorem offDiag_isEmpty {N : ℕ} (hN : N ≤ 1) : IsEmpty (OffDiag N) := by
  have := Fin.subsingleton_iff_le_one.mpr hN
  refine ⟨fun ⟨e, he⟩ => he ?_⟩
  induction e using Sym2.ind with
  | h u v => exact Sym2.mk_isDiag_iff.mpr (Subsingleton.elim u v)

/-- info: 'FourCycleHeadlineVerification.offDiag_isEmpty' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.offDiag_isEmpty

/-- So for `N ≤ 1` the standard model has no algorithm: its basis is empty, and no vector on an
empty basis is a unit vector. -/
theorem no_plain_algorithm {N : ℕ} (hN : N ≤ 1) {O W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) O W) : False := by
  have := offDiag_isEmpty hN
  have h := A.init_isQState
  simp [IsQState, qNormSq] at h

/-- info: 'FourCycleHeadlineVerification.no_plain_algorithm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.no_plain_algorithm

/-- `liftBip` places row `i` at vertex `i`, … -/
theorem bipEmb_inl {n m N : ℕ} (h : n + m = N) (i : Fin n) :
    ((bipEmb h (.inl i) : Fin N) : ℕ) = i := by
  simp [bipEmb]

/-- info: 'FourCycleHeadlineVerification.bipEmb_inl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.bipEmb_inl

/-- … and column `j` at vertex `n + j`. -/
theorem bipEmb_inr {n m N : ℕ} (h : n + m = N) (j : Fin m) :
    ((bipEmb h (.inr j) : Fin N) : ℕ) = n + j := by
  simp [bipEmb]

/-- info: 'FourCycleHeadlineVerification.bipEmb_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.bipEmb_inr

/-- Row `i` and column `j` are adjacent in `liftBip h x` exactly when `x (i, j)` is `true`. -/
theorem liftBip_adj_cross {n m N : ℕ} (h : n + m = N) (x : Fin n × Fin m → Bool) (i : Fin n)
    (j : Fin m) : (liftBip h x).Adj (bipEmb h (.inl i)) (bipEmb h (.inr j)) ↔ x (i, j) = true :=
  SimpleGraph.map_adj_apply

/-- info: 'FourCycleHeadlineVerification.liftBip_adj_cross' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.liftBip_adj_cross

/-- Every edge of `liftBip h x` joins a vertex below `n` to a vertex at or above `n`. -/
theorem liftBip_adj_parts {n m N : ℕ} (h : n + m = N) (x : Fin n × Fin m → Bool) {u v : Fin N}
    (huv : (liftBip h x).Adj u v) : ((u : ℕ) < n ∧ n ≤ (v : ℕ)) ∨ ((v : ℕ) < n ∧ n ≤ (u : ℕ)) := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
  rcases a with i | j <;> rcases b with i' | j'
  · exact absurd hab (bipGraph_not_adj_inl_inl x i i')
  · left; simp [bipEmb_inl, bipEmb_inr, i.2]
  · right; simp [bipEmb_inl, bipEmb_inr, i'.2]
  · exact absurd hab (bipGraph_not_adj_inr_inr x j j')

/-- info: 'FourCycleHeadlineVerification.liftBip_adj_parts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.liftBip_adj_parts

/-- An injective vertex map preserves the four-cycle condition. -/
theorem isFourCycle_map_iff {V V' : Type} (f : V ↪ V') (G : SimpleGraph V) (a b c d : V) :
    IsFourCycle (G.map f) (f a) (f b) (f c) (f d) ↔ IsFourCycle G a b c d := by
  simp only [IsFourCycle, SimpleGraph.map_adj_apply, f.injective.ne_iff]

/-- info: 'FourCycleHeadlineVerification.isFourCycle_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.isFourCycle_map_iff

/-- The edges of the image of a cycle are the images of its edges. -/
theorem cycleEdges_map {V V' : Type} [DecidableEq V] [DecidableEq V'] (f : V ↪ V') (a b c d : V) :
    (cycleEdges a b c d).image (Sym2.map f) = cycleEdges (f a) (f b) (f c) (f d) := by
  simp [cycleEdges, Finset.image_insert, Sym2.map_mk]

/-- info: 'FourCycleHeadlineVerification.cycleEdges_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.cycleEdges_map

/-- An isomorphic copy of a graph has as many four-cycles. -/
theorem card_fourCycles_map {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] (e : V ≃ V') (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G.map e.toEmbedding).Adj] :
    #(fourCycles (G.map e.toEmbedding)) = #(fourCycles G) := by
  have hinj : Function.Injective (fun S : Finset (Sym2 V) => S.image (Sym2.map e)) :=
    fun S T h => Finset.image_injective (Sym2.map.injective e.injective) h
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext S
  simp only [fourCycles, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, c, d, h, rfl⟩
    refine ⟨cycleEdges (e.symm a) (e.symm b) (e.symm c) (e.symm d),
      ⟨e.symm a, e.symm b, e.symm c, e.symm d, ?_, rfl⟩, ?_⟩
    · rw [← isFourCycle_map_iff e.toEmbedding]
      simpa using h
    · have := cycleEdges_map e.toEmbedding (e.symm a) (e.symm b) (e.symm c) (e.symm d)
      simpa using this
  · rintro ⟨S, ⟨a, b, c, d, h, rfl⟩, rfl⟩
    refine ⟨e a, e b, e c, e d, ?_, ?_⟩
    · exact (isFourCycle_map_iff e.toEmbedding G a b c d).mpr h
    · have := cycleEdges_map e.toEmbedding a b c d
      simpa using this.symm

/-- info: 'FourCycleHeadlineVerification.card_fourCycles_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.card_fourCycles_map

open Classical in
/-- The `N`-vertex graph `liftBip h x` has as many four-cycles as `bipGraph x`. -/
theorem card_fourCycles_liftBip {n m N : ℕ} (h : n + m = N) (x : Fin n × Fin m → Bool) :
    #(fourCycles (liftBip h x)) = #(fourCycles (bipGraph x)) := by
  unfold liftBip bipEmb
  convert card_fourCycles_map (finSumFinEquiv.trans (finCongr h)) (bipGraph x)

/-- info: 'FourCycleHeadlineVerification.card_fourCycles_liftBip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.card_fourCycles_liftBip

/-- The degree of a vertex does not depend on how adjacency is decided (relevant to the
`open Classical in` before the degree-promise statements). -/
theorem degree_instance_irrelevant {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N)
    (i₁ i₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree _ G v i₁ = @SimpleGraph.degree _ G v i₂ := by
  congr
  exact Subsingleton.elim _ _

/-- info: 'FourCycleHeadlineVerification.degree_instance_irrelevant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.degree_instance_irrelevant

end Graphs

/-! ## Theorem 1: the lower bound, in the standard model -/

section LowerPlain

open QuantumQueryComplexity QuantumQueryComplexity.Plain Finset
open QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Lower
open QuantumQueryProblems.FourCycle.Upper QuantumQueryProblems.FourCycle.Plain

theorem check_detection_lower_plain {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  QuantumQueryProblems.FourCycle.Plain.detection_lower_plain hN A t hA

/-- info: 'FourCycleHeadlineVerification.check_detection_lower_plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_detection_lower_plain

theorem check_unique_bipartite_detection_lower_plain_offDiag {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedBip (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  QuantumQueryProblems.FourCycle.Plain.unique_bipartite_detection_lower_plain_offDiag hN A t hA

/-- info: 'FourCycleHeadlineVerification.check_unique_bipartite_detection_lower_plain_offDiag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_unique_bipartite_detection_lower_plain_offDiag

theorem check_unique_bipartite_detection_lower_plain {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  QuantumQueryProblems.FourCycle.Plain.unique_bipartite_detection_lower_plain hN A t hA

/-- info: 'FourCycleHeadlineVerification.check_unique_bipartite_detection_lower_plain' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_unique_bipartite_detection_lower_plain

/-- **The hypothesis of the first claim can be met**: for `N ≥ 2` some standard algorithm, on a
finite workspace, decides four-cycle detection on every graph with error at most `1/3`. -/
theorem detection_lower_hypothesis_satisfiable {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
        (1 / 3) := by
  obtain ⟨q, ⟨W, hW, hW', A, hA⟩, -⟩ := exists_plain_upper hN
  exact ⟨W, hW, hW', A, q, hA⟩

/-- info: 'FourCycleHeadlineVerification.detection_lower_hypothesis_satisfiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.detection_lower_hypothesis_satisfiable

/-- **The hypothesis of the second claim can be met**, by the same algorithm. -/
theorem bipartite_lower_hypothesis_satisfiable {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      PlainComputesWithErrorOn A t
        (fun x : PromisedBip (N / 2) (N - N / 2) =>
          offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
        (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
        (1 / 3) := by
  obtain ⟨q, ⟨W, hW, hW', A, hA⟩, -⟩ := exists_plain_upper hN
  exact ⟨W, hW, hW', A, q, fun x => hA _⟩

/-- info: 'FourCycleHeadlineVerification.bipartite_lower_hypothesis_satisfiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.bipartite_lower_hypothesis_satisfiable

/-- **The query complexity form**: for `N ≥ 10⁴⁵` the least number of standard queries with which
some algorithm decides four-cycle detection on all graphs with error `1/3` is at least
`N^{19/18}/10⁴⁸`. (The set of achievable counts is nonempty, so this least element is a real
count, not the value `0` of an empty set.) -/
theorem detection_lower_qQuery {N : ℕ} (hN : 10 ^ 45 ≤ N) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48
      ≤ plainQQueryOn (fun G : SimpleGraph (Fin N) => offRead G) (fun G => fourCycleAnswer G)
        (1 / 3) := by
  obtain ⟨q, hq, -⟩ := exists_plain_upper (le_trans (by norm_num) hN : 2 ≤ N)
  obtain ⟨W, _, _, A, hA⟩ := Nat.sInf_mem ⟨q, hq⟩
  exact detection_lower_plain hN A _ hA

/-- info: 'FourCycleHeadlineVerification.detection_lower_qQuery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.detection_lower_qQuery

open Classical in
/-- **The second claim in the paper's words**: correctness is required only on the graphs on
`Fin N` whose edges all join `{0, …, N/2 − 1}` to `{N/2, …, N − 1}` and that have at most one
four-cycle. Every promised input of the Lean statement is such a graph, so the Lean statement
gives this one. -/
theorem bipartite_lower_paper_form {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun G : {G : SimpleGraph (Fin N) //
          (∀ u v, G.Adj u v → ((u : ℕ) < N / 2 ↔ N / 2 ≤ (v : ℕ))) ∧ #(fourCycles G) ≤ 1} =>
        offRead G.1)
      (fun G => fourCycleAnswer G.1) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t := by
  refine check_unique_bipartite_detection_lower_plain_offDiag hN A t fun x => ?_
  have hparts : ∀ u v, (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1).Adj u v →
      ((u : ℕ) < N / 2 ↔ N / 2 ≤ (v : ℕ)) := fun u v huv => by
    rcases liftBip_adj_parts _ x.1 huv with h | h <;> omega
  have hcount : #(fourCycles (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) ≤ 1 := by
    rw [card_fourCycles_liftBip]
    convert x.2
  exact hA ⟨_, hparts, hcount⟩

/-- info: 'FourCycleHeadlineVerification.bipartite_lower_paper_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.bipartite_lower_paper_form

/-- **At the threshold** `N = 10⁴⁵` the bound `N^{19/18}/10⁴⁸ = 10^{-1/2}` is below `1`. -/
theorem lower_bound_at_threshold : ((10 ^ 45 : ℕ) : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 < 1 := by
  have h : ((10 ^ 45 : ℕ) : ℝ) ^ ((19 : ℝ) / 18) = (10 : ℝ) ^ ((95 : ℝ) / 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) 45,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (10 : ℝ) ^ ((95 : ℝ) / 2) < (10 : ℝ) ^ ((48 : ℕ) : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  rw [h, div_lt_one (by positivity)]
  rw [Real.rpow_natCast] at h2
  simpa using h2

/-- info: 'FourCycleHeadlineVerification.lower_bound_at_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.lower_bound_at_threshold

/-- **The bound is below `N`** for every `N` with `1 ≤ N < 10⁸⁶⁴`, … -/
theorem lower_bound_lt_self {N : ℕ} (h1 : 1 ≤ N) (h : N < 10 ^ 864) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 < N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast h1
  have hsplit : (N : ℝ) ^ ((19 : ℝ) / 18) = N * (N : ℝ) ^ ((1 : ℝ) / 18) := by
    rw [show (19 : ℝ) / 18 = 1 + 1 / 18 by norm_num, Real.rpow_add hN0, Real.rpow_one]
  have hlt : (N : ℝ) ^ ((1 : ℝ) / 18) < 10 ^ 48 := by
    have hNlt : (N : ℝ) < (10 : ℝ) ^ (864 : ℕ) := by
      have := (Nat.cast_lt (α := ℝ)).mpr h
      rwa [Nat.cast_pow, Nat.cast_ofNat] at this
    calc (N : ℝ) ^ ((1 : ℝ) / 18) < ((10 : ℝ) ^ (864 : ℕ)) ^ ((1 : ℝ) / 18) :=
          Real.rpow_lt_rpow hN0.le hNlt (by norm_num)
      _ = 10 ^ 48 := by
          rw [← Real.rpow_natCast (10 : ℝ) 864, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (10 : ℝ) 48]
          norm_num
  rw [hsplit, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left hlt hN0

/-- info: 'FourCycleHeadlineVerification.lower_bound_lt_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.lower_bound_lt_self

/-- … and equal to `N` at `N = 10⁸⁶⁴`. -/
theorem lower_bound_at_crossover :
    ((10 ^ 864 : ℕ) : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 = ((10 ^ 864 : ℕ) : ℝ) := by
  have h : ((10 ^ 864 : ℕ) : ℝ) ^ ((19 : ℝ) / 18) = (10 : ℝ) ^ (912 : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) 864,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (10 : ℝ) 912]
    norm_num
  rw [h, Nat.cast_pow, Nat.cast_ofNat, div_eq_iff (by positivity), ← pow_add]

/-- info: 'FourCycleHeadlineVerification.lower_bound_at_crossover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.lower_bound_at_crossover

end LowerPlain

/-! ## Theorem 1 in the library's own model -/

section LowerLibrary

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Lower

variable {N : ℕ}

theorem check_detection_lower (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  QuantumQueryProblems.FourCycle.Lower.detection_lower hN A t hA

/-- info: 'FourCycleHeadlineVerification.check_detection_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_detection_lower

end LowerLibrary

/-! ## Theorem 2: the upper bound, in the standard model -/

section UpperPlain

open QuantumQueryComplexity QuantumQueryComplexity.Plain Finset
open QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Lower
open QuantumQueryProblems.FourCycle.Upper QuantumQueryProblems.FourCycle.Plain

theorem check_exists_plain_upper {N : ℕ} (hN : 2 ≤ N) :
    ∃ q ∈ PlainQueryCounts (fun G : SimpleGraph (Fin N) => offRead G)
        (fun G => fourCycleAnswer G) (1 / 3),
      (q : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  QuantumQueryProblems.FourCycle.Plain.exists_plain_upper hN

/-- info: 'FourCycleHeadlineVerification.check_exists_plain_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_exists_plain_upper

theorem check_detection_upper_plain {N : ℕ} (hN : 2 ≤ N) :
    (plainQQueryOn (fun G : SimpleGraph (Fin N) => offRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  QuantumQueryProblems.FourCycle.Plain.detection_upper_plain hN

/-- info: 'FourCycleHeadlineVerification.check_detection_upper_plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_detection_upper_plain

open Classical in
theorem check_detection_upper_rms_plain {N : ℕ} (hN : 2 ≤ N) (P : SimpleGraph (Fin N) → Prop)
    [DecidablePred P] {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    (plainQQueryOn (fun x : {G // P G} => offRead x.val) (fun x => fourCycleAnswer x.val)
      (1 / 3) : ℝ) ≤ 2 * upperConst * N * Real.sqrt D :=
  QuantumQueryProblems.FourCycle.Plain.detection_upper_rms_plain hN P hD hP

/-- info: 'FourCycleHeadlineVerification.check_detection_upper_rms_plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_detection_upper_rms_plain

/-- **The paper's rounded constants**: `2K < 1.4·10⁵` and `2K·2^{1/4} < 1.7·10⁵`, for
`K = upperConst = 8192(1 + √55)`. -/
theorem upperConst_bounds :
    2 * upperConst < 1.4 * 10 ^ 5 ∧ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) < 1.7 * 10 ^ 5 := by
  have h55 : Real.sqrt 55 < 7.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) < 1.19 := by
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
    have h4 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← pow_lt_pow_iff_left₀ h0 (by norm_num) (by norm_num : (4 : ℕ) ≠ 0), h4]
    norm_num
  have h2' : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
  have hs : 0 ≤ Real.sqrt 55 := Real.sqrt_nonneg _
  unfold upperConst
  constructor
  · nlinarith
  · nlinarith

/-- info: 'FourCycleHeadlineVerification.upperConst_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.upperConst_bounds

/-- **The first claim with the paper's constant**: for `N ≥ 2`, some standard algorithm decides
four-cycle detection on all graphs with at most `1.7·10⁵ N^{5/4}` queries. -/
theorem detection_upper_paper_constant {N : ℕ} (hN : 2 ≤ N) :
    ∃ q ∈ PlainQueryCounts (fun G : SimpleGraph (Fin N) => offRead G)
        (fun G => fourCycleAnswer G) (1 / 3),
      (q : ℝ) ≤ 1.7 * 10 ^ 5 * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  obtain ⟨q, hq, hle⟩ := exists_plain_upper hN
  refine ⟨q, hq, hle.trans ?_⟩
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul_of_nonneg_right upperConst_bounds.2.le hN0

/-- info: 'FourCycleHeadlineVerification.detection_upper_paper_constant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.detection_upper_paper_constant

/-- **The size of the constant**: for `N ≤ 10⁷` the bound `2K·2^{1/4}·N^{5/4}` is at least
`N(N − 1)/2`, the number of pairs, which is what reading the whole graph costs. -/
theorem upper_bound_vs_trivial {N : ℕ} (hN : N ≤ 10 ^ 7) :
    (N : ℝ) * (N - 1) / 2 ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  have hK : (65536 : ℝ) ≤ upperConst := by
    have h7 : (7 : ℝ) ≤ Real.sqrt 55 := Real.le_sqrt_of_sq_le (by norm_num)
    unfold upperConst
    linarith
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hC : (131072 : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) := by nlinarith
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have := upperConst_bounds
    simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hpos
  have hNle : (N : ℝ) ≤ 10 ^ 7 := by exact_mod_cast hN
  have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ 262144 := by
    have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hN0.le _
    rw [← pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : (4 : ℕ) ≠ 0),
      ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
    calc (N : ℝ) ^ (3 : ℕ) ≤ (10 ^ 7) ^ 3 := pow_le_pow_left₀ hN0.le hNle 3
      _ ≤ _ := by norm_num
  have hsplit : (N : ℝ) * N = (N : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hN0]
    norm_num
    ring
  have h54 : (0 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := Real.rpow_nonneg hN0.le _
  calc (N : ℝ) * (N - 1) / 2 ≤ (N : ℝ) * N / 2 := by nlinarith
    _ = (N : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) / 2 := by rw [hsplit]
    _ ≤ (N : ℝ) ^ ((5 : ℝ) / 4) * 262144 / 2 := by gcongr
    _ = 131072 * (N : ℝ) ^ ((5 : ℝ) / 4) := by ring
    _ ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hC h54

/-- info: 'FourCycleHeadlineVerification.upper_bound_vs_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.upper_bound_vs_trivial

/-- The library's read through `Sym2 (Fin N)` is the standard read padded with zeros on the
diagonal. -/
theorem padRead_offIdx_eq {N : ℕ} (G : SimpleGraph (Fin N)) :
    padRead offIdx (offRead G) = adjRead G := by
  funext e
  by_cases h : e.IsDiag
  · have he : e ∉ G.edgeSet := fun he => G.not_isDiag_of_mem_edgeSet he h
    simp [padRead, offIdx, h, adjRead, he]
  · simp [padRead, offIdx, h, offRead]

/-- info: 'FourCycleHeadlineVerification.padRead_offIdx_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.padRead_offIdx_eq

/-- A library XOR-model decider reading `Sym2 (Fin N)` gives a standard-model decider reading the
distinct pairs, with the same query count, for `N ≥ 2`. -/
theorem plain_of_xor {N : ℕ} (hN : 2 ≤ N) {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N))
    {q : ℕ}
    (hq : q ∈ XorQueryCounts (fun x => adjRead (g x)) (fun x => fourCycleAnswer (g x)) (1 / 3)) :
    q ∈ PlainQueryCounts (fun x => offRead (g x)) (fun x => fourCycleAnswer (g x)) (1 / 3) := by
  obtain ⟨V, _, _, C, hC⟩ := hq
  have hR := xorComputes_restrictIdx C offIdx q hC
    fun x => ⟨x, (padRead_offIdx_eq (g x)).symm, rfl⟩
  exact ⟨_, _, _, (C.restrictIdx offIdx).toPlain (offDiagPoint hN),
    plainComputes_toPlain (offDiagPoint hN) hR⟩

/-- info: 'FourCycleHeadlineVerification.plain_of_xor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FourCycleHeadlineVerification.plain_of_xor

open Classical in
/-- **The algorithm behind the second claim**: under the degree promise, some standard algorithm
on a finite workspace decides four-cycle detection on the promised graphs with at most
`2K·N·√D` queries. So the bound on `plainQQueryOn` is not the value `0` of an empty set. -/
theorem rms_plain_algorithm {N : ℕ} (hN : 2 ≤ N) (P : SimpleGraph (Fin N) → Prop)
    [DecidablePred P] {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    ∃ q ∈ PlainQueryCounts (fun x : {G // P G} => offRead x.val) (fun x => fourCycleAnswer x.val)
        (1 / 3), (q : ℝ) ≤ 2 * upperConst * N * Real.sqrt D := by
  obtain ⟨q, hq, hle⟩ := exists_queryCount_family (fun x : {G // P G} => x.val) hD
    fun x hx => (sum_card_nbrs_sq x.val).trans_le (hP x.val x.2 hx)
  refine ⟨2 * q, plain_of_xor hN (fun x : {G // P G} => x.val)
    (two_mul_mem_xorQueryCounts_of_std hq), ?_⟩
  push_cast
  linarith

/-- info: 'FourCycleHeadlineVerification.rms_plain_algorithm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.rms_plain_algorithm

open Classical in
/-- **The hypothesis of the second claim can be met**, by every graph, with `D = √(2N)`: a graph
without a four-cycle has `∑_v deg(v)² ≤ 2N(N − 1) ≤ N·(√(2N))²`. -/
theorem rms_hypothesis_all_graphs {N : ℕ} (G : SimpleGraph (Fin N)) (hG : ¬ HasFourCycle G) :
    ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * Real.sqrt (2 * N) ^ 2 := by
  rw [Real.sq_sqrt (by positivity)]
  have h := sum_degree_sq_le G hG
  have h' : ∑ v, G.degree v ^ 2 ≤ 2 * N * N := h.trans (Nat.mul_le_mul_left _ (Nat.sub_le N 1))
  have h'' : ((∑ v, G.degree v ^ 2 : ℕ) : ℝ) ≤ ((2 * N * N : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at h''
  linarith

/-- info: 'FourCycleHeadlineVerification.rms_hypothesis_all_graphs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.rms_hypothesis_all_graphs

open Classical in
/-- **The second claim with the paper's constant**: at most `1.4·10⁵ N√D` queries. -/
theorem detection_upper_rms_paper_constant {N : ℕ} (hN : 2 ≤ N)
    (P : SimpleGraph (Fin N) → Prop) [DecidablePred P] {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    ∃ q ∈ PlainQueryCounts (fun x : {G // P G} => offRead x.val) (fun x => fourCycleAnswer x.val)
        (1 / 3), (q : ℝ) ≤ 1.4 * 10 ^ 5 * N * Real.sqrt D := by
  obtain ⟨q, hq, hle⟩ := rms_plain_algorithm hN P hD hP
  refine ⟨q, hq, hle.trans ?_⟩
  have h0 : (0 : ℝ) ≤ N * Real.sqrt D := by positivity
  have := upperConst_bounds.1
  nlinarith

/-- info: 'FourCycleHeadlineVerification.detection_upper_rms_paper_constant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.detection_upper_rms_paper_constant

end UpperPlain

/-! ## Theorem 2 in the library's own model, and the degree moment -/

section UpperLibrary

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Lower
open QuantumQueryProblems.FourCycle.Upper

theorem check_detection_upper (N : ℕ) :
    (xorQQueryOn (fun G : SimpleGraph (Fin N) => adjRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  QuantumQueryProblems.FourCycle.Upper.detection_upper N

/-- info: 'FourCycleHeadlineVerification.check_detection_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_detection_upper

variable {N : ℕ}

theorem check_sum_degree_sq_le (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : ¬ HasFourCycle G) :
    ∑ v, G.degree v ^ 2 ≤ 2 * N * (N - 1) :=
  QuantumQueryProblems.FourCycle.Upper.sum_degree_sq_le G hG

/-- info: 'FourCycleHeadlineVerification.check_sum_degree_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms FourCycleHeadlineVerification.check_sum_degree_sq_le

end UpperLibrary

/-! ## The page's examples -/

section Examples

open QuantumQueryComplexity QuantumQueryComplexity.Plain Finset
open QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Lower

/-- The complete graph on four vertices has a four-cycle; on three vertices it has none. -/
example : fourCycleAnswer (⊤ : SimpleGraph (Fin 4)) = true :=
  (fourCycleAnswer_eq_true_iff _).mpr ⟨0, 1, 2, 3, by decide⟩

example : fourCycleAnswer (⊤ : SimpleGraph (Fin 3)) = false :=
  Bool.eq_false_iff.mpr fun h =>
    Upper.not_hasFourCycle_of_lt_four (by norm_num) _ ((fourCycleAnswer_eq_true_iff _).mp h)

/-- `K_{2,3}` has three four-cycles; without the edge from row `0` to column `2` it has one. -/
example : #(fourCycles (bipGraph fun _ : Fin 2 × Fin 3 => true)) = 3 := by
  rw [card_fourCycles_bipGraph]; decide

example : #(fourCycles (bipGraph fun e : Fin 2 × Fin 3 => decide (e ≠ (0, 2)))) = 1 := by
  rw [card_fourCycles_bipGraph]; decide

/-- A query to index `1` with answer bit `0` writes the input bit `a 1` into the answer. -/
example (a : Fin 3 → Bool) (w : Unit) :
    plainOracleMap a ((1, false, w) : PBasis (Fin 3) Unit) = (1, a 1, w) := by simp

end Examples

end FourCycleHeadlineVerification
