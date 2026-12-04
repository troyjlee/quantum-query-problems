import QuantumQueryProblems.FourCycle

/-!
# Endpoint statements of the four-cycle detection lower bound

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/Endpoints.lean

The endpoints of Theorems 1 and 2 of [4C], *A Superlinear Quantum Query Lower Bound and a
Log-Free Upper Bound for Four-Cycle Detection* (draft, December 2026), are restated here in
full, with every hypothesis and constant written out, and each restatement is proved by the
theorem it restates. A change that weakens an endpoint, or changes what it says,
breaks this file. The axioms of the endpoints are checked by `Axioms.lean`.

The first checks pin down the input model and the answer in elementary terms: what a four-cycle
is, what the adjacency read returns, the public bipartition and its promise, and what
"error at most `1/3` on every input" means. Every bound then holds for every finite workspace
`W`, every algorithm `A` on it and every query count `t`. Two checks state Theorem 1 in its usual
form: no algorithm, on any finite workspace, decides four-cycle detection with fewer queries than
the bound. The intermediate results that the endpoints combine (the planted finding bound and the
masked finder) are restated too, and the last checks instantiate the endpoints at concrete
workspaces.
-/

open QuantumQueryComplexity QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Lower
open Finset

/-! ## The input model and the answer -/

/-- The answer is `true` exactly when `G` has four distinct vertices `a, b, c, d` with the edges
`ab, bc, cd, da`. Chords are allowed. -/
example {V : Type} (G : SimpleGraph V) :
    fourCycleAnswer G = true ↔ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a :=
  fourCycleAnswer_eq_true_iff G

/-- The unordered adjacency read: the bit at `s(u, v)` is `1` iff `uv` is an edge. -/
example {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) :
    adjRead G s(u, v) = true ↔ G.Adj u v := by
  simp [adjRead]

/-- Diagonal pairs read `0`. -/
example {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : adjRead G s(v, v) = false := by
  simp [adjRead]

/-- The public bipartition: `bipGraph x` joins row `i` and column `j` iff `x (i, j)`, and has no
edges inside a part. -/
example {a b : ℕ} (x : Fin a × Fin b → Bool) (i i' : Fin a) (j j' : Fin b) :
    ((bipGraph x).Adj (.inl i) (.inr j) ↔ x (i, j) = true) ∧
      ((bipGraph x).Adj (.inr j) (.inl i) ↔ x (i, j) = true) ∧
      ¬ (bipGraph x).Adj (.inl i) (.inl i') ∧ ¬ (bipGraph x).Adj (.inr j) (.inr j') :=
  ⟨Iff.rfl, Iff.rfl, id, id⟩

/-- The promise: the input lies in `PromisedBip a b` iff `bipGraph x` has at most one
four-cycle. -/
example {a b : ℕ} (x : Fin a × Fin b → Bool) :
    (∃ y : PromisedBip a b, y.1 = x) ↔ #(fourCycles (bipGraph x)) ≤ 1 :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- `fourCycles` counts each four-cycle once: `K_{2,2}`, which is a single four-cycle, has
exactly one. -/
example : #(fourCycles (bipGraph fun _ : Fin 2 × Fin 2 => true)) = 1 :=
  card_fourCycles_K22

/-- A bipartite input has a four-cycle iff some rectangle (two rows, two columns, all four cross
edges present) is present. -/
example {a b : ℕ} (x : Fin a × Fin b → Bool) :
    HasFourCycle (bipGraph x) ↔ ∃ C : Rect (Fin a) (Fin b), C.Present x :=
  hasFourCycle_bipGraph_iff x

/-- "Error at most `1/3` on every graph", unfolded: the right answer has probability at least
`2/3` after `t` XOR queries on every `N`-vertex graph. -/
example {N : ℕ} {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W)
    (t : ℕ) :
    XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3)
      ↔ ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ qProb A.readout (xorState A (adjRead G) t) (fourCycleAnswer G) := by
  unfold XorComputesWithErrorOn
  norm_num

/-! ## Theorem 1 -/

/-- **Theorem 1**, four-cycle detection, XOR oracle on `Sym2 (Fin N)`. For `N ≥ 10⁴⁵`, an
algorithm making `t` queries that outputs whether the graph contains a four-cycle, correctly with
probability at least `2/3` on every `N`-vertex graph, has `N^{19/18}/10⁴⁸ ≤ t`. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  detection_lower hN A t hA

/-- **Theorem 1**, four-cycle detection, value oracle: `N^{19/18}/(2·10⁴⁸) ≤ t`. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / (2 * 10 ^ 48) ≤ t :=
  detection_lower_std hN A t hA

/-- **Theorem 1**, public bipartition and at most one four-cycle, XOR oracle on the cross-edge
bits. For `N ≥ 10⁴⁵`, an algorithm making `t` queries that outputs whether a graph on the public
parts `Fin (N / 2)` and `Fin (N - N / 2)` contains a four-cycle, correctly with probability at
least `2/3` on every such graph with at most one four-cycle, has `N^{19/18}/10⁴⁸ ≤ t`. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  unique_bipartite_detection_lower hN A t hA

/-- **Theorem 1**, public bipartition and at most one four-cycle, value oracle:
`N^{19/18}/(2·10⁴⁸) ≤ t`. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / (2 * 10 ^ 48) ≤ t :=
  unique_bipartite_detection_lower_std hN A t hA

/-- **Theorem 1**, XOR oracle, as a nonexistence statement: the workspace is chosen together with
the algorithm, after `N`. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      (t : ℝ) < (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ∧
      XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
        (1 / 3) := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (detection_lower hN A t hA).not_gt ht

/-- **Theorem 1**, public bipartition, value oracle, as a nonexistence statement. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
      (t : ℝ) < (N : ℝ) ^ ((19 : ℝ) / 18) / (2 * 10 ^ 48) ∧
      ComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
        (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3) := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (unique_bipartite_detection_lower_std hN A t hA).not_gt ht

/-! ## The results the endpoints combine -/

/-- **The planted finding bound** (milestone 5), value oracle: for `n ≥ 10⁶`, every algorithm
outputting a candidate rectangle finds the planted one with average probability `σ` satisfying
`√σ ≤ (2t + 4)√K n^{-19/18}`, `K = finalConst qbK₁ qbK₂ ≤ (5·10⁴²)²`. -/
example {n : ℕ} (hn : 10 ^ 6 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    haveI := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
    Real.sqrt ((posMix n (qOf n)).avgSuccessProb A t (fun ty => ty.2)
        (fun ty o => RectOut n ty.2 o))
      ≤ (2 * (t : ℝ) + 4) * Real.sqrt (finalConst qbK₁ qbK₂) * (n : ℝ) ^ (-(19 / 18 : ℝ)) :=
  finding_bound_params_std hn A t

/-- `√K ≤ 5·10⁴²`. -/
example : Real.sqrt (finalConst qbK₁ qbK₂) ≤ 5 * 10 ^ 42 := sqrt_finalConst_le

/-- **The masked finder** (milestone 6): a promised XOR decider with `t` queries gives a
value-oracle algorithm with `672t` queries that outputs the rectangle with probability at least
`49/4096` on every input with exactly one rectangle. -/
example {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n × Fin n) Bool Bool W)
    (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1) (1 / 3))
    {x : Fin n × Fin n → Bool} (hx : #(presentRects x) = 1) :
    49 / 4096 ≤ successProbOn (maskedFinder A t) (672 * t) (fun y => y)
      (fun y o => ∃ C : Rect (Fin n) (Fin n), o = some C ∧ C.Present y) x :=
  maskedFinder_successProbOn A t hA hx

/-- **The promised square instance**: the two combined. -/
example {n : ℕ} (hn : 10 ^ 6 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1)
      (1 / 3)) :
    7 / 64 ≤ (1344 * (t : ℝ) + 4) * Real.sqrt (finalConst qbK₁ qbK₂)
      * (n : ℝ) ^ (-(19 / 18 : ℝ)) :=
  promised_square_bound hn A t hA

/-! ## Concrete workspaces -/

/-- **Theorem 1** for detection algorithms whose workspace has a single basis state. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) (A : QAlg (Sym2 (Fin N)) Bool Bool (Fin 1)) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  detection_lower hN A t hA

/-- **Theorem 1**, public bipartition, for algorithms whose workspace has five basis states. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N)
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool (Fin 5)) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  unique_bipartite_detection_lower hN A t hA

/-! ## The log-free upper bound

Theorem 2 of [4C], with
`K = upperConst = 8192(1 + √55)`. The bounds are on the library's bounded-error query
complexities at error `1/3`: a single algorithm and finite workspace, chosen before the input,
is correct with probability at least `2/3` on every input of the domain. -/

open QuantumQueryProblems.FourCycle.Upper

/-- The constant of the upper bound. -/
example : upperConst = 8192 * (1 + Real.sqrt 55) := rfl

open Classical in
/-- **Theorem 2 under a degree promise**, XOR oracle. For every promise `P` on graphs on `Fin N`
and every `D ≥ 1` such that each promised graph without a four-cycle has `∑_v deg(v)² ≤ N D²`,
four-cycle detection on `{G // P G}` takes at most `2K·N·√D` XOR queries. Positive inputs may have
any degrees. -/
example {N : ℕ} (P : SimpleGraph (Fin N) → Prop) [DecidablePred P] {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    (xorQQueryOn (fun x : {G // P G} => adjRead x.val) (fun x => fourCycleAnswer x.val)
      (1 / 3) : ℝ) ≤ 2 * upperConst * N * Real.sqrt D :=
  detection_upper_rms P hD hP

open Classical in
/-- **Theorem 2 under a degree promise**, value oracle: at most `K·N·√D`. -/
example {N : ℕ} (P : SimpleGraph (Fin N) → Prop) [DecidablePred P] {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    (qQueryOn (fun x : {G // P G} => adjRead x.val) (fun x => fourCycleAnswer x.val) (1 / 3) : ℝ)
      ≤ upperConst * N * Real.sqrt D :=
  detection_upper_rms_std P hD hP

/-- **Theorem 2**, XOR oracle on all graphs on `Fin N`: at most `2K·2^{1/4}·N^{5/4}` queries. -/
example (N : ℕ) :
    (xorQQueryOn (fun G : SimpleGraph (Fin N) => adjRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  detection_upper N

/-- **Theorem 2**, value oracle on all graphs: at most `K·2^{1/4}·N^{5/4}` queries. -/
example (N : ℕ) :
    (qQueryOn (fun G : SimpleGraph (Fin N) => adjRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  detection_upper_std N

/-- **Theorem 2 as an existence statement**: some algorithm on a finite workspace decides
four-cycle detection on all graphs with error at most `1/3` using at most `K·2^{1/4}·N^{5/4}`
value queries. The complexity bounds above are not vacuous: they come from this witness. -/
example (N : ℕ) :
    ∃ q ∈ QueryCounts (fun G : SimpleGraph (Fin N) => adjRead G)
        (fun G => fourCycleAnswer G) (1 / 3),
      (q : ℝ) ≤ upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  exists_queryCount_upper N

/-- The same, unfolded: a workspace, an algorithm and a query count. -/
example (N : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W)
      (q : ℕ), (q : ℝ) ≤ upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ComputesWithErrorOn A q (fun G : SimpleGraph (Fin N) => adjRead G)
        (fun G => fourCycleAnswer G) (1 / 3) := by
  obtain ⟨q, ⟨W, hW, hW', A, hA⟩, hq⟩ := exists_queryCount_upper N
  exact ⟨W, hW, hW', A, q, hq, hA⟩

/-! ## Upper-bound instances -/

/-- `K₄` contains a four-cycle; its two chords are present. -/
example : fourCycleAnswer (⊤ : SimpleGraph (Fin 4)) = true :=
  (fourCycleAnswer_eq_true_iff _).mpr ⟨0, 1, 2, 3, by decide⟩

/-- The edgeless graph has none. -/
example : fourCycleAnswer (⊥ : SimpleGraph (Fin 4)) = false := by
  cases h : fourCycleAnswer (⊥ : SimpleGraph (Fin 4))
  · rfl
  · obtain ⟨a, b, c, d, -, -, -, -, -, -, h1, -⟩ := (fourCycleAnswer_eq_true_iff _).mp h
    exact absurd h1 (by simp)

open Classical in
/-- **The promise `{edgeless graph, K₄}` at `D = 1`**: the only negative input is edgeless, and the
positive input `K₄` is dense and has chords, which the promise allows. -/
example :
    (xorQQueryOn (fun x : {G : SimpleGraph (Fin 4) // G = ⊥ ∨ G = ⊤} => adjRead x.val)
      (fun x => fourCycleAnswer x.val) (1 / 3) : ℝ) ≤ 2 * upperConst * 4 * Real.sqrt 1 := by
  have := detection_upper_rms (N := 4) (fun G => G = ⊥ ∨ G = ⊤) (D := 1) le_rfl ?_
  · simpa using this
  rintro G (rfl | rfl) hG
  · simp
  · exact absurd ⟨0, 1, 2, 3, by decide⟩ hG

/-- The star on five vertices, centered at `0`. -/
def star5 : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b => a = 0 ∨ b = 0

instance : DecidableRel star5.Adj := fun a b => by
  unfold star5; simp only [SimpleGraph.fromRel_adj]; infer_instance

/-- The star has no four-cycle. -/
example : ¬ HasFourCycle star5 := by
  rintro ⟨a, b, c, d, h⟩
  revert h; revert a b c d; decide

/-- The degrees of the star: `4` at the center and `1` at each leaf, so `∑_v deg(v)² = 20`. -/
theorem sum_degree_sq_star5 : ∑ v, ((star5.degree v : ℕ) : ℝ) ^ 2 = 20 := by
  have h : ∀ v, star5.degree v = if v = 0 then 4 else 1 := by decide
  simp only [h, Fin.sum_univ_five]
  norm_num

open Classical in
/-- **A high-degree negative row**: the star on five vertices, whose center has degree `4`, meets
the promise with equality at `D = 2` (`20 = 5·2²`). -/
example :
    (xorQQueryOn (fun x : {G : SimpleGraph (Fin 5) // G = star5} => adjRead x.val)
      (fun x => fourCycleAnswer x.val) (1 / 3) : ℝ) ≤ 2 * upperConst * 5 * Real.sqrt 2 := by
  refine detection_upper_rms (N := 5) (fun G => G = star5) (D := 2) (by norm_num) ?_
  rintro G rfl -
  have h := sum_degree_sq_star5
  norm_num
  convert h.le using 4
  congr 1
  exact Subsingleton.elim _ _

/-- **The empty vertex set**: no queries are needed. -/
example :
    (xorQQueryOn (fun G : SimpleGraph (Fin 0) => adjRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ 0 := by
  simpa using detection_upper 0

/-! ## The standard XOR model

The bounds above are stated in the library's oracle model, which has an idle query index and a
blank answer, and read graphs through `Sym2 (Fin N)`, diagonal pairs included. The checks below
pin down the library's standard model (`QuantumQueryComplexity.Quantum.PlainOracle`; query register
over the pairs of distinct vertices,
answer register a bit, oracle `|e, b, w⟩ ↦ |e, b ⊕ [e ∈ E(G)], w⟩`), its equivalence with the
library's XOR model, and both bounds restated in it with the same constants. -/

open QuantumQueryComplexity.Plain QuantumQueryProblems.FourCycle.Plain

/-- The standard oracle flips the answer bit by the queried input bit, and changes nothing
else. -/
example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] (a : ι → Bool)
    (i : ι) (b : Bool) (w : W) : plainOracleMap a ((i, b, w) : PBasis ι W) = (i, xor b (a i), w) :=
  rfl

/-- The indices of the standard adjacency oracle are the pairs of distinct vertices, and the bit
of `{u, v}` is `1` iff `uv` is an edge. -/
example {N : ℕ} (G : SimpleGraph (Fin N)) (e : OffDiag N) :
    ¬ e.1.IsDiag ∧ (offRead G e = true ↔ e.1 ∈ G.edgeSet) :=
  ⟨e.2, by simp [offRead, adjRead]⟩

/-- "Error at most `1/3` on every graph" in the standard model, unfolded. -/
example {N : ℕ} {W : Type} [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ) :
    PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3)
      ↔ ∀ G : SimpleGraph (Fin N), 2 / 3 ≤ qProb A.readout (A.state (offRead G) t)
        (fourCycleAnswer G) := by
  unfold PlainComputesWithErrorOn
  norm_num

/-- **The two models are equivalent**: for a nonempty index type, the standard XOR model and the
library's XOR model achieve exactly the same query counts, for every promise, function and
error. -/
example {ι O X : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq O] [Fintype X]
    (read : X → ι → Bool) (f : X → O) (ε : ℝ) :
    PlainQueryCounts read f ε = XorQueryCounts read f ε :=
  plainQueryCounts_eq read f ε

/-- **[4C] Theorem 1 in the standard model.** -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  detection_lower_plain hN A t hA

/-- **[4C] Theorem 1 in the standard model**, public bipartition and at most one four-cycle. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  unique_bipartite_detection_lower_plain hN A t hA

/-- **[4C] Theorem 1 in the standard model**, public bipartition and at most one four-cycle, with
the full adjacency oracle on the pairs of distinct vertices of `Fin N`. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedBip (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  unique_bipartite_detection_lower_plain_offDiag hN A t hA

/-- **[4C] Theorem 1 in the standard model**, as a nonexistence statement. -/
example {N : ℕ} (hN : 10 ^ 45 ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      (t : ℝ) < (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ∧
      PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
        (1 / 3) := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (detection_lower_plain hN A t hA).not_gt ht

/-- **[4C] Theorem 2 in the standard model, the algorithm**: for `N ≥ 2`, a workspace, an algorithm
and a query count. -/
example {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg (OffDiag N) Bool W) (q : ℕ),
      (q : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      PlainComputesWithErrorOn A q offRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
        (1 / 3) := by
  obtain ⟨q, ⟨W, hW, hW', A, hA⟩, hq⟩ := exists_plain_upper hN
  exact ⟨W, hW, hW', A, q, hq, hA⟩

/-- **[4C] Theorem 2 in the standard model.** -/
example {N : ℕ} (hN : 2 ≤ N) :
    (plainQQueryOn (fun G : SimpleGraph (Fin N) => offRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  detection_upper_plain hN

open Classical in
/-- **[4C] Theorem 2 under a degree promise, in the standard model.** -/
example {N : ℕ} (hN : 2 ≤ N) (P : SimpleGraph (Fin N) → Prop) [DecidablePred P] {D : ℝ}
    (hD : 1 ≤ D) (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    (plainQQueryOn (fun x : {G // P G} => offRead x.val) (fun x => fourCycleAnswer x.val)
      (1 / 3) : ℝ) ≤ 2 * upperConst * N * Real.sqrt D :=
  detection_upper_rms_plain hN P hD hP
