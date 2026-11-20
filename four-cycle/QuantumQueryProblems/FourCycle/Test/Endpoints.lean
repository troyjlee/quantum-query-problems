import QuantumQueryProblems.FourCycle

/-!
# Endpoint statements of the four-cycle detection lower bound

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/Endpoints.lean

The endpoints of Theorem 1 of *A superlinear quantum query lower bound for four-cycle detection*
are restated here in full, with every hypothesis and constant written out, and each restatement
is proved by the theorem it restates. A change that weakens an endpoint, or changes what it says,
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
