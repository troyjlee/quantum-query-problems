import QuantumQueryProblems.Triangle

/-!
# Endpoint statements of the triangle finding and detection lower bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/TriangleEndpoints.lean

The six endpoints are restated here in full, with every hypothesis and constant written out, and
each restatement is proved by the theorem it restates. A change that weakens an endpoint, or
changes what it says, breaks this file. The axioms of the endpoints are checked by
`TriangleAxioms.lean`.

Every bound holds for every finite workspace `W`, every algorithm `A` on it and every query count
`t`. Two checks state Theorem 1.1 in its usual form: no algorithm, on any finite workspace, finds
a triangle with probability at least `2/3` on every graph that has one, using fewer queries than
the bound. The last checks instantiate the endpoints at concrete workspaces.
-/

open QuantumQueryComplexity QuantumQueryProblems.Triangle.Lower

/-! ## Theorem 5.1: planted triangles in a host graph -/

/-- **Theorem 5.1**, XOR oracle. For a host graph `G` with `M ≥ 1` triangles, maximum degree `Δ`
and `m` edges, and a density `p` with `p ≤ 1/(10√Δ)` and `log(2m) ≤ Δp` (that is, (5.1) with
`C₀ = 1`), every `t`-query algorithm on every finite workspace finds the planted triangle with
average probability `σ` satisfying `√σ ≤ 2200 (t + 3) Δ^{1/3} / (√M p^{1/6})` (`C₁ = 2200`). -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ) :
    Real.sqrt ((posMix G q).avgXorSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) :=
  theorem_5_1 G q hp hlog A t

/-- **Theorem 5.1**, value oracle: the same with `2t + 3` in place of `t + 3`. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ) :
    Real.sqrt ((posMix G q).avgSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * (2 * (t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) :=
  theorem_5_1_std G q hp hlog A t

/-! ## Theorem 1.1: the `Ω(N^{13/12})` lower bound -/

/-- **Theorem 1.1**, XOR oracle on `Sym2 (Fin N)`. For `N ≥ 3·10⁸`, an algorithm making `t`
queries that outputs a triangle with probability at least `2/3` on every `N`-vertex graph
containing one has `N^{13/12}/50000 ≤ t`. Nothing is assumed on triangle-free graphs. -/
example {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t :=
  theorem_1_1 hN A t hA

/-- **Theorem 1.1**, value oracle: `N^{13/12}/100000 ≤ t`. -/
example {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ successProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 100000 ≤ t :=
  theorem_1_1_std hN A t hA

/-- **Theorem 1.1**, XOR oracle, as a nonexistence statement: the workspace is chosen together
with the algorithm, after `N`. -/
example {N : ℕ} (hN : 300000000 ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ),
      (t : ℝ) < (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G o => IsTriangleOut G o) G := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (theorem_1_1 hN A t hA).not_gt ht

/-- **Theorem 1.1**, value oracle, as a nonexistence statement. -/
example {N : ℕ} (hN : 300000000 ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ),
      (t : ℝ) < (N : ℝ) ^ ((13 : ℝ) / 12) / 100000 ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ successProbOn A t adjRead (fun G o => IsTriangleOut G o) G := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (theorem_1_1_std hN A t hA).not_gt ht

/-! ## Triangle detection -/

/-- A correct detection output is `true` exactly when the graph contains a triangle. -/
example {N : ℕ} (G : SimpleGraph (Fin N)) (b : Bool) :
    IsDetectOut G b ↔ (b = true ↔ ¬ G.CliqueFree 3) :=
  Iff.rfl

/-- **Triangle detection**, XOR oracle on `Sym2 (Fin N)`. For `N ≥ 3·10⁸`, an algorithm making `t`
queries that says whether the graph contains a triangle, correctly with probability at least
`2/3` on every `N`-vertex graph (with or without a triangle), has `N^{13/12}/(2·10¹⁶) ≤ t`. -/
example {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  detection_lower hN A t hA

/-- **Triangle detection**, value oracle: `N^{13/12}/(4·10¹⁶) ≤ t`. -/
example {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ successProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 40000000000000000 ≤ t :=
  detection_lower_std hN A t hA

/-- **Triangle detection**, XOR oracle, as a nonexistence statement. -/
example {N : ℕ} (hN : 300000000 ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      (t : ℝ) < (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (detection_lower hN A t hA).not_gt ht

/-! ## Concrete workspaces -/

/-- **Theorem 1.1** for algorithms whose workspace has a single basis state. -/
example {N : ℕ} (hN : 300000000 ≤ N)
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) (Fin 1)) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t :=
  theorem_1_1 hN A t hA

/-- **Theorem 5.1** for algorithms whose workspace has seven basis states. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    (A : QAlg (Coord G) Bool (V × V × V) (Fin 7)) (t : ℕ) :
    Real.sqrt ((posMix G q).avgXorSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) :=
  theorem_5_1 G q hp hlog A t
