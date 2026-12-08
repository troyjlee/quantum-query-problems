import QuantumQueryProblems.Triangle

/-!
# Endpoint statements of the triangle finding and detection lower bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/TriangleEndpoints.lean

The nine endpoints of the lower bound, the three of Corollary 1.2 with the reduction behind them,
and the six of the log-free upper bound (Carette–Laurière–Magniez, Theorem 5.1) are restated here
in full, with every hypothesis and constant written out,
and each restatement is proved by the theorem it restates. A change that weakens an endpoint, or
changes what it says, breaks this file. The axioms of the endpoints are checked by
`TriangleAxioms.lean`.

Every **lower** bound holds for every finite workspace `W`, every algorithm `A` on it and every
query count `t`. The **upper** bounds are existential in the other order: one finite workspace, one
algorithm and one query count, chosen before the graph, work for every graph. Two checks state
Theorem 1.1 in its usual form: no algorithm, on any finite workspace, finds a triangle with
probability at least `2/3` on every graph that has one, using fewer queries than the bound. The last
checks instantiate the endpoints at concrete workspaces.
-/

open QuantumQueryComplexity QuantumQueryComplexity.Plain QuantumQueryProblems.Triangle.Lower
  QuantumQueryProblems.Triangle.Upper QuantumQueryProblems.Triangle.Plain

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

/-- **Theorem 5.1**, standard XOR model on the host edges: the bound of the XOR model, with the
average success written out as a sum over the labelled planted distribution. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : PAlg (Coord G) (V × V × V) W) (t : ℕ) :
    Real.sqrt (∑ ty, (posMix G q).mass ty *
        goodProb A.readout (fun o => TriOut G ty.2 o) (A.state ty.2 t))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) :=
  theorem_5_1_plain G q hp hlog A t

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

/-- **Theorem 1.1**, standard XOR model on the pairs of distinct vertices: the bound of the XOR
model, `N^{13/12}/50000 ≤ t`. -/
example {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ goodProb A.readout (fun o => IsTriangleOut G o) (A.state (offRead G) t)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t :=
  theorem_1_1_plain hN A t hA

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

/-- **Triangle detection**, standard XOR model on the pairs of distinct vertices:
`N^{13/12}/(2·10¹⁶) ≤ t`. -/
example {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ goodProb A.readout (fun b => IsDetectOut G b) (A.state (offRead G) t)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  detection_lower_plain hN A t hA

/-! ## Corollary 1.2: a connected non-bipartite subgraph -/

open scoped SimpleGraph in
/-- A correct output for detecting `H` is `true` exactly when the graph contains `H` as a
subgraph (`SimpleGraph.IsContained`: an injective homomorphism `H → G`). -/
example {U : Type} (H : SimpleGraph U) {N : ℕ} (G : SimpleGraph (Fin N)) (b : Bool) :
    IsSubgraphDetectOut H G b ↔ (b = true ↔ H ⊑ G) :=
  Iff.rfl

/-- The reduction graph on `U × V`: `(h, u) ~ (h', v)` iff `hh'` is an edge of `H` and `u = v`
(if `col h = col h'`) or `uv` is an edge of `G` (otherwise). -/
example {U V : Type} (H : SimpleGraph U) (col : U → Fin 3) (G : SimpleGraph V) (p q : U × V) :
    (triRed H col G).Adj p q ↔
      H.Adj p.1 q.1 ∧ (if col p.1 = col q.1 then p.2 = q.2 else G.Adj p.2 q.2) :=
  Iff.rfl

open scoped SimpleGraph in
/-- **The deterministic reduction.** For a connected non-bipartite `H` on a finite type, one
colouring `col` works for every graph `G` on every type: `triRed H col G` contains `H` iff `G`
contains a triangle. -/
example {U : Type} [Finite U] (H : SimpleGraph U) (hconn : H.Connected)
    (hbip : ¬ H.Colorable 2) :
    ∃ col : U → Fin 3, ∀ (V : Type) (G : SimpleGraph V),
      (H ⊑ triRed H col G ↔ ¬ G.CliqueFree 3) :=
  exists_triangle_reduction H hconn hbip

/-- **Corollary 1.2**, XOR oracle on `Sym2 (Fin N)`. For a connected non-bipartite graph `H` on a
finite type `U` and `N ≥ 3·10⁸ |U|`, an algorithm making `t` queries that says whether the graph
contains `H`, correctly with probability at least `2/3` on every `N`-vertex graph, has
`(N/(2|U|))^{13/12}/(2·10¹⁶) ≤ t`. -/
example {U : Type} [Fintype U] (H : SimpleGraph U) (hconn : H.Connected)
    (hbip : ¬ H.Colorable 2) {N : ℕ} (hN : 300000000 * Fintype.card U ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  corollary_1_2 H hconn hbip hN A t hA

/-- **Corollary 1.2**, value oracle: `(N/(2|U|))^{13/12}/(4·10¹⁶) ≤ t`. -/
example {U : Type} [Fintype U] (H : SimpleGraph U) (hconn : H.Connected)
    (hbip : ¬ H.Colorable 2) {N : ℕ} (hN : 300000000 * Fintype.card U ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ successProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 40000000000000000 ≤ t :=
  corollary_1_2_std H hconn hbip hN A t hA

/-- **Corollary 1.2** in the standard model: `t` standard XOR queries to the pairs of distinct
vertices, `(N/(2|U|))^{13/12}/(2·10¹⁶) ≤ t`. -/
example {U : Type} [Fintype U] (H : SimpleGraph U) (hconn : H.Connected)
    (hbip : ¬ H.Colorable 2) {N : ℕ} (hN : 300000000 * Fintype.card U ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ goodProb A.readout (fun b => IsSubgraphDetectOut H G b) (A.state (offRead G) t)) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  corollary_1_2_plain H hconn hbip hN A t hA

/-- **Corollary 1.2**, XOR oracle, as a nonexistence statement. -/
example {U : Type} [Fintype U] (H : SimpleGraph U) (hconn : H.Connected)
    (hbip : ¬ H.Colorable 2) {N : ℕ} (hN : 300000000 * Fintype.card U ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      (t : ℝ) < ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 20000000000000000 ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (corollary_1_2 H hconn hbip hN A t hA).not_gt ht

/-! ## The log-free upper bound (Carette–Laurière–Magniez, Theorem 5.1) -/

/-- **The detection cost**: for every `N` (including `0`), triangle detection on all pair-bit
strings of `N` vertices (diagonal bits arbitrary) has bounded-error XOR query complexity at most
`16793600 · N^{5/4}`. -/
example (N : ℕ) : (detCost N : ℝ) ≤ 16793600 * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  detCost_upper N

/-- The detection cost is pinned between the two bounds for `N ≥ 3·10⁸`. -/
example {N : ℕ} (hN : 300000000 ≤ N) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ detCost N ∧
      (detCost N : ℝ) ≤ 16793600 * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  ⟨detCost_lower hN, detCost_upper N⟩

/-- **The detector**, XOR oracle on `Sym2 (Fin N)`: some algorithm on a finite workspace says
whether an `N`-vertex graph contains a triangle, correctly with probability at least `2/3` on every
graph, using at most `16793600 · N^{5/4}` queries. -/
example (N : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W)
      (t : ℕ), (t : ℝ) ≤ 16793600 * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G :=
  detection_upper N

/-- **The finder**, value oracle on `Sym2 (Fin N)`: for `N ≥ 1`, some algorithm on a finite
workspace returns three pairwise adjacent vertices with probability at least `2/3` on every graph
containing a triangle, using at most `(10¹¹ · 16793600 + 1200) · N^{5/4}` queries. -/
example {N : ℕ} (hN : 1 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (q : ℕ),
      (q : ℝ) ≤ (100000000000 * 16793600 + 1200) * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ successProbOn A q adjRead (fun G o => IsTriangleOut G o) G :=
  finding_upper hN

/-- The standard read of a graph: the bit of a pair of distinct vertices is `1` iff it is an
edge. -/
example {N : ℕ} (G : SimpleGraph (Fin N)) (e : OffDiag N) :
    offRead G e = true ↔ e.1 ∈ G.edgeSet := by
  simp [offRead, adjRead]

/-- **The detector in the standard XOR model** on the pairs of distinct vertices, for `N ≥ 2`:
at most `16793600 · N^{5/4}` queries, correct with probability at least `2/3` on every graph. -/
example {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      (t : ℝ) ≤ 16793600 * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ goodProb A.readout (fun b => IsDetectOut G b) (A.state (offRead G) t) :=
  detection_upper_plain hN

/-- **The finder in the standard XOR model** on the pairs of distinct vertices, for `N ≥ 2`: at
most `2 (10¹¹ · 16793600 + 1200) · N^{5/4}` queries, a triangle with probability at least `2/3` on
every graph containing one. -/
example {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : PAlg (OffDiag N) (Fin N × Fin N × Fin N) W) (t : ℕ),
      (t : ℝ) ≤ 2 * (100000000000 * 16793600 + 1200) * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ goodProb A.readout (fun o => IsTriangleOut G o) (A.state (offRead G) t) :=
  finding_upper_plain hN

/-- **The dual certificate** behind the bound: for `L ≥ 2`, a dual adversary solution of cost
`32 L⁵` for triangle detection on `L⁴` vertices, on all pair-bit strings. -/
example {L : ℕ} (hL : 2 ≤ L) :
    HasDualOn (id : (Sym2 (Fin (L ^ 4)) → Bool) → Sym2 (Fin (L ^ 4)) → Bool)
      (triDetect (L ^ 4)) (32 * (L : ℝ) ^ 5) :=
  hasDualOn_triDetect hL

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
