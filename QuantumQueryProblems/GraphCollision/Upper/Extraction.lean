import QuantumQueryProblems.GraphCollision.Upper.BipartiteTest
import QuantumQueryProblems.GraphCollision.Upper.MarkedSampling
import QuantumQueryProblems.GraphCollision.Upper.Partition

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Extraction of dense regions

[CGKLPZ26, Section 4.2 Part 3: Lemma 4.5 and Algorithm 7]. For a row `u` and columns `v` of a
source set `A`, `c_uv = |N(u) ∩ N(v)|` and `c_{u,Q} = ∑_{v ∈ Q} c_uv` (`coefSum`). The large
columns of `u` are those with `c_uv ≥ s_A` (`largeCols`); a set `Q` of large columns is **dense**
if `T |Q| ≤ c_{u,Q}²` (`IsDense`).

**Algorithm 7** (`extractEdges`, `extractOut`) works on edge lists, with the graph `edgeGraph E`
of Appendix C. For each row `u ∈ A` in a fixed order (`A.toList`), let `R` be a longest dense set
of maximum sum (`extractSet`: the longest dense initial segment of the large columns sorted by
decreasing coefficient); if `c_{u,R} > δ`, record the edges between `R` and `N(u)` and delete them
(`extractStep`). Everything here is known data; the threshold is
`T = s_A θ_A d_A / (1 + ln n)` (`extractThr`). The recorded graphs are then tested for a collision
(Lemma 2.5 applied to bipartite tests).

* `SparseRow.mono`: a **sparse row** (no set of large columns with sum above `δ` is dense) stays
  sparse under every edge deletion.
* `rowSplit_of_sparseRow` ((4.2)): in a sparse row `u` with `deg u ≤ d_A` and at most `θ_A` marked
  neighbours in `A` at every vertex, the columns split by an exceptional set `E_u ⊆ A` with
  `∑_{v ∈ E_u ∩ M} c_uv ≤ δ` and `∑_{v ∈ (A \ E_u) ∩ M} c_uv² ≤ 2 s_A θ_A d_A` (`RowSplit`).
* `exists_extract` (Lemma 4.5): for a bipartite graph with disjoint sides `A`, `B` and degrees at
  most `d_A` on `A`, the output edge list `E'` is a sublist of the edges of `G`, every row of `A`
  is sparse in `edgeGraph E'`, and one algorithm with `extractBudget` queries (on every execution)
  accepts, except with probability `ε`, every input on which `G` has a collision and `edgeGraph E'`
  has none, and rejects, except with probability `ε`, every negative input with at most `θ_B`
  marked neighbours in `B` at every vertex.

Proofs. After row `u` extracts `R`, its columns in `R` become `0` (every edge from `R` to `N(u)` is
deleted), and the others can only decrease. A dense set `Q` of the new large columns is disjoint
from `R`, and `R ∪ Q` would be dense (`√(T|R|) + √(T|Q|) ≥ √(T(|R| + |Q|))`) and longer than `R`.
If `c_{u,R} ≤ δ`, a dense set with sum above `δ` would be at most as long as `R`, so of sum at most
`c_{u,R}`. Deletions only decrease coefficients, which keeps rows sparse. For (4.2), take `E_u` the
longest initial segment of the large columns, sorted decreasingly, with sum at most `δ`: the
`i`-th largest column outside it has `c_i² ≤ (c_{u,top i}/i)² < T/i`, and
`∑_{i ≤ n} 1/i ≤ 1 + ln n`; the columns below `s_A` contribute at most
`s_A ∑_{v ∈ A ∩ M} c_uv = s_A ∑_{w ∈ N(u)} |N(w) ∩ A ∩ M| ≤ s_A d_A θ_A`. For the cost, a
recorded graph has sides `R` and `N(u)` with `|R| ≤ c_{u,R}/s_A`, `|N(u)| ≤ d_A ≤ d_A c_{u,R}/δ`
and `|R|² |N(u)| θ_B ≤ (1 + ln n) c_{u,R}³ θ_B / (s_A² θ_A)`, and its edges number exactly
`c_{u,R}`; the recorded edge lists are disjoint, so the squared costs of the bipartite tests sum
to `Õ(m/s_A + m d_A/δ + m s_A^{-2/3} (θ_B/θ_A)^{1/3})`.

**Changes from the paper.** The paper's threshold is `T = s_A θ_A d_A/(2 log n)`; here the
harmonic sum is bounded by `1 + ln n`. The paper assumes `s_A ≥ 1`; here `s_A > 0`. The coefficient
bound holds on every input satisfying the marked-neighbour bound, not only on negative inputs. The
budget holds on every execution: it depends only on the known graph.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The coefficient sum** `c_{u,Q} = ∑_{v ∈ Q} c_uv`, with `c_uv = |N(u) ∩ N(v)|`. -/
def coefSum (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) (Q : Finset V) : ℕ :=
  ∑ v ∈ Q, (commonNeighbors H u v).card

/-- **The large columns** of row `u`: `{v ∈ A : c_uv ≥ s_A}`. -/
noncomputable def largeCols (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (sA : ℝ)
    (u : V) : Finset V :=
  A.filter fun v => sA ≤ ((commonNeighbors H u v).card : ℝ)

/-- **A dense set** of row `u`: large columns `Q` with `T |Q| ≤ c_{u,Q}²`. -/
def IsDense (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (sA T : ℝ) (u : V)
    (Q : Finset V) : Prop :=
  Q ⊆ largeCols H A sA u ∧ T * Q.card ≤ (coefSum H u Q : ℝ) ^ 2

/-- **A longest dense set**: dense, of maximum size, and of maximum sum among the dense sets of
that size (a longest dense initial segment of the large columns sorted decreasingly). -/
def IsLongestDense (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (sA T : ℝ) (u : V)
    (R : Finset V) : Prop :=
  IsDense H A sA T u R ∧ ∀ Q, IsDense H A sA T u Q →
    Q.card < R.card ∨ Q.card = R.card ∧ coefSum H u Q ≤ coefSum H u R

open Classical in
/-- **The region of row `u`** in Algorithm 7: a chosen longest dense set (`∅` if there is none;
the empty set is dense). -/
noncomputable def extractSet (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (sA T : ℝ)
    (u : V) : Finset V :=
  if h : ∃ R, IsLongestDense H A sA T u R then h.choose else ∅

/-- **The edges between `R` and `N`** in the edge list `E`. -/
def betweenEdges (E : Finset (Sym2 V)) (R N : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∃ v ∈ R, ∃ w ∈ N, e = s(v, w)

/-- **One row of Algorithm 7** on the edge list `E`: with `R` the region of `u` in `edgeGraph E`,
if `c_{u,R} > δ`, delete the edges between `R` and `N(u)`; otherwise keep `E`. -/
noncomputable def extractStep (A : Finset V) (sA T δ : ℝ) (E : Finset (Sym2 V)) (u : V) :
    Finset (Sym2 V) :=
  if δ < (coefSum (edgeGraph E) u (extractSet (edgeGraph E) A sA T u) : ℝ) then
    E \ betweenEdges E (extractSet (edgeGraph E) A sA T u) ((edgeGraph E).neighborFinset u)
  else E

/-- **Algorithm 7's deletions** with threshold `T`: the rows of `A` in a fixed order
(`A.toList`), starting from the edges of `G`. -/
noncomputable def extractEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (sA T δ : ℝ) : Finset (Sym2 V) :=
  A.toList.foldl (extractStep A sA T δ) G.edgeFinset

/-- **The density threshold** `T = s_A θ_A d_A / (1 + ln n)`. -/
noncomputable def extractThr (n : ℕ) (sA θA : ℝ) (dA : ℕ) : ℝ :=
  sA * θA * dA / (1 + Real.log n)

/-- **The output of Algorithm 7** for the rows `A`: its edge list, with threshold
`extractThr n s_A θ_A d_A`, `n = |V|`. -/
noncomputable def extractOut (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (sA θA : ℝ) (dA : ℕ) (δ : ℝ) : Finset (Sym2 V) :=
  extractEdges G A sA (extractThr (Fintype.card V) sA θA dA) δ

/-- **A sparse row**: no set of large columns of row `u` with coefficient sum above `δ` is dense
(strictly). -/
def SparseRow (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (sA T δ : ℝ) (u : V) :
    Prop :=
  ∀ Q ⊆ largeCols H A sA u, δ < (coefSum H u Q : ℝ) → (coefSum H u Q : ℝ) ^ 2 < T * Q.card

/-- **The split of row `u`** [CGKLPZ26, (4.2)]: an exceptional set `E ⊆ A` whose marked columns
have coefficient sum at most `δ`, while the squared marked coefficients outside `E` sum to at most
`v`. -/
def RowSplit (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (x : V → Bool) (δ v : ℝ)
    (u : V) : Prop :=
  ∃ E ⊆ A, (∑ w ∈ E ∩ marked x, ((commonNeighbors H u w).card : ℝ)) ≤ δ ∧
    ∑ w ∈ (A \ E) ∩ marked x, ((commonNeighbors H u w).card : ℝ) ^ 2 ≤ v

/-- **The extraction budget** for `n` vertices and `m` edges:
`⌈10²² √m (s_A^{-1/2} + √(d_A/δ) + s_A^{-1/3} (θ_B/θ_A)^{1/6}) (1 + ln(n + 1))⁵ (1 + ln(1/ε))⌉`. -/
noncomputable def extractBudget (n m : ℕ) (sA θA θB : ℝ) (dA : ℕ) (δ ε : ℝ) : ℕ :=
  ⌈10 ^ 22 * Real.sqrt m *
      (1 / Real.sqrt sA + Real.sqrt (dA / δ) + (θB / θA) ^ ((1 : ℝ) / 6) / sA ^ ((1 : ℝ) / 3)) *
      (1 + Real.log (n + 1)) ^ 5 * (1 + Real.log (1 / ε))⌉₊

/-- **Sparse rows stay sparse under edge deletions** [CGKLPZ26, proof of Lemma 4.5]. -/
theorem SparseRow.mono {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H ≤ H') {A : Finset V} {sA T δ : ℝ} {u : V} (h : SparseRow H' A sA T δ u) :
    SparseRow H A sA T δ u := by
  sorry

/-- **The coefficient bounds** [CGKLPZ26, (4.2)]: a sparse row `u` (threshold
`T = s_A θ_A d_A / (1 + ln n)`) with `deg u ≤ d_A`, in a graph where every vertex has at most `θ_A`
marked neighbours in `A`, splits with `v = 2 s_A θ_A d_A`. -/
theorem rowSplit_of_sparseRow (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    {sA θA δ : ℝ} {dA : ℕ} (hsA : 0 < sA) (hδ : 0 ≤ δ) (x : V → Bool) {u : V}
    (hS : SparseRow H A sA (extractThr (Fintype.card V) sA θA dA) δ u) (hdeg : H.degree u ≤ dA)
    (hθ : NbrBounded H A x θA) :
    RowSplit H A x δ (2 * sA * θA * dA) u := by
  sorry

/-- **Extraction** [CGKLPZ26, Lemma 4.5 and Algorithm 7]: for a bipartite graph with disjoint
sides `A`, `B` and degrees at most `d_A` on `A`, the output edge list `E' = extractOut G A s_A θ_A
d_A δ` consists of edges of `G`, every row of `A` is sparse in `edgeGraph E'`, and one algorithm
with `extractBudget n m s_A θ_A θ_B d_A δ ε` queries (`m` the number of edges of `G`) accepts every
input on which `G` has a collision and `edgeGraph E'` has none, and rejects every negative input
with at most `θ_B` marked neighbours in `B` at every vertex, each with probability at least
`1 − ε`. -/
theorem exists_extract (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {dA : ℕ}
    (hdA : ∀ u ∈ A, G.degree u ≤ dA) {sA θA θB δ ε : ℝ} (hsA : 0 < sA) (hθA : 0 < θA)
    (hθB : 0 ≤ θB) (hδ : 0 < δ) (hε0 : 0 < ε) :
    extractOut G A sA θA dA δ ⊆ G.edgeFinset ∧
      (∀ u ∈ A, SparseRow (edgeGraph (extractOut G A sA θA dA δ)) A sA
        (extractThr (Fintype.card V) sA θA dA) δ u) ∧
      ∃ P : (V → Bool) → Bool → ℝ,
        Realizes (id : (V → Bool) → V → Bool)
          (extractBudget (Fintype.card V) G.edgeFinset.card sA θA θB dA δ ε) P ∧
        IsPromiseLaw P
          (fun x => HasCollision G x ∧ ¬ HasCollision (edgeGraph (extractOut G A sA θA dA δ)) x)
          (fun x => ¬ HasCollision G x ∧ NbrBounded G B x θB) ε := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
