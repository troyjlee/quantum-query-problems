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

/-- Common neighbourhoods grow with the graph: `c^H_uv ≤ c^{H'}_uv` for `H ≤ H'`. -/
private theorem es_card_cn_le {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H ≤ H') (u v : V) :
    (commonNeighbors H u v).card ≤ (commonNeighbors H' u v).card := by
  apply Finset.card_le_card
  intro w hw
  simp only [commonNeighbors, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw ⊢
  exact ⟨hle hw.1, hle hw.2⟩

/-- Coefficient sums grow with the graph. -/
private theorem es_coefSum_le {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H ≤ H') (u : V) (Q : Finset V) : coefSum H u Q ≤ coefSum H' u Q :=
  Finset.sum_le_sum fun v _ => es_card_cn_le hle u v

/-- Large columns grow with the graph. -/
private theorem es_largeCols_mono {H H' : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel H'.Adj] (hle : H ≤ H') (A : Finset V) (sA : ℝ) (u : V) :
    largeCols H A sA u ⊆ largeCols H' A sA u := by
  intro v hv
  simp only [largeCols, Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hv.2.trans (by exact_mod_cast es_card_cn_le hle u v)⟩

/-- **Sparse rows stay sparse under edge deletions** (`SparseRow.mono`). -/
private theorem es_SparseRow_mono {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H ≤ H') {A : Finset V} {sA T δ : ℝ} {u : V} (h : SparseRow H' A sA T δ u) :
    SparseRow H A sA T δ u := by
  intro Q hQ hδQ
  have hc : (coefSum H u Q : ℝ) ≤ coefSum H' u Q := by exact_mod_cast es_coefSum_le hle u Q
  have h' := h Q (hQ.trans (es_largeCols_mono hle A sA u)) (hδQ.trans_le hc)
  calc (coefSum H u Q : ℝ) ^ 2 ≤ (coefSum H' u Q : ℝ) ^ 2 := by gcongr
    _ < T * Q.card := h'

/-- A longest dense set exists: the dense sets form a finite family containing `∅`. -/
private theorem es_exists_longest (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    (sA T : ℝ) (u : V) : ∃ R, IsLongestDense H A sA T u R := by
  classical
  set D := (largeCols H A sA u).powerset.filter (IsDense H A sA T u) with hD
  have hD0 : (∅ : Finset V) ∈ D := by
    simp [hD, IsDense, coefSum]
  obtain ⟨R₀, hR₀, hR₀max⟩ := D.exists_max_image Finset.card ⟨∅, hD0⟩
  set D' := D.filter (fun Q => Q.card = R₀.card) with hD'
  obtain ⟨R, hR, hRmax⟩ := D'.exists_max_image (coefSum H u) ⟨R₀, by simp [hD', hR₀]⟩
  have hRD : R ∈ D := (Finset.mem_filter.mp hR).1
  have hRc : R.card = R₀.card := (Finset.mem_filter.mp hR).2
  refine ⟨R, (Finset.mem_filter.mp hRD).2, fun Q hQ => ?_⟩
  have hQD : Q ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ.1, hQ⟩
  rcases (hR₀max Q hQD).lt_or_eq with hlt | heq
  · left; omega
  · right
    exact ⟨by omega, hRmax Q (Finset.mem_filter.mpr ⟨hQD, heq⟩)⟩

/-- `extractSet` is a longest dense set. -/
private theorem es_extractSet_spec (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    (sA T : ℝ) (u : V) : IsLongestDense H A sA T u (extractSet H A sA T u) := by
  unfold extractSet
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (es_exists_longest H A sA T u) h

/-- A skipped row (`c_{u,R} ≤ δ` for a longest dense `R`) is sparse: a dense `Q` shorter than `R`
extends inside the large columns to a dense set of size `|R|` and larger sum. -/
private theorem es_sparse_skip {H : SimpleGraph V} [DecidableRel H.Adj] {A : Finset V}
    {sA T δ : ℝ} {u : V} {R : Finset V} (hRL : IsLongestDense H A sA T u R)
    (hRδ : (coefSum H u R : ℝ) ≤ δ) : SparseRow H A sA T δ u := by
  intro Q hQ hδQ
  by_contra hlt
  have hQd : IsDense H A sA T u Q := ⟨hQ, not_lt.mp hlt⟩
  rcases hRL.2 Q hQd with hcard | ⟨_, hcQ⟩
  · obtain ⟨Q', hQQ', hQ'L, hQ'c⟩ :=
      Finset.exists_subsuperset_card_eq hQ hcard.le (Finset.card_le_card hRL.1.1)
    have hc' : (coefSum H u Q : ℝ) ≤ coefSum H u Q' := by
      exact_mod_cast Finset.sum_le_sum_of_subset hQQ'
    have hR0 : (0 : ℝ) ≤ coefSum H u R := Nat.cast_nonneg _
    have hQ'd : IsDense H A sA T u Q' := by
      refine ⟨hQ'L, ?_⟩
      rw [hQ'c]
      calc T * R.card ≤ (coefSum H u R : ℝ) ^ 2 := hRL.1.2
        _ ≤ (coefSum H u Q' : ℝ) ^ 2 := pow_le_pow_left₀ hR0 (by linarith) 2
    rcases hRL.2 Q' hQ'd with hlt' | ⟨_, hle'⟩
    · omega
    · have : (coefSum H u Q' : ℝ) ≤ coefSum H u R := by exact_mod_cast hle'
      linarith
  · have : (coefSum H u Q : ℝ) ≤ coefSum H u R := by exact_mod_cast hcQ
    linarith

/-- The graph of an edge list is monotone in the list. -/
private theorem es_edgeGraph_mono {E E' : Finset (Sym2 V)} (h : E' ⊆ E) :
    edgeGraph E' ≤ edgeGraph E :=
  SimpleGraph.fromEdgeSet_mono (by exact_mod_cast h)

/-- Adjacency in the graph of an edge list. -/
private theorem es_adj (E : Finset (Sym2 V)) (a b : V) :
    (edgeGraph E).Adj a b ↔ s(a, b) ∈ E ∧ a ≠ b := by
  simp [edgeGraph]

/-- After deleting the edges between `R` and `N(u)`, a column `v ∈ R` has no common neighbour
with `u`. -/
private theorem es_cn_extract {E : Finset (Sym2 V)} {R : Finset V} {u v : V} (hv : v ∈ R) :
    (commonNeighbors (edgeGraph (E \ betweenEdges E R ((edgeGraph E).neighborFinset u))) u
      v).card = 0 := by
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
  simp only [commonNeighbors, Finset.mem_inter, SimpleGraph.mem_neighborFinset, es_adj,
    Finset.mem_sdiff] at hw
  obtain ⟨⟨⟨huwE, -⟩, huw⟩, ⟨hvwE, hvwB⟩, -⟩ := hw
  apply hvwB
  simp only [betweenEdges, Finset.mem_filter]
  refine ⟨hvwE, v, hv, w, ?_, rfl⟩
  rw [SimpleGraph.mem_neighborFinset, es_adj]
  exact ⟨huwE, huw⟩

/-- The coefficient sum is additive over disjoint sets. -/
private theorem es_coefSum_union (H : SimpleGraph V) [DecidableRel H.Adj] (u : V)
    {R Q : Finset V} (h : Disjoint R Q) :
    coefSum H u (R ∪ Q) = coefSum H u R + coefSum H u Q :=
  Finset.sum_union h

/-- An extracting row is sparse: if `H' ≤ H` and the columns of a longest dense `R` (of `H`) have
coefficient `0` in `H'`, a dense `Q` of `H'` with sum above `δ` would make `R ∪ Q` dense in `H` and
longer than `R`. -/
private theorem es_sparse_extract {H H' : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel H'.Adj] {A : Finset V} {sA T δ : ℝ} {u : V} {R : Finset V} (hsA : 0 < sA)
    (hδ : 0 ≤ δ) (hRL : IsLongestDense H A sA T u R) (hle : H' ≤ H)
    (hzero : ∀ v ∈ R, (commonNeighbors H' u v).card = 0) : SparseRow H' A sA T δ u := by
  intro Q hQ hδQ
  by_contra hlt
  have hQL : Q ⊆ largeCols H A sA u := hQ.trans (es_largeCols_mono hle A sA u)
  have hdisj : Disjoint R Q := by
    rw [Finset.disjoint_left]
    intro v hvR hvQ
    have h1 := hQ hvQ
    simp only [largeCols, Finset.mem_filter, hzero v hvR, Nat.cast_zero] at h1
    linarith [h1.2]
  have hc : (coefSum H' u Q : ℝ) ≤ coefSum H u Q := by exact_mod_cast es_coefSum_le hle u Q
  have hQne : 0 < Q.card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [coefSum, Finset.sum_empty, Nat.cast_zero] at hδQ
    linarith
  have hRQd : IsDense H A sA T u (R ∪ Q) := by
    refine ⟨Finset.union_subset hRL.1.1 hQL, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, es_coefSum_union H u hdisj]
    have h1 := hRL.1.2
    have h2 : T * Q.card ≤ (coefSum H' u Q : ℝ) ^ 2 := not_lt.mp hlt
    have h3 : (coefSum H' u Q : ℝ) ^ 2 ≤ (coefSum H u Q : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
    have h4 : (0 : ℝ) ≤ coefSum H u R := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ coefSum H u Q := Nat.cast_nonneg _
    push_cast
    nlinarith
  rcases hRL.2 (R ∪ Q) hRQd with hlt' | ⟨heq, _⟩
  · rw [Finset.card_union_of_disjoint hdisj] at hlt'
    omega
  · rw [Finset.card_union_of_disjoint hdisj] at heq
    omega

/-- **A processed row is sparse** (the proof of `ex_step_sparse`). -/
private theorem es_ex_step_sparse (A : Finset V) {sA T δ : ℝ} (hsA : 0 < sA) (hδ : 0 ≤ δ)
    (E : Finset (Sym2 V)) (u : V) :
    SparseRow (edgeGraph (extractStep A sA T δ E u)) A sA T δ u := by
  have hRL := es_extractSet_spec (edgeGraph E) A sA T u
  unfold extractStep
  split_ifs with hc
  · exact es_sparse_extract hsA hδ hRL (es_edgeGraph_mono Finset.sdiff_subset)
      fun v hv => es_cn_extract hv
  · exact es_sparse_skip hRL (not_lt.mp hc)

/-- **A processed row is sparse** [CGKLPZ26, proof of Lemma 4.5]: after the step of
row `u` (whether it extracts or not), row `u` is sparse. -/
private theorem ex_step_sparse (A : Finset V) {sA T δ : ℝ} (hsA : 0 < sA) (hδ : 0 ≤ δ)
    (E : Finset (Sym2 V)) (u : V) :
    SparseRow (edgeGraph (extractStep A sA T δ E u)) A sA T δ u := by
  exact es_ex_step_sparse A hsA hδ E u

/-- `1/2 ≤ ln 2`. -/
private lemma eb_log_two_ge : 1 / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  norm_num at this ⊢; linarith

/-- `log₂ x ≤ 2 ln x` when `ln x ≥ 0`. -/
private lemma eb_logb_le {x : ℝ} (hx : 0 ≤ Real.log x) : Real.logb 2 x ≤ 2 * Real.log x := by
  have h2 := eb_log_two_ge
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `(x^{1/6})^6 = x` for `x ≥ 0`. -/
private lemma eb_rpow_six {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 6)) ^ 6 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `(s^{1/3})^6 = s^2` for `s ≥ 0`. -/
private lemma eb_rpow_third_six {s : ℝ} (hs : 0 ≤ s) : (s ^ ((1 : ℝ) / 3)) ^ 6 = s ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
  norm_num

/-- The per-child estimate `X² ≤ 3 c L Br²`, with `X = √a + √b + (a² b k)^{1/6}`,
`L = 1 + ln(n + 1)` and `Br` the bracket of `extractBudget`. -/
private lemma eb_X_sq {a b k c n dA : ℕ} {sA θA θB δ : ℝ}
    (hsA : 0 < sA) (hθA : 0 < θA) (hθB : 0 ≤ θB) (hδ : 0 < δ) (hn : 1 ≤ n)
    (hk : (k : ℝ) ≤ θB) (hbd : b ≤ dA) (hcδ : δ < c) (hca : sA * a ≤ c)
    (hcT : extractThr n sA θA dA * a ≤ (c : ℝ) ^ 2) :
    (Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6)) ^ 2 ≤
      3 * c * (1 + Real.log (n + 1)) *
        (1 / Real.sqrt sA + Real.sqrt (dA / δ) +
          (θB / θA) ^ ((1 : ℝ) / 6) / sA ^ ((1 : ℝ) / 3)) ^ 2 := by
  set u := 1 / Real.sqrt sA with hu
  set v := Real.sqrt (dA / δ) with hv
  set w := (θB / θA) ^ ((1 : ℝ) / 6) / sA ^ ((1 : ℝ) / 3) with hw
  set Y := ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) with hY
  set L := 1 + Real.log (n + 1) with hL
  set Λ := 1 + Real.log n with hΛ
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hw0 : 0 ≤ w := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hu2 : u ^ 2 = 1 / sA := by rw [hu, div_pow, Real.sq_sqrt hsA.le, one_pow]
  have hv2 : v ^ 2 = dA / δ := Real.sq_sqrt (by positivity)
  have hw6 : w ^ 6 = θB / θA / sA ^ 2 := by
    rw [hw, div_pow, eb_rpow_six (div_nonneg hθB hθA.le), eb_rpow_third_six hsA.le]
  have hY6 : Y ^ 6 = (a : ℝ) ^ 2 * b * k := eb_rpow_six (by positivity)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn0
  have hΛ0 : 0 < Λ := by linarith
  have hΛL : Λ ≤ L := by
    have := Real.log_le_log (by linarith) (show (n : ℝ) ≤ n + 1 by linarith)
    linarith
  have hL1 : 1 ≤ L := by linarith
  have hT : sA * θA * dA * a ≤ (c : ℝ) ^ 2 * Λ := by
    unfold extractThr at hcT
    rw [div_mul_eq_mul_div, div_le_iff₀ hΛ0] at hcT
    exact hcT
  have ha' : (a : ℝ) ≤ c * u ^ 2 := by
    rw [hu2, mul_one_div, le_div_iff₀ hsA]
    linarith
  have hb' : (b : ℝ) ≤ c * v ^ 2 := by
    rw [hv2]
    have hbd' : (b : ℝ) ≤ dA := by exact_mod_cast hbd
    have h1 : (1 : ℝ) ≤ c / δ := by rw [le_div_iff₀ hδ]; linarith
    calc (b : ℝ) ≤ dA * 1 := by linarith
      _ ≤ dA * (c / δ) := by gcongr
      _ = c * (dA / δ) := by ring
  have hY' : Y ^ 2 ≤ c * L * w ^ 2 := by
    have key : (a : ℝ) ^ 2 * b * k * (θA * sA ^ 2) ≤ c ^ 3 * L ^ 3 * θB := by
      have hbd' : (b : ℝ) ≤ dA := by exact_mod_cast hbd
      calc (a : ℝ) ^ 2 * b * k * (θA * sA ^ 2) ≤ (a : ℝ) ^ 2 * dA * θB * (θA * sA ^ 2) := by
            gcongr
        _ = (sA * a) * (sA * θA * dA * a) * θB := by ring
        _ ≤ c * (c ^ 2 * Λ) * θB := by gcongr
        _ = c ^ 3 * Λ * θB := by ring
        _ ≤ c ^ 3 * L ^ 3 * θB := by
            have : Λ ≤ L ^ 3 := hΛL.trans (le_self_pow₀ hL1 (by norm_num))
            gcongr
    have h6 : (Y ^ 2) ^ 3 ≤ (c * L * w ^ 2) ^ 3 := by
      have e1 : (Y ^ 2) ^ 3 = Y ^ 6 := by ring
      have e2 : (c * L * w ^ 2) ^ 3 = c ^ 3 * L ^ 3 * w ^ 6 := by ring
      rw [e1, e2, hY6, hw6]
      rw [show c ^ 3 * L ^ 3 * (θB / θA / sA ^ 2) = c ^ 3 * L ^ 3 * θB / (θA * sA ^ 2) by
        field_simp]
      rw [le_div_iff₀ (by positivity)]
      exact key
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h6
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by positivity)
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt (by positivity)
  calc (Real.sqrt a + Real.sqrt b + Y) ^ 2
      ≤ 3 * (Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + Y ^ 2) := by
        linarith only [sq_nonneg (Real.sqrt a - Real.sqrt b), sq_nonneg (Real.sqrt a - Y),
          sq_nonneg (Real.sqrt b - Y)]
    _ ≤ 3 * (c * u ^ 2 + c * v ^ 2 + c * L * w ^ 2) := by
        rw [hsa, hsb]; gcongr
    _ ≤ 3 * c * L * (u ^ 2 + v ^ 2 + w ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hc0 (sq_nonneg u))
        have h2 := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hc0 (sq_nonneg v))
        linarith only [h1, h2]
    _ ≤ 3 * c * L * (u + v + w) ^ 2 := by
        have h3 : 0 ≤ 3 * c * L := by positivity
        have h4 : u ^ 2 + v ^ 2 + w ^ 2 ≤ (u + v + w) ^ 2 := by
          linarith only [mul_nonneg hu0 hv0, mul_nonneg hu0 hw0, mul_nonneg hv0 hw0]
        exact mul_le_mul_of_nonneg_left h4 h3

/-- A child budget with error `1/3`: `q + 1 ≤ 4·10¹² X L`, `X = √a + √b + (a² b k)^{1/6}`,
`L = 1 + ln(n + 1)`. -/
private lemma eb_q_le {a b n : ℕ} (k : ℕ) (ha : 1 ≤ a) (habn : a + b ≤ n) :
    (bipartiteBudget a b k (1 / 3) : ℝ) + 1 ≤
      4 * 10 ^ 12 * (Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6)) *
        (1 + Real.log (n + 1)) := by
  set X := Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) with hX
  have hX1 : 1 ≤ X := by
    have h1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr (by exact_mod_cast ha)
    have h2 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
    have h3 : 0 ≤ ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) := by positivity
    linarith only [h1, h2, h3, hX]
  have hLi0 : 0 ≤ Real.log ((a : ℝ) + b + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
      (Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
  have hLi : 1 + Real.log ((a : ℝ) + b + 1) ≤ 1 + Real.log (n + 1) := by
    have h : (a : ℝ) + b + 1 ≤ n + 1 := by exact_mod_cast (by omega : a + b + 1 ≤ n + 1)
    linarith only [Real.log_le_log (by positivity) h]
  have h3 : 1 + Real.log (1 / (1 / 3 : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
    norm_num; linarith
  have hlog3 : 0 ≤ 1 + Real.log (1 / (1 / 3 : ℝ)) := by
    have : 0 ≤ Real.log (1 / (1 / 3 : ℝ)) := Real.log_nonneg (by norm_num)
    linarith
  have hprod : 10 ^ 12 * X * (1 + Real.log ((a : ℝ) + b + 1)) * (1 + Real.log (1 / (1 / 3))) ≤
      10 ^ 12 * X * (1 + Real.log (n + 1)) * 3 := by
    have hX0 : (0 : ℝ) ≤ 10 ^ 12 * X := by positivity
    have hA := mul_le_mul_of_nonneg_left hLi hX0
    have hB : 0 ≤ 10 ^ 12 * X * (1 + Real.log (n + 1)) :=
      mul_nonneg hX0 (by linarith only [hLi0, hLi])
    exact mul_le_mul hA h3 hlog3 hB
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by positivity) (by linarith))
    hlog3 : (0 : ℝ) ≤ 10 ^ 12 * X * (1 + Real.log ((a : ℝ) + b + 1)) *
      (1 + Real.log (1 / (1 / 3))))
  have hXL : 1 ≤ X * (1 + Real.log (n + 1)) := by
    have : 1 ≤ 1 + Real.log ((n : ℝ) + 1) := by linarith only [hLi0, hLi]
    nlinarith
  unfold bipartiteBudget
  rw [← hX]
  nlinarith

/-- `X = √a + √b + (a² b k)^{1/6} ≤ 3n` when `a + b ≤ n`, `k ≤ b`. -/
private lemma eb_X_le {a b k n : ℕ} (habn : a + b ≤ n) (hkb : k ≤ b) :
    Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) ≤ 3 * n := by
  have han : (a : ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
  have hbn : (b : ℝ) ≤ n := by exact_mod_cast (by omega : b ≤ n)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hsq : ∀ x : ℕ, (x : ℝ) ≤ n → Real.sqrt x ≤ n := fun x hx =>
    Real.sqrt_le_iff.mpr ⟨hn0, by nlinarith⟩
  have hY : ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) ≤ n := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hn0 ?_
    rw [eb_rpow_six (by positivity)]
    calc (a : ℝ) ^ 2 * b * k ≤ (n : ℝ) ^ 2 * n * n := by gcongr
      _ = (n : ℝ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by norm_num)
  linarith [hsq a han, hsq b hbn]

/-- The squared child costs: `√(∑ (q_i + 1)²) ≤ 7·10¹² L² Br √m`. -/
private lemma eb_sqrt_sum {j : ℕ} (a b k c : Fin j → ℕ) {n m dA : ℕ} {sA θA θB δ : ℝ}
    (hsA : 0 < sA) (hθA : 0 < θA) (hθB : 0 ≤ θB) (hδ : 0 < δ) (hn : 1 ≤ n)
    (ha : ∀ i, 1 ≤ a i) (habn : ∀ i, a i + b i ≤ n)
    (hk : ∀ i, (k i : ℝ) ≤ θB) (hbd : ∀ i, b i ≤ dA)
    (hcδ : ∀ i, δ < c i) (hca : ∀ i, sA * a i ≤ c i)
    (hcT : ∀ i, extractThr n sA θA dA * a i ≤ (c i : ℝ) ^ 2) (hcm : ∑ i, c i ≤ m) :
    Real.sqrt (∑ i, ((bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) + 1) ^ 2) ≤
      7 * 10 ^ 12 * (1 + Real.log (n + 1)) ^ 2 *
        (1 / Real.sqrt sA + Real.sqrt (dA / δ) +
          (θB / θA) ^ ((1 : ℝ) / 6) / sA ^ ((1 : ℝ) / 3)) * Real.sqrt m := by
  set L := 1 + Real.log (n + 1) with hL
  set Br := 1 / Real.sqrt sA + Real.sqrt (dA / δ) +
    (θB / θA) ^ ((1 : ℝ) / 6) / sA ^ ((1 : ℝ) / 3) with hBr
  have hL1 : 1 ≤ L := by
    have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith
  have hBr0 : 0 ≤ Br := by positivity
  have hterm : ∀ i, ((bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) + 1) ^ 2 ≤
      48 * 10 ^ 24 * L ^ 3 * Br ^ 2 * c i := by
    intro i
    have h1 := eb_q_le (k i) (ha i) (habn i)
    have h2 := eb_X_sq hsA hθA hθB hδ hn (hk i) (hbd i) (hcδ i) (hca i) (hcT i)
    have hq0 : 0 ≤ (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) + 1 := by positivity
    calc ((bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) + 1) ^ 2
        ≤ (4 * 10 ^ 12 * (Real.sqrt (a i) + Real.sqrt (b i) +
            ((a i : ℝ) ^ 2 * b i * k i) ^ ((1 : ℝ) / 6)) * L) ^ 2 :=
          pow_le_pow_left₀ hq0 h1 2
      _ = 16 * 10 ^ 24 * L ^ 2 * (Real.sqrt (a i) + Real.sqrt (b i) +
            ((a i : ℝ) ^ 2 * b i * k i) ^ ((1 : ℝ) / 6)) ^ 2 := by ring
      _ ≤ 16 * 10 ^ 24 * L ^ 2 * (3 * c i * L * Br ^ 2) := by gcongr
      _ = 48 * 10 ^ 24 * L ^ 3 * Br ^ 2 * c i := by ring
  have hsum : ∑ i, ((bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) + 1) ^ 2 ≤
      48 * 10 ^ 24 * L ^ 3 * Br ^ 2 * m := by
    calc ∑ i, ((bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) + 1) ^ 2
        ≤ ∑ i, 48 * 10 ^ 24 * L ^ 3 * Br ^ 2 * (c i : ℝ) := sum_le_sum fun i _ => hterm i
      _ = 48 * 10 ^ 24 * L ^ 3 * Br ^ 2 * ∑ i, (c i : ℝ) := by rw [mul_sum]
      _ ≤ 48 * 10 ^ 24 * L ^ 3 * Br ^ 2 * m := by
          gcongr
          exact_mod_cast hcm
  have hfin : 48 * 10 ^ 24 * L ^ 3 * Br ^ 2 * m ≤ (7 * 10 ^ 12 * L ^ 2 * Br * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    have h34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    calc 48 * 10 ^ 24 * L ^ 3 * Br ^ 2 * m = 48 * 10 ^ 24 * (L ^ 3 * (Br ^ 2 * m)) := by ring
      _ ≤ 49 * 10 ^ 24 * (L ^ 4 * (Br ^ 2 * m)) := by gcongr; norm_num
      _ = _ := by ring
  calc Real.sqrt (∑ i, ((bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) + 1) ^ 2)
      ≤ Real.sqrt ((7 * 10 ^ 12 * L ^ 2 * Br * Real.sqrt m) ^ 2) :=
        Real.sqrt_le_sqrt (hsum.trans hfin)
    _ = _ := Real.sqrt_sq (by positivity)

/-- The logarithm of the total cost: `3 + log₂(1 + ∑ q_i) ≤ 47 L`. -/
private lemma eb_log_sum {j : ℕ} (a b k : Fin j → ℕ) {n : ℕ} (hjn : j ≤ n)
    (ha : ∀ i, 1 ≤ a i) (habn : ∀ i, a i + b i ≤ n) (hkb : ∀ i, k i ≤ b i) :
    3 + Real.logb 2 (1 + ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ)) ≤
      47 * (1 + Real.log (n + 1)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLn : 1 + Real.log ((n : ℝ) + 1) ≤ n + 1 := by
    have := Real.log_le_sub_one_of_pos (x := (n : ℝ) + 1) (by linarith)
    linarith
  have hqi : ∀ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) ≤
      12 * 10 ^ 12 * n * (n + 1) := by
    intro i
    have h1 := eb_q_le (k i) (ha i) (habn i)
    have h2 := eb_X_le (habn i) (hkb i)
    have hX0 : 0 ≤ Real.sqrt (a i) + Real.sqrt (b i) +
        ((a i : ℝ) ^ 2 * b i * k i) ^ ((1 : ℝ) / 6) := by positivity
    have h3 := mul_le_mul h2 hLn (by linarith) (by positivity)
    linarith
  have hsum : ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) ≤
      12 * 10 ^ 12 * (n + 1) ^ 3 := by
    calc ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ)
        ≤ ∑ _i : Fin j, (12 * 10 ^ 12 * n * (n + 1) : ℝ) := sum_le_sum fun i _ => hqi i
      _ = j * (12 * 10 ^ 12 * n * (n + 1) : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ n * (12 * 10 ^ 12 * n * (n + 1) : ℝ) := by gcongr
      _ ≤ 12 * 10 ^ 12 * (n + 1) ^ 3 := by nlinarith
  have hS0 : 0 ≤ ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) := by positivity
  have hpos : 0 < 1 + ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) := by linarith
  have hle : 1 + ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) ≤
      2 ^ 44 * ((n : ℝ) + 1) ^ 3 := by
    have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have hlog : Real.log (1 + ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ)) ≤
      44 * Real.log 2 + 3 * Real.log ((n : ℝ) + 1) := by
    calc Real.log (1 + ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ))
        ≤ Real.log (2 ^ 44 * ((n : ℝ) + 1) ^ 3) := Real.log_le_log hpos hle
      _ = 44 * Real.log 2 + 3 * Real.log ((n : ℝ) + 1) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          ring
  have h2 := eb_log_two_ge
  have hlb : Real.logb 2 (1 + ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ)) ≤
      44 + 6 * Real.log ((n : ℝ) + 1) := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **The budget of the test** [CGKLPZ26, (4.1)]. -/
private theorem eb_ex_budget_le {j : ℕ} (a b k c : Fin j → ℕ) {n m dA : ℕ} {sA θA θB δ ε : ℝ}
    (hsA : 0 < sA) (hθA : 0 < θA) (hθB : 0 ≤ θB) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hjn : j ≤ n) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) (habn : ∀ i, a i + b i ≤ n)
    (hk : ∀ i, (k i : ℝ) ≤ θB) (hkb : ∀ i, k i ≤ b i) (hbd : ∀ i, b i ≤ dA)
    (hcδ : ∀ i, δ < c i) (hca : ∀ i, sA * a i ≤ c i)
    (hcT : ∀ i, extractThr n sA θA dA * a i ≤ (c i : ℝ) ^ 2) (hcm : ∑ i, c i ≤ m) :
    promiseOrBudget (fun i => bipartiteBudget (a i) (b i) (k i) (1 / 3)) ε ≤
      extractBudget n m sA θA θB dA δ ε := by
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    have h0 : promiseOrBudget (fun i : Fin 0 => bipartiteBudget (a i) (b i) (k i) (1 / 3)) ε =
        0 := by
      simp [promiseOrBudget, numClasses, classSize]
    rw [h0]
    exact Nat.zero_le _
  have hn : 1 ≤ n := by
    have := ha ⟨0, hjpos⟩
    have := habn ⟨0, hjpos⟩
    omega
  have hS := eb_sqrt_sum a b k c hsA hθA hθB hδ hn ha habn hk hbd hcδ hca hcT hcm
  have hD := eb_log_sum a b k hjn ha habn hkb
  have hP := promiseOrBudget_le (fun i => bipartiteBudget (a i) (b i) (k i) (1 / 3)) hε0 hε1.le
  have h2 := eb_log_two_ge
  have hlogn : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hB : 1 + Real.logb 2 j ≤ 2 * (1 + Real.log (n + 1)) := by
    have hj0 : 0 ≤ Real.log j := Real.log_natCast_nonneg j
    have hjl : Real.log j ≤ Real.log (n + 1) :=
      Real.log_le_log (by exact_mod_cast hjpos) (by
        have : (j : ℝ) ≤ n := by exact_mod_cast hjn
        linarith)
    linarith [eb_logb_le hj0]
  have hC : 1 + Real.logb 2 (1 / ε) ≤ 2 * (1 + Real.log (1 / ε)) := by
    linarith [eb_logb_le hlogε]
  have hB0 : 0 ≤ 1 + Real.logb 2 j := by
    have : 0 ≤ Real.logb 2 j := Real.logb_nonneg one_lt_two (by exact_mod_cast hjpos)
    linarith
  have hC0 : 0 ≤ 1 + Real.logb 2 (1 / ε) := by
    have : 0 ≤ Real.logb 2 (1 / ε) :=
      Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have hD0 : 0 ≤ 3 + Real.logb 2 (1 + ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ)) := by
    have : 0 ≤ Real.logb 2 (1 + ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ)) :=
      Real.logb_nonneg one_lt_two (by
        have : 0 ≤ ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) := by positivity
        linarith)
    linarith
  set L := 1 + Real.log ((n : ℝ) + 1) with hL
  set Le := 1 + Real.log (1 / ε) with hLe
  set Br := 1 / Real.sqrt sA + Real.sqrt (dA / δ) +
    (θB / θA) ^ ((1 : ℝ) / 6) / sA ^ ((1 : ℝ) / 3) with hBr
  have hL0 : 0 ≤ L := by linarith
  have hLe0 : 0 ≤ Le := by linarith
  have hBr0 : 0 ≤ Br := by positivity
  have hmain : (promiseOrBudget (fun i => bipartiteBudget (a i) (b i) (k i) (1 / 3)) ε : ℝ) ≤
      10 ^ 22 * Real.sqrt m * Br * L ^ 5 * Le := by
    refine hP.trans ?_
    calc 100000 * Real.sqrt (∑ i, ((bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ) + 1) ^ 2) *
          (1 + Real.logb 2 j) *
          (3 + Real.logb 2 (1 + ∑ i, (bipartiteBudget (a i) (b i) (k i) (1 / 3) : ℝ))) ^ 2 *
          (1 + Real.logb 2 (1 / ε))
        ≤ 100000 * (7 * 10 ^ 12 * L ^ 2 * Br * Real.sqrt m) * (2 * L) * (47 * L) ^ 2 *
            (2 * Le) := by gcongr
      _ = (100000 * (7 * 10 ^ 12) * 2 * 47 ^ 2 * 2) * (Real.sqrt m * Br * L ^ 5 * Le) := by ring
      _ ≤ 10 ^ 22 * (Real.sqrt m * Br * L ^ 5 * Le) := by gcongr; norm_num
      _ = 10 ^ 22 * Real.sqrt m * Br * L ^ 5 * Le := by ring
  unfold extractBudget
  exact Nat.cast_le.mp (hmain.trans (Nat.le_ceil _))

/-- **The budget of the test** [CGKLPZ26, (4.1)]: the OR of bipartite tests with
error `1/3` on recorded graphs with sides of sizes `a_i`, `b_i`, marked bounds `k_i ≤ θ_B` and
`c_i` edges, under the selection rule (`c_i > δ`, `s_A a_i ≤ c_i`, `T a_i ≤ c_i²`, `b_i ≤ d_A`)
and `∑ c_i ≤ m`, fits in `extractBudget`. -/
private theorem ex_budget_le {j : ℕ} (a b k c : Fin j → ℕ) {n m dA : ℕ} {sA θA θB δ ε : ℝ}
    (hsA : 0 < sA) (hθA : 0 < θA) (hθB : 0 ≤ θB) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hjn : j ≤ n) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) (habn : ∀ i, a i + b i ≤ n)
    (hk : ∀ i, (k i : ℝ) ≤ θB) (hkb : ∀ i, k i ≤ b i) (hbd : ∀ i, b i ≤ dA)
    (hcδ : ∀ i, δ < c i) (hca : ∀ i, sA * a i ≤ c i)
    (hcT : ∀ i, extractThr n sA θA dA * a i ≤ (c i : ℝ) ^ 2) (hcm : ∑ i, c i ≤ m) :
    promiseOrBudget (fun i => bipartiteBudget (a i) (b i) (k i) (1 / 3)) ε ≤
      extractBudget n m sA θA θB dA δ ε := by
  exact eb_ex_budget_le a b k c hsA hθA hθB hδ hε0 hε1 hjn ha hb habn hk hkb hbd hcδ hca hcT hcm

/-- **Sparse rows stay sparse under edge deletions** [CGKLPZ26, proof of Lemma 4.5]. -/
theorem SparseRow.mono {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H ≤ H') {A : Finset V} {sA T δ : ℝ} {u : V} (h : SparseRow H' A sA T δ u) :
    SparseRow H A sA T δ u := by
  exact es_SparseRow_mono hle h

/-- **The harmonic bound** `∑_{i < k} 1/(i + 1) ≤ 1 + ln k`. -/
private lemma rs_harmonic_le (k : ℕ) :
    ∑ i ∈ range k, (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h := Real.log_le_sub_one_of_pos (x := (k : ℝ) / (k + 1)) (by positivity)
      rw [Real.log_div hk'.ne' (by positivity)] at h
      have he : (k : ℝ) / (k + 1) - 1 = -(1 / (k + 1)) := by field_simp; ring
      push_cast
      linarith

/-- **The sorting bound**: if every subset `Q ⊆ s` with `f`-sum above `δ` has squared sum below
`T |Q|`, some `E ⊆ s` has sum at most `δ` and leaves squares summing to at most `T H_{|s|}`
(induction inserting a minimum: it has `f a ≤ S/|s|`, so `f a² < T/|s|`). -/
private lemma rs_core {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {δ T : ℝ}
    (hδ : 0 ≤ δ) (hT : 0 ≤ T) (s : Finset ι)
    (hP : ∀ Q ⊆ s, δ < ∑ i ∈ Q, f i → (∑ i ∈ Q, f i) ^ 2 < T * Q.card) :
    ∃ E ⊆ s, ∑ i ∈ E, f i ≤ δ ∧
      ∑ i ∈ s \ E, f i ^ 2 ≤ T * ∑ i ∈ range s.card, (1 : ℝ) / ((i : ℝ) + 1) := by
  induction s using Finset.induction_on_min_value f with
  | empty => exact ⟨∅, subset_refl _, by simpa using hδ, by simp⟩
  | insert a s has hmin ih =>
    by_cases hsum : ∑ i ∈ insert a s, f i ≤ δ
    · refine ⟨insert a s, subset_refl _, hsum, ?_⟩
      rw [sdiff_self, bot_eq_empty, sum_empty]
      exact mul_nonneg hT (sum_nonneg fun i _ => by positivity)
    · push Not at hsum
      obtain ⟨E, hEs, hEδ, hEsq⟩ := ih fun Q hQ => hP Q (hQ.trans (subset_insert a s))
      refine ⟨E, hEs.trans (subset_insert a s), hEδ, ?_⟩
      have haE : a ∉ E := fun h => has (hEs h)
      have hdiff : insert a s \ E = insert a (s \ E) := by
        rw [insert_sdiff_of_notMem _ haE]
      have hcard : (insert a s).card = s.card + 1 := card_insert_of_notMem has
      rw [hdiff, sum_insert (fun h => has (mem_sdiff.mp h).1), hcard, sum_range_succ, mul_add]
      have hk : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
      have hS2 := hP _ (subset_refl _) hsum
      rw [hcard] at hS2
      push_cast at hS2
      have hle : ((s.card : ℝ) + 1) * f a ≤ ∑ i ∈ insert a s, f i := by
        have h1 : ∑ i ∈ insert a s, f a ≤ ∑ i ∈ insert a s, f i := by
          refine sum_le_sum fun i hi => ?_
          rcases mem_insert.mp hi with rfl | hi
          · exact le_rfl
          · exact hmin i hi
        rw [sum_const, hcard, nsmul_eq_mul] at h1
        push_cast at h1
        exact h1
      have hsq : (((s.card : ℝ) + 1) * f a) ^ 2 ≤ (∑ i ∈ insert a s, f i) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hk.le (hf a)) hle 2
      have hfa : f a ^ 2 ≤ T * (1 / ((s.card : ℝ) + 1)) := by
        rw [mul_one_div, le_div_iff₀ hk]
        nlinarith
      linarith

/-- **Double counting**: `∑_{v ∈ S} c_uv = ∑_{w ∈ N(u)} |N(w) ∩ S|`. -/
private lemma rs_double_count (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) (S : Finset V) :
    ∑ v ∈ S, (commonNeighbors H u v).card =
      ∑ w ∈ H.neighborFinset u, (H.neighborFinset w ∩ S).card := by
  calc ∑ v ∈ S, (commonNeighbors H u v).card
      = ∑ v ∈ S, ∑ w ∈ H.neighborFinset u, if w ∈ H.neighborFinset v then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [commonNeighbors, ← filter_mem_eq_inter, card_filter]
    _ = ∑ w ∈ H.neighborFinset u, ∑ v ∈ S, if v ∈ H.neighborFinset w then 1 else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
        simp [SimpleGraph.mem_neighborFinset, H.adj_comm]
    _ = _ := by
        refine sum_congr rfl fun w _ => ?_
        rw [inter_comm, ← filter_mem_eq_inter, card_filter]

/-- **The marked columns' sum** `∑_{v ∈ A ∩ M} c_uv ≤ θ_A d_A` (double counting). -/
private lemma rs_marked_sum_le (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    {θA : ℝ} {dA : ℕ} (x : V → Bool) {u : V} (hdeg : H.degree u ≤ dA)
    (hθ : NbrBounded H A x θA) :
    ∑ v ∈ A ∩ marked x, ((commonNeighbors H u v).card : ℝ) ≤ θA * dA := by
  have hθ0 : 0 ≤ θA := le_trans (Nat.cast_nonneg _) (hθ u)
  have h1 : ∑ v ∈ A ∩ marked x, ((commonNeighbors H u v).card : ℝ) =
      ∑ w ∈ H.neighborFinset u, ((markedNbrs H A x w).card : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, rs_double_count]
    rfl
  rw [h1]
  calc _ ≤ ∑ w ∈ H.neighborFinset u, θA := sum_le_sum fun w _ => hθ w
    _ = H.degree u * θA := by
      rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    _ ≤ dA * θA := mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) hθ0
    _ = θA * dA := mul_comm _ _

/-- **The coefficient bounds** [CGKLPZ26, (4.2)]: a sparse row `u` (threshold
`T = s_A θ_A d_A / (1 + ln n)`) with `deg u ≤ d_A`, in a graph where every vertex has at most `θ_A`
marked neighbours in `A`, splits with `v = 2 s_A θ_A d_A`. -/
private theorem rs_rowSplit_of_sparseRow (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    {sA θA δ : ℝ} {dA : ℕ} (hsA : 0 < sA) (hδ : 0 ≤ δ) (x : V → Bool) {u : V}
    (hS : SparseRow H A sA (extractThr (Fintype.card V) sA θA dA) δ u) (hdeg : H.degree u ≤ dA)
    (hθ : NbrBounded H A x θA) :
    RowSplit H A x δ (2 * sA * θA * dA) u := by
  set c : V → ℝ := fun v => ((commonNeighbors H u v).card : ℝ)
  have hc0 : ∀ v, 0 ≤ c v := fun v => Nat.cast_nonneg _
  have hθ0 : 0 ≤ θA := le_trans (Nat.cast_nonneg _) (hθ u)
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hlog : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg (by exact_mod_cast hn)
  set L := largeCols H A sA u
  set T := extractThr (Fintype.card V) sA θA dA
  have hT0 : 0 ≤ T :=
    div_nonneg (mul_nonneg (mul_nonneg hsA.le hθ0) (Nat.cast_nonneg _)) (by linarith)
  have hTL : T * (1 + Real.log (Fintype.card V)) = sA * θA * dA :=
    div_mul_cancel₀ _ (by linarith)
  obtain ⟨E, hEL, hEδ, hEsq⟩ := rs_core c hc0 hδ hT0 L fun Q hQ hQδ => by
    have hcs : (coefSum H u Q : ℝ) = ∑ v ∈ Q, c v := by simp [coefSum, c]
    rw [← hcs] at hQδ ⊢
    exact hS Q hQ hQδ
  refine ⟨E, hEL.trans (filter_subset _ _), ?_, ?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg inter_subset_left fun v _ _ => hc0 v).trans hEδ
  have hlarge : ∑ v ∈ L \ E, c v ^ 2 ≤ sA * θA * dA := by
    refine hEsq.trans ?_
    rw [← hTL]
    refine mul_le_mul_of_nonneg_left ?_ hT0
    calc ∑ i ∈ range L.card, (1 : ℝ) / ((i : ℝ) + 1)
        ≤ ∑ i ∈ range (Fintype.card V), (1 : ℝ) / ((i : ℝ) + 1) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (card_le_univ L))
            fun i _ _ => by positivity
      _ ≤ 1 + Real.log (Fintype.card V) := rs_harmonic_le _
  have hsmall : ∑ v ∈ ((A \ E) ∩ marked x).filter (· ∉ L), c v ^ 2 ≤ sA * (θA * dA) := by
    calc ∑ v ∈ ((A \ E) ∩ marked x).filter (· ∉ L), c v ^ 2
        ≤ ∑ v ∈ ((A \ E) ∩ marked x).filter (· ∉ L), sA * c v := by
          refine sum_le_sum fun v hv => ?_
          obtain ⟨hvAE, hvL⟩ := mem_filter.mp hv
          have hvA : v ∈ A := (mem_sdiff.mp (mem_inter.mp hvAE).1).1
          have hlt : c v < sA := by
            by_contra hge
            exact hvL (mem_filter.mpr ⟨hvA, not_lt.mp hge⟩)
          rw [sq]
          exact mul_le_mul_of_nonneg_right hlt.le (hc0 v)
      _ = sA * ∑ v ∈ ((A \ E) ∩ marked x).filter (· ∉ L), c v := by rw [mul_sum]
      _ ≤ sA * ∑ v ∈ A ∩ marked x, c v := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
            fun v _ _ => hc0 v) hsA.le
          intro v hv
          obtain ⟨hvAE, -⟩ := mem_filter.mp hv
          obtain ⟨hvAE', hvM⟩ := mem_inter.mp hvAE
          exact mem_inter.mpr ⟨(mem_sdiff.mp hvAE').1, hvM⟩
      _ ≤ sA * (θA * dA) :=
          mul_le_mul_of_nonneg_left (rs_marked_sum_le H A x hdeg hθ) hsA.le
  rw [← sum_filter_add_sum_filter_not _ (· ∈ L)]
  have hsub : ∑ v ∈ ((A \ E) ∩ marked x).filter (· ∈ L), c v ^ 2 ≤ ∑ v ∈ L \ E, c v ^ 2 := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => by positivity
    intro v hv
    obtain ⟨hvAE, hvL⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hvL, (mem_sdiff.mp (mem_inter.mp hvAE).1).2⟩
  linarith

/-- **The coefficient bounds** [CGKLPZ26, (4.2)]: a sparse row `u` (threshold
`T = s_A θ_A d_A / (1 + ln n)`) with `deg u ≤ d_A`, in a graph where every vertex has at most `θ_A`
marked neighbours in `A`, splits with `v = 2 s_A θ_A d_A`. -/
theorem rowSplit_of_sparseRow (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    {sA θA δ : ℝ} {dA : ℕ} (hsA : 0 < sA) (hδ : 0 ≤ δ) (x : V → Bool) {u : V}
    (hS : SparseRow H A sA (extractThr (Fintype.card V) sA θA dA) δ u) (hdeg : H.degree u ≤ dA)
    (hθ : NbrBounded H A x θA) :
    RowSplit H A x δ (2 * sA * θA * dA) u := by
  exact rs_rowSplit_of_sparseRow H A hsA hδ x hS hdeg hθ

/-! ## Generic facts: padding and constant laws -/

/-- Padding a realization to a larger budget (a copy of `sc_realizes_mono`). -/
private lemma ea_realizes_mono {O : Type} [DecidableEq O] {q q' : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q (q' - q), fun x o => ?_⟩
  have h1 := padAlg_prob A q (q' - q) (id x) o
  rw [show q + (q' - q) = q' by omega] at h1
  rw [h1, hA]

/-- A constant Boolean law needs no queries (a copy of `as_realizes_const`). -/
private lemma ea_realizes_const (c : Bool) :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ o => if o = c then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, constAlg V Bool c, fun x o => ?_⟩
  simp only [QAlg.prob, constAlg]
  simp [eq_comm]

/-! ## Edge lists -/

/-- Adjacency in the graph of an edge list. -/
private lemma ea_adj {E : Finset (Sym2 V)} {a b : V} :
    (edgeGraph E).Adj a b ↔ s(a, b) ∈ E ∧ a ≠ b := by
  simp [edgeGraph]

/-- The region of Algorithm 7 is always dense (the empty set is dense). -/
private lemma ea_extractSet_dense (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    (sA T : ℝ) (u : V) : IsDense H A sA T u (extractSet H A sA T u) := by
  unfold extractSet
  split_ifs with h
  · exact h.choose_spec.1
  · exact ⟨Finset.empty_subset _, by simp⟩

/-! ## The records of Algorithm 7 -/

/-- The rows of Algorithm 7 that extract, along the row list `l` from the edge list `E`: each
record is the edge list before the step and the row. -/
private noncomputable def ea_recs (A : Finset V) (sA T δ : ℝ) :
    Finset (Sym2 V) → List V → List (Finset (Sym2 V) × V)
  | _, [] => []
  | E, u :: l =>
    (if δ < (coefSum (edgeGraph E) u (extractSet (edgeGraph E) A sA T u) : ℝ) then [(E, u)]
      else []) ++ ea_recs A sA T δ (extractStep A sA T δ E u) l

/-- The region of a record. -/
private noncomputable def ea_R (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V) :
    Finset V :=
  extractSet (edgeGraph r.1) A sA T r.2

/-- The neighbourhood of the row of a record, in the current graph. -/
private def ea_N (r : Finset (Sym2 V) × V) : Finset V :=
  (edgeGraph r.1).neighborFinset r.2

/-- The recorded edges of a record. -/
private noncomputable def ea_F (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V) :
    Finset (Sym2 V) :=
  betweenEdges r.1 (ea_R A sA T r) (ea_N r)

/-- The coefficient sum of the region of a record, in the current graph. -/
private noncomputable def ea_c (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V) : ℕ :=
  coefSum (edgeGraph r.1) r.2 (ea_R A sA T r)

/-- One step only deletes edges. -/
private lemma ea_step_subset (A : Finset V) (sA T δ : ℝ) (E : Finset (Sym2 V)) (u : V) :
    extractStep A sA T δ E u ⊆ E := by
  unfold extractStep
  split_ifs
  · exact Finset.sdiff_subset
  · exact subset_rfl

/-- The fold only deletes edges. -/
private lemma ea_fold_subset (A : Finset V) (sA T δ : ℝ) :
    ∀ (l : List V) (E : Finset (Sym2 V)), l.foldl (extractStep A sA T δ) E ⊆ E
  | [], _ => subset_rfl
  | u :: l, E => (ea_fold_subset A sA T δ l _).trans (ea_step_subset A sA T δ E u)

/-- **The fold and its records**: the deleted edges lie in recorded edge lists, the records
come from earlier edge lists and rows of the list, and the recorded edge numbers add up. -/
private lemma ea_fold_spec (A : Finset V) (sA T δ : ℝ) :
    ∀ (l : List V) (E : Finset (Sym2 V)),
      (∀ e ∈ E, e ∉ l.foldl (extractStep A sA T δ) E →
        ∃ r ∈ ea_recs A sA T δ E l, e ∈ ea_F A sA T r) ∧
      (∀ r ∈ ea_recs A sA T δ E l, r.1 ⊆ E ∧ r.2 ∈ l ∧ δ < (ea_c A sA T r : ℝ)) ∧
      (ea_recs A sA T δ E l).length ≤ l.length ∧
      ((ea_recs A sA T δ E l).map fun r => (ea_F A sA T r).card).sum +
        (l.foldl (extractStep A sA T δ) E).card = E.card
  | [], E => by simp [ea_recs]
  | u :: l, E => by
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ea_fold_spec A sA T δ l (extractStep A sA T δ E u)
    have hsub := ea_step_subset A sA T δ E u
    rw [List.foldl_cons]
    by_cases h : δ < (coefSum (edgeGraph E) u (extractSet (edgeGraph E) A sA T u) : ℝ)
    · have hrec : ea_recs A sA T δ E (u :: l) =
          (E, u) :: ea_recs A sA T δ (extractStep A sA T δ E u) l := by
        simp [ea_recs, h]
      have hstep : extractStep A sA T δ E u = E \ ea_F A sA T (E, u) := by
        simp [extractStep, h, ea_F, ea_R, ea_N]
      have hF : ea_F A sA T (E, u) ⊆ E := Finset.filter_subset _ _
      rw [hrec]
      refine ⟨fun e he hne => ?_, fun r hr => ?_, ?_, ?_⟩
      · by_cases he' : e ∈ extractStep A sA T δ E u
        · obtain ⟨r, hr, her⟩ := ih1 e he' hne
          exact ⟨r, List.mem_cons_of_mem _ hr, her⟩
        · refine ⟨(E, u), List.mem_cons_self, ?_⟩
          rw [hstep] at he'
          by_contra hn
          exact he' (Finset.mem_sdiff.2 ⟨he, hn⟩)
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨subset_rfl, List.mem_cons_self, h⟩
        · obtain ⟨h1, h2, h3⟩ := ih2 r hr
          exact ⟨h1.trans hsub, List.mem_cons_of_mem _ h2, h3⟩
      · simpa using ih3
      · rw [List.map_cons, List.sum_cons, add_assoc, ih4, hstep, add_comm,
          Finset.card_sdiff_add_card_eq_card hF]
    · have hrec : ea_recs A sA T δ E (u :: l) =
          ea_recs A sA T δ (extractStep A sA T δ E u) l := by
        simp [ea_recs, h]
      have hstep : extractStep A sA T δ E u = E := by
        simp [extractStep, h]
      rw [hrec]
      refine ⟨fun e he hne => ih1 e (by rw [hstep]; exact he) hne, fun r hr => ?_, ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := ih2 r hr
        exact ⟨h1.trans hsub, List.mem_cons_of_mem _ h2, h3⟩
      · exact ih3.trans (Nat.le_succ _)
      · rw [ih4, hstep]

/-- **Sparse rows along the fold**: every row of the list is sparse at the end. -/
private lemma ea_fold_sparse (A : Finset V) {sA T δ : ℝ} (hsA : 0 < sA)
    (hδ : 0 ≤ δ) : ∀ (l : List V) (E : Finset (Sym2 V)), ∀ u ∈ l,
      SparseRow (edgeGraph (l.foldl (extractStep A sA T δ) E)) A sA T δ u
  | [], _, _, hu => absurd hu List.not_mem_nil
  | w :: l, E, u, hu => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact SparseRow.mono (es_edgeGraph_mono (ea_fold_subset A sA T δ l _))
        (ex_step_sparse A hsA hδ E u)
    · exact ea_fold_sparse A hsA hδ l _ u hu

/-! ## The facts of one record -/

/-- The graph of a sublist of the edges of `G` is a subgraph of `G`. -/
private lemma ea_edgeGraph_le (G : SimpleGraph V) [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hE : E ⊆ G.edgeFinset) : edgeGraph E ≤ G := fun a b hab => by
  simpa using hE (ea_adj.1 hab).1

/-- The recorded edges are edges of the current list. -/
private lemma ea_F_sub (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V) :
    ea_F A sA T r ⊆ r.1 :=
  Finset.filter_subset _ _

/-- The region of a record consists of columns of `A`. -/
private lemma ea_R_sub (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V) :
    ea_R A sA T r ⊆ A :=
  (ea_extractSet_dense _ A sA T r.2).1.trans (Finset.filter_subset _ _)

/-- The neighbourhood of the row of a record lies in its neighbourhood in `G`. -/
private lemma ea_N_sub (G : SimpleGraph V) [DecidableRel G.Adj] {r : Finset (Sym2 V) × V}
    (hE : r.1 ⊆ G.edgeFinset) : ea_N r ⊆ G.neighborFinset r.2 := by
  intro w hw
  rw [ea_N, SimpleGraph.mem_neighborFinset] at hw
  rw [SimpleGraph.mem_neighborFinset]
  exact ea_edgeGraph_le G hE hw

/-- The neighbourhood of a row of `A` lies in `B`. -/
private lemma ea_N_subB (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {r : Finset (Sym2 V) × V} (hE : r.1 ⊆ G.edgeFinset) (hu : r.2 ∈ A) : ea_N r ⊆ B := by
  intro w hw
  have hadj : G.Adj r.2 w := (SimpleGraph.mem_neighborFinset _ _ _).1 (ea_N_sub G hE hw)
  rcases hbip _ _ hadj with h | h
  · exact h.2
  · exact absurd h.1 (Finset.disjoint_left.1 hAB hu)

/-- Every edge of a recorded graph joins its region and its neighbourhood. -/
private lemma ea_F_adj (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V) :
    ∀ a b, (edgeGraph (ea_F A sA T r)).Adj a b →
      a ∈ ea_R A sA T r ∧ b ∈ ea_N r ∨ a ∈ ea_N r ∧ b ∈ ea_R A sA T r := by
  intro a b hab
  obtain ⟨-, v, hv, w, hw, he⟩ := Finset.mem_filter.1 (ea_adj.1 hab).1
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hv, hw⟩
  · exact Or.inr ⟨hw, hv⟩

/-- A recorded graph has at least `c_{u,R}` edges when its sides are disjoint. -/
private lemma ea_c_le_F (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V)
    (hd : Disjoint (ea_R A sA T r) (ea_N r)) : ea_c A sA T r ≤ (ea_F A sA T r).card := by
  have hc : ea_c A sA T r =
      ((ea_R A sA T r).sigma fun v => commonNeighbors (edgeGraph r.1) r.2 v).card := by
    rw [Finset.card_sigma]
    rfl
  rw [hc]
  refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    obtain ⟨hv, hw⟩ := hp
    rw [commonNeighbors, Finset.mem_inter] at hw
    rw [Finset.mem_coe, ea_F, betweenEdges, Finset.mem_filter]
    exact ⟨(ea_adj.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hw.2)).1, p.1, hv, p.2, hw.1, rfl⟩
  · rintro ⟨v, w⟩ hp ⟨v', w'⟩ hp' he
    simp only [Finset.mem_coe, Finset.mem_sigma] at hp hp'
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (Finset.mem_inter.1 hp'.2).1 (Finset.disjoint_left.1 hd hp.1)

/-- `c_{u,R} ≤ |R| |N|`. -/
private lemma ea_c_le_mul (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V) :
    ea_c A sA T r ≤ (ea_R A sA T r).card * (ea_N r).card := by
  calc ea_c A sA T r ≤ ∑ _v ∈ ea_R A sA T r, (ea_N r).card :=
        Finset.sum_le_sum fun v _ => Finset.card_le_card Finset.inter_subset_left
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- The columns of a region are large: `s_A |R| ≤ c_{u,R}`. -/
private lemma ea_sA_le (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V) :
    sA * (ea_R A sA T r).card ≤ (ea_c A sA T r : ℝ) := by
  have hd := (ea_extractSet_dense (edgeGraph r.1) A sA T r.2).1
  have h := Finset.card_nsmul_le_sum (ea_R A sA T r)
    (fun v => ((commonNeighbors (edgeGraph r.1) r.2 v).card : ℝ)) sA
    fun v hv => (Finset.mem_filter.1 (hd hv)).2
  rw [nsmul_eq_mul, mul_comm] at h
  unfold ea_c coefSum
  push_cast
  exact h

/-- A region is dense: `T |R| ≤ c_{u,R}²`. -/
private lemma ea_T_le (A : Finset V) (sA T : ℝ) (r : Finset (Sym2 V) × V) :
    T * (ea_R A sA T r).card ≤ (ea_c A sA T r : ℝ) ^ 2 :=
  (ea_extractSet_dense (edgeGraph r.1) A sA T r.2).2

/-! ## The test of the recorded graphs -/

/-- **The test for `ε < 1`**: the promise OR of the bipartite tests of the recorded graphs,
padded to `extractBudget`. -/
private lemma ea_test (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {dA : ℕ}
    (hdA : ∀ u ∈ A, G.degree u ≤ dA) {sA θA θB δ ε : ℝ} (hsA : 0 < sA) (hθA : 0 < θA)
    (hθB : 0 ≤ θB) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (extractBudget (Fintype.card V) G.edgeFinset.card sA θA θB dA δ ε) P ∧
      IsPromiseLaw P
        (fun x => HasCollision G x ∧ ¬ HasCollision (edgeGraph (A.toList.foldl
          (extractStep A sA (extractThr (Fintype.card V) sA θA dA) δ) G.edgeFinset)) x)
        (fun x => ¬ HasCollision G x ∧ NbrBounded G B x θB) ε := by
  set T := extractThr (Fintype.card V) sA θA dA
  obtain ⟨hdel, hrec, hlen, hsum⟩ := ea_fold_spec A sA T δ A.toList G.edgeFinset
  set recs := ea_recs A sA T δ G.edgeFinset A.toList
  have hfacts : ∀ i : Fin recs.length, (recs[i.1]).1 ⊆ G.edgeFinset ∧ (recs[i.1]).2 ∈ A ∧
      δ < (ea_c A sA T recs[i.1] : ℝ) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hrec _ (List.getElem_mem _)
    exact ⟨h1, Finset.mem_toList.1 h2, h3⟩
  have hd : ∀ i : Fin recs.length, Disjoint (ea_R A sA T recs[i.1]) (ea_N recs[i.1]) :=
    fun i => hAB.mono (ea_R_sub A sA T _)
      (ea_N_subB G A B hAB hbip (hfacts i).1 (hfacts i).2.1)
  set a : Fin recs.length → ℕ := fun i => (ea_R A sA T recs[i.1]).card with ha_def
  set b : Fin recs.length → ℕ := fun i => (ea_N recs[i.1]).card with hb_def
  set k : Fin recs.length → ℕ := fun i => min ⌊θB⌋₊ (b i)
  set c : Fin recs.length → ℕ := fun i => ea_c A sA T recs[i.1]
  have hcpos : ∀ i, 0 < c i := fun i => by
    have := hδ.trans (hfacts i).2.2
    exact_mod_cast this
  have hcab : ∀ i, 0 < a i * b i := fun i => (hcpos i).trans_le (ea_c_le_mul A sA T _)
  have hjn : recs.length ≤ Fintype.card V :=
    hlen.trans (by rw [Finset.length_toList]; exact Finset.card_le_univ A)
  have ha : ∀ i, 1 ≤ a i := fun i => Nat.pos_of_ne_zero fun h0 => by
    have := hcab i
    rw [h0, zero_mul] at this
    omega
  have hb : ∀ i, 1 ≤ b i := fun i => Nat.pos_of_ne_zero fun h0 => by
    have := hcab i
    rw [h0, mul_zero] at this
    omega
  have habn : ∀ i, a i + b i ≤ Fintype.card V := fun i => by
    rw [ha_def, hb_def, ← Finset.card_union_of_disjoint (hd i)]
    exact Finset.card_le_univ _
  have hk : ∀ i, (k i : ℝ) ≤ θB := fun i =>
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hθB)
  have hkb : ∀ i, k i ≤ b i := fun i => min_le_right _ _
  have hbd : ∀ i, b i ≤ dA := fun i =>
    (Finset.card_le_card (ea_N_sub G (hfacts i).1)).trans
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdA _ (hfacts i).2.1)
  have hcm : ∑ i, c i ≤ G.edgeFinset.card :=
    calc ∑ i, c i ≤ ∑ i : Fin recs.length, (ea_F A sA T recs[i.1]).card :=
          Finset.sum_le_sum fun i _ => ea_c_le_F A sA T _ (hd i)
      _ = (recs.map fun r => (ea_F A sA T r).card).sum :=
        Fin.sum_univ_fun_getElem recs fun r => (ea_F A sA T r).card
      _ ≤ G.edgeFinset.card := hsum ▸ Nat.le_add_right _ _
  have hbud := ex_budget_le a b k c hsA hθA hθB hδ hε0 hε1 hjn ha hb habn hk hkb hbd
    (fun i => (hfacts i).2.2) (fun i => ea_sA_le A sA T _) (fun i => ea_T_le A sA T _) hcm
  have hch : ∀ i : Fin recs.length, ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (bipartiteBudget (a i) (b i) (k i) (1 / 3)) P ∧
      IsPromiseLaw P (HasCollision (edgeGraph (ea_F A sA T recs[i.1])))
        (fun x => ¬ HasCollision (edgeGraph (ea_F A sA T recs[i.1])) x ∧
          (ea_N recs[i.1] ∩ marked x).card ≤ k i) (1 / 3) := fun i =>
    exists_bipartiteTest _ _ _ (ea_F_adj A sA T _) (k i) (by norm_num)
  choose Pc hPc hLc using hch
  obtain ⟨P, hP, hL⟩ := exists_promiseOr hPc hLc hε0
  refine ⟨P, ea_realizes_mono hP hbud, fun x hx => hL.1 x ?_, fun x hx => hL.2 x ?_⟩
  · obtain ⟨⟨u, v, huv, hu, hv⟩, hE'⟩ := hx
    have he : s(u, v) ∈ G.edgeFinset := by simpa using huv
    have hne : s(u, v) ∉ A.toList.foldl (extractStep A sA T δ) G.edgeFinset := fun h =>
      hE' ⟨u, v, ea_adj.2 ⟨h, G.ne_of_adj huv⟩, hu, hv⟩
    obtain ⟨r, hr, her⟩ := hdel _ he hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    exact ⟨⟨i, hi⟩, u, v, ea_adj.2 ⟨her, G.ne_of_adj huv⟩, hu, hv⟩
  · obtain ⟨hG, hθ⟩ := hx
    intro i
    refine ⟨fun hc => hG (hc.mono (ea_edgeGraph_le G ((ea_F_sub A sA T _).trans (hfacts i).1))),
      le_min (Nat.le_floor ((Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hθ recs[i.1].2)))
        (Finset.card_le_card Finset.inter_subset_left)⟩
    intro w hw
    obtain ⟨hwN, hwM⟩ := Finset.mem_inter.1 hw
    exact Finset.mem_inter.2 ⟨ea_N_sub G (hfacts i).1 hwN, Finset.mem_inter.2
      ⟨ea_N_subB G A B hAB hbip (hfacts i).1 (hfacts i).2.1 hwN, hwM⟩⟩

/-! ## Lemma 4.5 -/

/-- **Extraction** [CGKLPZ26, Lemma 4.5 and Algorithm 7] (the statement of `exists_extract`). -/
private theorem ea_exists_extract (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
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
  have hout : extractOut G A sA θA dA δ = A.toList.foldl
      (extractStep A sA (extractThr (Fintype.card V) sA θA dA) δ) G.edgeFinset := rfl
  rw [hout]
  refine ⟨ea_fold_subset A sA _ δ _ _,
    fun u hu => ea_fold_sparse A hsA hδ.le _ _ u (Finset.mem_toList.2 hu), ?_⟩
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨_, ea_realizes_mono (ea_realizes_const false) (Nat.zero_le _),
      fun x _ => ?_, fun x _ => ?_⟩
    · simp only [Bool.true_eq_false, ite_false]
      linarith
    · simp only [ite_true]
      linarith
  · exact ea_test G A B hAB hbip hdA hsA hθA hθB hδ hε0 hε1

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
  exact ea_exists_extract G A B hAB hbip hdA hsA hθA hθB hδ hε0

end QuantumQueryProblems.GraphCollision.Upper
