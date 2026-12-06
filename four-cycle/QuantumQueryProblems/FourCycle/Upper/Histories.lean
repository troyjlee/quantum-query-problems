import QuantumQueryProblems.FourCycle.Basic
import QuantumQueryComplexity.FirstDiff
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Query histories of the four-cycle witnesses

*A superlinear quantum query lower bound for four-cycle detection*,
Section 8.2 ("The learning graph"). The extended learning graph of `Upper.LearningGraph` follows
two scans of the adjacency matrix of a graph `G` on `Fin N`, read through `Lower.adjRead`:

* **the row of `v`**: query `{v, w}` for every `w`, in the library's fixed order `idxRank` on
  `Fin N`, obtaining the neighborhood `S = nbrs G v`;
* **the continuation `(v, S, u)`** for `u ≠ v`: query `{u, w}` for the `w ∈ S \ {u}` in the same
  order, and stop after the second present edge (two ones certify the four-cycle `v, a, u, b`).

A query node is labelled by its history (`Node`): a row node by `v`, the queried `w` and the answers
`p` read so far in the row; a continuation node also by the completed neighborhood `S` and by `u`.
The answers are recorded as the library's `prefixOf` of the scanned Boolean row; a continuation
scans `maskRow G S u`, the bits of `{u, w}` for `w ∈ S \ {u}` and `false` elsewhere. Each node
determines its queried edge (`Node.edge`).

A **negative** graph (no four-cycle) visits every row and every continuation (`NegVisits`). A
**positive** graph uses one path: the row of `v` and the continuation for `u`, for an ordered pair
`(v, u)` of opposite vertices of a four-cycle (`IsPosPair`, chosen by `posPair`), up to its second
one (`PosVisits`).

## Main results

* `hasFourCycle_iff_exists_posPair`: four-cycles are exactly pairs `u ≠ v` whose neighborhoods
  meet in at least two vertices; `card_inter_nbrs_le_one`: without a four-cycle they meet in at
  most one.
* `filter_maskRow`, `onesBefore_eq_of_prefixOf_eq`: the edges of a continuation row are the common
  neighbors in `S`, and equal prefixes have equal numbers of edges.
-/

namespace QuantumQueryProblems.FourCycle.Upper

open QuantumQueryComplexity Finset Lower

variable {N : ℕ}

/-! ## Query nodes -/

/-- **The query nodes**: row nodes `(v, w, p)` and continuation nodes `(v, S, u, w, p)`, with `p`
the answers read so far in the scanned row. -/
abbrev Node (N : ℕ) : Type :=
  (Fin N × Fin N × (Fin N → Option Bool)) ⊕
    (Fin N × Finset (Fin N) × Fin N × Fin N × (Fin N → Option Bool))

/-- **The queried edge** of a node: `{v, w}` for a row node, `{u, w}` for a continuation node. -/
def Node.edge : Node N → Sym2 (Fin N)
  | .inl ⟨v, w, _⟩ => s(v, w)
  | .inr ⟨_, _, u, w, _⟩ => s(u, w)

/-! ## The scanned rows -/

/-- **The row of `v`** in `G`: `w ↦ [vw ∈ G]` (`false` at `w = v`). -/
noncomputable def rowOf (G : SimpleGraph (Fin N)) (v : Fin N) : Fin N → Bool := fun w =>
  adjRead G s(v, w)

/-- **The neighborhood of `v`**, as read from its row. -/
noncomputable def nbrs (G : SimpleGraph (Fin N)) (v : Fin N) : Finset (Fin N) :=
  univ.filter fun w => rowOf G v w = true

/-- **The continuation row** for `(S, u)`: the bit of `{u, w}` for `w ∈ S \ {u}`, `false`
elsewhere. -/
noncomputable def maskRow (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (u : Fin N) :
    Fin N → Bool := fun w => if w ∈ S.erase u then rowOf G u w else false

/-- The number of ones of the row `r` strictly before `w` in the scan order. -/
noncomputable def onesBefore (r : Fin N → Bool) (w : Fin N) : ℕ :=
  #(univ.filter fun w' => idxRank w' < idxRank w ∧ r w' = true)

/-! ## The witnesses' paths -/

/-- **The nodes visited by a negative graph**: every row node with its true history, and every
continuation node `(v, nbrs G v, u, w, ·)` with `u ≠ v`, `w ∈ S \ {u}` and fewer than two earlier
ones in the continuation. -/
def NegVisits (G : SimpleGraph (Fin N)) : Node N → Prop
  | .inl ⟨v, w, p⟩ => p = prefixOf (rowOf G v) w
  | .inr ⟨v, S, u, w, p⟩ => S = nbrs G v ∧ u ≠ v ∧ w ∈ S.erase u ∧
      p = prefixOf (maskRow G S u) w ∧ onesBefore (maskRow G S u) w < 2

/-- **The nodes visited by a positive graph** along the path of the pair `(v₀, u₀)`: the row of
`v₀`, then the continuation for `u₀` up to its second one. -/
def PosVisits (H : SimpleGraph (Fin N)) (v₀ u₀ : Fin N) : Node N → Prop
  | .inl ⟨v, w, p⟩ => v = v₀ ∧ p = prefixOf (rowOf H v) w
  | .inr ⟨v, S, u, w, p⟩ => v = v₀ ∧ u = u₀ ∧ S = nbrs H v ∧ w ∈ S.erase u ∧
      p = prefixOf (maskRow H S u) w ∧ onesBefore (maskRow H S u) w < 2

/-- `(v, u)` is **a pair of opposite vertices of a four-cycle** of `H`: `u ≠ v`, with at least two
common neighbors. -/
def IsPosPair (H : SimpleGraph (Fin N)) (v u : Fin N) : Prop :=
  u ≠ v ∧ 1 < #(nbrs H v ∩ nbrs H u)

private theorem rowOf_eq_true {G : SimpleGraph (Fin N)} {v w : Fin N} :
    rowOf G v w = true ↔ G.Adj v w := by
  unfold rowOf adjRead
  simp

theorem mem_nbrs {G : SimpleGraph (Fin N)} {v w : Fin N} : w ∈ nbrs G v ↔ G.Adj v w := by
  simp [nbrs, rowOf_eq_true]

theorem card_nbrs (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (v : Fin N) :
    #(nbrs G v) = G.degree v := by
  have h : nbrs G v = G.neighborFinset v := by
    ext w
    rw [mem_nbrs, SimpleGraph.mem_neighborFinset]
  rw [h, SimpleGraph.card_neighborFinset_eq_degree]

private theorem mem_inter_nbrs {G : SimpleGraph (Fin N)} {v u w : Fin N} :
    w ∈ nbrs G v ∩ nbrs G u ↔ w ∈ G.commonNeighbors v u := by
  rw [Finset.mem_inter, mem_nbrs, mem_nbrs, SimpleGraph.mem_commonNeighbors]

/-- A graph has a four-cycle iff it has a pair of opposite vertices. -/
theorem hasFourCycle_iff_exists_posPair (G : SimpleGraph (Fin N)) :
    HasFourCycle G ↔ ∃ p : Fin N × Fin N, IsPosPair G p.1 p.2 := by
  rw [hasFourCycle_iff_commonNeighbors]
  constructor
  · rintro ⟨v, u, hvu, a, b, hab, ha, hb⟩
    exact ⟨(v, u), hvu.symm, Finset.one_lt_card.mpr
      ⟨a, mem_inter_nbrs.mpr ha, b, mem_inter_nbrs.mpr hb, hab⟩⟩
  · rintro ⟨⟨v, u⟩, huv, h⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    exact ⟨v, u, huv.symm, a, b, hab, mem_inter_nbrs.mp ha, mem_inter_nbrs.mp hb⟩

/-- Without a four-cycle, two distinct vertices have at most one common neighbor. -/
theorem card_inter_nbrs_le_one {G : SimpleGraph (Fin N)} (hG : ¬ HasFourCycle G) {v u : Fin N}
    (huv : u ≠ v) : #(nbrs G v ∩ nbrs G u) ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  exact commonNeighbors_subsingleton G hG huv.symm (mem_inter_nbrs.mp ha) (mem_inter_nbrs.mp hb)

/-- **The chosen pair** of a graph with a four-cycle. -/
noncomputable def posPair {H : SimpleGraph (Fin N)} (h : HasFourCycle H) : Fin N × Fin N :=
  ((hasFourCycle_iff_exists_posPair H).mp h).choose

theorem isPosPair_posPair {H : SimpleGraph (Fin N)} (h : HasFourCycle H) :
    IsPosPair H (posPair h).1 (posPair h).2 :=
  ((hasFourCycle_iff_exists_posPair H).mp h).choose_spec

/-! ## Rows and continuation rows -/

theorem rowOf_eq_true_iff_mem {G : SimpleGraph (Fin N)} {v w : Fin N} :
    rowOf G v w = true ↔ w ∈ nbrs G v := by
  simp [nbrs]

theorem nbrs_eq_of_rowOf_eq {G H : SimpleGraph (Fin N)} {v : Fin N}
    (h : rowOf G v = rowOf H v) : nbrs G v = nbrs H v := by
  simp only [nbrs, h]

theorem maskRow_of_mem {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {u w : Fin N}
    (h : w ∈ S.erase u) : maskRow G S u w = rowOf G u w := by
  simp [maskRow, h]

theorem maskRow_of_not_mem {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {u w : Fin N}
    (h : w ∉ S.erase u) : maskRow G S u w = false := by
  simp [maskRow, h]

theorem filter_maskRow (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (u : Fin N) :
    univ.filter (fun w => maskRow G S u w = true) = S ∩ nbrs G u := by
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_inter, mem_nbrs]
  by_cases hw : w ∈ S.erase u
  · rw [maskRow_of_mem hw, rowOf_eq_true]
    exact ⟨fun h => ⟨(Finset.mem_erase.mp hw).2, h⟩, fun h => h.2⟩
  · rw [maskRow_of_not_mem hw]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hS hadj
    exact hw (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hS⟩)

theorem onesBefore_eq_of_prefixOf_eq {r r' : Fin N → Bool} {w : Fin N}
    (h : prefixOf r w = prefixOf r' w) : onesBefore r w = onesBefore r' w := by
  unfold onesBefore
  congr 1
  apply Finset.filter_congr
  intro x _
  refine and_congr_right fun hx => ?_
  rw [prefixOf_eq_iff.mp h x hx]

end QuantumQueryProblems.FourCycle.Upper
