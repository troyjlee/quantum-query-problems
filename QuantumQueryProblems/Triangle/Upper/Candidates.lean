import QuantumQueryProblems.Triangle.Lower.DetectCost
import QuantumQueryComplexity.LearningGraph.BlockSys

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The residual candidates and the triangle dichotomy

Carette–Laurière–Magniez, *Extended learning graphs for triangle finding*, Section 5.1. For a
sample `X` of vertices, a vertex set `B` and a vertex `w`, the **residual candidates**
`Δ_G(X, B, w)` (`candPairs`) are the pairs `{u, v}` of distinct vertices of `B` such that `w` is a
common neighbour of `u` and `v` and no vertex of `X` is.

* `not_cliqueFree_iff_meets_or_cand`: for **each** sample `X`, a graph has a triangle iff it has
  a triangle meeting `X` or some `Δ_G(X, V, w)` contains an edge. If no triangle meets `X`, an
  edge `uv` of any triangle `uvw` has no common neighbour in `X` (such a neighbour would complete
  a triangle meeting `X`), so `uv ∈ Δ_G(X, B, w)` for every `B ∋ u, v`
  (`mk_mem_candPairs_of_isTri`).
* Membership in `Δ_G(X, B, w)` is decided by the pairs between `X` and `B` and between `w` and `B`
  (`crossEdges`, all off the diagonal): `candPairs_fillRec` reads `Δ` off the record of an input
  on any set containing them, with unknown pairs read as non-edges (`fillRec`).
-/

namespace QuantumQueryProblems.Triangle.Upper

open QuantumQueryComplexity Finset Lower

variable {n : ℕ}

/-! ## Pairs between vertex sets -/

/-- **The pairs between two vertex sets**: `s(z, a)` for `z ∈ X`, `a ∈ A` and `z ≠ a`. Every such
pair is off the diagonal. -/
def crossEdges (X A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((X ×ˢ A).filter fun p => p.1 ≠ p.2).image fun p => s(p.1, p.2)

theorem mem_crossEdges {X A : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ crossEdges X A ↔ ∃ z ∈ X, ∃ a ∈ A, z ≠ a ∧ s(z, a) = e := by
  simp only [crossEdges, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨z, a, ⟨⟨hz, ha⟩, h⟩, rfl⟩
    exact ⟨z, hz, a, ha, h, rfl⟩
  · rintro ⟨z, hz, a, ha, h, rfl⟩
    exact ⟨z, a, ⟨⟨hz, ha⟩, h⟩, rfl⟩

theorem mk_mem_crossEdges {X A : Finset (Fin n)} {z a : Fin n} (hz : z ∈ X) (ha : a ∈ A)
    (h : z ≠ a) : s(z, a) ∈ crossEdges X A :=
  mem_crossEdges.mpr ⟨z, hz, a, ha, h, rfl⟩

theorem not_isDiag_of_mem_crossEdges {X A : Finset (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ crossEdges X A) : ¬ e.IsDiag := by
  obtain ⟨z, -, a, -, h, rfl⟩ := mem_crossEdges.mp he
  simpa using h

theorem crossEdges_insert (X A : Finset (Fin n)) (v : Fin n) :
    crossEdges X (insert v A) = crossEdges X A ∪ crossEdges X {v} := by
  ext e
  simp only [mem_union, mem_crossEdges, mem_insert, mem_singleton]
  constructor
  · rintro ⟨z, hz, a, ha | ha, h, rfl⟩
    · exact Or.inr ⟨z, hz, a, ha, h, rfl⟩
    · exact Or.inl ⟨z, hz, a, ha, h, rfl⟩
  · rintro (⟨z, hz, a, ha, h, rfl⟩ | ⟨z, hz, a, ha, h, rfl⟩)
    · exact ⟨z, hz, a, Or.inr ha, h, rfl⟩
    · exact ⟨z, hz, a, Or.inl ha, h, rfl⟩

theorem crossEdges_mono {X A A' : Finset (Fin n)} (h : A ⊆ A') :
    crossEdges X A ⊆ crossEdges X A' := by
  intro e he
  obtain ⟨z, hz, a, ha, hza, rfl⟩ := mem_crossEdges.mp he
  exact mk_mem_crossEdges hz (h ha) hza

theorem card_crossEdges_le (X A : Finset (Fin n)) : #(crossEdges X A) ≤ #X * #A := by
  unfold crossEdges
  calc _ ≤ #((X ×ˢ A).filter fun p => p.1 ≠ p.2) := card_image_le
    _ ≤ #(X ×ˢ A) := card_filter_le _ _
    _ = #X * #A := card_product _ _

/-! ## Triangles and residual candidates -/

/-- **A triangle** on the vertices `u, v, w` (as in `Lower.IsTriangleOut`). -/
def IsTri (G : SimpleGraph (Fin n)) (u v w : Fin n) : Prop :=
  G.Adj u v ∧ G.Adj v w ∧ G.Adj u w

theorem not_cliqueFree_three_iff (G : SimpleGraph (Fin n)) :
    ¬ G.CliqueFree 3 ↔ ∃ u v w, IsTri G u v w := by
  simp only [SimpleGraph.CliqueFree, not_forall, not_not, SimpleGraph.is3Clique_iff, IsTri]
  constructor
  · rintro ⟨_, a, b, c, hab, hac, hbc, -⟩
    exact ⟨a, b, c, hab, hbc, hac⟩
  · rintro ⟨a, b, c, hab, hbc, hac⟩
    exact ⟨{a, b, c}, a, b, c, hab, hac, hbc, rfl⟩

/-- On pair bits, a triangle is three distinct vertices whose three pairs read `true`. -/
theorem isTri_graphOf_iff {x : Sym2 (Fin n) → Bool} {u v w : Fin n} :
    IsTri (graphOf x) u v w ↔
      u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ x s(u, v) = true ∧ x s(v, w) = true ∧ x s(u, w) = true := by
  simp only [IsTri, graphOf, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  tauto

theorem triDetect_eq_true_iff (x : Sym2 (Fin n) → Bool) :
    triDetect n x = true ↔ ∃ u v w, IsTri (graphOf x) u v w := by
  rw [← not_cliqueFree_three_iff]
  simp only [triDetect, decide_eq_true_eq]

/-- **A loaded triangle separates.** If the pairs of a triangle of `x` are loaded, `x` disagrees
there with every input without a triangle. -/
theorem agree_eq_zero_of_isTri {x y : Sym2 (Fin n) → Bool} {u v w : Fin n}
    (hx : IsTri (graphOf x) u v w) (hy : triDetect n y = false) {D : Finset (Sym2 (Fin n))}
    (huv : s(u, v) ∈ D) (hvw : s(v, w) ∈ D) (huw : s(u, w) ∈ D) : agree D x y = 0 := by
  obtain ⟨huv', hvw', huw', hxuv, hxvw, hxuw⟩ := isTri_graphOf_iff.mp hx
  have hne : ¬ ∀ i ∈ D, x i = y i := by
    intro hall
    have ht : triDetect n y = true := (triDetect_eq_true_iff y).mpr ⟨u, v, w,
      isTri_graphOf_iff.mpr ⟨huv', hvw', huw', hall _ huv ▸ hxuv, hall _ hvw ▸ hxvw,
        hall _ huw ▸ hxuw⟩⟩
    simp [ht] at hy
  simp [agree, hne]

/-- `z` is adjacent to both ends of the pair `e`. -/
def IsCommonNbr (G : SimpleGraph (Fin n)) (z : Fin n) (e : Sym2 (Fin n)) : Prop :=
  ∀ c ∈ e, G.Adj z c

/-- **The residual candidates** `Δ_G(X, B, w)`: the pairs of distinct vertices of `B` with common
neighbour `w` and no common neighbour in `X`. -/
noncomputable def candPairs (G : SimpleGraph (Fin n)) (X B : Finset (Fin n)) (w : Fin n) :
    Finset (Sym2 (Fin n)) := by
  classical exact
    B.sym2.filter fun e => ¬ e.IsDiag ∧ IsCommonNbr G w e ∧ ∀ z ∈ X, ¬ IsCommonNbr G z e

theorem mk_mem_candPairs_iff {G : SimpleGraph (Fin n)} {X B : Finset (Fin n)} {w u v : Fin n} :
    s(u, v) ∈ candPairs G X B w ↔
      u ∈ B ∧ v ∈ B ∧ u ≠ v ∧ G.Adj w u ∧ G.Adj w v ∧ ∀ z ∈ X, ¬ (G.Adj z u ∧ G.Adj z v) := by
  classical
  unfold candPairs
  rw [Finset.mem_filter]
  simp only [mk_mem_sym2_iff, Sym2.mk_isDiag_iff, IsCommonNbr, Sym2.mem_iff,
    forall_eq_or_imp, forall_eq]
  tauto

theorem candPairs_subset_sym2 (G : SimpleGraph (Fin n)) (X B : Finset (Fin n)) (w : Fin n) :
    candPairs G X B w ⊆ B.sym2 := by
  classical
  unfold candPairs
  exact filter_subset _ _

/-- **The residual branch.** If no triangle meets `X`, the edge `uv` of a triangle `uvw` is a
residual candidate for `w` in every `B` containing `u` and `v`. -/
theorem mk_mem_candPairs_of_isTri {G : SimpleGraph (Fin n)} {X B : Finset (Fin n)}
    {u v w : Fin n} (hX : ∀ z ∈ X, ∀ u' v', ¬ IsTri G z u' v') (h : IsTri G u v w)
    (hu : u ∈ B) (hv : v ∈ B) : s(u, v) ∈ candPairs G X B w := by
  obtain ⟨huv, hvw, huw⟩ := h
  exact mk_mem_candPairs_iff.mpr ⟨hu, hv, huv.ne, huw.symm, hvw.symm,
    fun z hz ⟨hzu, hzv⟩ => hX z hz u v ⟨hzu, huv, hzv⟩⟩

/-- **The triangle dichotomy for a sample** (CLM, Section 5.1): a graph has a triangle iff it has
a triangle meeting `X`, or some `Δ_G(X, V, w)` contains an edge. -/
theorem not_cliqueFree_iff_meets_or_cand (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    ¬ G.CliqueFree 3 ↔
      (∃ z ∈ X, ∃ u v, IsTri G z u v) ∨ ∃ w, ∃ e ∈ candPairs G X univ w, e ∈ G.edgeSet := by
  rw [not_cliqueFree_three_iff]
  constructor
  · rintro ⟨u, v, w, h⟩
    by_cases hX : ∃ z ∈ X, ∃ u v, IsTri G z u v
    · exact Or.inl hX
    · simp only [not_exists, not_and] at hX
      exact Or.inr ⟨w, s(u, v), mk_mem_candPairs_of_isTri hX h (mem_univ _) (mem_univ _),
        (SimpleGraph.mem_edgeSet G).mpr h.1⟩
  · rintro (⟨z, -, u, v, h⟩ | ⟨w, e, he, hG⟩)
    · exact ⟨z, u, v, h⟩
    · induction e using Sym2.ind with
      | h u v =>
        obtain ⟨-, -, -, hwu, hwv, -⟩ := mk_mem_candPairs_iff.mp he
        exact ⟨u, v, w, (SimpleGraph.mem_edgeSet G).mp hG, hwv.symm, hwu.symm⟩

/-! ## Reading the candidates off a record -/

/-- **The bits of a record**, unknown positions read as `false`. -/
def fillRec (r : Sym2 (Fin n) → Option Bool) : Sym2 (Fin n) → Bool :=
  fun i => decide (r i = some true)

/-- An adjacency of the graph read off a record whose pair is loaded (or diagonal) is that of the
input. -/
private theorem adj_graphOf_fillRec_setMask_iff {y : Sym2 (Fin n) → Bool}
    {D : Finset (Sym2 (Fin n))} {a b : Fin n} (h : a ≠ b → s(a, b) ∈ D) :
    (graphOf (fillRec (setMask y D))).Adj a b ↔ (graphOf y).Adj a b := by
  simp only [graphOf, fillRec, setMask, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  by_cases hab : a = b
  · simp [hab]
  · simp [h hab, hab]

/-- **Locality of the candidates.** On a record containing every pair between `X` and `B` and
between `w` and `B`, the candidates read off the record are those of the input. -/
theorem candPairs_fillRec (y : Sym2 (Fin n) → Bool) {X B : Finset (Fin n)} {w : Fin n}
    {D : Finset (Sym2 (Fin n))} (hD : crossEdges X B ∪ crossEdges {w} B ⊆ D) :
    candPairs (graphOf (fillRec (setMask y D))) X B w = candPairs (graphOf y) X B w := by
  have key : ∀ z, (z = w ∨ z ∈ X) → ∀ a ∈ B,
      ((graphOf (fillRec (setMask y D))).Adj z a ↔ (graphOf y).Adj z a) := by
    rintro z hz a ha
    refine adj_graphOf_fillRec_setMask_iff fun hza => hD ?_
    rcases hz with rfl | hz
    · exact mem_union_right _ (mk_mem_crossEdges (mem_singleton_self z) ha hza)
    · exact mem_union_left _ (mk_mem_crossEdges hz ha hza)
  ext e
  induction e using Sym2.ind with
  | h u v =>
    rw [mk_mem_candPairs_iff, mk_mem_candPairs_iff]
    refine and_congr_right fun hu => and_congr_right fun hv => and_congr_right fun _ => ?_
    rw [key w (Or.inl rfl) u hu, key w (Or.inl rfl) v hv]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun z hz => ?_
    rw [key z (Or.inr hz) u hu, key z (Or.inr hz) v hv]

end QuantumQueryProblems.Triangle.Upper
