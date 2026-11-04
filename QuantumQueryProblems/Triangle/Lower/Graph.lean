import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Host graphs, coordinates and triangle candidates

Cornelissen–Gilani–Zhou [CGZ, Section 5] fix a finite simple **host graph** `G`.  The input bits
are indexed by the host edges `I = E(G)` (`Coord G`), so an input `x : Coord G → Bool` is a
subgraph of `G`.  The **triangle candidates** `𝒯` are the triangles of `G`, its 3-cliques
(`Tri G`).  A candidate `T` is **present** in `x` when all three of its edges are.

Two facts about candidates drive the probability estimates of Section 5.1:

* distinct candidates share at most one edge (`card_triEdges_inter_le_one`);
* at most `Δ` candidates contain a given edge, where `Δ` is the maximum degree of `G`
  (`card_tri_mem_le_maxDegree`).

`setT T U x` is `x` with the three coordinates of `T` replaced by the indicator of `U ⊆ T`.  It
gives the inputs `y^U` of CGZ: `y^∅`, `y^{i}`, and `y` with `T` filled in.

## Main definitions

* `Coord G`, `Tri G`, `triEdges G T`, `Present G T x`, `setT G T U x`.
-/

namespace QuantumQueryProblems.Triangle.Lower

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The coordinates**: the edges of the host graph. -/
abbrev Coord : Type := G.edgeFinset

/-- **The triangle candidates**: the triangles (3-cliques) of the host graph. -/
abbrev Tri : Type := G.cliqueFinset 3

/-- **The three edges of a candidate**, as coordinates: the host edges with both endpoints in
`T`. -/
def triEdges (T : Tri G) : Finset (Coord G) :=
  Finset.univ.filter fun i => ∀ v ∈ (i.1 : Sym2 V), v ∈ T.1

private lemma mem_triEdges_iff {T : Tri G} {i : Coord G} :
    i ∈ triEdges G T ↔ ∀ v ∈ (i.1 : Sym2 V), v ∈ T.1 := by
  simp [triEdges]

private lemma tri_isNClique (T : Tri G) : G.IsNClique 3 T.1 :=
  SimpleGraph.mem_cliqueFinset_iff.mp T.2

/-- Three distinct vertices of a candidate are all of it. -/
private lemma tri_eq_of_mem {T : Tri G} {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ T.1) (hb : b ∈ T.1) (hc : c ∈ T.1) : T.1 = {a, b, c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [(tri_isNClique G T).card_eq, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]

/-- A candidate containing two distinct vertices has a third one. -/
private lemma exists_third (T : Tri G) {u v : V} (huv : u ≠ v) :
    ∃ w ∈ T.1, u ≠ w ∧ v ≠ w := by
  have h : ({u, v} : Finset V).card < T.1.card := by
    rw [(tri_isNClique G T).card_eq, Finset.card_pair huv]
    omega
  obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
  exact ⟨w, hw, fun h => hw'.1 h.symm, fun h => hw'.2 h.symm⟩

/-- A candidate has exactly three edges. -/
theorem card_triEdges (T : Tri G) : (triEdges G T).card = 3 := by
  obtain ⟨T, hT⟩ := T
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
    SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hT)
  have hab' : s(a, b) ∈ G.edgeFinset := by simpa using hab
  have hac' : s(a, c) ∈ G.edgeFinset := by simpa using hac
  have hbc' : s(b, c) ∈ G.edgeFinset := by simpa using hbc
  have nab := G.ne_of_adj hab
  have nac := G.ne_of_adj hac
  have nbc := G.ne_of_adj hbc
  rw [Finset.card_eq_three]
  refine ⟨⟨s(a, b), hab'⟩, ⟨s(a, c), hac'⟩, ⟨s(b, c), hbc'⟩, ?_, ?_, ?_, ?_⟩
  · simp [nbc, nac]
  · simp [nac, nab]
  · simp [nac, nab]
  · ext ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      have huv : u ≠ v := G.ne_of_adj (by simpa using he)
      simp only [mem_triEdges_iff, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, Subtype.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk]
      constructor
      · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> simp_all
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp

/-- **Distinct candidates share at most one edge.** -/
theorem card_triEdges_inter_le_one {T T' : Tri G} (h : T ≠ T') :
    (triEdges G T ∩ triEdges G T').card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨e, he⟩ hi ⟨f, hf⟩ hj
  by_contra hij
  apply h
  simp only [Finset.mem_inter, mem_triEdges_iff] at hi hj
  induction e using Sym2.ind with | h u v => ?_
  induction f using Sym2.ind with | h x y => ?_
  have huv : u ≠ v := G.ne_of_adj (by simpa using he)
  have hxy : x ≠ y := G.ne_of_adj (by simpa using hf)
  have key : ∃ w, (w = x ∨ w = y) ∧ u ≠ w ∧ v ≠ w := by
    by_contra hcon
    have hx : u = x ∨ v = x := by
      by_contra! hx
      exact hcon ⟨x, Or.inl rfl, hx.1, hx.2⟩
    have hy : u = y ∨ v = y := by
      by_contra! hy
      exact hcon ⟨y, Or.inr rfl, hy.1, hy.2⟩
    apply hij
    simp only [Subtype.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    grind
  obtain ⟨w, hw, huw, hvw⟩ := key
  have hwT : w ∈ T.1 ∧ w ∈ T'.1 := by
    rcases hw with rfl | rfl
    · exact ⟨hj.1 w (Sym2.mem_mk_left _ _), hj.2 w (Sym2.mem_mk_left _ _)⟩
    · exact ⟨hj.1 w (Sym2.mem_mk_right _ _), hj.2 w (Sym2.mem_mk_right _ _)⟩
  apply Subtype.ext
  rw [tri_eq_of_mem G huv huw hvw (hi.1 u (Sym2.mem_mk_left _ _)) (hi.1 v (Sym2.mem_mk_right _ _))
      hwT.1,
    tri_eq_of_mem G huv huw hvw (hi.2 u (Sym2.mem_mk_left _ _)) (hi.2 v (Sym2.mem_mk_right _ _))
      hwT.2]

/-- **At most `Δ` candidates contain a given edge.** -/
theorem card_tri_mem_le_maxDegree (i : Coord G) :
    (Finset.univ.filter fun T : Tri G => i ∈ triEdges G T).card ≤ G.maxDegree := by
  obtain ⟨e, he⟩ := i
  induction e using Sym2.ind with | h u v => ?_
  have huv : u ≠ v := G.ne_of_adj (by simpa using he)
  calc _ ≤ ((G.neighborFinset u).image fun w => ({u, v, w} : Finset V)).card := by
        apply Finset.card_le_card_of_injOn (fun T => T.1)
        · intro T hT
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
            mem_triEdges_iff] at hT
          have hu : u ∈ T.1 := hT u (Sym2.mem_mk_left u v)
          have hv : v ∈ T.1 := hT v (Sym2.mem_mk_right u v)
          obtain ⟨w, hw, huw, hvw⟩ := exists_third G T huv
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe,
            SimpleGraph.mem_neighborFinset]
          exact ⟨w, (tri_isNClique G T).isClique hu hw huw,
            (tri_eq_of_mem G huv huw hvw hu hv hw).symm⟩
        · intro T _ T' _ h
          exact Subtype.ext h
    _ ≤ (G.neighborFinset u).card := Finset.card_image_le
    _ = G.degree u := G.card_neighborFinset_eq_degree u
    _ ≤ G.maxDegree := G.degree_le_maxDegree u

/-- The candidate `T` is **present** in the subgraph `x`: all three of its edges are. -/
def Present (T : Tri G) (x : Coord G → Bool) : Prop := ∀ i ∈ triEdges G T, x i = true

instance (T : Tri G) : DecidablePred (Present G T) := fun _ => by
  unfold Present; infer_instance

/-- `x` with the coordinates of `T` replaced by the indicator of `U`: CGZ's `x^U` for `U ⊆ T`.
Coordinates outside `T` are unchanged. -/
def setT (T : Tri G) (U : Finset (Coord G)) (x : Coord G → Bool) : Coord G → Bool :=
  fun i => if i ∈ triEdges G T then decide (i ∈ U) else x i

end QuantumQueryProblems.Triangle.Lower
