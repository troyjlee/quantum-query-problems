import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

set_option linter.style.header false

/-!
# Block transfer: separations, blocks and layouts

Milestone B0 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, first part: the graph structure of a pattern
`H` around a copy of a two-connected block `B`. This module and the other modules of B0
(`Blocks.Attachment`, `Blocks.Labels`, `Blocks.DisjointSum`) import only Mathlib; they are the
graph proofs of the standalone prototypes `BlockTransfer.lean`, `BlockLabels.lean` and
`DisjointSum.lean` (in `../output/lean/`, outside Git), moved into the library. The query
simulations come in B1 and B3.

All copies are Mathlib's `SimpleGraph.Copy`, injective graph homomorphisms, so containment
`B ⊑ H` is ordinary (not necessarily induced) subgraph containment and allows extra edges.

**Separations.** `Attached H T r` says that the only way out of the vertex set `T` along an edge
of `H` is through `r ∈ T`. `NoCut B` is a separation form of two-connectivity: a vertex set `U`
whose outgoing edges all start in a set `Z` of at most one vertex, and which has a vertex outside
`Z`, is everything. On at least three vertices it is meant as "connected, and connected after
deleting any one vertex" (B2 proves this equivalence). It also holds for a single edge, a single
vertex and the empty graph, so the statements below that need a nontrivial block assume
`Nontrivial I`; B2 adds `3 ≤ |I|` where a block must contain a cycle. With `Nontrivial I`, every
vertex of a `NoCut` graph has a neighbour (`NoCut.has_neighbor`), and a copy of a `NoCut` graph
that meets an attached set away from its root lies inside it (`NoCut.stays`). Complete graphs
are `NoCut` (`noCut_top`).

**The metric argument** (`no_escape`). In a connected finite `H`, let `T` be attached at `r`, and
let `f : V → V` be injective on `T` only, send each edge inside `T` to an edge, and send the
outside of `T` to `f r`. If every copy of `B` that meets `T` lies inside `T`, then every copy
through `f r` that meets `T` lies in `f(T)`. No assumption `f(T) ⊆ T` is made. The proof first
shows that `S = {u ∈ T | d(u, f u) ≤ d(r, f r)}` is mapped into itself (distances do not grow
under `f`, and for a point `x` of `S` with `f x ∉ T` the shortest paths from `x` and from `f r`
to `f x` pass through `r`, which gives `2 d(r, f x) ≤ 0`), and only then uses finiteness, on the
union `A ⊆ T` of the copies meeting `S`: `f` maps `A` into itself injectively, hence onto `A`.

**Layouts.** A `Layout B H` is a copy `core` of `B` with a map `role : V → I` that is a left
inverse on the copy and such that every edge of `H` between vertices of different roles is an
edge of the copy: the branch `{v | role v = i}` is attached at `core i`. `Layout.Exposed L b`
says that every copy of `B` lying in a single branch lies in the branch at `b`.

**Blocks.** `Arcs G` is the type of ordered adjacent pairs (twice the edge count).
`IsBlock c` says that every vertex set `S` containing the image of `c` on which the induced graph
is `NoCut` has at most as many arcs as `B`; it constrains this copy only, and does **not** assert
that `B` itself is `NoCut`, which every statement assumes separately. `MostEdges B H` compares
`B` with every induced `NoCut` subgraph of `H`; it gives `IsBlock c` for every copy `c`
(`layout_of_most_edges`). Induced subgraphs suffice, because adding edges on a fixed vertex set
preserves `NoCut` (`NoCut.mono`).

**From maximality to a layout** (`layout_of_block`). If `B` is `NoCut`, `I` is nontrivial and
the copy `c` is a block, then `c` is the core of a layout. The proof repeatedly discards a side of
a separation away from the copy (`keep_side`): when the induced graph on `S ⊇ range c` has a cut,
the side containing the copy, with its separating vertex, is a proper subset; when it has no cut,
the arc bound forces the induced graph on `S` to be the copy itself (`full_copy`). This needs
maximality only for the given copy.

**A farthest copy** (`exposed_layout`). If every copy of `B` is the core of a layout, a copy
whose layout puts the root of the branch containing a fixed vertex `z` farthest from `z` gives an
exposed layout. This needs maximality for every copy of the type of `B` (for instance
`MostEdges B H`), not only for one.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open SimpleGraph Function Set
open scoped SimpleGraph

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I}

/-! ## Attached sets and the metric argument -/

/-- **An attached set**: the only way to leave the set `T` along an edge of `H` is via `r ∈ T`. -/
def Attached (H : SimpleGraph V) (T : Set V) (r : V) : Prop :=
  r ∈ T ∧ ∀ ⦃x y⦄, H.Adj x y → x ∈ T → y ∉ T → x = r

variable {T : Set V} {r : V}

/-- A shortest path from inside an attached set to outside passes through its root. -/
lemma Attached.dist_through (ht : Attached H T r) (hc : H.Connected)
    {x y : V} (hx : x ∈ T) (hy : y ∉ T) :
    H.dist x r + H.dist r y ≤ H.dist x y := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  rw [← hp]
  clear hp
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c hab p ih =>
    by_cases h : b ∈ T
    · have h₁ := ih h hy
      have h₂ : H.dist a r ≤ H.dist a b + H.dist b r := hc.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hab] at h₂
      rw [Walk.length_cons]
      omega
    · have h₁ := ht.2 hab hx h
      subst a
      rw [dist_self, zero_add]
      exact dist_le _

/-- A map that sends each edge to an edge or contracts it does not increase distances. -/
private lemma dist_contract (hc : H.Connected) (f : V → V)
    (he : ∀ ⦃x y⦄, H.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    (u v : V) : H.dist (f u) (f v) ≤ H.dist u v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [Walk.length_cons]
    rcases he hab with h | h
    · rw [h]
      exact ih.trans (Nat.le_succ _)
    · have h₁ : H.dist (f a) (f c) ≤ H.dist (f a) (f b) + H.dist (f b) (f c) :=
        hc.dist_triangle
      rw [dist_eq_one_iff_adj.mpr h] at h₁
      omega

/-- **No escape.** In a connected finite pattern, let `T` be attached at `r` and let `f` be
injective on `T` (only), map the edges inside `T` to edges, and send the outside of `T` to
`f r`. If every copy of `B` meeting `T` lies in `T`, then every vertex of a copy `e` of `B` with
`e i = f r ∈ T` is the image under `f` of a vertex of `T`. -/
theorem no_escape [Finite V] (hc : H.Connected) (ht : Attached H T r)
    (f : V → V) (houtside : ∀ x, x ∉ T → f x = f r)
    (hinj : InjOn f T)
    (hmap : ∀ ⦃x y⦄, H.Adj x y → x ∈ T → y ∈ T → H.Adj (f x) (f y))
    (hclosed : ∀ (e : B.Copy H) (i : I), e i ∈ T → ∀ j, e j ∈ T)
    (e : B.Copy H) (i j : I) (hi : e i = f r) (hiT : e i ∈ T) :
    ∃ x ∈ T, f x = e j := by
  have hd : ∀ x y, H.dist (f x) (f y) ≤ H.dist x y := by
    apply dist_contract hc
    intro x y h
    by_cases hx : x ∈ T
    · by_cases hy : y ∈ T
      · exact Or.inr (hmap h hx hy)
      · exact Or.inl ((congrArg f (ht.2 h hx hy)).trans (houtside _ hy).symm)
    · by_cases hy : y ∈ T
      · exact Or.inl ((houtside _ hx).trans (congrArg f (ht.2 h.symm hy hx)).symm)
      · exact Or.inl ((houtside _ hx).trans (houtside _ hy).symm)
  let S : Set V := {x | x ∈ T ∧ H.dist x (f x) ≤ H.dist r (f r)}
  have hS : MapsTo f S S := by
    rintro x ⟨hx, h⟩
    refine ⟨?_, (hd x (f x)).trans h⟩
    by_contra hout
    have h₁ := ht.dist_through hc hx hout
    have h₂ := (ht.dist_through hc (show f r ∈ T from hi ▸ hiT) hout).trans (hd r x)
    have h₃ := hc.pos_dist_of_ne (show r ≠ f x from fun he => hout (he ▸ ht.1))
    rw [dist_comm (u := x) (v := r)] at h₁
    rw [dist_comm (u := f r) (v := r)] at h₂
    omega
  let A : Set V := {x | ∃ (a : B.Copy H) (u w : I), a u ∈ S ∧ a w = x}
  have hAT : A ⊆ T := by
    rintro _ ⟨a, u, w, hu, rfl⟩
    exact hclosed a u hu.1 w
  have hA : MapsTo f A A := by
    rintro _ ⟨a, u, w, hu, rfl⟩
    have ha := hclosed a u hu.1
    let a' : B.Copy H := ⟨⟨fun t => f (a t),
      fun {k l} h => hmap (a.toHom.map_rel' h) (ha k) (ha l)⟩,
      fun {k l} h => a.injective (hinj (ha k) (ha l) h)⟩
    exact ⟨a', u, w, hS hu, rfl⟩
  have hsur := ((Set.toFinite A).injOn_iff_bijOn_of_mapsTo hA).mp (hinj.mono hAT)
  have hiS : e i ∈ S := hi.symm ▸ hS (show r ∈ S from ⟨ht.1, le_rfl⟩)
  obtain ⟨x, hx, hfx⟩ := hsur.2.2 (show e j ∈ A from ⟨e, i, j, hiS, rfl⟩)
  exact ⟨x, hAT hx, hfx⟩

/-! ## Two-connectivity without a cut -/

/-- **No cut**: the separation property of a two-connected graph. A vertex set `U` whose
outgoing edges all start in a set `Z` of at most one vertex, and which has a vertex outside `Z`,
is the whole vertex set. -/
def NoCut (B : SimpleGraph I) : Prop :=
  ∀ (U Z : Set I), Z.Subsingleton →
    (∀ ⦃i j⦄, B.Adj i j → i ∈ U → j ∉ U → i ∈ Z) →
    ∀ i ∈ U, i ∉ Z → ∀ j, j ∈ U

/-- In a nontrivial `NoCut` graph every vertex has a neighbour. -/
lemma NoCut.has_neighbor [Nontrivial I] (hb : NoCut B) (i : I) :
    ∃ j, B.Adj i j := by
  by_contra hn
  obtain ⟨j, hj⟩ := exists_ne i
  have hall := hb {i} ∅ (by simp) (by
    intro k l he hk _
    exact (hn ⟨l, (show k = i from hk) ▸ he⟩).elim) i rfl (by simp) j
  exact hj hall

/-- A copy of a `NoCut` graph that meets a set attached at `w` in a vertex other than `w` lies
in that set. -/
lemma NoCut.stays {W : Type} {G : SimpleGraph W} (h : NoCut B) (e : B.Copy G)
    {A : Set W} {w : W} (ha : Attached G A w) (i : I)
    (hi : e i ∈ A) (hiw : e i ≠ w) : ∀ j, e j ∈ A := by
  apply h (e ⁻¹' A) (e ⁻¹' {w}) _ _ i hi hiw
  · intro j hj k hk
    exact e.injective ((show e j = w from hj).trans (show e k = w from hk).symm)
  · intro j k hjk hj hk
    exact ha.2 (e.toHom.map_rel' hjk) hj hk

/-- Extra edges on the same vertex set preserve `NoCut`. -/
lemma NoCut.mono {B' : SimpleGraph I} (hb : NoCut B) (hle : B ≤ B') : NoCut B' :=
  fun U Z hZ hU => hb U Z hZ (fun _ _ h => hU (hle h))

/-- A complete graph has no cut. -/
lemma noCut_top : NoCut (⊤ : SimpleGraph I) := by
  intro U Z _ hU i hi hiz j
  by_contra hj
  exact hiz (hU (show (⊤ : SimpleGraph I).Adj i j from fun h => hj (h ▸ hi)) hi hj)

/-! ## Layouts and the farthest copy -/

/-- **A layout**: a copy of `B` together with its rooted branches. The branch of `i` is the
vertex set of role `i`; it contains `core i`, and an edge between different branches is an edge
of the distinguished copy. -/
structure Layout (B : SimpleGraph I) (H : SimpleGraph V) where
  /-- The distinguished copy of `B`. -/
  core : B.Copy H
  /-- The branch of each vertex of `H`. -/
  role : V → I
  back : ∀ i, role (core i) = i
  cross : ∀ ⦃x y⦄, H.Adj x y → role x ≠ role y →
    x = core (role x) ∧ y = core (role y) ∧ B.Adj (role x) (role y)

/-- Each branch is attached at its root. -/
lemma Layout.attached (L : Layout B H) (i : I) :
    Attached H {v | L.role v = i} (L.core i) := by
  refine ⟨L.back i, ?_⟩
  intro x y hxy hx hy
  change L.role x = i at hx
  have hne : L.role x ≠ L.role y := fun h => hy (h.symm.trans hx)
  exact (L.cross hxy hne).1.trans (congrArg L.core hx)

/-- **An exposed branch**: among all branches only the one at `b` can contain a copy of `B`. -/
def Layout.Exposed (L : Layout B H) (b : I) : Prop :=
  ∀ (e : B.Copy H) (i : I), (∀ j, L.role (e j) = i) → i = b

/-- **A farthest copy gives an exposed layout.** Fix a vertex `z`. Among the layouts, choose one
whose root of the branch containing `z` is farthest from `z`; that branch is exposed. Every copy
must itself be the core of a layout, which holds for blocks of maximum edge count. -/
theorem exposed_layout [Finite V] (hc : H.Connected) (z : V)
    (ex : B ⊑ H) (hall : ∀ e : B.Copy H, ∃ L : Layout B H, L.core = e) :
    ∃ (L : Layout B H) (b : I), L.Exposed b := by
  classical
  let ends : Set V := {x | ∃ L : Layout B H, L.core (L.role z) = x}
  let F := (Set.toFinite ends).toFinset
  have hm : ∀ x, x ∈ F ↔ x ∈ ends := by
    intro x
    exact Set.Finite.mem_toFinset _
  obtain ⟨e⟩ := ex
  obtain ⟨L₀, _⟩ := hall e
  have hF : F.Nonempty := ⟨_, (hm _).mpr ⟨L₀, rfl⟩⟩
  obtain ⟨x, hx, hmax⟩ := F.exists_max_image (H.dist z) hF
  obtain ⟨L, rfl⟩ := (hm x).mp hx
  refine ⟨L, L.role z, ?_⟩
  intro a i ha
  by_contra hne
  obtain ⟨K, rfl⟩ := hall a
  let y := K.core (K.role z)
  have hout : y ∉ {v | L.role v = L.role z} := fun he =>
    hne ((ha _).symm.trans he)
  have hdist := (L.attached (L.role z)).dist_through hc
    (show z ∈ {v | L.role v = L.role z} from rfl) hout
  have hpos := hc.pos_dist_of_ne (show L.core (L.role z) ≠ y from fun he =>
    hout (he ▸ (L.attached _).1))
  have hle := hmax y ((hm _).mpr ⟨K, rfl⟩)
  omega

/-! ## Blocks and their layouts -/

/-- **Ordered edges.** For a finite simple graph the cardinality is twice the edge count. -/
abbrev Arcs (G : SimpleGraph V) := {a : V × V // G.Adj a.1 a.2}

/-- **Maximum edge count** among the induced `NoCut` subgraphs of `H`. Testing induced subgraphs
suffices, as adding edges on a fixed vertex set preserves `NoCut`. -/
def MostEdges (B : SimpleGraph I) (H : SimpleGraph V) : Prop :=
  ∀ S : Set V, NoCut (H.induce S) → Nat.card (Arcs (H.induce S)) ≤ Nat.card (Arcs B)

/-- A copy of `B` in a nontrivial `NoCut` graph `H` with at most as many arcs as `B` is onto,
and every edge of `H` is the image of an edge of `B`. -/
lemma full_copy [Finite V] [Nontrivial I] (hc : NoCut H)
    (c : B.Copy H) (he : Nat.card (Arcs H) ≤ Nat.card (Arcs B)) :
    Surjective c ∧ ∀ ⦃i j⦄, H.Adj (c i) (c j) → B.Adj i j := by
  let F : Arcs B → Arcs H := fun a =>
    ⟨(c a.1.1, c a.1.2), c.toHom.map_rel' a.2⟩
  have hin : Injective F := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (c.injective (congrArg (fun a : Arcs H => a.1.1) h))
      (c.injective (congrArg (fun a : Arcs H => a.1.2) h))
  have hsur := (hin.bijective_of_nat_card_le he).2
  constructor
  · have : Nontrivial V := c.injective.nontrivial
    intro x
    obtain ⟨y, hxy⟩ := hc.has_neighbor x
    obtain ⟨a, ha⟩ := hsur ⟨(x, y), hxy⟩
    exact ⟨a.1.1, congrArg (fun z : Arcs H => z.1.1) ha⟩
  · intro i j hij
    obtain ⟨a, ha⟩ := hsur ⟨(c i, c j), hij⟩
    have h₁ : a.1.1 = i := c.injective (congrArg (fun z : Arcs H => z.1.1) ha)
    have h₂ : a.1.2 = j := c.injective (congrArg (fun z : Arcs H => z.1.2) ha)
    exact h₁ ▸ h₂ ▸ a.2

/-- If the ambient graph can be separated, keep the side containing the whole copy, retaining
the separating vertex if there is one. -/
private lemma keep_side (hb : NoCut B) (c : B.Copy H) (hn : ¬ NoCut H) :
    ∃ T : Set V, (∃ u, u ∉ T) ∧ (∀ i, c i ∈ T) ∧
      {x | x ∈ T ∧ ∃ y, H.Adj x y ∧ y ∉ T}.Subsingleton := by
  classical
  simp only [NoCut, not_forall] at hn
  obtain ⟨U, Z, hZ, edge, u, hu, huz, w, hw⟩ := hn
  by_cases hall : ∀ i, c i ∈ U
  · refine ⟨U, ⟨w, hw⟩, hall, ?_⟩
    rintro x ⟨hx, y, hxy, hy⟩ a ⟨ha, d, had, hd⟩
    exact hZ (edge hxy hx hy) (edge had ha hd)
  · let T := {x | x ∉ U ∨ x ∈ Z}
    have hC : ∀ i, c i ∈ T := by
      intro i
      by_cases hi : c i ∈ U
      · right
        by_contra hnz
        have hz' : (c ⁻¹' Z).Subsingleton :=
          fun _ hj _ hk => c.injective (hZ hj hk)
        exact hall (hb (c ⁻¹' U) (c ⁻¹' Z) hz'
          (fun {_ _} h h₁ h₂ => edge (c.toHom.map_rel' h) h₁ h₂) i hi hnz)
      · exact Or.inl hi
    refine ⟨T, ⟨u, fun h => h.elim (fun h' => h' hu) huz⟩, hC, ?_⟩
    have only : ∀ x, x ∈ T → ∀ y, H.Adj x y → y ∉ T → x ∈ Z := by
      intro x hx y hxy hy
      rcases hx with h | h
      · have hy' : y ∈ U := by
          by_contra hh
          exact hy (Or.inl hh)
        exact (hy (Or.inr (edge hxy.symm hy' h))).elim
      · exact h
    rintro x ⟨hx, y, hxy, hy⟩ a ⟨ha, d, had, hd⟩
    exact hZ (only x hx y hxy hy) (only a ha d had hd)

/-- A role map on `S`: a left inverse of the copy whose role changes along edges inside `S`
only on edges of the copy. -/
private def Fits (c : B.Copy H) (S : Set V) : Prop :=
  ∃ f : V → I, (∀ i, f (c i) = i) ∧
    ∀ ⦃x y⦄, x ∈ S → y ∈ S → H.Adj x y → f x ≠ f y →
      x = c (f x) ∧ y = c (f y) ∧ B.Adj (f x) (f y)

/-- A role map on a side `D ⊆ S` with at most one vertex joined to `S ∖ D` extends to `S`, by
giving `S ∖ D` the role of that vertex. -/
private lemma extend_side [Nonempty I] (c : B.Copy H) {S D : Set V}
    (hin : ∀ i, c i ∈ D)
    (hs : {x | x ∈ D ∧ ∃ y ∈ S, H.Adj x y ∧ y ∉ D}.Subsingleton)
    (hfit : Fits c D) : Fits c S := by
  classical
  obtain ⟨f, hf, hcross⟩ := hfit
  let W := {x | x ∈ D ∧ ∃ y ∈ S, H.Adj x y ∧ y ∉ D}
  obtain ⟨k, hk⟩ : ∃ k : I, ∀ x ∈ W, f x = k := by
    by_cases h : W.Nonempty
    · obtain ⟨w, hw⟩ := h
      exact ⟨f w, fun x hx => congrArg f (hs hx hw)⟩
    · exact ⟨Classical.arbitrary I, fun x hx => (h ⟨x, hx⟩).elim⟩
  let g : V → I := fun x => if x ∈ D then f x else k
  refine ⟨g, fun i => (show g (c i) = f (c i) from ite_eq_left (hin i)).trans (hf i), ?_⟩
  intro x y hx hy hxy hne
  by_cases hxd : x ∈ D
  · by_cases hyd : y ∈ D
    · simp only [g, ite_eq_left hxd, ite_eq_left hyd] at hne ⊢
      exact hcross hxd hyd hxy hne
    · have he := hk x ⟨hxd, y, hy, hxy, hyd⟩
      exact (hne (by simp [g, hxd, hyd, he])).elim
  · by_cases hyd : y ∈ D
    · have he := hk y ⟨hyd, x, hx, hxy.symm, hxd⟩
      exact (hne (by simp [g, hxd, hyd, he])).elim
    · exact (hne (by simp [g, hxd, hyd])).elim

/-- **A block copy**: the copy `c` is maximal among the `NoCut` subgraphs, including the edges
on its own vertex set: every vertex set containing its image on which the induced graph is
`NoCut` has at most as many arcs as `B`. No condition is imposed on unrelated copies, and the
predicate does not assert that `B` is `NoCut`. -/
def IsBlock (c : B.Copy H) : Prop :=
  ∀ S : Set V, (∀ i, c i ∈ S) → NoCut (H.induce S) →
    Nat.card (Arcs (H.induce S)) ≤ Nat.card (Arcs B)

/-- Repeatedly discard a side away from the copy. Once no cut is left, the edge bound forces the
remaining induced graph to equal the copy. -/
private lemma fits_of_max [Finite V] [Nontrivial I] (hb : NoCut B)
    (c : B.Copy H) (hm : IsBlock c) (S : Set V) (hS : ∀ i, c i ∈ S) : Fits c S := by
  classical
  let e : B.Copy (H.induce S) :=
    ⟨⟨fun i => ⟨c i, hS i⟩, fun {_ _} h => c.toHom.map_rel' h⟩,
        fun {_ _} h => c.injective (congrArg Subtype.val h)⟩
  by_cases hc : NoCut (H.induce S)
  · obtain ⟨hsur, href⟩ := full_copy hc e (hm S hS hc)
    let f := Function.invFun c
    have hf : ∀ i, f (c i) = i := Function.leftInverse_invFun c.injective
    refine ⟨f, hf, ?_⟩
    intro x y hx hy hxy _
    obtain ⟨i, hi⟩ := hsur ⟨x, hx⟩
    obtain ⟨j, hj⟩ := hsur ⟨y, hy⟩
    have hix : c i = x := congrArg Subtype.val hi
    have hjy : c j = y := congrArg Subtype.val hj
    have hij : B.Adj i j := href (by rw [hi, hj]; exact hxy)
    rw [← hix, ← hjy, hf i, hf j]
    exact ⟨rfl, rfl, hij⟩
  · obtain ⟨U, ⟨u, hu⟩, he, hbound⟩ := keep_side hb e hc
    let D : Set V := Subtype.val '' U
    have hD : ∀ i, c i ∈ D := fun i => ⟨e i, he i, rfl⟩
    have hd : D ⊂ S := by
      constructor
      · rintro x ⟨z, _, rfl⟩
        exact z.property
      · intro h
        obtain ⟨z, hz, hzu⟩ := h u.property
        exact hu ((Subtype.ext hzu : z = u) ▸ hz)
    have hsub : {x | x ∈ D ∧ ∃ y ∈ S, H.Adj x y ∧ y ∉ D}.Subsingleton := by
      rintro _ ⟨⟨a, ha, rfl⟩, y, hy, hay, hyn⟩ _ ⟨⟨b, hb', rfl⟩, z, hz, hbz, hzn⟩
      have hab : a = b := hbound
        ⟨ha, ⟨y, hy⟩, hay, fun h => hyn ⟨⟨y, hy⟩, h, rfl⟩⟩
        ⟨hb', ⟨z, hz⟩, hbz, fun h => hzn ⟨⟨z, hz⟩, h, rfl⟩⟩
      exact congrArg Subtype.val hab
    exact extend_side c hD hsub (fits_of_max hb c hm D hD)
termination_by S.ncard
decreasing_by exact Set.ncard_lt_ncard hd

/-- **A block copy is the core of a layout.** Only maximality of the given copy is used. -/
theorem layout_of_block [Finite V] [Nontrivial I] (hb : NoCut B)
    (c : B.Copy H) (hm : IsBlock c) : ∃ L : Layout B H, L.core = c := by
  obtain ⟨f, back, cross⟩ := fits_of_max hb c hm Set.univ (fun _ => Set.mem_univ _)
  exact ⟨⟨c, f, back, fun {_ _} h hn => cross (Set.mem_univ _) (Set.mem_univ _) h hn⟩, rfl⟩

/-- With a block of maximum edge count, **every** copy of it is the core of a layout. -/
theorem layout_of_most_edges [Finite V] [Nontrivial I] (hb : NoCut B)
    (hm : MostEdges B H) (c : B.Copy H) : ∃ L : Layout B H, L.core = c :=
  layout_of_block hb c (fun S _ => hm S)

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
