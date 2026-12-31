import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Structure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Block transfer: two-connectivity, maximality and the existence of blocks

Milestone B2 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, first part (items 1–3 of B2). Graph theory
only, like the other modules under `Subgraph/Blocks/`: this module imports only Mathlib and
`Blocks.Structure`. Copies are Mathlib's `SimpleGraph.Copy` (not necessarily induced).

**`NoCut` against connectivity** (`noCut_iff_connected`). For a graph `B` on at least two
vertices, `NoCut B` holds exactly when `B` is connected and stays connected after deleting any one
vertex (`B.induce {k}ᶜ`); on at least three vertices this is two-connectivity. One direction
applies `NoCut` to the set reachable from a vertex `i` in the vertex-deleted graph, with the
deleted vertex as the only possible boundary (`NoCut.connected_induce_compl`), or to the set
reachable in `B` with an empty boundary (`NoCut.connected`). In the other direction
(`noCut_of_connected`), a walk from `i ∈ U ∖ Z` along which no vertex before the last lies in
`Z` stays in `U`; such a walk exists in `B` if `Z` is empty or contains the target, and otherwise
in `B` minus the vertex of `Z`. On at least three vertices every vertex of a `NoCut` graph has
two distinct neighbours (`NoCut.exists_two_neighbors`, `NoCut.two_le_degree`), and a `NoCut`
graph is not a forest (`NoCut.not_isAcyclic`, from a leaf of a tree). `NoCut` passes along a
bijective homomorphism (`NoCut.of_bijective`), so it is invariant under isomorphisms
(`noCut_congr`), and the induced graph on the image of a copy of a `NoCut` graph is `NoCut`
(`NoCut.induce_range`).

**`IsBlock` against inclusion maximality** (`isBlock_iff_maximal`). For a nontrivial `NoCut`
graph `B` and a copy `c` of `B` in a finite `H`, `IsBlock c` holds exactly when `c` is induced
(every edge of `H` between two image vertices is the image of an edge of `B`) and its image is a
maximal vertex set, under inclusion, on which the induced graph is `NoCut`. A proper enlargement
`S` of the image with `NoCut (H.induce S)` would have more arcs, since `full_copy` makes a copy
with at most as many arcs onto; at the image itself the arc count of `B` forces the copy to be
induced. The predicate is invariant under isomorphisms of the block (`isBlock_comp_iso`) and of
the pattern (`IsBlock.map_iso`, `isBlock_map_iso_iff`). The arc count is invariant under
isomorphisms (`card_arcs_congr`), and `MostEdges B H` under isomorphisms of the block `B`, with the
pattern `H` fixed (`mostEdges_congr`).

**Cycles have no cut** (`noCut_cycleGraph`): from `i ∈ U ∖ Z`, step forwards `i, i + 1, …`
until the vertex of `Z`, and backwards `i, i − 1, …`; the two runs cover every vertex.

**Existence** (`exists_mostEdges_induce`, `exists_blockIn_mostEdges`). If `H` is finite and not a
forest, it contains `cycleGraph l` for some `l ≥ 3` (`isAcyclic_iff_free_cycleGraph`); the image is
a vertex set with a `NoCut` induced graph. Among the finitely many vertex sets with a `NoCut`
induced graph take one with the most arcs: it is `MostEdges`, and it has at least three
vertices, because it has at least as many arcs as the cycle's image, which has at least as many
arcs as vertices since each of its vertices has a neighbour (`card_le_card_arcs`; a `NoCut` graph
on at least two vertices has this property, but a single vertex is `NoCut` with no arc), while a
graph on at most two vertices has at most two arcs (`card_arcs_le_two`). Reindexed over `Fin b`
(`Iso.map` along `Finite.equivFin`), it is a block of maximum edge count. **`BlockIn B H`** (the
interface of section 3 of the plan) says that `B` has at least three vertices, is `NoCut`, and
has a block copy in `H`; **`HasSize H b`** that some block of `H` has `b` vertices. A pattern has a
block exactly when it is not a forest (`exists_hasSize_iff`; a block contains a cycle,
`BlockIn.not_isAcyclic`), so forests, single vertices and the empty graph have none. The least
block order is attained (`exists_min_hasSize`, by `Nat.find`), also against blocks indexed by any
finite type (`exists_min_blockIn`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open SimpleGraph Function Set
open scoped SimpleGraph

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I}

/-! ## Transport of `NoCut` -/

/-- **`NoCut` passes along a bijective homomorphism**: the target may have extra edges. -/
theorem NoCut.of_bijective {I' : Type} {B' : SimpleGraph I'} (hb : NoCut B) (f : B →g B')
    (hf : Bijective f) : NoCut B' := by
  intro U Z hZ hU x hx hxz y
  obtain ⟨i, rfl⟩ := hf.2 x
  obtain ⟨j, rfl⟩ := hf.2 y
  exact hb (f ⁻¹' U) (f ⁻¹' Z) (fun a ha b hb' => hf.1 (hZ ha hb'))
    (fun a b hab ha hb' => hU (f.map_adj hab) ha hb') i hx hxz j

/-- `NoCut` is invariant under isomorphisms. -/
theorem noCut_congr {I' : Type} {B' : SimpleGraph I'} (φ : B ≃g B') : NoCut B ↔ NoCut B' :=
  ⟨fun h => h.of_bijective φ.toHom φ.bijective,
    fun h => h.of_bijective φ.symm.toHom φ.symm.bijective⟩

/-- A copy as a bijective homomorphism onto the induced graph on its image. -/
def rangeHom (c : B.Copy H) : B →g H.induce (Set.range c) :=
  ⟨fun i => ⟨c i, i, rfl⟩, fun h => c.toHom.map_adj h⟩

theorem rangeHom_bijective (c : B.Copy H) : Bijective (rangeHom c) :=
  ⟨fun _ _ h => c.injective (congrArg Subtype.val h), fun ⟨_, i, rfl⟩ => ⟨i, rfl⟩⟩

/-- **The image of a copy of a `NoCut` graph** induces a `NoCut` graph. -/
theorem NoCut.induce_range (hb : NoCut B) (c : B.Copy H) : NoCut (H.induce (Set.range c)) :=
  hb.of_bijective (rangeHom c) (rangeHom_bijective c)

/-! ## `NoCut` against connectivity -/

/-- A `NoCut` graph with a vertex is connected. -/
theorem NoCut.connected [Nonempty I] (hb : NoCut B) : B.Connected := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := hb {j | B.Reachable i j} ∅ Set.subsingleton_empty
    (fun a b hab ha hbn => (hbn (Reachable.trans ha hab.reachable)).elim) i (Reachable.refl i)
    (Set.notMem_empty i)
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

/-- **A nontrivial `NoCut` graph stays connected after deleting any vertex.** -/
theorem NoCut.connected_induce_compl [Nontrivial I] (hb : NoCut B) (k : I) :
    (B.induce ({k}ᶜ : Set I)).Connected := by
  obtain ⟨i, hik⟩ := exists_ne k
  have hreach : ∀ j (hj : j ≠ k),
      (B.induce ({k}ᶜ : Set I)).Reachable ⟨i, hik⟩ ⟨j, hj⟩ := by
    have h := hb {j | j = k ∨ ∃ hj : j ≠ k,
        (B.induce ({k}ᶜ : Set I)).Reachable ⟨i, hik⟩ ⟨j, hj⟩} {k}
      Set.subsingleton_singleton ?_ i (Or.inr ⟨hik, Reachable.refl _⟩) hik
    · intro j hj
      rcases h j with h' | ⟨_, h'⟩
      · exact (hj h').elim
      · exact h'
    · intro a b hab ha hb'
      rcases ha with ha | ⟨ha, hr⟩
      · exact ha
      · exfalso
        apply hb'
        by_cases hbk : b = k
        · exact Or.inl hbk
        · exact Or.inr ⟨hbk, hr.trans (Adj.reachable
            (show (B.induce ({k}ᶜ : Set I)).Adj ⟨a, ha⟩ ⟨b, hbk⟩ from hab))⟩
  have : Nonempty ({k}ᶜ : Set I) := ⟨⟨i, hik⟩⟩
  exact ⟨fun x y => (hreach x.1 x.2).symm.trans (hreach y.1 y.2)⟩

/-- A walk out of `U` whose vertices before the last avoid `Z` stays in `U`, when every edge
leaving `U` starts in `Z`. -/
private lemma mem_of_walk {U Z : Set I} (hU : ∀ ⦃i j⦄, B.Adj i j → i ∈ U → j ∉ U → i ∈ Z)
    {x y : I} (p : B.Walk x y) (hp : ∀ z ∈ p.support, z ∈ Z → z = y) (hx : x ∈ U) : y ∈ U := by
  induction p with
  | nil => exact hx
  | @cons a b c hab p ih =>
    by_cases ha : a ∈ Z
    · exact (hp a (Walk.start_mem_support _) ha) ▸ hx
    · have hb : b ∈ U := by
        by_contra hb
        exact ha (hU hab hx hb)
      exact ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) hb

/-- **Connected after deleting any vertex gives `NoCut`.** -/
theorem noCut_of_connected (hc : B.Connected)
    (hd : ∀ k, (B.induce ({k}ᶜ : Set I)).Connected) : NoCut B := by
  intro U Z hZ hU i hi hiz j
  by_cases hj : j ∈ Z
  · obtain ⟨p⟩ := hc.preconnected i j
    exact mem_of_walk hU p (fun z _ hz => hZ hz hj) hi
  · by_cases hne : ∃ z, z ∈ Z
    · obtain ⟨z, hz⟩ := hne
      have hiz' : i ≠ z := fun h => hiz (h ▸ hz)
      have hjz' : j ≠ z := fun h => hj (h ▸ hz)
      obtain ⟨p⟩ := (hd z).preconnected ⟨i, hiz'⟩ ⟨j, hjz'⟩
      have key : ∀ w ∈ (p.map (Embedding.induce ({z}ᶜ : Set I)).toHom).support, w ≠ z := by
        intro w hw
        rw [Walk.support_map, List.mem_map] at hw
        obtain ⟨⟨w', hw'⟩, _, rfl⟩ := hw
        exact hw'
      exact mem_of_walk hU (p.map (Embedding.induce ({z}ᶜ : Set I)).toHom)
        (fun w hw hwZ => (key w hw (hZ hwZ hz)).elim) hi
    · obtain ⟨p⟩ := hc.preconnected i j
      exact mem_of_walk hU p (fun z _ hz => (hne ⟨z, hz⟩).elim) hi

/-- **`NoCut` is two-connectivity**: on at least two vertices, `NoCut B` holds exactly when `B`
is connected and connected after deleting any one vertex. -/
theorem noCut_iff_connected [Nontrivial I] :
    NoCut B ↔ B.Connected ∧ ∀ k, (B.induce ({k}ᶜ : Set I)).Connected :=
  ⟨fun h => ⟨h.connected, h.connected_induce_compl⟩, fun h => noCut_of_connected h.1 h.2⟩

/-- Three vertices make the vertex type finite and nontrivial. -/
theorem finite_of_three_le_card (h3 : 3 ≤ Nat.card I) : Finite I :=
  Nat.finite_of_card_ne_zero (by omega)

theorem nontrivial_of_three_le_card (h3 : 3 ≤ Nat.card I) : Nontrivial I := by
  have := finite_of_three_le_card h3
  exact Finite.one_lt_card_iff_nontrivial.1 (by omega)

/-- **Minimum degree two**: on at least three vertices, every vertex of a `NoCut` graph has two
distinct neighbours. -/
theorem NoCut.exists_two_neighbors (hb : NoCut B) (h3 : 3 ≤ Nat.card I) (i : I) :
    ∃ j k, j ≠ k ∧ B.Adj i j ∧ B.Adj i k := by
  classical
  have := finite_of_three_le_card h3
  have := nontrivial_of_three_le_card h3
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨j, hij⟩ := hb.has_neighbor i
  by_contra hno
  have honly : ∀ k, B.Adj i k → k = j := fun k hk => by
    by_contra hkj
    exact hno ⟨j, k, Ne.symm hkj, hij, hk⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, j} : Finset I)) (t := Finset.univ) (by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact (Finset.card_le_two).trans_lt (by omega))
  have hall := hb {x | x = i ∨ x = j} {j} Set.subsingleton_singleton (by
    intro x y hxy hx hy
    rcases hx with rfl | rfl
    · exact (hy (Or.inr (honly y hxy))).elim
    · rfl) i (Or.inl rfl) (fun h => hij.ne h) l
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  rcases hall with h | h
  · exact hl.1 h
  · exact hl.2 h

/-- **Minimum degree two**, as a degree bound. -/
theorem NoCut.two_le_degree [Fintype I] [DecidableRel B.Adj] (hb : NoCut B)
    (h3 : 3 ≤ Fintype.card I) (i : I) : 2 ≤ B.degree i := by
  classical
  obtain ⟨j, k, hjk, hj, hk⟩ := hb.exists_two_neighbors (by rwa [Nat.card_eq_fintype_card]) i
  rw [← card_neighborFinset_eq_degree]
  calc 2 = ({j, k} : Finset I).card := (Finset.card_pair hjk).symm
    _ ≤ _ := Finset.card_le_card fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact (mem_neighborFinset _ _ _).2 hj
      · rw [Finset.mem_singleton.1 hx]
        exact (mem_neighborFinset _ _ _).2 hk

/-- **A `NoCut` graph on at least three vertices is not a forest**: it is connected, and a tree
with two vertices has a leaf. -/
theorem NoCut.not_isAcyclic (hb : NoCut B) (h3 : 3 ≤ Nat.card I) : ¬ B.IsAcyclic := by
  classical
  have := finite_of_three_le_card h3
  have := nontrivial_of_three_le_card h3
  have : Fintype I := Fintype.ofFinite I
  intro hac
  obtain ⟨v, hv⟩ := (IsTree.mk hb.connected hac).exists_vert_degree_one_of_nontrivial
  have := hb.two_le_degree (by rwa [← Nat.card_eq_fintype_card]) v
  omega

/-! ## Arcs and isomorphisms -/

/-- **The arc count is invariant under isomorphisms.** -/
theorem card_arcs_congr {V' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G') :
    Nat.card (Arcs G) = Nat.card (Arcs G') :=
  Nat.card_congr (Equiv.subtypeEquiv (φ.toEquiv.prodCongr φ.toEquiv)
    fun _ => φ.map_adj_iff.symm)

/-- `MostEdges` depends on the block only up to isomorphism. -/
theorem mostEdges_congr {I' : Type} {B' : SimpleGraph I'} (φ : B ≃g B') :
    MostEdges B H ↔ MostEdges B' H := by
  unfold MostEdges
  rw [card_arcs_congr φ]

/-- `IsBlock` depends only on the vertex map of the copy. -/
theorem isBlock_congr {c c' : B.Copy H} (h : ∀ i, c i = c' i) : IsBlock c ↔ IsBlock c' := by
  unfold IsBlock
  simp only [h]

/-- **Reindexing the block**: along an isomorphism `φ : B ≃g B'`, the copy `c ∘ φ⁻¹` of `B'` is
a block exactly when `c` is. -/
theorem isBlock_comp_iso {I' : Type} {B' : SimpleGraph I'} (φ : B ≃g B') (c : B.Copy H) :
    IsBlock (c.comp φ.symm.toCopy) ↔ IsBlock c := by
  unfold IsBlock
  rw [card_arcs_congr φ]
  refine forall_congr' fun S => ?_
  have : (∀ i, (c.comp φ.symm.toCopy) i ∈ S) ↔ ∀ i, c i ∈ S :=
    ⟨fun h i => by simpa using h (φ i), fun h i => h _⟩
  rw [this]

/-- The induced graphs on a set and on its preimage under an isomorphism are isomorphic. -/
def induceIso {V' : Type} {H' : SimpleGraph V'} (ψ : H ≃g H') (S : Set V') :
    H.induce (ψ ⁻¹' S) ≃g H'.induce S where
  toEquiv := ψ.toEquiv.subtypeEquiv fun _ => Iff.rfl
  map_rel_iff' := ψ.map_adj_iff

/-- **Transport of a block along an isomorphism of the pattern.** -/
theorem IsBlock.map_iso {V' : Type} {H' : SimpleGraph V'} (ψ : H ≃g H') {c : B.Copy H}
    (hc : IsBlock c) : IsBlock (ψ.toCopy.comp c) := by
  intro S hS hn
  rw [← card_arcs_congr (induceIso ψ S)]
  exact hc _ hS ((noCut_congr (induceIso ψ S)).2 hn)

theorem isBlock_map_iso_iff {V' : Type} {H' : SimpleGraph V'} (ψ : H ≃g H') (c : B.Copy H) :
    IsBlock (ψ.toCopy.comp c) ↔ IsBlock c := by
  refine ⟨fun h => ?_, IsBlock.map_iso ψ⟩
  have h' := h.map_iso ψ.symm
  exact (isBlock_congr fun i => by simp).1 h'

/-! ## `IsBlock` against inclusion maximality -/

/-- The copy `c` with values in a set containing its image. -/
def copyInduce (c : B.Copy H) (S : Set V) (hS : ∀ i, c i ∈ S) : B.Copy (H.induce S) :=
  ⟨⟨fun i => ⟨c i, hS i⟩, fun {_ _} h => c.toHom.map_adj h⟩,
    fun {_ _} h => c.injective (congrArg Subtype.val h)⟩

@[simp]
theorem copyInduce_apply (c : B.Copy H) (S : Set V) (hS : ∀ i, c i ∈ S) (i : I) :
    ((copyInduce c S hS i : S) : V) = c i :=
  rfl

/-- **`IsBlock` is inclusion maximality.** For a nontrivial `NoCut` graph `B` and a copy `c` in a
finite pattern, `c` is a block exactly when it is induced (every edge of `H` between image
vertices comes from an edge of `B`) and its image is a maximal vertex set, under inclusion, on
which the induced graph is `NoCut`. -/
theorem isBlock_iff_maximal [Finite V] [Nontrivial I] (hb : NoCut B) (c : B.Copy H) :
    IsBlock c ↔ (∀ ⦃i j⦄, H.Adj (c i) (c j) → B.Adj i j) ∧
      Maximal (fun S : Set V => NoCut (H.induce S)) (Set.range c) := by
  have hR : ∀ i, c i ∈ Set.range c := fun i => ⟨i, rfl⟩
  constructor
  · intro hc
    refine ⟨fun i j hij => ?_, hb.induce_range c, fun S hS hle => ?_⟩
    · exact (full_copy (hb.induce_range c) (copyInduce c _ hR)
        (hc _ hR (hb.induce_range c))).2 hij
    · have hSc : ∀ i, c i ∈ S := fun i => hle (hR i)
      obtain ⟨hsur, -⟩ := full_copy hS (copyInduce c S hSc) (hc S hSc hS)
      intro x hx
      obtain ⟨i, hi⟩ := hsur ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨hind, hmax⟩ S hS hn
    have hsub : S ⊆ Set.range c := hmax.2 hn fun x ⟨i, hi⟩ => hi ▸ hS i
    have : Finite I := Finite.of_injective c c.injective
    have hpre : ∀ x : S, ∃ i, c i = x.1 := fun x => hsub x.2
    choose g hg using hpre
    let F : Arcs (H.induce S) → Arcs B := fun a =>
      ⟨(g a.1.1, g a.1.2), hind (by rw [hg, hg]; exact a.2)⟩
    refine Nat.card_le_card_of_injective F fun a a' h => ?_
    have h1 := congrArg (fun z : Arcs B => c z.1.1) h
    have h2 := congrArg (fun z : Arcs B => c z.1.2) h
    simp only [F, hg] at h1 h2
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

/-! ## Cycles have no cut -/

open Fin.CommRing in
/-- **A cycle has no cut.** From `i ∈ U ∖ Z`, the run `i, i + 1, …` stays in `U` until it meets
`Z`, and so does the run `i, i − 1, …`; together they reach every vertex. -/
theorem noCut_cycleGraph (n : ℕ) : NoCut (cycleGraph n) := by
  match n with
  | 0 => intro _ _ _ _ i; exact i.elim0
  | 1 => intro _ _ _ _ i hi _ j; rwa [Subsingleton.elim j i]
  | n + 2 =>
    intro U Z hZ hU i hi hiz j
    have step : ∀ x y : Fin (n + 2), (cycleGraph (n + 2)).Adj x y → x ∈ U → x ∉ Z → y ∈ U :=
      fun x y hxy hx hxz => by
        by_contra hy
        exact hxz (hU hxy hx hy)
    have fwd : ∀ k : ℕ, (∀ t < k, i + (t : Fin (n + 2)) ∉ Z) → i + (k : Fin (n + 2)) ∈ U := by
      intro k
      induction k with
      | zero => intro _; simpa using hi
      | succ k ih =>
        intro h
        refine step _ _ ?_ (ih fun t ht => h t (by omega)) (h k (by omega))
        rw [cycleGraph_adj]
        right
        push_cast
        ring
    have bwd : ∀ k : ℕ, (∀ t < k, i - (t : Fin (n + 2)) ∉ Z) → i - (k : Fin (n + 2)) ∈ U := by
      intro k
      induction k with
      | zero => intro _; simpa using hi
      | succ k ih =>
        intro h
        refine step _ _ ?_ (ih fun t ht => h t (by omega)) (h k (by omega))
        rw [cycleGraph_adj]
        left
        push_cast
        ring
    set d := (j - i).val with hd
    have hdj : i + (d : Fin (n + 2)) = j := by
      rw [hd, Fin.cast_val_eq_self]
      ring
    by_cases hfree : ∀ t < d, i + (t : Fin (n + 2)) ∉ Z
    · exact hdj ▸ fwd d hfree
    · push Not at hfree
      obtain ⟨t, htd, htZ⟩ := hfree
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hiz (by simpa using htZ)
      have hdlt : d < n + 2 := (j - i).isLt
      have hback : i - ((n + 2 - d : ℕ) : Fin (n + 2)) = j := by
        rw [← hdj, Nat.cast_sub hdlt.le, Fin.natCast_self]
        ring
      rw [← hback]
      refine bwd _ fun s hs hsZ => ?_
      have heq : i - (s : Fin (n + 2)) = i + (t : Fin (n + 2)) := hZ hsZ htZ
      have hzero : ((s + t : ℕ) : Fin (n + 2)) = 0 := by
        push_cast
        linear_combination -heq
      rw [Fin.natCast_eq_zero] at hzero
      have := Nat.le_of_dvd (by omega) hzero
      omega

/-! ## Existence of blocks -/

/-- A graph in which every vertex has a neighbour has at least as many arcs as vertices. -/
theorem card_le_card_arcs [Finite V] {G : SimpleGraph V} (h : ∀ v, ∃ w, G.Adj v w) :
    Nat.card V ≤ Nat.card (Arcs G) := by
  choose f hf using h
  exact Nat.card_le_card_of_injective (fun v => (⟨(v, f v), hf v⟩ : Arcs G))
    fun a b hab => congrArg (fun z : Arcs G => z.1.1) hab

/-- A graph on at most two vertices has at most two arcs: an arc is determined by its tail. -/
theorem card_arcs_le_two [Finite V] {G : SimpleGraph V} (h : Nat.card V ≤ 2) :
    Nat.card (Arcs G) ≤ 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine (Nat.card_le_card_of_injective (fun a : Arcs G => a.1.1) ?_).trans h
  rintro ⟨⟨x, y⟩, hxy⟩ ⟨⟨x', y'⟩, hxy'⟩ hx
  simp only at hx
  subst hx
  by_contra hne
  have hyy : y ≠ y' := fun h' => hne (by subst h'; rfl)
  have h3 : 2 < Fintype.card V := Fintype.two_lt_card_iff.2 ⟨x, y, y', hxy.ne, hxy'.ne, hyy⟩
  rw [Nat.card_eq_fintype_card] at h
  omega

/-- An induced subgraph has at most as many arcs as the graph. -/
theorem card_arcs_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    Nat.card (Arcs (G.induce S)) ≤ Nat.card (Arcs G) :=
  Nat.card_le_card_of_injective (fun a => (⟨(a.1.1.1, a.1.2.1), a.2⟩ : Arcs G)) fun a b h => by
    have h1 := congrArg (fun z : Arcs G => z.1.1) h
    have h2 := congrArg (fun z : Arcs G => z.1.2) h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

/-- If `B` has at least as many arcs as the whole pattern, it has maximum edge count. -/
theorem mostEdges_of_card_arcs_le [Finite V] (h : Nat.card (Arcs H) ≤ Nat.card (Arcs B)) :
    MostEdges B H :=
  fun S _ => (card_arcs_induce_le H S).trans h

/-- **A maximum-edge block of a graph that is not a forest.** Among the vertex sets of a finite
pattern `H` with a `NoCut` induced graph, one with the most arcs has at least three vertices: the
image of a cycle of `H` is such a set, with at least three arcs, and a set of at most two vertices
induces at most two arcs. -/
theorem exists_mostEdges_induce [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ S : Set V, 3 ≤ Nat.card S ∧ NoCut (H.induce S) ∧ MostEdges (H.induce S) H := by
  obtain ⟨l, hl, hc⟩ : ∃ l ≥ 3, cycleGraph l ⊑ H := by
    by_contra hno
    exact h (isAcyclic_iff_free_cycleGraph.2 fun n hn hc => hno ⟨n, hn, hc⟩)
  obtain ⟨e⟩ := hc
  have h0 : NoCut (H.induce (Set.range e)) := (noCut_cycleGraph l).induce_range e
  have hF := Set.toFinite {S : Set V | NoCut (H.induce S)}
  obtain ⟨S, hSF, hmax⟩ := hF.toFinset.exists_max_image
    (fun S => Nat.card (Arcs (H.induce S))) ⟨_, hF.mem_toFinset.2 h0⟩
  have hS : NoCut (H.induce S) := hF.mem_toFinset.1 hSF
  refine ⟨S, ?_, hS, fun S' hS' => hmax S' (hF.mem_toFinset.2 hS')⟩
  have hr : Nat.card (Set.range e) = l := by
    have hinj : Injective e := e.injective
    rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have : Nontrivial (Set.range e) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have h1 := card_le_card_arcs h0.has_neighbor
  have h2 := hmax _ (hF.mem_toFinset.2 h0)
  by_contra hlt
  have h3 := card_arcs_le_two (G := H.induce S) (by omega)
  omega

/-- **A block** (the interface `BlockIn` of section 3 of the plan): `B` has at least three
vertices, no cut, and a block copy in `H`. -/
def BlockIn (B : SimpleGraph I) (H : SimpleGraph V) : Prop :=
  3 ≤ Nat.card I ∧ NoCut B ∧ ∃ e : B.Copy H, IsBlock e

/-- **Some block of `H` has `b` vertices**, as a graph on `Fin b`. -/
def HasSize (H : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ B : SimpleGraph (Fin b), BlockIn B H

/-- `BlockIn` depends on the block only up to isomorphism. -/
theorem blockIn_congr {I' : Type} {B' : SimpleGraph I'} (φ : B ≃g B') :
    BlockIn B H ↔ BlockIn B' H := by
  unfold BlockIn
  rw [Nat.card_congr φ.toEquiv, noCut_congr φ]
  constructor
  · rintro ⟨h3, hn, e, he⟩
    exact ⟨h3, hn, e.comp φ.symm.toCopy, (isBlock_comp_iso φ e).2 he⟩
  · rintro ⟨h3, hn, e, he⟩
    refine ⟨h3, hn, e.comp φ.toCopy, ?_⟩
    exact (isBlock_congr fun i => by simp).1 ((isBlock_comp_iso φ.symm e).2 he)

/-- A `NoCut` graph on at least three vertices of maximum edge count is a block. -/
theorem blockIn_of_mostEdges (h3 : 3 ≤ Nat.card I) (hb : NoCut B) (ex : B ⊑ H)
    (hm : MostEdges B H) : BlockIn B H :=
  ⟨h3, hb, ex.some, fun S _ => hm S⟩

/-- A block has at least three vertices. -/
theorem HasSize.three_le {b : ℕ} (h : HasSize H b) : 3 ≤ b := by
  obtain ⟨_, h3, -⟩ := h
  simpa using h3

/-- **Reindexing a block over `Fin b`.** -/
theorem hasSize_of_blockIn (h : BlockIn B H) : HasSize H (Nat.card I) := by
  have := finite_of_three_le_card h.1
  exact ⟨_, (blockIn_congr (Iso.map (Finite.equivFin I) B)).1 h⟩

/-- **A block of maximum edge count**, over `Fin b`, of every finite pattern that is not a
forest. -/
theorem exists_blockIn_mostEdges [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B H ∧ MostEdges B H := by
  obtain ⟨S, h3, hn, hm⟩ := exists_mostEdges_induce h
  let φ := Iso.map (Finite.equivFin S) (H.induce S)
  exact ⟨Nat.card S, _, (blockIn_congr φ).1 ⟨h3, hn, Copy.induce H S, fun S' _ => hm S'⟩,
    (mostEdges_congr φ).1 hm⟩

/-- **A block contains a cycle**: a pattern with a block is not a forest. -/
theorem BlockIn.not_isAcyclic (h : BlockIn B H) : ¬ H.IsAcyclic := fun hac =>
  h.2.1.not_isAcyclic h.1 (hac.comap h.2.2.choose.toHom h.2.2.choose.injective)

/-- **A finite pattern has a block exactly when it is not a forest.** -/
theorem exists_hasSize_iff [Finite V] : (∃ b, HasSize H b) ↔ ¬ H.IsAcyclic :=
  ⟨fun ⟨_, _, h⟩ => h.not_isAcyclic, fun h =>
    let ⟨b, B, hB, _⟩ := exists_blockIn_mostEdges h
    ⟨b, B, hB⟩⟩

/-- **The least order of a block is attained** (by `Nat.find`). -/
theorem exists_min_hasSize [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ b, HasSize H b ∧ ∀ a, HasSize H a → b ≤ a := by
  classical
  have hex := exists_hasSize_iff.2 h
  exact ⟨Nat.find hex, Nat.find_spec hex, fun a ha => Nat.find_min' hex ha⟩

/-- **A block of minimum order**, over `Fin b`: no block of `H`, on any finite vertex type, has
fewer vertices. -/
theorem exists_min_blockIn [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B H ∧
      ∀ {I' : Type} (B' : SimpleGraph I'), BlockIn B' H → b ≤ Nat.card I' := by
  obtain ⟨b, ⟨B, hB⟩, hmin⟩ := exists_min_hasSize h
  exact ⟨b, B, hB, fun _ hB' => hmin _ (hasSize_of_blockIn hB')⟩

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
