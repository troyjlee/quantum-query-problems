import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# König's theorem for a finite bipartite relation

A finite bipartite graph is given here by its edge set `A : Finset (α × β)`, a finite relation
between the left vertices `α` and the right vertices `β` (neither type is assumed finite). A
**matching** (`IsMatching`) is a set of pairs with pairwise distinct first coordinates and
pairwise distinct second coordinates.

* `exists_matching_cover` (**König's theorem**): there are a matching `M ⊆ A` and a vertex cover
  `(K₁, K₂)` of `A` (every edge has its left end in `K₁` or its right end in `K₂`) with
  `|K₁| + |K₂| ≤ |M|`.
* `card_le_of_forall_matching_lt`: if `A` has no matching with `h` edges and every vertex meets at
  most `Δ` edges of `A`, then `|A| ≤ (h − 1)Δ`. By König, a matching `M` and a cover with
  `|K₁| + |K₂| ≤ |M| ≤ h − 1` exist, and each cover vertex accounts for at most `Δ` edges.

## Proof of König's theorem

The proof is Hall's theorem with deficiency. Let `X` be the set of left ends of edges of `A` and
`N(S)` the set of right neighbours of `S ⊆ X`. Choose `S* ⊆ X` maximising `|S| − |N(S)|`; the
maximum `k` is at least `0` (take `S = ∅`), and `|S| ≤ |N(S)| + k` for every `S ⊆ X`.

* **Cover.** `K₁ = X \ S*` and `K₂ = N(S*)` cover `A`, and `|K₁| + |K₂| = |X| − k`.
* **Matching.** Add `k` new right vertices `Fin k` adjacent to every vertex of `X`. Hall's
  condition holds for the augmented neighbourhoods (`|N(S)| + k ≥ |S|` for nonempty `S`), so
  Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective` gives an injective
  `f : X → β ⊕ Fin k` choosing a neighbour of every vertex. The pairs `(a, b)` with
  `f a = inl b` form a matching inside `A`, and at most `k` vertices of `X` are sent to the new
  vertices, so this matching has at least `|X| − k` edges (`exists_matching_of_deficiency`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- A matching of the bipartite relation: pairs with pairwise distinct first coordinates and
pairwise distinct second coordinates. -/
def IsMatching (M : Finset (α × β)) : Prop :=
  Set.InjOn Prod.fst (M : Set (α × β)) ∧ Set.InjOn Prod.snd (M : Set (α × β))

/-- A subset of a matching is a matching. -/
theorem IsMatching.subset {M M' : Finset (α × β)} (h : IsMatching M) (h' : M' ⊆ M) :
    IsMatching M' :=
  ⟨h.1.mono (coe_subset.2 h'), h.2.mono (coe_subset.2 h')⟩

/-- The right neighbours `N(S)` in `A` of a set `S` of left vertices. -/
private def nbhd (A : Finset (α × β)) (S : Finset α) : Finset β :=
  (A.filter fun e => e.1 ∈ S).image Prod.snd

/-- `b ∈ N(S)` iff some `a ∈ S` is joined to `b` in `A`. -/
private theorem mem_nbhd {A : Finset (α × β)} {S : Finset α} {b : β} :
    b ∈ nbhd A S ↔ ∃ a ∈ S, (a, b) ∈ A := by
  simp only [nbhd, mem_image, mem_filter]
  constructor
  · rintro ⟨e, ⟨he, ha⟩, rfl⟩
    exact ⟨e.1, ha, he⟩
  · rintro ⟨a, ha, hab⟩
    exact ⟨(a, b), ⟨hab, ha⟩, rfl⟩

/-- The empty set has no neighbours. -/
private theorem nbhd_empty (A : Finset (α × β)) : nbhd A ∅ = ∅ := by
  simp [nbhd]

/-- **Hall's theorem with deficiency `k`**: if every set `S` of left ends of edges of `A` has at
least `|S| − k` right neighbours, then `A` contains a matching with at least `|X| − k` edges,
where `X` is the set of left ends. -/
private theorem exists_matching_of_deficiency (A : Finset (α × β)) (k : ℕ)
    (hk : ∀ S ⊆ A.image Prod.fst, S.card ≤ (nbhd A S).card + k) :
    ∃ M ⊆ A, IsMatching M ∧ (A.image Prod.fst).card ≤ M.card + k := by
  classical
  set X := A.image Prod.fst
  let t : X → Finset (β ⊕ Fin k) := fun a => (nbhd A {a.1}).disjSum univ
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp
    set S := s.map (Function.Embedding.subtype (· ∈ X))
    have hSX : S ⊆ X := by
      intro a ha
      obtain ⟨a', -, rfl⟩ := mem_map.1 ha
      exact a'.2
    have hsub : (nbhd A S).disjSum (univ : Finset (Fin k)) ⊆ s.biUnion t := by
      intro x hx
      rw [mem_biUnion]
      rcases x with b | j
      · obtain ⟨a, ha, hab⟩ := mem_nbhd.1 (inl_mem_disjSum.1 hx)
        obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
        exact ⟨a', ha', inl_mem_disjSum.2 (mem_nbhd.2 ⟨a'.1, mem_singleton_self _, hab⟩)⟩
      · exact ⟨a₀, ha₀, inr_mem_disjSum.2 (mem_univ j)⟩
    calc s.card = S.card := (card_map _).symm
      _ ≤ (nbhd A S).card + k := hk S hSX
      _ = ((nbhd A S).disjSum (univ : Finset (Fin k))).card := by
          rw [card_disjSum, card_univ, Fintype.card_fin]
      _ ≤ (s.biUnion t).card := card_le_card hsub
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hfe : ∀ e ∈ A, e.1 ∈ X := fun e he => mem_image_of_mem _ he
  refine ⟨A.filter fun e => ∃ h : e.1 ∈ X, f ⟨e.1, h⟩ = Sum.inl e.2, filter_subset _ _, ?_, ?_⟩
  · constructor
    · rintro e he e' he' hee
      obtain ⟨-, h, hfe⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨-, h', hfe'⟩ := mem_filter.1 (mem_coe.1 he')
      have hsub : (⟨e.1, h⟩ : X) = ⟨e'.1, h'⟩ := Subtype.ext hee
      rw [hsub, hfe'] at hfe
      exact Prod.ext hee (Sum.inl_injective hfe).symm
    · rintro e he e' he' hee
      obtain ⟨-, h, hfe⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨-, h', hfe'⟩ := mem_filter.1 (mem_coe.1 he')
      have hsub : (⟨e.1, h⟩ : X) = ⟨e'.1, h'⟩ := hf (by rw [hfe, hfe', hee])
      exact Prod.ext (congrArg Subtype.val hsub) hee
  · set L := (univ : Finset X).filter fun a => ∃ b, f a = Sum.inl b
    set R := (univ : Finset X).filter fun a => ¬∃ b, f a = Sum.inl b
    have hLR : L.card + R.card = X.card := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
    have hR : R.card ≤ k := by
      have := card_le_card_of_injOn f (s := R) (t := (univ : Finset (Fin k)).map
        ⟨Sum.inr, Sum.inr_injective⟩) ?_ hf.injOn
      · simpa using this
      · intro a ha
        have hna : ¬∃ b, f a = Sum.inl b := (mem_filter.1 (mem_coe.1 ha)).2
        rcases hfa : f a with b | j
        · exact absurd ⟨b, hfa⟩ hna
        · exact mem_coe.2 (mem_map_of_mem _ (mem_univ j))
    have hL : L.card ≤ (A.filter fun e => ∃ h : e.1 ∈ X, f ⟨e.1, h⟩ = Sum.inl e.2).card := by
      rw [← card_map (Function.Embedding.subtype (· ∈ X))]
      refine card_le_card_of_surjOn Prod.fst ?_
      intro a ha
      obtain ⟨a', ha', rfl⟩ := mem_map.1 (mem_coe.1 ha)
      obtain ⟨b, hb⟩ := (mem_filter.1 ha').2
      have hab : (a'.1, b) ∈ A := by
        have := hft a'
        rw [hb, inl_mem_disjSum, mem_nbhd] at this
        obtain ⟨a'', ha'', hab⟩ := this
        rwa [mem_singleton.1 ha''] at hab
      exact ⟨(a'.1, b), mem_coe.2 (mem_filter.2 ⟨hab, a'.2, hb⟩), rfl⟩
    omega

/-- **König's theorem** for a finite bipartite graph given by its edge set `A ⊆ α × β`: there is
a matching `M ⊆ A` and a vertex cover `(K₁, K₂)` of `A` with `|K₁| + |K₂| ≤ |M|`. -/
theorem exists_matching_cover (A : Finset (α × β)) :
    ∃ M ⊆ A, IsMatching M ∧ ∃ (K₁ : Finset α) (K₂ : Finset β),
      (∀ e ∈ A, e.1 ∈ K₁ ∨ e.2 ∈ K₂) ∧ K₁.card + K₂.card ≤ M.card := by
  set X := A.image Prod.fst with hX
  obtain ⟨S, hS, hmax⟩ := exists_max_image X.powerset
    (fun S => (S.card : ℤ) - (nbhd A S).card) ⟨∅, empty_mem_powerset _⟩
  rw [mem_powerset] at hS
  have h0 := hmax ∅ (empty_mem_powerset _)
  simp only [nbhd_empty, card_empty] at h0
  obtain ⟨M, hMA, hM, hcard⟩ := exists_matching_of_deficiency A (S.card - (nbhd A S).card) (by
    intro T hT
    have := hmax T (mem_powerset.2 hT)
    omega)
  rw [← hX] at hcard
  refine ⟨M, hMA, hM, X \ S, nbhd A S, ?_, ?_⟩
  · intro e he
    by_cases h : e.1 ∈ S
    · exact Or.inr (mem_nbhd.2 ⟨e.1, h, he⟩)
    · exact Or.inl (mem_sdiff.2 ⟨mem_image_of_mem _ he, h⟩)
  · have := card_sdiff_add_card_eq_card hS
    have := card_le_card hS
    omega

/-- **A set of edges without an `h`-matching has at most `(h − 1)Δ` edges** when every vertex
meets at most `Δ` of them: by König, `h − 1` vertices cover it. -/
theorem card_le_of_forall_matching_lt (A : Finset (α × β)) {h Δ : ℕ}
    (hM : ∀ M ⊆ A, IsMatching M → M.card < h)
    (h₁ : ∀ a, (A.filter fun e => e.1 = a).card ≤ Δ)
    (h₂ : ∀ b, (A.filter fun e => e.2 = b).card ≤ Δ) :
    A.card ≤ (h - 1) * Δ := by
  obtain ⟨M, hMA, hM', K₁, K₂, hcov, hK⟩ := exists_matching_cover A
  have hlt := hM M hMA hM'
  have hsub : A ⊆ (K₁.biUnion fun a => A.filter fun e => e.1 = a) ∪
      (K₂.biUnion fun b => A.filter fun e => e.2 = b) := by
    intro e he
    rcases hcov e he with hc | hc
    · exact mem_union_left _ (mem_biUnion.2 ⟨e.1, hc, mem_filter.2 ⟨he, rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨e.2, hc, mem_filter.2 ⟨he, rfl⟩⟩)
  calc A.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ K₁.card * Δ + K₂.card * Δ :=
        add_le_add (card_biUnion_le_card_mul _ _ _ fun a _ => h₁ a)
          (card_biUnion_le_card_mul _ _ _ fun b _ => h₂ b)
    _ = (K₁.card + K₂.card) * Δ := (Nat.add_mul _ _ _).symm
    _ ≤ (h - 1) * Δ := Nat.mul_le_mul_right _ (by omega)

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
