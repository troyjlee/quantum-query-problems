import QuantumQueryProblems.FourCycle.Quadratic.Main
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Subgraph detection: the frozen statements and the basic facts about copies

Milestone S0 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`. The first part of this module is the
block of section 2.2 of the plan that concerns an arbitrary pattern `H`, frozen for the whole
subgraph track (the patterns themselves are in `Subgraph.Patterns`):

* `answer H G`: whether `G` contains a copy of `H` (Mathlib's `H ⊑ G`, an injective
  homomorphism; extra edges are allowed);
* `copies H G`: the copies of `H` in `G`, counted by their **image edge sets**, so the labellings
  that differ by an automorphism of `H` give one copy, and both orientations of an asymmetric
  bipartite pattern count;
* `PromisedCopies H a b`: the cross-edge bits `x` of a graph `bipGraph x` on the public parts
  `Fin a` and `Fin b`, with at most one copy of `H`;
* `support J` (the vertices met by an edge set), `InterpHyp H d` (the hypotheses of the
  interpolation theorem at degree `d`, with strict 2-balance) and `expo H d` (its exponent
  `1 + (1 − θ) d / (2(d + 2))` with `θ = (v − 2)/(m − 1)`).

The second part relates copies to labellings, the injective homomorphisms `labelings H G`:

* `answer_eq_true_iff_nonempty`: `answer H G = true` iff `copies H G` is nonempty;
* `card_fiber`: if `H` has no isolated vertex, each copy is the image of exactly `autCard H`
  labellings, where `autCard H` is the number of labellings of `H` in itself, that is, of
  automorphisms of `H` (`mem_labelings_self_iff`); hence
  `#labelings = #copies · autCard H` (`card_labelings_eq`), sums over labellings are `autCard H`
  times sums over copies (`sum_labelings_eq`), and for nonnegative weights a sum over copies is
  at most the sum over labellings, with no hypothesis on `H` (`sum_copies_le`);
* `copies_self`: `H` has exactly one copy in itself;
* copies under injective vertex maps (`copies_map`, `card_copies_map`, `answer_map`; these need
  `H` without isolated vertices, since an isolated vertex of `H` could otherwise be placed outside
  the range of the map) and under isomorphisms (`card_copies_iso`, `answer_iso`, with no
  hypothesis).
-/

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph

open Lower Plain

/-! ## The frozen definitions (section 2.2 of the plan) -/

/-- `G` contains a copy of `H` (extra edges allowed). -/
noncomputable def answer {V U : Type} (H : SimpleGraph V) (G : SimpleGraph U) : Bool := by
  classical exact decide (H ⊑ G)

/-- The copies of `H` in `G`, counted by image edge sets. -/
noncomputable def copies {V U : Type} [Fintype V] [Fintype U] (H : SimpleGraph V)
    (G : SimpleGraph U) : Finset (Finset (Sym2 U)) := by
  classical
  exact (Finset.univ.filter fun f : V ↪ U => ∀ u w, H.Adj u w → G.Adj (f u) (f w)).image
    fun f : V ↪ U => H.edgeFinset.image (Sym2.map f)

/-- Public bipartite inputs with at most one copy of `H`. -/
abbrev PromisedCopies {V : Type} [Fintype V] (H : SimpleGraph V) (a b : ℕ) : Type :=
  {x : Fin a × Fin b → Bool // (copies H (bipGraph x)).card ≤ 1}

/-- The endpoints of a set of edges. -/
def support {V : Type} [Fintype V] [DecidableEq V] (J : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun u => ∃ e ∈ J, u ∈ e

/-- The hypotheses of the notes' theorem (2) at degree `d`, with (1) as `strict2bal`. -/
structure InterpHyp {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) : Prop where
  connected : H.Connected
  two_le_degree : ∀ u, 2 ≤ H.degree u
  strict2bal : ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
    ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
      < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)
  one_le : 1 ≤ d
  acyclic : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic

/-- `r(H, d) = 1 + (1 − θ) d / (2(d + 2))` with `θ = (v − 2)/(m − 1)`. -/
noncomputable def expo {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) : ℝ :=
  1 + (1 - ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)) * d / (2 * (d + 2))

/-! ## Containment and the answer -/

/-- Containment as a labelling: an injective vertex map that sends edges to edges. -/
theorem isContained_iff_exists_labeling {V U : Type} {H : SimpleGraph V} {G : SimpleGraph U} :
    H ⊑ G ↔ ∃ f : V ↪ U, ∀ u w, H.Adj u w → G.Adj (f u) (f w) := by
  rw [SimpleGraph.isContained_iff_exists_le_comap]
  exact exists_congr fun f => ⟨fun h u w huw => h huw, fun h u w huw => h u w huw⟩

theorem answer_eq_true_iff {V U : Type} (H : SimpleGraph V) (G : SimpleGraph U) :
    answer H G = true ↔ H ⊑ G := by
  unfold answer
  simp

/-! ## Labellings -/

section Labelings

/-- The **labelled copies** of `H` in `G`: the injective vertex maps that send edges to edges. -/
noncomputable def labelings {V U : Type} [Fintype V] [Fintype U] (H : SimpleGraph V)
    (G : SimpleGraph U) : Finset (V ↪ U) := by
  classical
  exact Finset.univ.filter fun f : V ↪ U => ∀ u w, H.Adj u w → G.Adj (f u) (f w)

/-- The **edge set of the copy** given by a labelling `f`: the image of the edges of `H`. -/
noncomputable def copyOf {V U : Type} [Fintype V] (H : SimpleGraph V) (f : V ↪ U) :
    Finset (Sym2 U) := by
  classical
  exact H.edgeFinset.image (Sym2.map f)

/-- The **number of automorphisms** of `H`, counted as the labellings of `H` in itself: for a
finite graph these are exactly the automorphisms (`mem_labelings_self_iff`). -/
noncomputable def autCard {V : Type} [Fintype V] (H : SimpleGraph V) : ℕ :=
  (labelings H H).card

variable {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} {G : SimpleGraph U}

theorem mem_labelings {f : V ↪ U} :
    f ∈ labelings H G ↔ ∀ u w, H.Adj u w → G.Adj (f u) (f w) := by
  unfold labelings
  simp

omit [Fintype U] in
theorem mem_copyOf {f : V ↪ U} {e : Sym2 U} :
    e ∈ copyOf H f ↔ ∃ e' ∈ H.edgeSet, Sym2.map f e' = e := by
  unfold copyOf
  simp

omit [Fintype U] in
theorem copyOf_eq [DecidableEq U] [DecidableRel H.Adj] (f : V ↪ U) :
    copyOf H f = H.edgeFinset.image (Sym2.map f) := by
  ext e
  simp [mem_copyOf]

theorem mem_copies {C : Finset (Sym2 U)} :
    C ∈ copies H G ↔ ∃ f ∈ labelings H G, copyOf H f = C := by
  unfold copies labelings copyOf
  simp only [Finset.mem_image]

theorem copies_eq_image [DecidableEq U] : copies H G = (labelings H G).image (copyOf H) := by
  ext C
  rw [mem_copies, Finset.mem_image]

omit [Fintype U] in
theorem copyOf_mem_edge {f : V ↪ U} {u w : V} (h : H.Adj u w) : s(f u, f w) ∈ copyOf H f :=
  mem_copyOf.2 ⟨s(u, w), h, rfl⟩

/-- **The answer and the copies**: `G` contains `H` iff `H` has a copy in `G`. -/
theorem answer_eq_true_iff_nonempty : answer H G = true ↔ (copies H G).Nonempty := by
  rw [answer_eq_true_iff, isContained_iff_exists_labeling]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨copyOf H f, mem_copies.2 ⟨f, mem_labelings.2 hf, rfl⟩⟩
  · rintro ⟨C, hC⟩
    obtain ⟨f, hf, -⟩ := mem_copies.1 hC
    exact ⟨f, mem_labelings.1 hf⟩

theorem answer_eq_false_iff : answer H G = false ↔ copies H G = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, ← answer_eq_true_iff_nonempty]
  simp

/-- The identity is a labelling of `H` in itself. -/
theorem refl_mem_labelings : Function.Embedding.refl V ∈ labelings H H :=
  mem_labelings.2 fun _ _ h => h

/-- A labelling of `H` in itself maps the edge set of `H` onto itself. -/
theorem copyOf_self [DecidableRel H.Adj] {σ : V ↪ V}
    (hσ : σ ∈ labelings H H) : copyOf H σ = H.edgeFinset := by
  classical
  rw [copyOf_eq]
  refine Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    induction e' using Sym2.ind with
    | h u w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
      rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact mem_labelings.1 hσ u w he'
  · rw [Finset.card_image_of_injective _ (Sym2.map.injective σ.injective)]

/-- **The labellings of `H` in itself are its automorphisms**: they also reflect adjacency. -/
theorem mem_labelings_self_iff {σ : V ↪ V} :
    σ ∈ labelings H H ↔ ∀ u w, H.Adj u w ↔ H.Adj (σ u) (σ w) := by
  classical
  refine ⟨fun hσ u w => ⟨mem_labelings.1 hσ u w, fun h => ?_⟩,
    fun h => mem_labelings.2 fun u w => (h u w).1⟩
  have hmem : s(σ u, σ w) ∈ copyOf H σ := by
    rw [copyOf_self hσ, SimpleGraph.mem_edgeFinset]
    exact h
  obtain ⟨e', he', he⟩ := mem_copyOf.1 hmem
  rw [← Sym2.map_mk] at he
  rw [Sym2.map.injective σ.injective he] at he'
  exact he'

theorem autCard_pos : 0 < autCard H :=
  Finset.card_pos.2 ⟨_, refl_mem_labelings⟩

theorem autCard_le_factorial : autCard H ≤ (Fintype.card V).factorial := by
  classical
  calc autCard H ≤ Fintype.card (V ↪ V) := Finset.card_le_univ _
    _ = (Fintype.card V).factorial := by
      rw [Fintype.card_embedding_eq, Nat.descFactorial_self]

/-- **`H` has exactly one copy in itself**: its own edge set. -/
theorem copies_self [DecidableRel H.Adj] : copies H H = {H.edgeFinset} := by
  ext C
  rw [mem_copies, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact copyOf_self hσ
  · rintro rfl
    exact ⟨_, refl_mem_labelings, copyOf_self refl_mem_labelings⟩

theorem card_copies_self : (copies H H).card = 1 := by
  classical
  rw [copies_self, Finset.card_singleton]

omit [Fintype U] in
/-- Composing a labelling with an automorphism does not change the copy. -/
theorem copyOf_trans {σ : V ↪ V} (hσ : σ ∈ labelings H H) (f : V ↪ U) :
    copyOf H (σ.trans f) = copyOf H f := by
  classical
  have hσE : H.edgeFinset.image (Sym2.map σ) = H.edgeFinset := by
    rw [← copyOf_eq]
    exact copyOf_self hσ
  calc copyOf H (σ.trans f) = H.edgeFinset.image (Sym2.map (σ.trans f)) := copyOf_eq _
    _ = (H.edgeFinset.image (Sym2.map σ)).image (Sym2.map f) := by
      rw [Finset.image_image]
      congr 1
      funext e
      simp [Sym2.map_map]
    _ = H.edgeFinset.image (Sym2.map f) := by rw [hσE]
    _ = copyOf H f := (copyOf_eq f).symm

omit [Fintype U] in
/-- **Two labellings of the same copy differ by an automorphism**, when `H` has no isolated
vertex: every vertex of `H` lies on an edge, so its image is a vertex of the copy. -/
theorem exists_aut_of_copyOf_eq (hH : ∀ u, ∃ w, H.Adj u w) {f g : V ↪ U}
    (h : copyOf H g = copyOf H f) : ∃ σ ∈ labelings H H, σ.trans f = g := by
  have hr : ∀ u, ∃ a, f a = g u := fun u => by
    obtain ⟨w, huw⟩ := hH u
    have hmem : s(g u, g w) ∈ copyOf H f := h ▸ copyOf_mem_edge huw
    obtain ⟨e', -, he'⟩ := mem_copyOf.1 hmem
    obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 (he'.symm ▸ Sym2.mem_mk_left (g u) (g w))
    exact ⟨a, ha⟩
  choose σ hσ using hr
  have hinj : Function.Injective σ := fun u u' huu' =>
    g.injective ((hσ u).symm.trans ((congrArg f huu').trans (hσ u')))
  refine ⟨⟨σ, hinj⟩, mem_labelings.2 fun u w huw => ?_, ?_⟩
  · have hmem : s(g u, g w) ∈ copyOf H f := h ▸ copyOf_mem_edge huw
    obtain ⟨e', he', hmap⟩ := mem_copyOf.1 hmem
    rw [← hσ u, ← hσ w, ← Sym2.map_mk] at hmap
    rw [Sym2.map.injective f.injective hmap] at he'
    exact he'
  · ext u
    exact hσ u

/-- **Each copy has exactly `autCard H` labellings**, when `H` has no isolated vertex. -/
theorem card_fiber [DecidableEq U] (hH : ∀ u, ∃ w, H.Adj u w) {C : Finset (Sym2 U)}
    (hC : C ∈ copies H G) :
    ((labelings H G).filter fun f => copyOf H f = C).card = autCard H := by
  obtain ⟨f₀, hf₀, rfl⟩ := mem_copies.1 hC
  symm
  refine Finset.card_nbij (fun σ => σ.trans f₀) (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ h => ?_)
    (fun g hg => ?_)
  · rw [Finset.mem_coe] at hσ
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨mem_labelings.2 fun u w huw =>
      mem_labelings.1 hf₀ _ _ (mem_labelings.1 hσ u w huw), copyOf_trans hσ f₀⟩
  · ext u
    exact f₀.injective (DFunLike.congr_fun h u)
  · rw [Finset.mem_coe, Finset.mem_filter] at hg
    obtain ⟨σ, hσ, rfl⟩ := exists_aut_of_copyOf_eq hH hg.2
    exact ⟨σ, hσ, rfl⟩

/-- **Labellings and copies**: `#labelings H G = #copies H G · autCard H`, when `H` has no
isolated vertex. -/
theorem card_labelings_eq (hH : ∀ u, ∃ w, H.Adj u w) :
    (labelings H G).card = (copies H G).card * autCard H := by
  classical
  rw [Finset.card_eq_sum_card_image (copyOf H) (labelings H G), ← copies_eq_image,
    Finset.sum_congr rfl fun C hC => card_fiber hH hC, Finset.sum_const, smul_eq_mul]

/-- **Sums over labellings are `autCard H` times sums over copies**, when `H` has no isolated
vertex. -/
theorem sum_labelings_eq {M : Type} [AddCommMonoid M] (hH : ∀ u, ∃ w, H.Adj u w)
    (w : Finset (Sym2 U) → M) :
    ∑ f ∈ labelings H G, w (copyOf H f) = autCard H • ∑ C ∈ copies H G, w C := by
  classical
  rw [Finset.sum_comp, ← copies_eq_image, Finset.smul_sum]
  exact Finset.sum_congr rfl fun C hC => by rw [card_fiber hH hC]

/-- **A sum of nonnegative weights over the copies is at most the sum over the labellings**
(no hypothesis on `H`). -/
theorem sum_copies_le (w : Finset (Sym2 U) → ℝ) (hw : ∀ C ∈ copies H G, 0 ≤ w C) :
    ∑ C ∈ copies H G, w C ≤ ∑ f ∈ labelings H G, w (copyOf H f) := by
  classical
  rw [copies_eq_image] at hw ⊢
  exact Finset.sum_image_le_of_nonneg hw

theorem card_copies_le : (copies H G).card ≤ (labelings H G).card := by
  classical
  rw [copies_eq_image]
  exact Finset.card_image_le

end Labelings

/-! ## Copies under injective vertex maps -/

section Map

variable {V U U' : Type} {H : SimpleGraph V} {G : SimpleGraph U}

/-- A labelling into `G.map f` whose vertices all lie in the range of `f` comes from a labelling
into `G`. -/
private theorem factor_of_range {f : U ↪ U'} {g : V ↪ U'} (hr : ∀ u, ∃ a, f a = g u)
    (hg : ∀ u w, H.Adj u w → (G.map f).Adj (g u) (g w)) :
    ∃ g' : V ↪ U, (∀ u w, H.Adj u w → G.Adj (g' u) (g' w)) ∧ g'.trans f = g := by
  choose g' hg' using hr
  have hinj : Function.Injective g' := fun u u' huu' =>
    g.injective ((hg' u).symm.trans ((congrArg f huu').trans (hg' u')))
  refine ⟨⟨g', hinj⟩, fun u w huw => ?_, ?_⟩
  · have h := hg u w huw
    rw [← hg' u, ← hg' w, SimpleGraph.map_adj_apply] at h
    exact h
  · ext u
    exact hg' u

/-- If `H` has no isolated vertex, every labelling of `H` into `G.map f` has its vertices in the
range of `f`. -/
private theorem range_of_noIsolated (hH : ∀ u, ∃ w, H.Adj u w) {f : U ↪ U'} {g : V ↪ U'}
    (hg : ∀ u w, H.Adj u w → (G.map f).Adj (g u) (g w)) : ∀ u, ∃ a, f a = g u := fun u => by
  obtain ⟨w, huw⟩ := hH u
  obtain ⟨a, b, -, ha, -⟩ := (SimpleGraph.map_adj f G _ _).1 (hg u w huw)
  exact ⟨a, ha⟩

private theorem trans_adj {f : U ↪ U'} {g : V ↪ U} (hg : ∀ u w, H.Adj u w → G.Adj (g u) (g w)) :
    ∀ u w, H.Adj u w → (G.map f).Adj ((g.trans f) u) ((g.trans f) w) := fun u w huw => by
  simp only [Function.Embedding.trans_apply]
  exact SimpleGraph.map_adj_apply.2 (hg u w huw)

/-- **Containment under an injective vertex map**: if `H` has no isolated vertex, `G.map f`
contains `H` iff `G` does. -/
theorem isContained_map_iff (hH : ∀ u, ∃ w, H.Adj u w) (f : U ↪ U') :
    H ⊑ G.map f ↔ H ⊑ G := by
  rw [isContained_iff_exists_labeling, isContained_iff_exists_labeling]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨g', hg', -⟩ := factor_of_range (range_of_noIsolated hH hg) hg
    exact ⟨g', hg'⟩
  · rintro ⟨g, hg⟩
    exact ⟨g.trans f, trans_adj hg⟩

/-- **The answer under an injective vertex map**, for `H` without isolated vertices. -/
theorem answer_map (hH : ∀ u, ∃ w, H.Adj u w) (f : U ↪ U') :
    answer H (G.map f) = answer H G := by
  rw [Bool.eq_iff_iff, answer_eq_true_iff, answer_eq_true_iff, isContained_map_iff hH]

variable [Fintype V] [Fintype U] [Fintype U']

omit [Fintype U] [Fintype U'] in
theorem copyOf_trans_map (g : V ↪ U) (f : U ↪ U') :
    copyOf H (g.trans f) = (copyOf H g).map f.sym2Map := by
  ext e
  simp only [mem_copyOf, Finset.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact ⟨Sym2.map g e', ⟨e', he', rfl⟩, by simp [Sym2.map_map]⟩
  · rintro ⟨e'', ⟨e', he', rfl⟩, rfl⟩
    exact ⟨e', he', by simp [Sym2.map_map]⟩

private theorem copies_map_of_range [DecidableEq U']
    {f : U ↪ U'} (hr : ∀ g : V ↪ U', (∀ u w, H.Adj u w → (G.map f).Adj (g u) (g w)) →
      ∀ u, ∃ a, f a = g u) :
    copies H (G.map f) = (copies H G).image (Finset.map f.sym2Map) := by
  ext C
  rw [mem_copies, Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_labelings] at hg
    obtain ⟨g', hg', rfl⟩ := factor_of_range (hr g hg) hg
    exact ⟨copyOf H g', mem_copies.2 ⟨g', mem_labelings.2 hg', rfl⟩,
      (copyOf_trans_map g' f).symm⟩
  · rintro ⟨C', hC', rfl⟩
    obtain ⟨g', hg', rfl⟩ := mem_copies.1 hC'
    exact ⟨g'.trans f, mem_labelings.2 (trans_adj (mem_labelings.1 hg')), copyOf_trans_map g' f⟩

/-- **Copies under an injective vertex map**: if `H` has no isolated vertex, the copies of `H`
in `G.map f` are the images of the copies in `G`. -/
theorem copies_map [DecidableEq U'] (hH : ∀ u, ∃ w, H.Adj u w) (f : U ↪ U') :
    copies H (G.map f) = (copies H G).image (Finset.map f.sym2Map) :=
  copies_map_of_range fun _ hg => range_of_noIsolated hH hg

theorem card_copies_map (hH : ∀ u, ∃ w, H.Adj u w) (f : U ↪ U') :
    (copies H (G.map f)).card = (copies H G).card := by
  classical
  rw [copies_map hH f, Finset.card_image_of_injective _ (Finset.map_injective _)]

omit [Fintype V] [Fintype U] [Fintype U'] in
/-- An isomorphism is the map along its underlying embedding. -/
theorem map_iso_eq {G' : SimpleGraph U'} (e : G ≃g G') : G.map e.toEquiv.toEmbedding = G' := by
  ext u' v'
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨u, v, h, rfl, rfl⟩
    simpa using e.map_adj_iff.2 h
  · intro h
    exact ⟨e.symm u', e.symm v', by simpa using e.symm.map_adj_iff.2 h, by simp, by simp⟩

/-- **Copies are invariant under isomorphism** (no hypothesis on `H`). -/
theorem card_copies_iso {G' : SimpleGraph U'} (e : G ≃g G') :
    (copies H G').card = (copies H G).card := by
  classical
  rw [← map_iso_eq e, copies_map_of_range fun g _ u => ⟨e.symm (g u), by simp⟩,
    Finset.card_image_of_injective _ (Finset.map_injective _)]

omit [Fintype V] [Fintype U] [Fintype U'] in
/-- **The answer is invariant under isomorphism** (no hypothesis on `H`). -/
theorem answer_iso {G' : SimpleGraph U'} (e : G ≃g G') : answer H G' = answer H G := by
  rw [Bool.eq_iff_iff, answer_eq_true_iff, answer_eq_true_iff]
  exact (SimpleGraph.isContained_congr_right e).symm

end Map

end QuantumQueryProblems.FourCycle.Subgraph
