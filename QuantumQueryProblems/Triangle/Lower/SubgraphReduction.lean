import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# From triangles to a connected non-bipartite subgraph

Corollary 1.2 of Cornelissen–Gilani–Zhou bounds the detection of every fixed connected
non-bipartite graph `H` through a reduction from triangle detection, which they cite from
Gilani–Zhou [GZ26, Corollary 5.3] (built on two reductions of Dalirrooyfard and Vassilevska
Williams, one by random colour coding). Here the reduction is deterministic.

**The graph.** For `col : U → Fin 3` and a graph `G` on `V`, `triRed H col G` is the graph on
`U × V` in which `(h, u)` and `(h', v)` are adjacent when `hh'` is an edge of `H` and
* `u = v`, if `col h = col h'`;
* `uv` is an edge of `G`, otherwise.

**The reduction** (`exists_triangle_reduction`). For connected non-bipartite `H` there is a
`col` with `H ⊑ triRed H col G ↔ ¬ G.CliqueFree 3` for every graph `G`. The colouring is
`β ∘ r`, where `r : H → C` is a homomorphism onto a core `C` of `H` (`exists_minimal_retract`)
and `β` colours `C` so that three connected, pairwise adjacent sets of vertices get one colour
each (a `K₃` minor, `exists_k3_split`).
-/

namespace QuantumQueryProblems.Triangle.Lower

open scoped SimpleGraph

/-- **The reduction graph.** `(h, u)` and `(h', v)` are adjacent when `hh'` is an edge of `H` and
`u = v` (if `col h = col h'`) or `uv` is an edge of `G` (otherwise). -/
def triRed {U V : Type} (H : SimpleGraph U) (col : U → Fin 3) (G : SimpleGraph V) :
    SimpleGraph (U × V) where
  Adj p q := H.Adj p.1 q.1 ∧ (if col p.1 = col q.1 then p.2 = q.2 else G.Adj p.2 q.2)
  symm := ⟨by
    rintro p q ⟨h, h'⟩
    refine ⟨h.symm, ?_⟩
    by_cases hc : col p.1 = col q.1
    · simp only [hc, ↓reduceIte] at h' ⊢
      exact h'.symm
    · simp only [hc, Ne.symm hc, ↓reduceIte] at h' ⊢
      exact h'.symm⟩
  loopless := ⟨fun _ h => H.irrefl h.1⟩

lemma triRed_adj {U V : Type} (H : SimpleGraph U) (col : U → Fin 3) (G : SimpleGraph V)
    (p q : U × V) : (triRed H col G).Adj p q ↔
      H.Adj p.1 q.1 ∧ (if col p.1 = col q.1 then p.2 = q.2 else G.Adj p.2 q.2) := Iff.rfl

/-! ## Three connected, pairwise adjacent classes -/

section Split

variable {S : Type} (C : SimpleGraph S)

/-- In a connected graph, a vertex `s ≠ z` has a neighbour one step closer to `z`. -/
private lemma exists_adj_dist_succ (hC : C.Connected) {s z : S} (hne : s ≠ z) :
    ∃ y, C.Adj s y ∧ C.dist y z + 1 = C.dist s z := by
  obtain ⟨p, hp⟩ := hC.exists_walk_length_eq_dist s z
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ y _ h q =>
    refine ⟨y, h, le_antisymm ?_ ?_⟩
    · have := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
    · have := hC.dist_triangle (u := s) (v := y) (w := z)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at this
      omega

/-- **Constancy along geodesics.** If `χ` agrees across every edge whose ends have the same
colour, and every vertex `s ≠ x` on a geodesic from `x` to `z` has colour `c`, then `χ` takes
the value `χ z` on all of them. -/
private lemma const_on_geodesic (hC : C.Connected) {V : Type} (β : S → Fin 3) (χ : S → V)
    (hχ : ∀ s s', C.Adj s s' → β s = β s' → χ s = χ s') (x z : S) (c : Fin 3)
    (hβ : ∀ s, s ≠ x → C.dist x s + C.dist s z = C.dist x z → β s = c) :
    ∀ s, s ≠ x → C.dist x s + C.dist s z = C.dist x z → χ s = χ z := by
  suffices h : ∀ m s, C.dist s z = m → s ≠ x → C.dist x s + C.dist s z = C.dist x z →
      χ s = χ z from fun s => h _ s rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hm hsx hs
    by_cases hsz : s = z
    · rw [hsz]
    obtain ⟨y, hsy, hy⟩ := exists_adj_dist_succ C hC hsz
    have hyx : y ≠ x := by
      rintro rfl
      omega
    have h1 : C.dist x y ≤ C.dist x s + 1 := by
      have := hC.dist_triangle (u := x) (v := s) (w := y)
      rwa [SimpleGraph.dist_eq_one_iff_adj.mpr hsy] at this
    have h2 : C.dist x z ≤ C.dist x y + C.dist y z := hC.dist_triangle
    have hyg : C.dist x y + C.dist y z = C.dist x z := by omega
    rw [hχ s y hsy ((hβ s hsx hs).trans (hβ y hyx hyg).symm)]
    exact ih (C.dist y z) (by omega) y rfl hyx hyg

/-- **A `K₃` minor.** A connected non-bipartite graph has a colouring `β` by `Fin 3` such that,
for every graph `G`, a map `χ` into `G` that is constant across edges with ends of equal colour
and sends edges with ends of different colours to edges of `G` forces a triangle in `G`.

Take `x, u, v` with `uv` an edge and `d(x,u) = d(x,v) = k`, `k` least (such a triple exists, or
the parity of the distance from a vertex would be a 2-colouring). Colour `x` with `0`, the other
vertices on geodesics from `x` to `u` with `1`, and the rest with `2`. By minimality of `k`, no
vertex other than `x` is on geodesics to both `u` and `v`, so the vertices other than `x` on
geodesics to `v` have colour `2`. Then `χ` is constant on each geodesic set, and the edges from
`x` to its neighbours towards `u` and `v`, and the edge `uv`, give a triangle. -/
theorem exists_k3_split (hC : C.Connected) (hb : ¬ C.Colorable 2) :
    ∃ β : S → Fin 3, ∀ {V : Type} (G : SimpleGraph V) (χ : S → V),
      (∀ s s', C.Adj s s' → β s = β s' → χ s = χ s') →
      (∀ s s', C.Adj s s' → β s ≠ β s' → G.Adj (χ s) (χ s')) → ¬ G.CliqueFree 3 := by
  classical
  have hex : ∃ k, ∃ x u v, C.Adj u v ∧ C.dist x u = k ∧ C.dist x v = k := by
    by_contra hno
    push Not at hno
    obtain ⟨x⟩ := hC.nonempty
    refine hb ⟨SimpleGraph.Coloring.mk
      (fun s => (⟨C.dist x s % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)) fun {s s'} h => ?_⟩
    have hne := hno (C.dist x s) x s s' h rfl
    have hd := h.diff_dist_adj (u := x)
    simp only [Ne, Fin.ext_iff]
    omega
  have hmin : ∀ m < Nat.find hex, ¬ ∃ x u v, C.Adj u v ∧ C.dist x u = m ∧ C.dist x v = m :=
    fun m hm => Nat.find_min hex hm
  obtain ⟨x, u, v, huv, hu, hv⟩ := Nat.find_spec hex
  generalize Nat.find hex = k at hu hv hmin
  have hxu : x ≠ u := by
    rintro rfl
    rw [SimpleGraph.dist_self] at hu
    rw [← hu, hC.dist_eq_zero_iff] at hv
    exact huv.ne hv
  have hxv : x ≠ v := by
    rintro rfl
    rw [SimpleGraph.dist_self] at hv
    rw [← hv, hC.dist_eq_zero_iff] at hu
    exact huv.ne hu.symm
  -- no vertex other than `x` is on geodesics to both `u` and `v`
  have hdisj : ∀ s, s ≠ x → C.dist x s + C.dist s u = k → C.dist x s + C.dist s v = k →
      False := by
    intro s hsx h1 h2
    have := hC.pos_dist_of_ne hsx.symm
    exact hmin (C.dist s u) (by omega) ⟨s, u, v, huv, rfl, by omega⟩
  set β : S → Fin 3 := fun s => if s = x then 0 else if C.dist x s + C.dist s u = k then 1 else 2
    with hβ
  have hβ1 : ∀ s, s ≠ x → C.dist x s + C.dist s u = C.dist x u → β s = 1 := by
    intro s hsx hs
    simp [hβ, hsx, hs, hu]
  have hβ2 : ∀ s, s ≠ x → C.dist x s + C.dist s v = C.dist x v → β s = 2 := by
    intro s hsx hs
    rw [hv] at hs
    have : ¬ C.dist x s + C.dist s u = k := fun h => hdisj s hsx h hs
    simp [hβ, hsx, this]
  refine ⟨β, fun {V} G χ hsame hdiff => ?_⟩
  have hcu := const_on_geodesic C hC β χ hsame x u 1 hβ1
  have hcv := const_on_geodesic C hC β χ hsame x v 2 hβ2
  obtain ⟨y1, hxy1, hy1⟩ := exists_adj_dist_succ C hC hxu
  obtain ⟨y2, hxy2, hy2⟩ := exists_adj_dist_succ C hC hxv
  have hd1 : C.dist x y1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy1
  have hd2 : C.dist x y2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy2
  have hg1 : C.dist x y1 + C.dist y1 u = C.dist x u := by omega
  have hg2 : C.dist x y2 + C.dist y2 v = C.dist x v := by omega
  have hβx : β x = 0 := by simp [hβ]
  have hβu : β u = 1 := hβ1 u hxu.symm (by simp)
  have hβv : β v = 2 := hβ2 v hxv.symm (by simp)
  have h01 : G.Adj (χ x) (χ u) := by
    rw [← hcu y1 hxy1.ne.symm hg1]
    exact hdiff x y1 hxy1 (by rw [hβx, hβ1 y1 hxy1.ne.symm hg1]; decide)
  have h02 : G.Adj (χ x) (χ v) := by
    rw [← hcv y2 hxy2.ne.symm hg2]
    exact hdiff x y2 hxy2 (by rw [hβx, hβ2 y2 hxy2.ne.symm hg2]; decide)
  have h12 : G.Adj (χ u) (χ v) := hdiff u v huv (by rw [hβu, hβv]; decide)
  exact fun hfree => hfree {χ x, χ u, χ v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h01, h02, h12⟩)

end Split

/-! ## A minimal retract -/

section Core

variable {U : Type} [Fintype U] (H : SimpleGraph U)

/-- **A minimal retract** (a core of `H`): a set `S` of vertices with a homomorphism from `H`
onto the induced subgraph on `S`, such that no proper subset of `S` has one. -/
private lemma exists_minimal_retract : ∃ S : Finset U, Nonempty (H →g H.induce (S : Set U)) ∧
    ∀ T : Finset U, T ⊂ S → IsEmpty (H →g H.induce (T : Set U)) := by
  obtain ⟨S, hS, hmin⟩ := wellFounded_lt.has_min
    {S : Finset U | Nonempty (H →g H.induce (S : Set U))}
    ⟨Finset.univ, ⟨⟨fun h => ⟨h, Finset.mem_coe.mpr (Finset.mem_univ h)⟩, fun hab => hab⟩⟩⟩
  exact ⟨S, hS, fun T hT => not_nonempty_iff.mp fun hne => hmin T hne hT⟩

/-- **Every endomorphism of a minimal retract is injective**: otherwise its image is a smaller
set onto which `H` retracts. -/
private lemma injective_of_minimal {S : Finset U} (r : H →g H.induce (S : Set U))
    (hmin : ∀ T : Finset U, T ⊂ S → IsEmpty (H →g H.induce (T : Set U)))
    (g : H.induce (S : Set U) →g H.induce (S : Set U)) : Function.Injective g := by
  classical
  by_contra hg
  have hns : ¬ Function.Surjective g := fun hs => hg (Finite.injective_iff_surjective.mpr hs)
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨s0, hs0⟩ := hns
  let T : Finset U := S.filter fun y => ∃ s, (g s : U) = y
  have hTS : T ⊂ S := by
    refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨s0, s0.2, ?_⟩
    intro hmem
    obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hmem).2
    exact hs0 s (Subtype.ext hs)
  refine (hmin T hTS).false ⟨fun h => ⟨g (r h), ?_⟩, fun {a b} hab => ?_⟩
  · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(g (r h)).2, r h, rfl⟩)
  · exact g.map_rel (r.map_rel hab)

/-- The iterates of an endomorphism are endomorphisms. -/
private lemma iterate_adj {S : Type} {C : SimpleGraph S} (f : C →g C) (m : ℕ) {a b : S}
    (h : C.Adj a b) : C.Adj (f^[m] a) (f^[m] b) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact f.map_rel ih

end Core

/-- **The deterministic reduction.** For a connected non-bipartite graph `H` on a finite type,
some `col : U → Fin 3` makes `triRed H col G` contain `H` exactly when `G` contains a triangle,
for every graph `G` on every type.

The colouring is `β ∘ r`, with `r : H → C` a homomorphism onto a minimal retract `C` and `β` the
colouring of `exists_k3_split` on `C`, which is connected and non-bipartite because `r` is onto
and `H` is. A triangle `w₀w₁w₂` of `G` gives the copy `h ↦ (h, w_{col h})`. Conversely, for a
copy `ψ`, the endomorphism `σ = r ∘ fst ∘ ψ` of `C` is a bijection, so it has an iterate `τ`
with `σ ∘ τ = id`, and `s ↦ snd (ψ (τ s))` satisfies the hypotheses of `exists_k3_split`. -/
theorem exists_triangle_reduction {U : Type} [Finite U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) :
    ∃ col : U → Fin 3, ∀ (V : Type) (G : SimpleGraph V),
      (H ⊑ triRed H col G ↔ ¬ G.CliqueFree 3) := by
  classical
  cases nonempty_fintype U
  obtain ⟨S, ⟨r⟩, hmin⟩ := exists_minimal_retract H
  have hinj := injective_of_minimal H r hmin
  let incl : H.induce (S : Set U) →g H := (SimpleGraph.Embedding.induce (G := H) (S : Set U)).toHom
  have hsurj : Function.Surjective r := fun s =>
    let ⟨s', hs'⟩ := Finite.injective_iff_surjective.mp (hinj (r.comp incl)) s
    ⟨_, hs'⟩
  obtain ⟨β, hβ⟩ := exists_k3_split (H.induce (S : Set U)) (hconn.map r hsurj)
    fun h => hbip (h.of_hom r)
  refine ⟨fun h => β (r h), fun V G => ⟨fun ⟨ψ⟩ => ?_, fun hG => ?_⟩⟩
  · -- a copy of `H` gives a triangle
    let fst : triRed H (fun h => β (r h)) G →g H := ⟨Prod.fst, fun h => h.1⟩
    let σ : H.induce (S : Set U) →g H.induce (S : Set U) := r.comp (fst.comp (ψ.toHom.comp incl))
    have hσ := hinj σ
    let e : Equiv.Perm (S : Set U) :=
      Equiv.ofBijective σ ⟨hσ, Finite.injective_iff_surjective.mp hσ⟩
    have hn := orderOf_pos e
    have hid : (⇑σ)^[orderOf e] = id := by
      rw [show (⇑σ) = ⇑e from rfl, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one]
    have hστ : ∀ s, σ ((⇑σ)^[orderOf e - 1] s) = s := fun s => by
      have h1 : orderOf e - 1 + 1 = orderOf e := Nat.sub_add_cancel hn
      calc σ ((⇑σ)^[orderOf e - 1] s) = (⇑σ)^[orderOf e - 1 + 1] s :=
            (Function.iterate_succ_apply' _ _ _).symm
        _ = s := by rw [h1, hid, id]
    have hcol : ∀ s, β (r (ψ ((⇑σ)^[orderOf e - 1] s : U)).1) = β s := fun s => by
      rw [show r (ψ ((⇑σ)^[orderOf e - 1] s : U)).1 = σ ((⇑σ)^[orderOf e - 1] s) from rfl,
        hστ]
    have hadj : ∀ s s', (H.induce (S : Set U)).Adj s s' →
        H.Adj (ψ ((⇑σ)^[orderOf e - 1] s : U)).1 (ψ ((⇑σ)^[orderOf e - 1] s' : U)).1 ∧
        (if β s = β s' then (ψ ((⇑σ)^[orderOf e - 1] s : U)).2 = (ψ ((⇑σ)^[orderOf e - 1] s' : U)).2
          else G.Adj (ψ ((⇑σ)^[orderOf e - 1] s : U)).2
            (ψ ((⇑σ)^[orderOf e - 1] s' : U)).2) := fun s s' h => by
      have h2 : (triRed H (fun h => β (r h)) G).Adj (ψ ((⇑σ)^[orderOf e - 1] s : U))
          (ψ ((⇑σ)^[orderOf e - 1] s' : U)) := ψ.toHom.map_rel (iterate_adj σ (orderOf e - 1) h)
      rw [triRed_adj] at h2
      simp only [hcol] at h2
      exact h2
    refine hβ G (fun s => (ψ ((⇑σ)^[orderOf e - 1] s : U)).2)
      (fun s s' h hb => ?_) (fun s s' h hb => ?_)
    · simpa [hb] using (hadj s s' h).2
    · simpa [hb] using (hadj s s' h).2
  · -- a triangle of `G` gives a copy of `H`
    rw [SimpleGraph.CliqueFree] at hG
    push Not at hG
    obtain ⟨t, ht⟩ := hG
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
    let w : Fin 3 → V := ![a, b, c]
    have hw : ∀ i j, i ≠ j → G.Adj (w i) (w j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | exact hab | exact hac | exact hbc | exact hab.symm | exact hac.symm | exact hbc.symm
    refine ⟨⟨⟨fun h => (h, w (β (r h))), fun {x y} hxy => ?_⟩, fun x y hxy => ?_⟩⟩
    · rw [triRed_adj]
      refine ⟨hxy, ?_⟩
      by_cases hc : β (r x) = β (r y)
      · simp [hc]
      · simpa [hc] using hw _ _ hc
    · simpa using congrArg Prod.fst hxy

end QuantumQueryProblems.Triangle.Lower
