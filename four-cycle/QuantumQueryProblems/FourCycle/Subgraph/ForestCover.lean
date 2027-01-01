import QuantumQueryProblems.FourCycle.Subgraph.SmoothingD

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: labelled forest families for degree `d`

Milestone S8 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 6, "S8. The degree-`d`
bound, `C₆`, Heawood and the general theorem"), first part: the forest families of the notes
(`subgraph-interpolation.tex`, p. 8, "Counting the forest families") as `ForestFamily`s of
`Subgraph.Forests`, the coverage of the copies of a queried slot by them, and their number. This
is the degree-`d` counterpart of the labelled pair families of `Subgraph.Families` (S4), which
it does not change.

**Roles.** A role is a list `ρ = [(p_s, c_s), …, (p_1, c_1)]` of oriented edges of the pattern,
newest first, aligned with the slot lists of `Subgraph.Forests` (`L = [i_s, …, i_1]`). It is
*valid* for a pin set `P` (`RoleValid H P ρ`) if each `(p, c)` is an edge of `H` whose child `c`
is outside `P` and is not a vertex of any earlier edge (`roleVerts`). So the children are
distinct and outside `P`, the edges are distinct (`RoleValid.nodup_edges`), and every parent is
either an earlier child or a vertex that is no child of the role: a pin, or a root outside the
pins, which may itself be a vertex of the role (for `C₆` with pins `{0, 1}`, the role `[(2, 3)]`
has the parent `2`). The assignment `σ` fixes the labels of the parents of the second sort.

**The labelled family** (`roleFamily`). For a slot `e`, a role `ρ` valid for `P`, an assignment
`σ : V → W` and a length `s`, the members are the pairs `(C, L)` of a copy and an admissible list
avoiding `e` for which a labelling `f` of `H` in the host agrees with `σ` off the children of `ρ`,
has copy `C`, and sends the edges of `ρ` to the slots of `L` in order (`SlotRel`). The parent map
(`rolePar`) and the recovered labelling (`roleImg`) are computed from `σ` and the slots chosen so
far: the image of a child is the other endpoint of its slot from the image of its parent. Hence
the admissibility of `L` and the injectivity of `(C, L) ↦ L` (`roleImg_spec`).

**Rooting a forest** (`exists_role`). A set `A₀` of `s` edges of `H` from which one can peel off a
leaf outside `P` at every stage is the edge set of a valid role of length `s`. Leaves come from a
longest path in an acyclic graph (`exists_two_leaves`): both of its ends are leaves. For the
first kind the pins are the endpoints `x, y` of the edge of `H` sent to the query, and
`A₀ ∪ {xy}` is acyclic, so the two leaves cannot both be pins (they would be joined in `A₀`); for
the second kind the pin is one vertex (`leaf_pair`, `leaf_single`).

**Coverage** (`cover_forestA`, `cover_forestB`). For every pattern whose edge sets of at most
`s + 1` edges are acyclic (the girth condition of `InterpHyp H d` for `s ≤ d`), every set `S` of
`s` slots other than `e` of a copy through `e` is `L.toFinset` for a member `(C, L)` of a family
of the first kind (pins the endpoints of an edge of `H`), and every set of `s` slots of a copy not
through `e` that meets an endpoint of `e` is so covered by a family of the second kind (pins one
vertex). The second endpoint of `e` may also be a vertex of the copy; such a copy is then covered
from either endpoint, which only makes the class sums weaker.

**Counting** (`card_forestIdx_le`). With `v = |V(H)|`, there are at most `v^{2s}` roles of length
`s`, so at most `v^{2s} v² 2^{s+2} |W|^{v−s−2}` families of the first kind and
`v^{2s} v 2^{s+1} |W|^{v−s−1}` of the second (`card_forestIdxA_le`, `card_forestIdxB_le`): the
values of `σ` at the pins and the children are restricted to the endpoints of `e` (the children's
values are ignored by the family), the others are free.

**Summing over the covers** (`sum_coverForest_le`): each member covers one set of one copy, so
for nonnegative terms a sum over the copies of a class and their `s`-sets is at most the sum over
the members of all families of its kind.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open Finset
open scoped SimpleGraph

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-! ## Leaves of an acyclic graph -/

section Leaves

/-- **Two leaves**: a finite acyclic graph with an edge has two distinct vertices, joined by a
path, each with exactly one neighbour (the two ends of a longest path, as in Mathlib's
`IsTree.exists_ne_and_degree_eq_one`). -/
theorem exists_two_leaves {G : SimpleGraph V} (hG : G.IsAcyclic) {a b : V} (hab : G.Adj a b) :
    ∃ u w, u ≠ w ∧ G.Reachable u w ∧ (∃! x, G.Adj u x) ∧ ∃! x, G.Adj w x := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, w, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hnil : ¬ p.Nil := by
    intro h
    have h1 := hmax a b (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)
      (by simp [hab.ne])
    rw [SimpleGraph.Walk.length_eq_zero_iff.mpr h] at h1
    simp at h1
  refine ⟨u, w, hp.nil_iff_eq.not.mp hnil, ⟨p⟩, ?_, ?_⟩
  · refine ⟨_, p.adj_snd hnil, fun x hadj => ?_⟩
    apply hG.eq_snd_of_adj_start hp hadj
    have : ¬ (p.cons hadj.symm).IsPath := by
      intro h
      have := hmax _ _ _ h
      simp at this
    grind [hp.cons]
  · refine ⟨_, p.adj_penultimate hnil |>.symm, fun x hadj => ?_⟩
    apply hG.eq_penultimate_of_adj_end hp hadj
    have : ¬ (p.concat hadj).IsPath := by
      intro h
      have := hmax _ _ _ h
      simp at this
    grind [hp.concat]

/-- `c` is a **leaf** of the edge set `J`: it lies in exactly one edge of `J`, `s(p, c)`. -/
def IsLeafOf (J : Finset (Sym2 V)) (c : V) : Prop :=
  ∃ p, s(p, c) ∈ J ∧ ∀ α ∈ J, c ∈ α → α = s(p, c)

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- A vertex with a unique neighbour in the graph of a set of edges of `H` is a leaf. -/
private lemma isLeafOf_of_existsUnique {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) {c : V}
    (h : ∃! x, (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).Adj c x) : IsLeafOf J c := by
  obtain ⟨p, hp, huniq⟩ := h
  rw [SimpleGraph.fromEdgeSet_adj] at hp
  refine ⟨p, by rw [Sym2.eq_swap]; exact hp.1, fun α hα hcα => ?_⟩
  have hαd : ¬ α.IsDiag := by
    have := hJ hα
    rw [SimpleGraph.mem_edgeFinset] at this
    exact H.not_isDiag_of_mem_edgeSet this
  have hspec := Sym2.other_spec hcα
  have hx := huniq (Sym2.Mem.other hcα) (by
    change (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).Adj c (Sym2.Mem.other hcα)
    rw [SimpleGraph.fromEdgeSet_adj, hspec]
    refine ⟨hα, fun h => hαd ?_⟩
    rw [← hspec, Sym2.mk_isDiag_iff]
    exact h)
  rw [← hspec, hx, Sym2.eq_swap]

/-- A nonempty set of edges of `H` spans an edge of its graph. -/
private lemma exists_adj_of_nonempty {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    (hne : J.Nonempty) : ∃ a b, (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).Adj a b := by
  obtain ⟨α, hα⟩ := hne
  have hαH := hJ hα
  rw [SimpleGraph.mem_edgeFinset] at hαH
  induction α using Sym2.ind with
  | h a b => exact ⟨a, b, (SimpleGraph.fromEdgeSet_adj _).2 ⟨hα, (H.mem_edgeSet.1 hαH).ne⟩⟩

/-- **A leaf outside one pin**: a nonempty acyclic set of edges of `H` has a leaf other than `z`. -/
theorem leaf_single {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    (hac : (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic) (hne : J.Nonempty) (z : V) :
    ∃ c ∉ ({z} : Finset V), IsLeafOf J c := by
  obtain ⟨a, b, hab⟩ := exists_adj_of_nonempty hJ hne
  obtain ⟨u, w, huw, -, hu, hw⟩ := exists_two_leaves hac hab
  by_cases huz : u = z
  · refine ⟨w, ?_, isLeafOf_of_existsUnique hJ hw⟩
    rw [mem_singleton]
    exact fun h => huw (huz.trans h.symm)
  · exact ⟨u, by rwa [mem_singleton], isLeafOf_of_existsUnique hJ hu⟩

/-- **A leaf outside two pins**: if `J` is a nonempty set of edges of `H` avoiding `s(x, y)`,
`x ≠ y`, and `J ∪ {xy}` is acyclic, then `J` has a leaf other than `x` and `y` (two leaves equal
to `x` and `y` would join them in `J`, closing a cycle with `xy`). -/
theorem leaf_pair {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) {x y : V} (hxy : x ≠ y)
    (hJxy : s(x, y) ∉ J)
    (hac : (SimpleGraph.fromEdgeSet
      ((insert s(x, y) J : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic)
    (hne : J.Nonempty) : ∃ c ∉ ({x, y} : Finset V), IsLeafOf J c := by
  set G := SimpleGraph.fromEdgeSet (J : Set (Sym2 V)) with hG
  have hsup : G ⊔ SimpleGraph.edge x y
      = SimpleGraph.fromEdgeSet ((insert s(x, y) J : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rw [hG, SimpleGraph.edge, ← SimpleGraph.fromEdgeSet_union, coe_insert, Set.union_comm,
      Set.insert_eq]
  have hac' : (G ⊔ SimpleGraph.edge x y).IsAcyclic := hsup ▸ hac
  have hacG : G.IsAcyclic := hac'.anti le_sup_left
  have hreach : ¬ G.Reachable x y := by
    intro h
    rcases (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.1 hac').2 h with h | h
    · exact hxy h
    · exact hJxy ((SimpleGraph.fromEdgeSet_adj _).1 h).1
  obtain ⟨a, b, hab⟩ := exists_adj_of_nonempty hJ hne
  obtain ⟨u, w, huw, huwr, hu, hw⟩ := exists_two_leaves hacG hab
  by_cases hu' : u ∈ ({x, y} : Finset V)
  · by_cases hw' : w ∈ ({x, y} : Finset V)
    · exfalso
      simp only [mem_insert, mem_singleton] at hu' hw'
      rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl
      · exact huw rfl
      · exact hreach huwr
      · exact hreach huwr.symm
      · exact huw rfl
    · exact ⟨w, hw', isLeafOf_of_existsUnique hJ hw⟩
  · exact ⟨u, hu', isLeafOf_of_existsUnique hJ hu⟩

end Leaves

/-! ## Roles -/

section Roles

/-- The **vertices of a role**: all endpoints of its oriented edges. -/
def roleVerts : List (V × V) → Finset V
  | [] => ∅
  | pc :: ρ => insert pc.1 (insert pc.2 (roleVerts ρ))

/-- The **edges of a role**, as unordered pairs. -/
def roleEdges (ρ : List (V × V)) : List (Sym2 V) := ρ.map fun pc => s(pc.1, pc.2)

variable (H : SimpleGraph V)

/-- **A valid role** for the pin set `P` (newest edge first): every `(p, c)` is an edge of `H`
whose child `c` is outside `P` and is not a vertex of any earlier edge. -/
def RoleValid (P : Finset V) : List (V × V) → Prop
  | [] => True
  | pc :: ρ => H.Adj pc.1 pc.2 ∧ pc.2 ∉ P ∧ pc.2 ∉ roleVerts ρ ∧ RoleValid P ρ

/-- Validity of a role is decidable. -/
instance RoleValid.instDecidable [DecidableRel H.Adj] (P : Finset V) :
    ∀ ρ : List (V × V), Decidable (RoleValid H P ρ)
  | [] => isTrue trivial
  | _ :: ρ =>
    haveI := RoleValid.instDecidable P ρ
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

variable {H}

theorem roleVerts_cons (pc : V × V) (ρ : List (V × V)) :
    roleVerts (pc :: ρ) = insert pc.1 (insert pc.2 (roleVerts ρ)) := rfl

theorem RoleValid.cons_iff {P : Finset V} {pc : V × V} {ρ : List (V × V)} :
    RoleValid H P (pc :: ρ) ↔ H.Adj pc.1 pc.2 ∧ pc.2 ∉ P ∧ pc.2 ∉ roleVerts ρ ∧ RoleValid H P ρ :=
  Iff.rfl

/-- Both endpoints of an edge of a role are vertices of the role. -/
theorem mem_roleVerts_of_mem {ρ : List (V × V)} {pc : V × V} (h : pc ∈ ρ) :
    pc.1 ∈ roleVerts ρ ∧ pc.2 ∈ roleVerts ρ := by
  induction ρ with
  | nil => simp at h
  | cons pc' ρ ih =>
    rw [roleVerts_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨mem_insert_of_mem (mem_insert_of_mem h1), mem_insert_of_mem (mem_insert_of_mem h2)⟩

/-- A vertex of a role is an endpoint of one of its edges. -/
theorem exists_of_mem_roleVerts {ρ : List (V × V)} {a : V} (h : a ∈ roleVerts ρ) :
    ∃ pc ∈ ρ, a = pc.1 ∨ a = pc.2 := by
  induction ρ with
  | nil => simp [roleVerts] at h
  | cons pc ρ ih =>
    rw [roleVerts_cons, mem_insert, mem_insert] at h
    rcases h with h | h | h
    · exact ⟨pc, List.mem_cons_self, Or.inl h⟩
    · exact ⟨pc, List.mem_cons_self, Or.inr h⟩
    · obtain ⟨pc', hpc', h'⟩ := ih h
      exact ⟨pc', List.mem_cons_of_mem _ hpc', h'⟩

/-- The edges of a valid role are edges of `H`. -/
theorem RoleValid.adj {P : Finset V} {ρ : List (V × V)} (h : RoleValid H P ρ) {pc : V × V}
    (hpc : pc ∈ ρ) : H.Adj pc.1 pc.2 := by
  induction ρ with
  | nil => simp at hpc
  | cons pc' ρ ih =>
    rcases List.mem_cons.1 hpc with rfl | hpc
    · exact h.1
    · exact ih h.2.2.2 hpc

/-- The children of a valid role are outside the pin set. -/
theorem RoleValid.child_not_mem {P : Finset V} {ρ : List (V × V)} (h : RoleValid H P ρ)
    {c : V} (hc : c ∈ ρ.map Prod.snd) : c ∉ P := by
  induction ρ with
  | nil => simp at hc
  | cons pc ρ ih =>
    rw [List.map_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact h.2.1
    · exact ih h.2.2.2 hc

/-- The children of a valid role are distinct. -/
theorem RoleValid.nodup_children {P : Finset V} {ρ : List (V × V)} (h : RoleValid H P ρ) :
    (ρ.map Prod.snd).Nodup := by
  induction ρ with
  | nil => simp
  | cons pc ρ ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hc => h.2.2.1 ?_, ih h.2.2.2⟩
    obtain ⟨pc', hpc', hpc_eq⟩ := List.mem_map.1 hc
    rw [← hpc_eq]
    exact (mem_roleVerts_of_mem hpc').2

/-- The edges of a valid role are distinct. -/
theorem RoleValid.nodup_edges {P : Finset V} {ρ : List (V × V)} (h : RoleValid H P ρ) :
    (roleEdges ρ).Nodup := by
  induction ρ with
  | nil => simp [roleEdges]
  | cons pc ρ ih =>
    unfold roleEdges
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun he => h.2.2.1 ?_, ih h.2.2.2⟩
    obtain ⟨pc', hpc', he'⟩ := List.mem_map.1 he
    have hc : pc.2 ∈ s(pc'.1, pc'.2) := he' ▸ Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.1 hc with hc | hc
    · rw [hc]; exact (mem_roleVerts_of_mem hpc').1
    · rw [hc]; exact (mem_roleVerts_of_mem hpc').2

/-- **Rooting a forest** by peeling leaves: if every nonempty subset of a set `A₀` of `k` edges of
`H` has a leaf outside the pin set `P`, then `A₀` is the edge set of a valid role of length `k`. -/
theorem exists_role [DecidableRel H.Adj] {P : Finset V} :
    ∀ (k : ℕ) (A₀ : Finset (Sym2 V)), A₀.card = k →
      (∀ A' ⊆ A₀, A'.Nonempty → ∃ c ∉ P, IsLeafOf A' c) → A₀ ⊆ H.edgeFinset →
      ∃ ρ : List (V × V), RoleValid H P ρ ∧ ρ.length = k ∧ (roleEdges ρ).toFinset = A₀
  | 0, A₀, hk, _, _ => ⟨[], trivial, rfl, by rw [card_eq_zero.1 hk]; rfl⟩
  | k + 1, A₀, hk, hleaf, hH => by
    obtain ⟨c, hcP, p, hpc, huniq⟩ := hleaf A₀ subset_rfl (card_pos.1 (by omega))
    set A'' := A₀.erase s(p, c) with hA''
    have hk'' : A''.card = k := by rw [hA'', card_erase_of_mem hpc]; omega
    obtain ⟨ρ, hρ, hlen, hedges⟩ := exists_role k A'' hk''
      (fun A' hA' hne => hleaf A' (hA'.trans (erase_subset _ _)) hne)
      ((erase_subset _ _).trans hH)
    refine ⟨(p, c) :: ρ, ⟨?_, hcP, fun hcρ => ?_, hρ⟩, by rw [List.length_cons, hlen], ?_⟩
    · have := hH hpc
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
      exact this
    · obtain ⟨pc', hpc', hc'⟩ := exists_of_mem_roleVerts hcρ
      have hmem : s(pc'.1, pc'.2) ∈ A'' := by
        rw [← hedges, List.mem_toFinset]
        exact List.mem_map.2 ⟨pc', hpc', rfl⟩
      have hcin : c ∈ s(pc'.1, pc'.2) := by
        rcases hc' with rfl | rfl
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
      have := huniq _ (mem_of_mem_erase hmem) hcin
      rw [hA'', this] at hmem
      exact notMem_erase _ _ hmem
    · unfold roleEdges at hedges ⊢
      rw [List.map_cons, List.toFinset_cons, hedges, hA'', insert_erase hpc]

end Roles

/-! ## The labelled forest families -/

section Family

variable (T : Host ι W n)

/-- **The recovered labelling** from the assignment `σ`, a role and the slots chosen for its
edges (both newest first): `σ` on the vertices that are not children, and the other endpoint of
its slot from the image of its parent on each child. -/
noncomputable def roleImg (σ : V → W) : List (V × V) → List ι → V → W
  | [], _ => σ
  | pc :: ρ, i :: L => Function.update (roleImg σ ρ L) pc.2 (T.otherEnd (roleImg σ ρ L pc.1) i)
  | _ :: _, [] => σ

/-- **The parent map** of the family of a role: for a list of `k` slots, the recovered image of
the parent of the `(k+1)`-th edge (the edge with `k` older edges); `w₀` past the end. -/
noncomputable def rolePar (σ : V → W) (w₀ : W) : List (V × V) → List ι → W
  | [], _ => w₀
  | pc :: ρ, L => if L.length = ρ.length then roleImg T σ ρ L pc.1 else rolePar σ w₀ ρ L

variable {T}

/-- Admissible lists of length `k` depend only on the parent map on lists of length `< k`. -/
theorem admLists_congr {par₁ par₂ : List ι → W} :
    ∀ k : ℕ, (∀ L : List ι, L.length < k → par₁ L = par₂ L) → admLists T par₁ k = admLists T par₂ k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := admLists_congr k fun L hL => h L (Nat.lt_succ_of_lt hL)
    ext L'
    rw [mem_admLists_succ, mem_admLists_succ, ih]
    constructor
    · rintro ⟨L, hL, i, hi, rfl⟩
      refine ⟨L, hL, i, ?_, rfl⟩
      rwa [← h L (by rw [length_of_mem_admLists hL]; omega)]
    · rintro ⟨L, hL, i, hi, rfl⟩
      refine ⟨L, hL, i, ?_, rfl⟩
      rwa [h L (by rw [length_of_mem_admLists hL]; omega)]

variable {H : SimpleGraph V}

/-- **The recovery lemma**: if `g` agrees with `σ` off the children of a valid role and the slots
of `L` are the images under `g` of the edges of the role, then the recovered labelling is `g` and
`L` is admissible for the parent map of the role. -/
theorem roleImg_spec {P : Finset V} {σ : V → W} (w₀ : W) :
    ∀ {ρ : List (V × V)}, RoleValid H P ρ → ∀ {L : List ι} {g : V → W},
      (∀ a ∉ ρ.map Prod.snd, g a = σ a) →
      L.map T.ends = (roleEdges ρ).map (Sym2.map g) →
      roleImg T σ ρ L = g ∧ L ∈ admLists T (rolePar T σ w₀ ρ) ρ.length
  | [], _, L, g, hg, hL => by
    have hL' : L = [] := by simpa [roleEdges] using hL
    subst hL'
    refine ⟨funext fun a => (hg a (by simp)).symm, ?_⟩
    rw [List.length_nil, admLists_zero]
    exact mem_singleton_self _
  | pc :: ρ, hρ, L, g, hg, hL => by
    obtain ⟨hadj, -, hcρ, hρ'⟩ := hρ
    cases L with
    | nil => simp [roleEdges] at hL
    | cons i L =>
      simp only [roleEdges, List.map_cons, List.cons.injEq] at hL
      obtain ⟨hi, hL⟩ := hL
      set g' := Function.update g pc.2 (σ pc.2) with hg'
      have hcv : ∀ x ∈ roleVerts ρ, g' x = g x := fun x hx =>
        Function.update_of_ne (fun h : x = pc.2 => hcρ (h ▸ hx)) _ _
      have hg'σ : ∀ a ∉ ρ.map Prod.snd, g' a = σ a := fun a ha => by
        by_cases hac : a = pc.2
        · rw [hac, hg', Function.update_self]
        · rw [hg', Function.update_of_ne hac]
          exact hg a (by simpa [hac] using ha)
      have hL' : L.map T.ends = (roleEdges ρ).map (Sym2.map g') := by
        rw [hL]
        unfold roleEdges
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun pc' hpc' => ?_
        obtain ⟨h1, h2⟩ := mem_roleVerts_of_mem hpc'
        simp only [Function.comp_apply, Sym2.map_mk, hcv _ h1, hcv _ h2]
      obtain ⟨himg, hadm⟩ := roleImg_spec w₀ hρ' hg'σ hL'
      have hp : g' pc.1 = g pc.1 := Function.update_of_ne hadj.ne _ _
      have hother : T.otherEnd (g pc.1) i = g pc.2 := by
        have hmem : g pc.1 ∈ T.ends i := by rw [hi, Sym2.map_mk]; exact Sym2.mem_mk_left _ _
        have := T.otherEnd_spec hmem
        rw [hi, Sym2.map_mk] at this
        exact Sym2.congr_right.1 this
      have hlen : L.length = ρ.length := by
        have := congrArg List.length hL
        simpa [roleEdges] using this
      refine ⟨?_, ?_⟩
      · change Function.update (roleImg T σ ρ L) pc.2 (T.otherEnd (roleImg T σ ρ L pc.1) i) = g
        rw [himg, hp, hother, hg', Function.update_idem, Function.update_eq_self]
      · rw [List.length_cons]
        have hcongr : admLists T (rolePar T σ w₀ (pc :: ρ)) ρ.length
            = admLists T (rolePar T σ w₀ ρ) ρ.length :=
          admLists_congr _ fun L' hL' => by
            change (if L'.length = ρ.length then _ else _) = _
            split_ifs with h
            · omega
            · rfl
        refine cons_mem_admLists (hcongr ▸ hadm) ?_
        rw [T.mem_star]
        change (if L.length = ρ.length then roleImg T σ ρ L pc.1 else _) ∈ T.ends i
        rw [ite_eq_left hlen, himg, hp, hi, Sym2.map_mk]
        exact Sym2.mem_mk_left _ _

variable (T H) [DecidableRel H.Adj]

/-- The relation between a labelling `f`, a role and a slot list: the slots of the list are the
images of the edges of the role, in order. -/
def SlotRel (f : V → W) (ρ : List (V × V)) (L : List ι) : Prop :=
  L.map T.ends = (roleEdges ρ).map (Sym2.map f)

/-- **The members of the labelled family** of the slot `e`, the length `s`, the role `ρ` and the
assignment `σ`: for a role of length `s` valid without pins, the pairs `(C, L)` of a copy and an
admissible list avoiding `e` for which a labelling of `H` in the host agrees with `σ` off the
children, has copy `C` and sends the edges of `ρ` to the slots of `L`. -/
noncomputable def roleMem (e : ι) (s : ℕ) (ρ : List (V × V)) (σ : V → W) :
    Finset (T.Copy H × List ι) := by
  classical
  exact (univ ×ˢ admLists T (rolePar T σ (Quot.out (T.ends e)).1 ρ) s).filter fun m =>
    ρ.length = s ∧ RoleValid H ∅ ρ ∧ e ∉ m.2 ∧ ∃ f ∈ labelings H T.top,
      (∀ a ∉ ρ.map Prod.snd, f a = σ a) ∧ T.pull (copyOf H f) = m.1.1 ∧ SlotRel T (⇑f) ρ m.2

variable {T H}

theorem mem_roleMem {e : ι} {s : ℕ} {ρ : List (V × V)} {σ : V → W} {m : T.Copy H × List ι} :
    m ∈ roleMem T H e s ρ σ ↔ m.2 ∈ admLists T (rolePar T σ (Quot.out (T.ends e)).1 ρ) s ∧
      ρ.length = s ∧ RoleValid H ∅ ρ ∧ e ∉ m.2 ∧ ∃ f ∈ labelings H T.top,
        (∀ a ∉ ρ.map Prod.snd, f a = σ a) ∧ T.pull (copyOf H f) = m.1.1 ∧ SlotRel T (⇑f) ρ m.2 := by
  unfold roleMem
  simp only [mem_filter, mem_product, mem_univ, true_and]

/-- A valid role is valid without pins. -/
theorem RoleValid.of_pins {P : Finset V} : ∀ {ρ : List (V × V)}, RoleValid H P ρ → RoleValid H ∅ ρ
  | [], _ => trivial
  | _ :: _, h => ⟨h.1, Finset.notMem_empty _, h.2.2.1, RoleValid.of_pins h.2.2.2⟩

/-- **The labelled forest family** of a slot `e`, a length `s`, a role `ρ` and an assignment
`σ`: a `ForestFamily` with `r = s` (empty unless `ρ` is a valid role of length `s`). -/
noncomputable def roleFamily (e : ι) (s : ℕ) (ρ : List (V × V)) (σ : V → W) :
    ForestFamily T H s where
  mem := roleMem T H e s ρ σ
  par := rolePar T σ (Quot.out (T.ends e)).1 ρ
  adm := fun m hm => (mem_roleMem.1 hm).1
  sub := by
    intro m hm i hi
    obtain ⟨-, -, hρ, -, f, -, -, hC, hrel⟩ := mem_roleMem.1 hm
    rw [← hC, T.mem_pull]
    have : T.ends i ∈ m.2.map T.ends := List.mem_map_of_mem hi
    rw [show m.2.map T.ends = _ from hrel] at this
    obtain ⟨α, hα, hαi⟩ := List.mem_map.1 this
    obtain ⟨pc, hpc, rfl⟩ := List.mem_map.1 hα
    rw [← hαi]
    exact mem_copyOf.2 ⟨_, hρ.adj hpc, rfl⟩
  nodup := by
    intro m hm
    obtain ⟨-, -, hρ, -, f, -, -, -, hrel⟩ := mem_roleMem.1 hm
    refine List.Nodup.of_map T.ends ?_
    rw [show m.2.map T.ends = _ from hrel]
    exact hρ.nodup_edges.map (Sym2.map.injective f.injective)
  injOn := by
    intro m₁ hm₁ m₂ hm₂ h
    obtain ⟨-, -, hρ, -, f₁, -, hf₁, hC₁, hrel₁⟩ := mem_roleMem.1 hm₁
    obtain ⟨-, -, -, -, f₂, -, hf₂, hC₂, hrel₂⟩ := mem_roleMem.1 hm₂
    have h₁ := (roleImg_spec (Quot.out (T.ends e)).1 hρ hf₁ hrel₁).1
    have h₂ := (roleImg_spec (Quot.out (T.ends e)).1 hρ hf₂ hrel₂).1
    simp only at h
    rw [h] at h₁
    have hf : f₁ = f₂ := DFunLike.coe_injective (h₁.symm.trans h₂)
    refine Prod.ext (Subtype.ext ?_) h
    rw [← hC₁, ← hC₂, hf]

theorem roleFamily_mem (e : ι) (s : ℕ) (ρ : List (V × V)) (σ : V → W) :
    (roleFamily (T := T) (H := H) e s ρ σ).mem = roleMem T H e s ρ σ := rfl

/-- The lists of the labelled family of `e` avoid `e`. -/
theorem roleFamily_avoid {e : ι} {s : ℕ} {ρ : List (V × V)} {σ : V → W}
    {m : T.Copy H × List ι} (hm : m ∈ (roleFamily (T := T) (H := H) e s ρ σ).mem) : e ∉ m.2 :=
  (mem_roleMem.1 hm).2.2.2.1

/-- **Membership from a labelling**: a labelling `f` of `H` in the host with copy `C`, a valid
role `ρ` of length `s`, an assignment `σ` agreeing with `f` off the children, and a slot list `L`
avoiding `e` whose slots are the images of the edges of `ρ` give the member `(C, L)`. -/
theorem mem_roleFamily_of {e : ι} {s : ℕ} {ρ : List (V × V)} {σ : V → W} {P : Finset V}
    (hρ : RoleValid H P ρ) (hlen : ρ.length = s) {f : V ↪ W} (hf : f ∈ labelings H T.top)
    (hfσ : ∀ a ∉ ρ.map Prod.snd, f a = σ a) {C : T.Copy H} (hC : T.pull (copyOf H f) = C.1)
    {L : List ι} (heL : e ∉ L) (hrel : SlotRel T (⇑f) ρ L) :
    (C, L) ∈ (roleFamily (T := T) (H := H) e s ρ σ).mem := by
  refine mem_roleMem.2 ⟨?_, hlen, hρ.of_pins, heL, f, hf, hfσ, hC, hrel⟩
  rw [← hlen]
  exact (roleImg_spec _ hρ hfσ hrel).2

end Family

/-! ## The index sets and their size -/

section Index

variable (V) in
/-- **The roles of length `s`**: all lists of `s` ordered pairs of vertices. -/
noncomputable def rolesOf (s : ℕ) : Finset (List (V × V)) :=
  (univ : Finset (Fin s → V × V)).image List.ofFn

theorem mem_rolesOf {s : ℕ} {ρ : List (V × V)} : ρ ∈ rolesOf V s ↔ ρ.length = s := by
  unfold rolesOf
  rw [mem_image]
  constructor
  · rintro ⟨g, -, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨ρ.get, mem_univ _, List.ofFn_get ρ⟩

theorem card_rolesOf_le (s : ℕ) : (rolesOf V s).card ≤ Fintype.card V ^ (2 * s) := by
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The pinned vertices** of a (role, pin set) pair: the pins and the children. -/
def rolePins (ρ : List (V × V)) (Z : Finset V) : Finset V := Z ∪ (ρ.map Prod.snd).toFinset

/-- **The forest index set** of the slot `e` for the length `s` and the pin sets `𝒵`: a role of
length `s` valid for a pin set of `𝒵`, and an assignment that sends the pins and the children to
endpoints of `e`. -/
noncomputable def forestIdx (e : ι) (s : ℕ) (𝒵 : Finset (Finset V)) :
    Finset (Σ _ : List (V × V) × Finset V, V → W) :=
  ((rolesOf V s ×ˢ 𝒵).filter fun ρZ => RoleValid H ρZ.2 ρZ.1).sigma fun ρZ =>
    Fintype.piFinset fun a => if a ∈ rolePins ρZ.1 ρZ.2 then T.endsSet e else univ

variable {T H}

theorem mem_forestIdx {e : ι} {s : ℕ} {𝒵 : Finset (Finset V)}
    {x : Σ _ : List (V × V) × Finset V, V → W} :
    x ∈ forestIdx T H e s 𝒵 ↔ x.1.1.length = s ∧ x.1.2 ∈ 𝒵 ∧ RoleValid H x.1.2 x.1.1 ∧
      ∀ a ∈ rolePins x.1.1 x.1.2, x.2 a ∈ T.ends e := by
  unfold forestIdx
  rw [mem_sigma, mem_filter, mem_product, mem_rolesOf, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, h3, fun a ha => ?_⟩
    have := h4 a
    rw [ite_eq_left ha] at this
    exact T.mem_endsSet.1 this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, fun a => ?_⟩
    split_ifs with ha
    · exact T.mem_endsSet.2 (h4 a ha)
    · exact mem_univ _

/-- The pinned vertices of a valid role of length `s`: `|Z| + s` of them. -/
theorem card_rolePins {Z : Finset V} {ρ : List (V × V)} (hρ : RoleValid H Z ρ) :
    (rolePins ρ Z).card = Z.card + ρ.length := by
  rw [rolePins, card_union_of_disjoint, List.toFinset_card_of_nodup hρ.nodup_children,
    List.length_map]
  rw [disjoint_left]
  intro a ha hc
  exact hρ.child_not_mem (List.mem_toFinset.1 hc) ha

/-- **Counting the forest families**: if every pin set of `𝒵` has `k` vertices, there are at most
`v^{2s} |𝒵| 2^{k+s} |W|^{v−k−s}` families of length `s`. -/
theorem card_forestIdx_le (e : ι) (s : ℕ) {𝒵 : Finset (Finset V)} {k : ℕ}
    (hk : ∀ Z ∈ 𝒵, Z.card = k) :
    (forestIdx T H e s 𝒵).card
      ≤ Fintype.card V ^ (2 * s) * 𝒵.card
          * (2 ^ (k + s) * Fintype.card W ^ (Fintype.card V - (k + s))) := by
  unfold forestIdx
  rw [card_sigma]
  calc ∑ ρZ ∈ (rolesOf V s ×ˢ 𝒵).filter (fun ρZ => RoleValid H ρZ.2 ρZ.1),
        (Fintype.piFinset fun a => if a ∈ rolePins ρZ.1 ρZ.2 then T.endsSet e else univ).card
      ≤ ∑ _ρZ ∈ (rolesOf V s ×ˢ 𝒵).filter (fun ρZ => RoleValid H ρZ.2 ρZ.1),
          2 ^ (k + s) * Fintype.card W ^ (Fintype.card V - (k + s)) := by
        refine sum_le_sum fun ρZ hρZ => ?_
        obtain ⟨hρZ, hval⟩ := mem_filter.1 hρZ
        obtain ⟨hρ, hZ⟩ := mem_product.1 hρZ
        have hcard : (rolePins ρZ.1 ρZ.2).card = k + s := by
          rw [card_rolePins hval, hk _ hZ, mem_rolesOf.1 hρ]
        rw [Fintype.card_piFinset]
        calc ∏ a, (if a ∈ rolePins ρZ.1 ρZ.2 then T.endsSet e else univ).card
            ≤ ∏ a, (if a ∈ rolePins ρZ.1 ρZ.2 then 2 else Fintype.card W) := by
              refine prod_le_prod fun a _ => ?_
              split_ifs
              · exact T.card_endsSet_le e
              · exact (card_univ).le
          _ = 2 ^ (k + s) * Fintype.card W ^ (Fintype.card V - (k + s)) := by
              rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, hcard]
              congr 2
              have : (univ.filter fun a => a ∉ rolePins ρZ.1 ρZ.2) = (rolePins ρZ.1 ρZ.2)ᶜ := by
                ext a
                simp
              rw [this, card_compl, hcard]
    _ = ((rolesOf V s ×ˢ 𝒵).filter (fun ρZ => RoleValid H ρZ.2 ρZ.1)).card
          * (2 ^ (k + s) * Fintype.card W ^ (Fintype.card V - (k + s))) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ Fintype.card V ^ (2 * s) * 𝒵.card
          * (2 ^ (k + s) * Fintype.card W ^ (Fintype.card V - (k + s))) := by
        gcongr
        refine (card_filter_le _ _).trans ?_
        rw [card_product]
        exact Nat.mul_le_mul_right _ (card_rolesOf_le s)

/-- **The forest families of the first kind**: at most `v^{2s+2} 2^{s+2} |W|^{v−s−2}`. -/
theorem card_forestIdxA_le (e : ι) (s : ℕ) :
    (forestIdx T H e s (pinsA H)).card
      ≤ Fintype.card V ^ (2 * s + 2) * 2 ^ (s + 2)
          * Fintype.card W ^ (Fintype.card V - (s + 2)) := by
  refine (card_forestIdx_le e s fun Z hZ => card_of_mem_pinsA hZ).trans ?_
  calc Fintype.card V ^ (2 * s) * (pinsA H).card
        * (2 ^ (2 + s) * Fintype.card W ^ (Fintype.card V - (2 + s)))
      ≤ Fintype.card V ^ (2 * s) * Fintype.card V ^ 2
          * (2 ^ (2 + s) * Fintype.card W ^ (Fintype.card V - (2 + s))) := by
        gcongr
        exact card_pinsA_le
    _ = Fintype.card V ^ (2 * s + 2) * 2 ^ (s + 2)
          * Fintype.card W ^ (Fintype.card V - (s + 2)) := by
        rw [add_comm 2 s]
        ring

/-- **The forest families of the second kind**: at most `v^{2s+1} 2^{s+1} |W|^{v−s−1}`. -/
theorem card_forestIdxB_le (e : ι) (s : ℕ) :
    (forestIdx T H e s (pinsB V)).card
      ≤ Fintype.card V ^ (2 * s + 1) * 2 ^ (s + 1)
          * Fintype.card W ^ (Fintype.card V - (s + 1)) := by
  refine (card_forestIdx_le e s fun Z hZ => card_of_mem_pinsB hZ).trans ?_
  calc Fintype.card V ^ (2 * s) * (pinsB V).card
        * (2 ^ (1 + s) * Fintype.card W ^ (Fintype.card V - (1 + s)))
      ≤ Fintype.card V ^ (2 * s) * Fintype.card V
          * (2 ^ (1 + s) * Fintype.card W ^ (Fintype.card V - (1 + s))) := by
        gcongr
        exact card_pinsB_le
    _ = Fintype.card V ^ (2 * s + 1) * 2 ^ (s + 1)
          * Fintype.card W ^ (Fintype.card V - (s + 1)) := by
        rw [add_comm 1 s]
        ring

end Index

/-! ## Coverage -/

section Coverage

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The slot of a copy is the image of an edge of the pattern under its labelling. -/
theorem exists_edge_of_mem_copy {f : V ↪ W} {C : Finset ι} (hC : T.pull (copyOf H f) = C) {k : ι}
    (hk : k ∈ C) : ∃ α ∈ H.edgeFinset, T.ends k = Sym2.map f α := by
  obtain ⟨α, hα, hmap⟩ := mem_copyOf.1 (T.mem_pull.1 (hC ▸ hk))
  exact ⟨α, SimpleGraph.mem_edgeFinset.2 hα, hmap.symm⟩

/-- **The edges of the pattern behind a set of slots** `S` of a copy with labelling `f`. -/
noncomputable def patEdges (f : V ↪ W) (S : Finset ι) : Finset (Sym2 V) :=
  H.edgeFinset.filter fun α => Sym2.map f α ∈ S.image T.ends

theorem patEdges_subset (f : V ↪ W) (S : Finset ι) :
    patEdges (T := T) (H := H) f S ⊆ H.edgeFinset := filter_subset _ _

/-- The edges behind `S ⊆ C` are as many as the slots of `S`. -/
theorem card_patEdges {f : V ↪ W} {C : Finset ι} (hC : T.pull (copyOf H f) = C) {S : Finset ι}
    (hSC : S ⊆ C) : (patEdges (T := T) (H := H) f S).card = S.card := by
  have himg : (patEdges (T := T) (H := H) f S).image (Sym2.map f) = S.image T.ends := by
    ext β
    simp only [mem_image, patEdges, mem_filter]
    constructor
    · rintro ⟨α, ⟨-, i, hi, hiα⟩, rfl⟩
      exact ⟨i, hi, hiα⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨α, hα, hiα⟩ := exists_edge_of_mem_copy hC (hSC hi)
      exact ⟨α, ⟨hα, i, hi, hiα⟩, hiα.symm⟩
  rw [← card_image_of_injective _ (Sym2.map.injective f.injective), himg,
    card_image_of_injective _ T.ends_injective]

/-- **The core of the coverage**: a labelling `f` of the copy `C`, a set `S` of `s` slots of `C`
other than `e`, a pin set `Z ∈ 𝒵` that `f` sends to endpoints of `e`, and leaves outside `Z` in
every nonempty subset of the edges behind `S` give a member `(C, L)` of a forest family of
`forestIdx T H e s 𝒵` with `L.toFinset = S`. -/
theorem exists_forest_mem {e : ι} {s : ℕ} {𝒵 : Finset (Finset V)} {C : T.Copy H} {f : V ↪ W}
    (hf : f ∈ labelings H T.top) (hC : T.pull (copyOf H f) = C.1) {S : Finset ι} (hSC : S ⊆ C.1)
    (heS : e ∉ S) (hS : S.card = s) {Z : Finset V} (hZ : Z ∈ 𝒵) (hZe : ∀ a ∈ Z, f a ∈ T.ends e)
    {w₀ : W} (hw₀ : w₀ ∈ T.ends e)
    (hleaf : ∀ A' ⊆ patEdges (T := T) (H := H) f S, A'.Nonempty → ∃ c ∉ Z, IsLeafOf A' c) :
    ∃ x ∈ forestIdx T H e s 𝒵, ∃ m ∈ (roleFamily (T := T) (H := H) e s x.1.1 x.2).mem,
      m.1 = C ∧ m.2.toFinset = S := by
  classical
  set A₀ := patEdges (T := T) (H := H) f S with hA₀
  obtain ⟨ρ, hρ, hlen, hedges⟩ := exists_role s A₀ ((card_patEdges hC hSC).trans hS) hleaf
    (patEdges_subset f S)
  have hA₀mem : ∀ α ∈ A₀, ∃ i ∈ S, T.ends i = Sym2.map f α := fun α hα => by
    obtain ⟨-, hα⟩ := mem_filter.1 hα
    obtain ⟨i, hi, hiα⟩ := mem_image.1 hα
    exact ⟨i, hi, hiα⟩
  set slotOf : Sym2 V → ι := fun α =>
    if h : ∃ i ∈ S, T.ends i = Sym2.map f α then h.choose else e with hslotOf
  have hslot : ∀ α ∈ A₀, slotOf α ∈ S ∧ T.ends (slotOf α) = Sym2.map f α := fun α hα => by
    have h := hA₀mem α hα
    simp only [hslotOf, dite_eq_left h]
    exact h.choose_spec
  set L := (roleEdges ρ).map slotOf with hL
  have hmemA : ∀ α ∈ roleEdges ρ, α ∈ A₀ := fun α hα => by
    rw [← hedges]
    exact List.mem_toFinset.2 hα
  have hrel : SlotRel T (⇑f) ρ L := by
    unfold SlotRel
    rw [hL, List.map_map]
    exact List.map_congr_left fun α hα => (hslot α (hmemA α hα)).2
  have hLS : L.toFinset = S := by
    ext i
    rw [List.mem_toFinset, hL, List.mem_map]
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact (hslot α (hmemA α hα)).1
    · intro hi
      obtain ⟨α, hα, hiα⟩ := exists_edge_of_mem_copy hC (hSC hi)
      have hαA : α ∈ A₀ := mem_filter.2 ⟨hα, mem_image.2 ⟨i, hi, hiα⟩⟩
      refine ⟨α, ?_, T.ends_injective ((hslot α hαA).2.trans hiα.symm)⟩
      rw [← List.mem_toFinset, hedges]
      exact hαA
  have heL : e ∉ L := fun h => heS (hLS ▸ List.mem_toFinset.2 h)
  set σ : V → W := fun a => if a ∈ ρ.map Prod.snd then w₀ else f a with hσ
  have hfσ : ∀ a ∉ ρ.map Prod.snd, f a = σ a := fun a ha => by
    change f a = if a ∈ ρ.map Prod.snd then w₀ else f a
    rw [ite_eq_right ha]
  refine ⟨⟨(ρ, Z), σ⟩, mem_forestIdx.2 ⟨hlen, hZ, hρ, fun a ha => ?_⟩, (C, L),
    mem_roleFamily_of hρ hlen hf hfσ hC heL hrel, rfl, hLS⟩
  simp only [hσ]
  split_ifs with hac
  · exact hw₀
  · rcases mem_union.1 ha with ha | ha
    · exact hZe a ha
    · exact absurd (List.mem_toFinset.1 ha) hac

/-- **Coverage, first kind**: if every set of at most `s + 1` edges of `H` is acyclic, every set
`S` of `s` slots of a copy through `e`, other than `e`, is `L.toFinset` for a member `(C, L)` of a
forest family of the first kind (pins: the endpoints of the edge of `H` sent to `e`). -/
theorem cover_forestA {s : ℕ}
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ s + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    {e : ι} {C : T.Copy H} (heC : e ∈ C.1) {S : Finset ι}
    (hS : S ∈ (C.1.erase e).powersetCard s) :
    ∃ x ∈ forestIdx T H e s (pinsA H), ∃ m ∈ (roleFamily (T := T) (H := H) e s x.1.1 x.2).mem,
      m.1 = C ∧ m.2.toFinset = S := by
  obtain ⟨f, hf, hC⟩ := Host.mem_slotCopies.1 C.2
  obtain ⟨hSC, hS⟩ := mem_powersetCard.1 hS
  obtain ⟨α, hα, heα⟩ := exists_edge_of_mem_copy hC heC
  induction α using Sym2.ind with
  | h c₁ c₂ =>
  have hc : H.Adj c₁ c₂ := SimpleGraph.mem_edgeFinset.1 hα
  have hZ : ({c₁, c₂} : Finset V) ∈ pinsA H :=
    mem_image.2 ⟨(c₁, c₂), mem_filter.2 ⟨mem_univ _, hc⟩, rfl⟩
  have hZe : ∀ a ∈ ({c₁, c₂} : Finset V), f a ∈ T.ends e := fun a ha => by
    rw [heα, Sym2.map_mk]
    rcases mem_insert.1 ha with rfl | ha
    · exact Sym2.mem_mk_left _ _
    · rw [mem_singleton.1 ha]
      exact Sym2.mem_mk_right _ _
  have heS : e ∉ S := fun h => (mem_erase.1 (hSC h)).1 rfl
  have hSC' : S ⊆ C.1 := hSC.trans (erase_subset _ _)
  refine exists_forest_mem hf hC hSC' heS hS hZ hZe (hZe c₁ (mem_insert_self _ _))
    fun A' hA' hne => leaf_pair (hA'.trans (patEdges_subset f S)) hc.ne (fun h => heS ?_) ?_ hne
  · obtain ⟨-, hmem⟩ := mem_filter.1 (hA' h)
    obtain ⟨i, hi, hiα⟩ := mem_image.1 hmem
    rw [T.ends_injective (hiα.trans heα.symm)] at hi
    exact hi
  · refine hac _ (insert_subset (SimpleGraph.mem_edgeFinset.2 hc)
      (hA'.trans (patEdges_subset f S))) ?_
    calc (insert s(c₁, c₂) A').card ≤ A'.card + 1 := card_insert_le _ _
      _ ≤ (patEdges (T := T) (H := H) f S).card + 1 := by gcongr
      _ = s + 1 := by rw [card_patEdges hC hSC', hS]

/-- **Coverage, second kind**: if every set of at most `s` edges of `H` is acyclic, every set `S`
of `s` slots of a copy not through `e` that has the endpoint `w` of `e` as a vertex is
`L.toFinset` for a member `(C, L)` of a forest family of the second kind (pin: the vertex of `H`
sent to `w`). -/
theorem cover_forestB {s : ℕ}
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ s →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    {e : ι} {C : T.Copy H} (heC : e ∉ C.1) {w : W} (hw : w ∈ T.ends e) (hwC : w ∈ T.verts C.1)
    {S : Finset ι} (hS : S ∈ C.1.powersetCard s) :
    ∃ x ∈ forestIdx T H e s (pinsB V), ∃ m ∈ (roleFamily (T := T) (H := H) e s x.1.1 x.2).mem,
      m.1 = C ∧ m.2.toFinset = S := by
  obtain ⟨f, hf, hC⟩ := Host.mem_slotCopies.1 C.2
  obtain ⟨hSC, hS⟩ := mem_powersetCard.1 hS
  obtain ⟨k, hk, hwk⟩ := T.mem_verts.1 hwC
  obtain ⟨α, -, hkα⟩ := exists_edge_of_mem_copy hC hk
  rw [hkα] at hwk
  obtain ⟨z, -, rfl⟩ := Sym2.mem_map.1 hwk
  have hZ : ({z} : Finset V) ∈ pinsB V := mem_image.2 ⟨z, mem_univ _, rfl⟩
  have hZe : ∀ a ∈ ({z} : Finset V), f a ∈ T.ends e := fun a ha => by
    rw [mem_singleton.1 ha]
    exact hw
  refine exists_forest_mem hf hC hSC (fun h => heC (hSC h)) hS hZ hZe hw
    fun A' hA' hne => leaf_single (hA'.trans (patEdges_subset f S)) (hac _
      (hA'.trans (patEdges_subset f S)) ?_) hne z
  calc A'.card ≤ (patEdges (T := T) (H := H) f S).card := card_le_card hA'
    _ = s := by rw [card_patEdges hC hSC, hS]

end Coverage

/-! ## Summing over the covers -/

section CoverSums

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {κ : Type} {s : ℕ}

/-- **Each member covers one set of one copy.** If every `s`-set of `U C` (`C ∈ 𝒦`) is
`L.toFinset` for a member `(C, L)` of a family of `I`, and `χ(C, L.toFinset) ≤ φ(C, L)` on the
members, then for `φ ≥ 0`, `∑_{C ∈ 𝒦} ∑_{S ⊆ U C, |S| = s} χ(C, S) ≤ ∑_{k ∈ I} ∑_{m ∈ F k} φ(m)`. -/
theorem sum_coverForest_le (I : Finset κ) (F : κ → ForestFamily T H s) (𝒦 : Finset (T.Copy H))
    (U : T.Copy H → Finset ι)
    (hcov : ∀ C ∈ 𝒦, ∀ S ∈ (U C).powersetCard s, ∃ k ∈ I, ∃ m ∈ (F k).mem,
      m.1 = C ∧ m.2.toFinset = S)
    (χ : T.Copy H → Finset ι → ℝ) (φ : T.Copy H × List ι → ℝ) (hφ : ∀ m, 0 ≤ φ m)
    (hχφ : ∀ k ∈ I, ∀ m ∈ (F k).mem, χ m.1 m.2.toFinset ≤ φ m) :
    ∑ C ∈ 𝒦, ∑ S ∈ (U C).powersetCard s, χ C S ≤ ∑ k ∈ I, ∑ m ∈ (F k).mem, φ m := by
  classical
  set X := I.sigma fun k => (F k).mem with hX
  set P := 𝒦.sigma fun C => (U C).powersetCard s with hP
  set key : (Σ _ : κ, T.Copy H × List ι) → Σ _ : T.Copy H, Finset ι :=
    fun x => ⟨x.2.1, x.2.2.toFinset⟩ with hkey
  rw [← sum_sigma 𝒦 (fun C => (U C).powersetCard s) (fun p => χ p.1 p.2), ← sum_sigma I
    (fun k => (F k).mem) (fun x => φ x.2)]
  calc ∑ p ∈ P, χ p.1 p.2
      ≤ ∑ p ∈ P, ∑ x ∈ X.filter (fun x => key x = p), φ x.2 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hC, hS⟩ := mem_sigma.1 hp
        obtain ⟨k, hk, m, hm, hmC, hmS⟩ := hcov p.1 hC p.2 hS
        have hmem : (⟨k, m⟩ : Σ _ : κ, T.Copy H × List ι) ∈ X.filter (fun x => key x = p) := by
          refine mem_filter.2 ⟨mem_sigma.2 ⟨hk, hm⟩, ?_⟩
          rw [hkey]
          dsimp only
          rw [hmC, hmS]
        calc χ p.1 p.2 = χ m.1 m.2.toFinset := by rw [hmC, hmS]
          _ ≤ φ m := hχφ k hk m hm
          _ ≤ ∑ x ∈ X.filter (fun x => key x = p), φ x.2 :=
              single_le_sum (f := fun x : Σ _ : κ, T.Copy H × List ι => φ x.2)
                (fun x _ => hφ x.2) hmem
    _ = ∑ x ∈ X.filter (fun x => key x ∈ P), φ x.2 := by
        rw [← sum_fiberwise_of_maps_to (s := X.filter fun x => key x ∈ P) (t := P) (g := key)
          (fun x hx => (mem_filter.1 hx).2)]
        refine sum_congr rfl fun p hp => ?_
        rw [filter_filter]
        congr 1
        ext x
        simp only [mem_filter]
        constructor
        · rintro ⟨hx, hxp⟩
          exact ⟨hx, hxp ▸ hp, hxp⟩
        · rintro ⟨hx, -, hxp⟩
          exact ⟨hx, hxp⟩
    _ ≤ ∑ x ∈ X, φ x.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hφ _

end CoverSums

end QuantumQueryProblems.FourCycle.Subgraph
