import QuantumQueryProblems.FourCycle.Subgraph.Critical
import QuantumQueryProblems.FourCycle.Subgraph.Laws

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: critical copies in the host and the legal event

Milestone E1b of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`, from the page "At the critical
planting density" of the working notes `cyclic-patterns.tex` (label `critical`, subhead "Modify
the negative law"): *call a graph legal if it has no `H` and each edge is in at most `L = 2^m`
distinct present copies of critical patterns, counted together by their image edge sets.* The
negative law at the critical density is the prior conditioned on legality. Nothing here is
probabilistic except the last section, which reads the laws of `Subgraph.Laws` at the family of
cap witnesses.

**The graph of an edge set** (`edgeGraph P`, decision E-D3 of the plan). An edge set `P` of `V`
is the graph on its support `support P` (a subtype of `V`) whose edges are those of `P`. When `P`
has no loop, in particular when `P ⊆ E(H)`, its edges are exactly those of `P`
(`image_edgeFinset_edgeGraph`), so each of its copies in the host has `|P|` slots, and a
labelling `f` has the copy `P.image (Sym2.map g)` for any `g` that agrees with `f` on the support
(`copyOf_edgeGraph`). Copies do not depend on the pattern beyond isomorphism (`copies_eq_of_iso`,
`Host.slotCopies_eq_of_iso`); an injective map onto the support that carries the edges of `G`
onto `P` is an isomorphism `G ≃g edgeGraph P` (`edgeGraphIso`). The graph of `E(H)` is `H` when
`H` has no isolated vertex (`Host.slotCopies_edgeGraph_edgeFinset`), and the copies of a single
edge are the single slots (`Host.slotCopies_edgeGraph_singleton`).

**Critical copies** (`critSets`, `critCopies`, `critCopiesAt`, `critCount`). The critical edge
sets of `H` (`Subgraph.Critical`: nonempty, `w(P) = w(H)` at `θ_P`, `H` itself included) are
`critSets H`. A **critical copy** in the host `T` is the slot set of a copy of `edgeGraph P` in
the full host graph for some critical `P`; the copies of the different critical patterns are
taken together as one finset of slot sets, so a slot set is counted once however many critical
patterns it is a copy of (`critCopies T H`). A critical copy is nonempty and has at most `m`
slots (`nonempty_of_mem_critCopies`, `card_le_of_mem_critCopies`), and with an edge and no
isolated vertex every copy of `H` is one (`slotCopies_subset_critCopies`). A critical copy need
not extend to a copy of `H` in the host. `critCount T H x a` is the number of critical copies
through the slot `a` that are present in `x`: it is `0` at an absent slot (`critCount_eq_zero`)
and monotone in `x` (`critCount_mono`).

**The legal event** (`Legal T H x`): no copy of `H` is present, and every slot lies in at most
`L_* = Lstar H = 2^m` present critical copies; in terms of the frozen `copies`, the graph of `x`
has no copy of `H` (`legal_iff`). It is decreasing (`Legal.mono`) and holds at the all-zero input
when `H` has an edge (`legal_false`).

**Cap witnesses and the extra family** (`capWitnesses`, `capFamily`). A cap witness is the union
of `L_* + 1` distinct critical copies through one slot (`mem_capWitnesses`). It is nonempty (it
contains the slot, `nonempty_of_mem_capWitnesses`), lies inside no copy of `H` (a copy has `m`
slots and so only `2^m = L_*` subsets, `not_subset_of_mem_capWitnesses`), and has at most
`(L_* + 1) m` slots (`card_le_of_mem_capWitnesses`). An input avoids every cap witness exactly
when it satisfies the count restriction (`avoids_capWitnesses_iff`). So the cap witnesses form an
`ExtraFamily T H` (`capFamily T H`, milestone E1a), and forbidding the copies together with them
is legality (`avoids_slotCopies_union_capWitnesses_iff`). The family keeps every cap witness,
also those that contain a copy of `H` or a smaller cap witness: only the event matters to the
laws.

**The legal family** (`legalFamily T H`): the minimal illegal supports, that is, the slot sets
`S` whose indicator is illegal while the indicator of every proper subset is legal
(`mem_legalFamily`). Legality is avoiding it (`avoids_legalFamily_iff`), so the negative law is
again a conditioned Bernoulli law. Each minimal illegal support is a copy of `H` or a cap witness
(`legalFamily_subset`), each copy of `H` is one (`slotCopies_subset_legalFamily`), so each has at
most `(L_* + 1) m` slots (`card_le_of_mem_legalFamily`), and it is nonempty when `H` has an edge
(`nonempty_of_mem_legalFamily`). Every illegal input contains a present minimal illegal support
(`exists_witness_of_not_legal`: the witness lemma of milestone E5). The family `legalFamily` can
be strictly smaller than `slotCopies H ∪ capWitnesses`, since a cap witness may contain a copy of
`H` or another cap witness (for two squares sharing an edge in `K_{n,n}`, `n ≥ 129`, the driver
`Test/EndpointLegal.lean` exhibits a cap witness that strictly contains a copy), and it is not an
`ExtraFamily` once the host has a copy of `H`, since it contains the copies. **The combined
identity** that milestone E2 reads is therefore an identity of events, not of families: forbidding
`T.slotCopies H ∪ (capFamily T H).sets` is avoiding `legalFamily T H`
(`avoids_slotCopies_union_capFamily_iff`).

**The laws at the cap witnesses.** With `Fc = capFamily T H` the negative law `Extra.negDist` of
milestone E1a is the prior conditioned on legality (`avoids_subCB_capFamily_iff`,
`mass_pos_negDist_capFamily_iff`); the event `G_C` asks that filling in `C` leaves `C` the only
copy and respects every cap (`plantOK_capFamily_iff`), and the planted law `ν_C` is supported on
the inputs in which `C` is the only copy and every cap holds (`mass_pos_posDist_capFamily_iff`).
-/

open QuantumQueryComplexity Finset

namespace QuantumQueryProblems.FourCycle.Subgraph

open Host

/-! ## The graph of an edge set -/

section EdgeGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The graph of an edge set on its support** (decision E-D3): the vertices are the endpoints
of the edges of `P`, and two distinct vertices are adjacent when their edge lies in `P`. -/
def edgeGraph (P : Finset (Sym2 V)) : SimpleGraph (support P) where
  Adj a b := a ≠ b ∧ s(a.1, b.1) ∈ P
  symm := ⟨fun _ _ h => ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (P : Finset (Sym2 V)) : DecidableRel (edgeGraph P).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ s(a.1, b.1) ∈ P))

variable {P : Finset (Sym2 V)}

theorem edgeGraph_adj {a b : support P} : (edgeGraph P).Adj a b ↔ a ≠ b ∧ s(a.1, b.1) ∈ P :=
  Iff.rfl

/-- The endpoints of an edge of `P` lie in its support. -/
theorem mem_support_of_mem {e : Sym2 V} (he : e ∈ P) {u : V} (hu : u ∈ e) : u ∈ support P := by
  simp only [support, mem_filter, mem_univ, true_and]
  exact ⟨e, he, hu⟩

theorem mem_support_iff {u : V} : u ∈ support P ↔ ∃ e ∈ P, u ∈ e := by
  simp [support]

/-- An edge set of `H` has no loop. -/
theorem not_isDiag_of_subset {H : SimpleGraph V} [DecidableRel H.Adj] (hP : P ⊆ H.edgeFinset) :
    ∀ e ∈ P, ¬ e.IsDiag :=
  fun _ he => H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 (hP he))

/-- **The edges of `edgeGraph P`**, carried to `V`, are those of `P`, when `P` has no loop. -/
theorem image_edgeFinset_edgeGraph (hP : ∀ e ∈ P, ¬ e.IsDiag) :
    (edgeGraph P).edgeFinset.image (Sym2.map Subtype.val) = P := by
  ext e
  simp only [mem_image, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | h a b =>
      rw [Sym2.map_mk]
      exact ((SimpleGraph.mem_edgeSet _).1 he').2
  · intro he
    induction e using Sym2.ind with
    | h u w =>
      have hu := mem_support_of_mem he (Sym2.mem_mk_left u w)
      have hw := mem_support_of_mem he (Sym2.mem_mk_right u w)
      refine ⟨s(⟨u, hu⟩, ⟨w, hw⟩), (SimpleGraph.mem_edgeSet _).2 ⟨fun h => hP _ he ?_, he⟩, rfl⟩
      exact Sym2.mk_isDiag_iff.2 (congrArg Subtype.val h)

/-- **`edgeGraph P` has `|P|` edges** when `P` has no loop. -/
theorem card_edgeFinset_edgeGraph (hP : ∀ e ∈ P, ¬ e.IsDiag) :
    (edgeGraph P).edgeFinset.card = P.card := by
  conv_rhs => rw [← image_edgeFinset_edgeGraph hP]
  rw [card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- **The copy of a labelling of `edgeGraph P`** is the image of `P` under any map that agrees
with the labelling on the support. -/
theorem copyOf_edgeGraph {U : Type} [DecidableEq U] (hP : ∀ e ∈ P, ¬ e.IsDiag)
    (f : support P ↪ U) {g : V → U} (hg : ∀ u : support P, f u = g u.1) :
    copyOf (edgeGraph P) f = P.image (Sym2.map g) := by
  rw [copyOf_eq]
  conv_rhs => rw [← image_edgeFinset_edgeGraph hP, image_image]
  refine image_congr fun e _ => ?_
  induction e using Sym2.ind with
  | h a b => simp [hg]

/-- **The graph of `P` is `G`** when an injective map `g` from the vertices of `G` onto the support
of `P` carries the adjacency of `G` to `P`. -/
noncomputable def edgeGraphIso {U : Type} {G : SimpleGraph U} (g : U ↪ V)
    (hg : ∀ u, u ∈ support P ↔ ∃ a, g a = u)
    (hadj : ∀ a b, G.Adj a b ↔ a ≠ b ∧ s(g a, g b) ∈ P) : G ≃g edgeGraph P where
  toEquiv := Equiv.ofBijective (fun a => ⟨g a, (hg _).2 ⟨a, rfl⟩⟩)
    ⟨fun _ _ h => g.injective (congrArg Subtype.val h), fun u =>
      let ⟨a, ha⟩ := (hg u.1).1 u.2
      ⟨a, Subtype.ext ha⟩⟩
  map_rel_iff' {a b} := by
    change (⟨g a, _⟩ : support P) ≠ ⟨g b, _⟩ ∧ s(g a, g b) ∈ P ↔ G.Adj a b
    rw [hadj, ne_eq, Subtype.mk.injEq, g.injective.eq_iff, ne_eq]

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Without isolated vertices the support of `E(H)` is every vertex. -/
theorem support_edgeFinset (h : ∀ u, ∃ w, H.Adj u w) : support H.edgeFinset = univ := by
  ext u
  obtain ⟨w, hw⟩ := h u
  simp only [mem_univ, iff_true]
  exact mem_support_of_mem (SimpleGraph.mem_edgeFinset.2 ((SimpleGraph.mem_edgeSet H).2 hw))
    (Sym2.mem_mk_left u w)

/-- **Without isolated vertices the graph of `E(H)` is `H`.** -/
noncomputable def edgeGraphEdgeFinsetIso (h : ∀ u, ∃ w, H.Adj u w) :
    H ≃g edgeGraph H.edgeFinset :=
  edgeGraphIso (Function.Embedding.refl V)
    (fun u => by simp [support_edgeFinset h])
    (fun a b => by
      simp only [Function.Embedding.refl_apply, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      exact ⟨fun hab => ⟨hab.ne, hab⟩, fun hab => hab.2⟩)

end EdgeGraph

/-! ## Copies up to isomorphism, and two special patterns -/

section Iso

variable {V₁ V₂ U : Type} [Fintype V₁] [Fintype V₂] [Fintype U] {G₁ : SimpleGraph V₁}
  {G₂ : SimpleGraph V₂}

private theorem copies_subset_of_iso (e : G₁ ≃g G₂) (G : SimpleGraph U) :
    copies G₁ G ⊆ copies G₂ G := by
  intro C hC
  obtain ⟨f, hf, rfl⟩ := mem_copies.1 hC
  refine mem_copies.2 ⟨e.symm.toEquiv.toEmbedding.trans f, ?_, ?_⟩
  · rw [mem_labelings] at hf ⊢
    intro u w huw
    exact hf _ _ (e.symm.map_adj_iff.2 huw)
  · ext c
    simp only [mem_copyOf]
    constructor
    · rintro ⟨d, hd, rfl⟩
      induction d using Sym2.ind with
      | h a b =>
        refine ⟨s(e.symm a, e.symm b), (SimpleGraph.mem_edgeSet _).2
          (e.symm.map_adj_iff.2 ((SimpleGraph.mem_edgeSet _).1 hd)), ?_⟩
        simp
    · rintro ⟨d, hd, rfl⟩
      induction d using Sym2.ind with
      | h a b =>
        refine ⟨s(e a, e b), (SimpleGraph.mem_edgeSet _).2
          (e.map_adj_iff.2 ((SimpleGraph.mem_edgeSet _).1 hd)), ?_⟩
        simp

/-- **Copies depend on the pattern only up to isomorphism.** -/
theorem copies_eq_of_iso (e : G₁ ≃g G₂) (G : SimpleGraph U) : copies G₁ G = copies G₂ G :=
  (copies_subset_of_iso e G).antisymm (copies_subset_of_iso e.symm G)

end Iso

namespace Host

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  (T : Host ι W n)

/-- **Slot copies depend on the pattern only up to isomorphism.** -/
theorem slotCopies_eq_of_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) : T.slotCopies G₁ = T.slotCopies G₂ := by
  rw [slotCopies, slotCopies, copies_eq_of_iso e]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The copies of the graph of `E(H)` are the copies of `H`**, without isolated vertices. -/
theorem slotCopies_edgeGraph_edgeFinset {H : SimpleGraph V} [DecidableRel H.Adj]
    (h : ∀ u, ∃ w, H.Adj u w) : T.slotCopies (edgeGraph H.edgeFinset) = T.slotCopies H :=
  (T.slotCopies_eq_of_iso (edgeGraphEdgeFinsetIso h)).symm

/-- **The copies of one edge are the single slots.** -/
theorem slotCopies_edgeGraph_singleton {e : Sym2 V} (he : ¬ e.IsDiag) :
    T.slotCopies (edgeGraph {e}) = univ.image fun i => {i} := by
  have hP : ∀ e' ∈ ({e} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' h' => by
    rw [mem_singleton.1 h']
    exact he
  ext S
  simp only [mem_image, mem_univ, true_and]
  constructor
  · intro hS
    have h1 := card_of_mem_slotCopies hS
    rw [card_edgeFinset_edgeGraph hP, card_singleton] at h1
    obtain ⟨i, rfl⟩ := card_eq_one.1 h1
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    induction e using Sym2.ind with
    | h u w =>
    have huw : u ≠ w := fun h => he (Sym2.mk_isDiag_iff.2 h)
    obtain ⟨a, b, hab⟩ : ∃ a b, T.ends i = s(a, b) :=
      Sym2.ind (f := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (T.ends i)
    have hne : a ≠ b := fun h => T.not_isDiag i (hab ▸ Sym2.mk_isDiag_iff.2 h)
    have hsupp : ∀ v : support ({s(u, w)} : Finset (Sym2 V)), v.1 = u ∨ v.1 = w := by
      rintro ⟨v, hv⟩
      obtain ⟨e', he', hve⟩ := mem_support_iff.1 hv
      rw [mem_singleton.1 he'] at hve
      exact Sym2.mem_iff.1 hve
    let g : V → W := fun v => if v = u then a else b
    have hgu : g u = a := by simp [g]
    have hgw : g w = b := by simp [g, huw.symm]
    have hg : ∀ v : support ({s(u, w)} : Finset (Sym2 V)),
        (g v.1 = a ∧ v.1 = u) ∨ (g v.1 = b ∧ v.1 = w) := fun v =>
      (hsupp v).imp (fun h : v.1 = u => ⟨by rw [h, hgu], h⟩)
        (fun h : v.1 = w => ⟨by rw [h, hgw], h⟩)
    let f : support ({s(u, w)} : Finset (Sym2 V)) ↪ W :=
      ⟨fun v => g v.1, fun v v' h => by
        change g v.1 = g v'.1 at h
        rcases hg v with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hg v' with ⟨h2, e2⟩ | ⟨h2, e2⟩
        · exact Subtype.ext (e1.trans e2.symm)
        · exact absurd (h1.symm.trans (h.trans h2)) hne
        · exact absurd (h2.symm.trans (h.symm.trans h1)) hne
        · exact Subtype.ext (e1.trans e2.symm)⟩
    have hcopy : copyOf (edgeGraph {s(u, w)}) f = {s(a, b)} := by
      rw [copyOf_edgeGraph hP f (g := g) fun _ => rfl, image_singleton, Sym2.map_mk, hgu, hgw]
    refine mem_slotCopies.2 ⟨f, mem_labelings.2 fun v v' hvv' => ?_, ?_⟩
    · obtain ⟨hne', hmem⟩ := edgeGraph_adj.1 hvv'
      rw [mem_singleton, Sym2.eq_iff] at hmem
      refine T.top_adj.2 ⟨i, ?_⟩
      change T.ends i = s(g v.1, g v'.1)
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hgu, hgw, hab]
      · rw [h1, h2, hgu, hgw, hab, Sym2.eq_swap]
    · rw [hcopy]
      ext j
      rw [mem_pull, mem_singleton, mem_singleton, ← hab]
      exact T.ends_injective.eq_iff

end Host

/-! ## Critical copies, the critical count and the legal event -/

section Legal

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The critical edge sets** of `H`: nonempty, with `w(P) = w(H)` at `θ_P` (`Critical`). -/
noncomputable def critSets : Finset (Finset (Sym2 V)) := H.edgeFinset.powerset.filter (Critical H)

/-- **The critical copies in the host**: the slot sets of the copies, in the full host graph, of
the graphs of the critical edge sets of `H` on their supports, taken together, so that each slot
set counts once. -/
noncomputable def critCopies : Finset (Finset ι) :=
  (critSets H).biUnion fun P => T.slotCopies (edgeGraph P)

/-- The critical copies through the slot `a`. -/
noncomputable def critCopiesAt (a : ι) : Finset (Finset ι) := (critCopies T H).filter (a ∈ ·)

/-- **The critical count**: the number of critical copies through the slot `a` that are present
in `x`. -/
noncomputable def critCount (x : ι → Bool) (a : ι) : ℕ :=
  ((critCopiesAt T H a).filter (Present · x)).card

/-- **A legal input**: no copy of `H` is present, and every slot lies in at most `L_* = 2^m`
present critical copies. -/
def Legal (x : ι → Bool) : Prop :=
  (∀ C ∈ T.slotCopies H, ¬ Present C x) ∧ ∀ a, critCount T H x a ≤ Lstar H

noncomputable instance : DecidablePred (Legal T H) := fun _ => by
  unfold Legal; infer_instance

/-- **The cap witnesses**: the unions of `L_* + 1` distinct critical copies through one slot. -/
noncomputable def capWitnesses : Finset (Finset ι) :=
  univ.biUnion fun a =>
    ((critCopiesAt T H a).powersetCard (Lstar H + 1)).image fun 𝒮 => 𝒮.biUnion id

/-- **The legal family**: the minimal illegal supports, the slot sets whose indicator is illegal
while the indicator of each proper subset is legal. -/
noncomputable def legalFamily : Finset (Finset ι) := by
  classical
  exact univ.powerset.filter fun S =>
    ¬ Legal T H (fun i => decide (i ∈ S)) ∧ ∀ S' ⊂ S, Legal T H (fun i => decide (i ∈ S'))

variable {T H}

/-- `Avoids` is "no set present". -/
theorem avoids_iff_forall_not_present {F : Finset (Finset ι)} {x : ι → Bool} :
    Avoids F x ↔ ∀ S ∈ F, ¬ Present S x := by
  simp only [Avoids, Present, not_forall, Bool.not_eq_true, exists_prop]

/-- A set is present in the indicator of `S'` exactly when it lies in `S'`. -/
theorem present_indicator {S S' : Finset ι} :
    Present S (fun i => decide (i ∈ S')) ↔ S ⊆ S' := by
  simp only [Present, decide_eq_true_eq]
  rfl

theorem mem_critSets {P : Finset (Sym2 V)} : P ∈ critSets H ↔ Critical H P := by
  rw [critSets, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_critCopies {S : Finset ι} :
    S ∈ critCopies T H ↔ ∃ P, Critical H P ∧ S ∈ T.slotCopies (edgeGraph P) := by
  simp only [critCopies, mem_biUnion, mem_critSets]

theorem mem_critCopiesAt {a : ι} {S : Finset ι} :
    S ∈ critCopiesAt T H a ↔ S ∈ critCopies T H ∧ a ∈ S :=
  mem_filter

/-- A critical copy of `P` has `|P|` slots. -/
theorem card_of_mem_critCopies {S : Finset ι} (hS : S ∈ critCopies T H) :
    ∃ P, Critical H P ∧ S.card = P.card := by
  obtain ⟨P, hP, hS⟩ := mem_critCopies.1 hS
  exact ⟨P, hP, by rw [card_of_mem_slotCopies hS, card_edgeFinset_edgeGraph
    (not_isDiag_of_subset hP.1)]⟩

/-- **A critical copy has at most `m` slots.** -/
theorem card_le_of_mem_critCopies {S : Finset ι} (hS : S ∈ critCopies T H) :
    S.card ≤ H.edgeFinset.card := by
  obtain ⟨P, hP, h⟩ := card_of_mem_critCopies hS
  rw [h]
  exact card_le_card hP.1

/-- **A critical copy is nonempty.** -/
theorem nonempty_of_mem_critCopies {S : Finset ι} (hS : S ∈ critCopies T H) : S.Nonempty := by
  obtain ⟨P, hP, h⟩ := card_of_mem_critCopies hS
  exact card_pos.1 (h ▸ hP.2.1.card_pos)

/-- **Every copy of `H` is a critical copy**, when `H` has an edge and no isolated vertex. -/
theorem slotCopies_subset_critCopies (hE : H.edgeFinset.Nonempty) (h : ∀ u, ∃ w, H.Adj u w) :
    T.slotCopies H ⊆ critCopies T H := fun C hC =>
  mem_critCopies.2 ⟨H.edgeFinset, critical_edgeFinset hE,
    by rwa [T.slotCopies_edgeGraph_edgeFinset h]⟩

/-- **Every slot is a critical copy** when single edges are critical. -/
theorem singleton_mem_critCopies {e : Sym2 V} (he : Critical H {e}) (i : ι) :
    {i} ∈ critCopies T H :=
  mem_critCopies.2 ⟨{e}, he, by
    rw [T.slotCopies_edgeGraph_singleton
      (not_isDiag_of_subset he.1 e (mem_singleton_self e))]
    exact mem_image_of_mem _ (mem_univ i)⟩

/-- **The critical count is monotone** in the input. -/
theorem critCount_mono {x y : ι → Bool} (h : ∀ i, y i = true → x i = true) (a : ι) :
    critCount T H y a ≤ critCount T H x a :=
  card_le_card fun S hS => by
    rw [mem_filter] at hS ⊢
    exact ⟨hS.1, fun i hi => h i (hS.2 i hi)⟩

/-- **The critical count vanishes at an absent slot.** -/
theorem critCount_eq_zero {x : ι → Bool} {a : ι} (hx : x a = false) : critCount T H x a = 0 := by
  rw [critCount, card_eq_zero, filter_eq_empty_iff]
  intro S hS hP
  have := hP a (mem_critCopiesAt.1 hS).2
  rw [hx] at this
  exact Bool.false_ne_true this

/-- **Legality is decreasing.** -/
theorem Legal.mono {x y : ι → Bool} (hx : Legal T H x) (h : ∀ i, y i = true → x i = true) :
    Legal T H y :=
  ⟨fun C hC hy => hx.1 C hC fun i hi => h i (hy i hi),
    fun a => (critCount_mono h a).trans (hx.2 a)⟩

/-- **Legality**: the graph of `x` has no copy of `H`, and every slot lies in at most `L_*`
present critical copies. -/
theorem legal_iff {x : ι → Bool} :
    Legal T H x ↔ copies H (T.graph x) = ∅ ∧ ∀ a, critCount T H x a ≤ Lstar H := by
  rw [Legal, ← card_eq_zero, card_copies_graph, card_eq_zero, filter_eq_empty_iff]
  rfl

/-- **The all-zero input is legal** when `H` has an edge. -/
theorem legal_false (hE : H.edgeFinset.Nonempty) : Legal T H fun _ => false := by
  refine ⟨fun C hC hP => ?_, fun a => by rw [critCount_eq_zero rfl]; exact Nat.zero_le _⟩
  obtain ⟨i, hi⟩ := card_pos.1 (by rw [card_of_mem_slotCopies hC]; exact hE.card_pos)
  exact Bool.false_ne_true (hP i hi)

/-! ### Cap witnesses -/

theorem mem_capWitnesses {U : Finset ι} :
    U ∈ capWitnesses T H ↔
      ∃ a, ∃ 𝒮 ⊆ critCopiesAt T H a, 𝒮.card = Lstar H + 1 ∧ 𝒮.biUnion id = U := by
  simp only [capWitnesses, mem_biUnion, mem_univ, true_and, mem_image, mem_powersetCard,
    and_assoc]

/-- **A cap witness is nonempty**: it contains the slot of its critical copies. -/
theorem nonempty_of_mem_capWitnesses {U : Finset ι} (hU : U ∈ capWitnesses T H) : U.Nonempty := by
  obtain ⟨a, 𝒮, h𝒮, hcard, rfl⟩ := mem_capWitnesses.1 hU
  obtain ⟨S, hS⟩ := card_pos.1 (by omega : 0 < 𝒮.card)
  exact ⟨a, mem_biUnion.2 ⟨S, hS, (mem_critCopiesAt.1 (h𝒮 hS)).2⟩⟩

/-- **A cap witness lies inside no copy of `H`**: a copy has `m` slots, so only `2^m = L_*`
subsets, fewer than the `L_* + 1` critical copies of the witness. -/
theorem not_subset_of_mem_capWitnesses {U : Finset ι} (hU : U ∈ capWitnesses T H) {C : Finset ι}
    (hC : C ∈ T.slotCopies H) : ¬ U ⊆ C := by
  intro hUC
  obtain ⟨a, 𝒮, -, hcard, rfl⟩ := mem_capWitnesses.1 hU
  have hsub : 𝒮 ⊆ C.powerset := fun S hS =>
    mem_powerset.2 ((subset_biUnion_of_mem id hS).trans hUC)
  have h := card_le_card hsub
  rw [card_powerset, card_of_mem_slotCopies hC, hcard] at h
  exact (Nat.lt_succ_self _).not_ge h

/-- **A cap witness has at most `(L_* + 1) m` slots.** -/
theorem card_le_of_mem_capWitnesses {U : Finset ι} (hU : U ∈ capWitnesses T H) :
    U.card ≤ (Lstar H + 1) * H.edgeFinset.card := by
  obtain ⟨a, 𝒮, h𝒮, hcard, rfl⟩ := mem_capWitnesses.1 hU
  calc (𝒮.biUnion id).card ≤ ∑ S ∈ 𝒮, (id S).card := card_biUnion_le
    _ ≤ 𝒮.card • H.edgeFinset.card :=
        sum_le_card_nsmul _ _ _ fun S hS => card_le_of_mem_critCopies (mem_critCopiesAt.1 (h𝒮 hS)).1
    _ = (Lstar H + 1) * H.edgeFinset.card := by rw [hcard, smul_eq_mul]

/-- **Avoiding the cap witnesses is the count restriction**: every slot lies in at most `L_*`
present critical copies. -/
theorem avoids_capWitnesses_iff {x : ι → Bool} :
    Avoids (capWitnesses T H) x ↔ ∀ a, critCount T H x a ≤ Lstar H := by
  rw [avoids_iff_forall_not_present]
  constructor
  · intro h a
    by_contra hlt
    obtain ⟨𝒮, h𝒮, hcard⟩ := exists_subset_card_eq
      (show Lstar H + 1 ≤ ((critCopiesAt T H a).filter (Present · x)).card by
        rw [not_le] at hlt
        exact hlt)
    refine h (𝒮.biUnion id) (mem_capWitnesses.2 ⟨a, 𝒮, h𝒮.trans (filter_subset _ _), hcard, rfl⟩)
      fun i hi => ?_
    obtain ⟨S, hS, hiS⟩ := mem_biUnion.1 hi
    exact (mem_filter.1 (h𝒮 hS)).2 i hiS
  · intro h U hU hP
    obtain ⟨a, 𝒮, h𝒮, hcard, rfl⟩ := mem_capWitnesses.1 hU
    have hsub : 𝒮 ⊆ (critCopiesAt T H a).filter (Present · x) := fun S hS =>
      mem_filter.2 ⟨h𝒮 hS, fun i hi => hP i (mem_biUnion.2 ⟨S, hS, hi⟩)⟩
    have h1 := card_le_card hsub
    have h2 := h a
    rw [critCount] at h2
    omega

variable (T H) in
/-- **The cap witnesses as an extra family** for the laws of milestone E1a. -/
noncomputable def capFamily : ExtraFamily T H where
  sets := capWitnesses T H
  nonempty _ hU := nonempty_of_mem_capWitnesses hU
  not_subset _ hU _ hC := not_subset_of_mem_capWitnesses hU hC

@[simp] theorem capFamily_sets : (capFamily T H).sets = capWitnesses T H := rfl

/-- **Forbidding the copies and the cap witnesses is legality.** -/
theorem avoids_slotCopies_union_capWitnesses_iff {x : ι → Bool} :
    Avoids (T.slotCopies H ∪ capWitnesses T H) x ↔ Legal T H x := by
  rw [avoids_union_iff, avoids_capWitnesses_iff, avoids_iff_forall_not_present]
  rfl

/-! ### The legal family -/

theorem mem_legalFamily {S : Finset ι} :
    S ∈ legalFamily T H ↔
      ¬ Legal T H (fun i => decide (i ∈ S)) ∧ ∀ S' ⊂ S, Legal T H (fun i => decide (i ∈ S')) := by
  rw [legalFamily, mem_filter]
  exact and_iff_right (mem_powerset.2 (subset_univ _))

/-- **Legality is avoiding the minimal illegal supports.** -/
theorem avoids_legalFamily_iff {x : ι → Bool} : Avoids (legalFamily T H) x ↔ Legal T H x := by
  rw [avoids_iff_forall_not_present]
  constructor
  · intro h
    by_contra hx
    set S₀ : Finset ι := univ.filter fun i => x i = true with hS₀
    have hx0 : (fun i => decide (i ∈ S₀)) = x := by
      funext i
      simp [hS₀]
    obtain ⟨S, hS, hmin⟩ := exists_min_image
      (S₀.powerset.filter fun S => ¬ Legal T H (fun i => decide (i ∈ S))) card
      ⟨S₀, mem_filter.2 ⟨mem_powerset_self _, by rwa [hx0]⟩⟩
    obtain ⟨hSS₀, hSill⟩ := mem_filter.1 hS
    refine h S (mem_legalFamily.2 ⟨hSill, fun S' hS' => ?_⟩) fun i hi => ?_
    · by_contra hS'ill
      have := hmin S' (mem_filter.2
        ⟨mem_powerset.2 (hS'.subset.trans (mem_powerset.1 hSS₀)), hS'ill⟩)
      exact (card_lt_card hS').not_ge this
    · exact (mem_filter.1 (mem_powerset.1 hSS₀ hi)).2
  · intro hx S hS hP
    exact (mem_legalFamily.1 hS).1 (hx.mono fun i hi => hP i (by simpa using hi))

/-- **A minimal illegal support is a copy of `H` or a cap witness.** -/
theorem legalFamily_subset : legalFamily T H ⊆ T.slotCopies H ∪ capWitnesses T H := by
  intro S hS
  obtain ⟨hill, hmin⟩ := mem_legalFamily.1 hS
  rw [mem_union]
  rw [Legal, not_and_or] at hill
  rcases hill with h | h
  · push Not at h
    obtain ⟨C, hC, hP⟩ := h
    left
    rcases eq_or_ssubset_of_subset (present_indicator.1 hP) with rfl | hlt
    · exact hC
    · exact absurd (present_indicator.2 subset_rfl) ((hmin C hlt).1 C hC)
  · push Not at h
    obtain ⟨a, ha⟩ := h
    right
    obtain ⟨𝒮, h𝒮, hcard⟩ := exists_subset_card_eq
      (show Lstar H + 1 ≤ ((critCopiesAt T H a).filter
        (Present · fun i => decide (i ∈ S))).card from ha)
    have hU : 𝒮.biUnion id ∈ capWitnesses T H :=
      mem_capWitnesses.2 ⟨a, 𝒮, h𝒮.trans (filter_subset _ _), hcard, rfl⟩
    have hUS : 𝒮.biUnion id ⊆ S :=
      biUnion_subset.2 fun S' hS' => present_indicator.1 (mem_filter.1 (h𝒮 hS')).2
    rcases eq_or_ssubset_of_subset hUS with heq | hlt
    · rwa [← heq]
    · have hleg := (hmin _ hlt).2 a
      have hsub : 𝒮 ⊆ (critCopiesAt T H a).filter
          (Present · fun i => decide (i ∈ 𝒮.biUnion id)) := fun S' hS' =>
        mem_filter.2 ⟨(mem_filter.1 (h𝒮 hS')).1, present_indicator.2 (subset_biUnion_of_mem id hS')⟩
      have h1 := card_le_card hsub
      rw [critCount] at hleg
      omega

/-- **Every copy of `H` is a minimal illegal support**: a proper subset of a copy contains no copy
(it has fewer than `m` slots) and at most `2^m = L_*` slot sets. -/
theorem slotCopies_subset_legalFamily : T.slotCopies H ⊆ legalFamily T H := by
  intro C hC
  refine mem_legalFamily.2 ⟨fun h => h.1 C hC (present_indicator.2 subset_rfl),
    fun S' hS' => ⟨fun C' hC' hP => ?_, fun a => ?_⟩⟩
  · have h1 := card_le_card (present_indicator.1 hP)
    have h2 := card_lt_card hS'
    rw [card_of_mem_slotCopies hC'] at h1
    rw [card_of_mem_slotCopies hC] at h2
    omega
  · calc critCount T H _ a ≤ S'.powerset.card :=
          card_le_card fun S hS => mem_powerset.2 (present_indicator.1 (mem_filter.1 hS).2)
      _ = 2 ^ S'.card := card_powerset _
      _ ≤ 2 ^ H.edgeFinset.card := Nat.pow_le_pow_right (by norm_num)
          ((card_le_card hS'.subset).trans (card_of_mem_slotCopies hC).le)
      _ = Lstar H := rfl

/-- **A minimal illegal support has at most `(L_* + 1) m` slots.** -/
theorem card_le_of_mem_legalFamily {S : Finset ι} (hS : S ∈ legalFamily T H) :
    S.card ≤ (Lstar H + 1) * H.edgeFinset.card := by
  rcases mem_union.1 (legalFamily_subset hS) with h | h
  · rw [card_of_mem_slotCopies h]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact card_le_of_mem_capWitnesses h

/-- **A minimal illegal support is nonempty** when `H` has an edge. -/
theorem nonempty_of_mem_legalFamily (hE : H.edgeFinset.Nonempty) {S : Finset ι}
    (hS : S ∈ legalFamily T H) : S.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact (mem_legalFamily.1 hS).1 (by simpa using legal_false (T := T) hE)

/-- **The witness lemma**: an illegal input contains a present minimal illegal support, of at
most `(L_* + 1) m` slots. -/
theorem exists_witness_of_not_legal {x : ι → Bool} (hx : ¬ Legal T H x) :
    ∃ S ∈ legalFamily T H, Present S x ∧ S.card ≤ (Lstar H + 1) * H.edgeFinset.card := by
  rw [← avoids_legalFamily_iff, avoids_iff_forall_not_present] at hx
  push Not at hx
  obtain ⟨S, hS, hP⟩ := hx
  exact ⟨S, hS, hP, card_le_of_mem_legalFamily hS⟩

/-- **The combined identity**: forbidding the copies of `H` and the cap witnesses is avoiding the
minimal illegal supports (both are legality). -/
theorem avoids_slotCopies_union_capFamily_iff {x : ι → Bool} :
    Avoids (T.slotCopies H ∪ (capFamily T H).sets) x ↔ Avoids (legalFamily T H) x :=
  avoids_slotCopies_union_capWitnesses_iff.trans avoids_legalFamily_iff.symm

end Legal

/-! ## The laws at the cap witnesses -/

section Laws

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
  (hE : H.edgeFinset.Nonempty) (q : Density)

/-- **The allowed inputs of the law of copies with the cap witnesses are the legal inputs.** -/
theorem avoids_subCB_capFamily_iff {x : ι → Bool} :
    Avoids (Extra.subCB T H hE (capFamily T H) q).forbidden x ↔ Legal T H x :=
  avoids_slotCopies_union_capWitnesses_iff

/-- **The negative law at the cap witnesses is the prior conditioned on legality**: its support
is the legal inputs. -/
theorem mass_pos_negDist_capFamily_iff {x : ι → Bool} :
    0 < (Extra.negDist T H hE (capFamily T H) q).mass x ↔ Legal T H x := by
  rw [Extra.mass_pos_negDist_iff, legal_iff, capFamily_sets, avoids_capWitnesses_iff]

/-- **The event `G_C` at the cap witnesses**: after filling in `C`, `UniqueCopy` holds (the
present copies are exactly `C`: when `C` is a copy, `C` is the only copy; when `C` is not a copy,
no copy is present), and every slot then lies in at most `L_*` present critical copies. -/
theorem plantOK_capFamily_iff (C : Finset ι) (x : ι → Bool) :
    Extra.PlantOK T H (capFamily T H) C x ↔
      UniqueCopy T H C (setC C C x) ∧ ∀ a, critCount T H (setC C C x) a ≤ Lstar H :=
  and_congr_right' avoids_capWitnesses_iff

/-- **The support of the planted law at the cap witnesses**: `C` is the only copy, and every slot
lies in at most `L_*` present critical copies. -/
theorem mass_pos_posDist_capFamily_iff (C : T.Copy H) (y : ι → Bool) :
    0 < (Extra.posDist T H hE (capFamily T H) q C).mass y ↔
      UniqueCopy T H C.1 y ∧ ∀ a, critCount T H y a ≤ Lstar H := by
  rw [Extra.mass_pos_posDist_iff, capFamily_sets, avoids_capWitnesses_iff]

end Laws

end QuantumQueryProblems.FourCycle.Subgraph
