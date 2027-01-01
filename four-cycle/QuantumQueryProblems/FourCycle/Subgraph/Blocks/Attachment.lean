import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Structure

set_option linter.style.header false

/-!
# Block transfer: the attachment gadget and the deterministic transfer

Milestone B0 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, second part: the graph reduction from
detecting a block `B` to detecting a connected pattern `H`, from the prototype
`BlockTransfer.lean`. Graph theory only; the query simulation is B1.

**The gadget.** Fix a layout `L` of `B` in `H` and a root label `b : I`. Identify all roots
`core i` with the single tag `core b` (`Layout.tag`); the other vertices keep their names, so a
tag off the root lies in exactly one branch (`Layout.unique_role`), and `Layout.readTag i`
recovers the vertex of branch `i` from its tag. For an input graph `G` on `X`,
`L.attach b G` is the graph on `X × V` with

* the edges of `G` between root tags, `(x, core b) ~ (y, core b)` for `G.Adj x y`; and
* at each `x : X`, a private copy of every branch, glued at the common root `(x, core b)`:
  `(x, s) ~ (x, s')` when `s` and `s'` are tags of one branch `i` whose vertices are adjacent
  in `H`.

Only the first kind of edge depends on `G`. The vertices `(x, core i)` with `i ≠ b` are no tag,
so they are isolated padding.

**Forward** (`Layout.forward`). A copy `e` of `B` in `G` lifts to a copy of `H`: a vertex `u` of
`H` goes to `(e (role u), tag u)`.

**Backward** (`Layout.backward`, `Layout.disjoint_branches`). Suppose `B ⋢ G` and `a` is a copy
of `H` in the gadget. A copy of `B` in the gadget must leave the root layer (else its first
coordinates would be a copy of `B` in `G`, `Layout.has_nonroot`), so by `NoCut.stays` it lies in
one private side `{x} × branch i`, and reading the tags back gives a copy of `B` in one branch of
`H`, hence in the exposed branch `b` (`Layout.in_one_side`). Given any choice `ρ x` of one
branch per vertex `x` such that every copy of `B` in `H` is sent by `a` into one side
`{x} × branch (ρ x)`, `disjoint_branches` derives a contradiction: the sides are pairwise
vertex-disjoint (the distinguished private branches share no vertex, not even a root, as
different `x` give different first coordinates), so the inverse image `T` of the side of
`L.core` is closed under every copy meeting it, also at the root; and reading `a` back on `T` is
a map `f` that is injective on `T` only and misses `core j` for every `j ≠ ρ x`, which
`no_escape` rules out. If `a` never reaches the root `(x, core b)`, `T` is all of `V` and the
contradiction is direct.

**The transfer** (`Layout.transfer`, `block_transfer`, `maximum_block_transfer`). If `H` is
connected and finite, `B` is `NoCut` on a nontrivial vertex type and the branch `b` is exposed,
then `H ⊑ L.attach b G ↔ B ⊑ G` for every `G`. With `MostEdges B H` every copy is the core of a
layout (`layout_of_most_edges`), `exposed_layout` supplies an exposed layout, and
`maximum_block_transfer` states the reduction with the input vertex type `X` fixed first and the
layout and the root chosen **before** the input graph `G` on `X`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open SimpleGraph Function Set
open scoped SimpleGraph

variable {V I X : Type} {H : SimpleGraph V} {B : SimpleGraph I}

namespace Layout

variable (L : Layout B H) (b : I)
variable [DecidableEq V]

/-- **The tag of a vertex** in the gadget, with all the roots identified with `core b`. The
unused root tags are isolated padding vertices. -/
def tag (u : V) : V := if u = L.core (L.role u) then L.core b else u

/-- **Read a tag back** as the vertex of the branch `i`. -/
def readTag (i : I) (z : V) : V := if z = L.core b then L.core i else z

@[simp] lemma tag_core (i : I) : L.tag b (L.core i) = L.core b := by
  simp [tag, L.back]

lemma tag_ne {u : V} (h : u ≠ L.core (L.role u)) : L.tag b u ≠ L.core b := by
  rw [tag, ite_eq_right h]
  intro he
  exact h (by rw [he, L.back])

lemma read_tag (u : V) (i : I) (h : L.role u = i) :
    L.readTag b i (L.tag b u) = u := by
  subst i
  by_cases hu : u = L.core (L.role u)
  · rw [readTag, show L.tag b u = L.core b by rw [tag, ite_eq_left hu], ite_eq_left rfl]
    exact hu.symm
  · rw [readTag, ite_eq_right (L.tag_ne b hu), tag, ite_eq_right hu]

/-- **The tags of one branch** `i`, including the common root. -/
def OnBranch (i : I) (z : V) : Prop := ∃ u, L.role u = i ∧ L.tag b u = z

lemma root_on (i : I) : L.OnBranch b i (L.core b) :=
  ⟨L.core i, L.back i, L.tag_core b i⟩

lemma on_role {z : V} {i : I} (h : L.OnBranch b i z) :
    L.role (L.readTag b i z) = i ∧ L.tag b (L.readTag b i z) = z := by
  obtain ⟨u, hu, rfl⟩ := h
  rw [L.read_tag b u i hu]
  exact ⟨hu, rfl⟩

/-- A tag off the root lies in only one branch. -/
lemma unique_role {z : V} {i j : I} (hi : L.OnBranch b i z)
    (hj : L.OnBranch b j z) (hz : z ≠ L.core b) : i = j := by
  have ha := (L.on_role b hi).1
  have hb := (L.on_role b hj).1
  simp only [readTag, ite_eq_right hz] at ha hb
  exact ha.symm.trans hb

variable (G : SimpleGraph X)

/-- **The attachment gadget**: an input graph `G` on its root layer, with one private copy of the
union of the rooted branches at each vertex. Only the first disjunct depends on `G`. -/
def attach : SimpleGraph (X × V) where
  Adj p q :=
    (p.2 = L.core b ∧ q.2 = L.core b ∧ G.Adj p.1 q.1) ∨
    (p.1 = q.1 ∧ ∃ i, L.OnBranch b i p.2 ∧ L.OnBranch b i q.2 ∧
      H.Adj (L.readTag b i p.2) (L.readTag b i q.2))
  symm := by
    constructor
    intro p q h
    rcases h with ⟨hp, hq, hg⟩ | ⟨h, i, hp, hq, ha⟩
    · exact Or.inl ⟨hq, hp, hg.symm⟩
    · exact Or.inr ⟨h.symm, i, hq, hp, ha.symm⟩
  loopless := by
    constructor
    intro p h
    rcases h with ⟨_, _, hg⟩ | ⟨_, _, _, _, ha⟩
    · exact hg.ne rfl
    · exact ha.ne rfl

/-- **Lift an input copy** along its prescribed branches: `u ↦ (e (role u), tag u)`. -/
def liftCopy (e : B.Copy G) : H.Copy (L.attach b G) := by
  let f : V → X × V := fun u => (e (L.role u), L.tag b u)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro u w huw
    by_cases he : L.role u = L.role w
    · refine Or.inr ⟨congrArg e he, L.role u, ⟨u, rfl, rfl⟩, ⟨w, he.symm, rfl⟩, ?_⟩
      change H.Adj (L.readTag b (L.role u) (L.tag b u))
        (L.readTag b (L.role u) (L.tag b w))
      rw [L.read_tag b u _ rfl, L.read_tag b w _ he.symm]
      exact huw
    · obtain ⟨hu, hw, hg⟩ := L.cross huw he
      exact Or.inl ⟨(congrArg (L.tag b) hu).trans (L.tag_core b _),
        (congrArg (L.tag b) hw).trans (L.tag_core b _), e.toHom.map_rel' hg⟩
  · intro u w he
    change f u = f w at he
    have hh : L.role u = L.role w := e.injective (congrArg Prod.fst he)
    have hz : L.tag b u = L.tag b w := congrArg Prod.snd he
    exact (L.read_tag b u _ hh).symm.trans
      ((congrArg (L.readTag b (L.role w)) hz).trans (L.read_tag b w _ rfl))

/-- **Forward direction**: a copy of `B` in `G` gives a copy of `H` in the gadget. -/
lemma forward (e : B.Copy G) : H ⊑ L.attach b G :=
  ⟨L.liftCopy b G e⟩

/-- **A private side**: the branch `i` over the vertex `x` of the input graph. -/
def side (x : X) (i : I) : Set (X × V) := {p | p.1 = x ∧ L.OnBranch b i p.2}

/-- A private side is attached at the root `(x, core b)` over `x`. -/
lemma side_attached (x : X) (i : I) :
    Attached (L.attach b G) (L.side b x i) (x, L.core b) := by
  refine ⟨⟨rfl, L.root_on b _⟩, ?_⟩
  intro p q h hp hq
  apply Prod.ext hp.1
  by_contra hne
  rcases h with ⟨he, _, _⟩ | ⟨hfg, k, hpk, hqk, _⟩
  · exact hne he
  · have hk := L.unique_role b hp.2 hpk hne
    exact hq ⟨hfg.symm.trans hp.1, hk.symm ▸ hqk⟩

/-- An edge inside a private side reads back to an edge of `H`. -/
lemma side_adj {p q : X × V} {x : X} {i : I}
    (h : (L.attach b G).Adj p q) (hp : p ∈ L.side b x i) (hq : q ∈ L.side b x i) :
    H.Adj (L.readTag b i p.2) (L.readTag b i q.2) := by
  have he : p.1 = q.1 := hp.1.trans hq.1.symm
  rcases h with ⟨_, _, hg⟩ | ⟨_, k, hpk, hqk, ha⟩
  · exact (hg.ne he).elim
  · have hik : i = k := by
      by_cases h₁ : p.2 = L.core b
      · refine L.unique_role b hq.2 hqk ?_
        intro h₂
        exact ha.ne (congrArg (L.readTag b k) (h₁.trans h₂.symm))
      · exact L.unique_role b hp.2 hpk h₁
    exact hik ▸ ha

/-- Reading back is injective on a private side. -/
lemma side_inj {x : X} {i : I} : InjOn (fun p : X × V => L.readTag b i p.2)
    (L.side b x i) := by
  intro p hp q hq he
  apply Prod.ext (hp.1.trans hq.1.symm)
  exact (L.on_role b hp.2).2.symm.trans
    ((congrArg (L.tag b) he).trans (L.on_role b hq.2).2)

/-- If `B ⋢ G`, a copy of `B` in the gadget leaves the root layer. -/
lemma has_nonroot (hg : ¬ B ⊑ G) (a : B.Copy (L.attach b G)) :
    ∃ t, (a t).2 ≠ L.core b := by
  classical
  -- If all images are roots, projecting the first coordinates gives a forbidden copy in G.
  by_contra! hall
  apply hg
  refine ⟨⟨⟨fun i => (a i).1, ?_⟩, ?_⟩⟩
  · intro i j hij
    have ha : (L.attach b G).Adj (a i) (a j) := a.toHom.map_rel' hij
    rcases ha with ⟨_, _, h⟩ | ⟨_, k, _, _, hk⟩
    · exact h
    · exact (hk.ne (congrArg (L.readTag b k) ((hall i).trans (hall j).symm))).elim
  · intro i j h
    exact a.injective (Prod.ext h ((hall i).trans (hall j).symm))

/-- If `B ⋢ G` and the branch `b` is exposed, a copy of `B` in the gadget lies in one private
copy of the branch `b`. -/
lemma in_one_side [Nontrivial I] (hb : NoCut B) (hf : L.Exposed b)
    (hg : ¬ B ⊑ G) (a : B.Copy (L.attach b G)) :
    ∃ x : X, ∀ t, a t ∈ L.side b x b := by
  classical
  obtain ⟨t, ht⟩ := L.has_nonroot b G hg a
  obtain ⟨j, hj⟩ := hb.has_neighbor t
  have hj' : (L.attach b G).Adj (a t) (a j) := a.toHom.map_rel' hj
  rcases hj' with ⟨ht', _⟩ | ⟨_, i, hi, _⟩
  · exact (ht ht').elim
  let x := (a t).1
  have hs := hb.stays a (L.side_attached b G x i) t ⟨rfl, hi⟩
    (fun he => ht (congrArg Prod.snd he))
  let g : B.Copy H :=
    ⟨⟨fun k => L.readTag b i (a k).2, fun {k l} hkl =>
      L.side_adj b G (a.toHom.map_rel' hkl) (hs k) (hs l)⟩,
      fun {k l} he => a.injective (L.side_inj b (hs k) (hs l) he)⟩
  have hib := hf g i (fun k => (L.on_role b (hs k).2).1)
  exact ⟨x, hib ▸ hs⟩

/-- **Disjoint branches.** Let `a` be a copy of `H` in the gadget and `ρ` pick one branch at
every input vertex. It is impossible that `a` sends every copy of `B` in `H` into a single side
`{x} × branch (ρ x)`. The chosen sides are pairwise vertex-disjoint. -/
lemma disjoint_branches [Finite V] [Nontrivial I] (hc : H.Connected)
    (a : H.Copy (L.attach b G)) (ρ : X → I)
    (hlocal : ∀ e : B.Copy H, ∃ x, ∀ i, a (e i) ∈ L.side b x (ρ x)) : False := by
  classical
  obtain ⟨x, hx⟩ := hlocal L.core
  let T : Set V := a ⁻¹' L.side b x (ρ x)
  have hcore : ∀ i, L.core i ∈ T := hx
  have hclosed : ∀ (e : B.Copy H) (i : I), e i ∈ T → ∀ j, e j ∈ T := by
    intro e i hi j
    obtain ⟨y, hy⟩ := hlocal e
    have hyx : y = x := (hy i).1.symm.trans (show (a (e i)).1 = x from hi.1)
    subst y
    exact hy j
  let f : V → V := fun v => if v ∈ T then L.readTag b (ρ x) (a v).2 else L.core (ρ x)
  have hing : InjOn f T := by
    intro u hu w hw he
    simp only [f, ite_eq_left hu, ite_eq_left hw] at he
    exact a.injective (L.side_inj b (show a u ∈ L.side b x (ρ x) from hu)
      (show a w ∈ L.side b x (ρ x) from hw) he)
  have missed : ∀ u ∈ T, L.role (f u) = ρ x := by
    intro u hu
    rw [show f u = L.readTag b (ρ x) (a u).2 from ite_eq_left hu]
    exact (L.on_role b hu.2).1
  obtain ⟨j, hj⟩ := exists_ne (ρ x)
  have hmiss : ∀ u ∈ T, f u ≠ L.core j := by
    intro u hu he
    exact hj (((L.back j).symm.trans (congrArg L.role he.symm)).trans (missed u hu))
  have hsep : ∀ ⦃u w⦄, H.Adj u w → u ∈ T → w ∉ T → a u = (x, L.core b) :=
    fun {_ _} ha hu hw => (L.side_attached b G x (ρ x)).2 (a.toHom.map_rel' ha) hu hw
  have hr : ∃ r, a r = (x, L.core b) := by
    by_contra hn
    have hall : ∀ u, u ∈ T := by
      have spread : ∀ {u w}, H.Walk u w → u ∈ T → w ∈ T := by
        intro u w p
        induction p with
        | nil => exact id
        | @cons s t w hst p ih =>
          intro hs
          apply ih
          by_contra ht
          exact hn ⟨s, hsep hst hs ht⟩
      intro u
      obtain ⟨p⟩ := hc.preconnected (L.core b) u
      exact spread p (hcore b)
    have hin : Injective f := fun {u w} he => hing (hall u) (hall w) he
    obtain ⟨u, hu⟩ := Finite.surjective_of_injective hin (L.core j)
    exact hmiss u (hall u) hu
  obtain ⟨r, hr⟩ := hr
  have hrt : r ∈ T := by
    change a r ∈ L.side b x (ρ x)
    rw [hr]
    exact (L.side_attached b G x (ρ x)).1
  have ht : Attached H T r :=
    ⟨hrt, fun {_ _} h hu hw => a.injective ((hsep h hu hw).trans hr.symm)⟩
  have hfr : f r = L.core (ρ x) := by simp [f, hrt, hr, readTag]
  have hm : ∀ ⦃u w⦄, H.Adj u w → u ∈ T → w ∈ T → H.Adj (f u) (f w) := by
    intro u w ha hu hw
    simp only [f, ite_eq_left hu, ite_eq_left hw]
    exact L.side_adj b G (a.toHom.map_rel' ha) (show a u ∈ L.side b x (ρ x) from hu)
      (show a w ∈ L.side b x (ρ x) from hw)
  obtain ⟨u, hu, he⟩ := no_escape hc ht f (fun u h => (ite_eq_right h).trans hfr.symm)
    hing hm hclosed L.core (ρ x) j hfr.symm (hcore (ρ x))
  exact hmiss u hu he

/-- **Backward direction**: with an exposed branch, a copy of `H` in the gadget forces a copy of
`B` in the input graph. -/
lemma backward [Finite V] [Nontrivial I] (hc : H.Connected) (hb : NoCut B)
    (hf : L.Exposed b) (a : H.Copy (L.attach b G)) : B ⊑ G := by
  by_contra hg
  exact L.disjoint_branches b G hc a (fun _ => b)
    (fun e => L.in_one_side b G hb hf hg (a.comp e))

/-- **The transfer for one exposed layout**: `H ⊑ L.attach b G ↔ B ⊑ G`. -/
theorem transfer [Finite V] [Nontrivial I] (hc : H.Connected) (hb : NoCut B)
    (hf : L.Exposed b) : H ⊑ L.attach b G ↔ B ⊑ G :=
  ⟨fun ⟨e⟩ => L.backward b G hc hb hf e, fun ⟨e⟩ => L.forward b G e⟩

end Layout

/-- **The transfer when every copy has a layout.** The layout and the root are chosen before the
input graph. -/
theorem block_transfer [Finite V] [Nontrivial I] [DecidableEq V]
    (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H)
    (hall : ∀ e : B.Copy H, ∃ L : Layout B H, L.core = e) :
    ∃ (L : Layout B H) (b : I), ∀ (G : SimpleGraph X), H ⊑ L.attach b G ↔ B ⊑ G := by
  obtain ⟨z⟩ := hc.nonempty
  obtain ⟨L, b, hf⟩ := exposed_layout hc z ex hall
  exact ⟨L, b, fun G => L.transfer b G hc hb hf⟩

/-- **The deterministic graph reduction from a block of maximum edge count.** For a connected
finite `H` and a nontrivial `NoCut` block `B ⊑ H` with `MostEdges B H`, one layout and one root,
chosen before the input graph, give `H ⊑ L.attach b G ↔ B ⊑ G` for every `G`. -/
theorem maximum_block_transfer [Finite V] [Nontrivial I] [DecidableEq V]
    (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H) :
    ∃ (L : Layout B H) (b : I), ∀ (G : SimpleGraph X), H ⊑ L.attach b G ↔ B ⊑ G :=
  block_transfer hc hb ex (layout_of_most_edges hb hm)

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
