import QuantumQueryProblems.FourCycle.Subgraph.Basic
import QuantumQueryProblems.FourCycle.Subgraph.Balance
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Subgraph detection: the four patterns and their hypotheses

Milestone S0 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`. The patterns of section 2.2 of the
plan, frozen for the subgraph track: `K23` and `K33` (complete bipartite graphs), `C6` (the
six-cycle, Mathlib's `cycleGraph 6`) and `heawood` (the Heawood graph, the incidence graph of the
Fano plane on `ZMod 7 ⊕ ZMod 7`), with their decidability instances. Then:

* the edge counts `6, 9, 6, 21` and the exponents of the four targets,
  `expo K23 2 = 11/10`, `expo K33 2 = 9/8`, `expo C6 4 = 16/15`, `expo heawood 4 = 17/15`,
  and the regression values `19/18`, `13/12` for `C₄ = cycleGraph 4` at `d = 1, 2` and `21/20`,
  `53/50` for `C₆` at `d = 2, 3`;
* `InterpHyp` for each target at its degree: `interpHyp_K23`, `interpHyp_K33` (`d = 2`),
  `interpHyp_C6`, `interpHyp_heawood` (`d = 4`); a pattern satisfying `InterpHyp` has no isolated
  vertex (`InterpHyp.noIsolated`), the hypothesis of the transport.

The fields of `InterpHyp` are proved as follows. Connectivity: every vertex is within distance
three of a root (`connected_of_root`, checked by `decide`), or Mathlib's `cycleGraph_connected`.
Minimum degree: `decide`. Strict 2-balance (`strict2bal_of_masks`): its integer form
`a|J| + 2b < b|supp J| + a` (`strict2bal_of_nat`, with `v = a + 2` vertices and `b + 1` edges)
follows from the bit-mask checks of `Subgraph.Balance` over all vertex sets of the pattern. The
edges of `J` are distinct edges spanned by `supp J`, so `|J|` is at most the number of edges
spanned by the mask of `supp J` (`card_le_ecount`); every vertex set has a mask (`exists_mask`),
whose bit count is its size (`card_maskSet`); and when `supp J` is the whole vertex set, `|J| ≤ b`
suffices. Short edge sets are forests: a cycle in the graph of an edge set `J` of `H` has length
at most `|J|` (its edges are distinct), its length is even when `H` has a proper 2-colouring, and a
cycle of length four in `H` is a four-cycle (`HasFourCycle`); so `|J| ≤ 3` suffices for a
bipartite `H` (`acyclic_of_card_le_three`), and `|J| ≤ 5` for a bipartite `H` without four-cycles
(`acyclic_of_card_le_five`), the latter checked through common neighbours.
-/

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph

open Lower Plain

/-! ## The patterns (section 2.2 of the plan) -/

/-- Points and lines of the Fano plane: `x ~ y ↔ y − x ∈ {0, 1, 3}` in `ZMod 7`. -/
def heawoodRel : ZMod 7 ⊕ ZMod 7 → ZMod 7 ⊕ ZMod 7 → Prop
  | .inl x, .inr y => y - x ∈ ({0, 1, 3} : Finset (ZMod 7))
  | .inr y, .inl x => y - x ∈ ({0, 1, 3} : Finset (ZMod 7))
  | _, _ => False

def heawood : SimpleGraph (ZMod 7 ⊕ ZMod 7) where
  Adj := heawoodRel
  symm := ⟨by intro u w h; cases u <;> cases w <;> simp_all [heawoodRel]⟩
  loopless := ⟨by intro u h; cases u <;> simp [heawoodRel] at h⟩

abbrev K23 : SimpleGraph (Fin 2 ⊕ Fin 3) := completeBipartiteGraph (Fin 2) (Fin 3)
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)
abbrev C6 : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6

instance : DecidableRel heawoodRel := fun u w => by
  cases u <;> cases w <;> unfold heawoodRel <;> infer_instance

instance : DecidableRel heawood.Adj := inferInstanceAs (DecidableRel heawoodRel)

instance : DecidableRel K23.Adj := fun v w =>
  inferInstanceAs (Decidable ((v.isLeft ∧ w.isRight) ∨ (v.isRight ∧ w.isLeft)))

instance : DecidableRel K33.Adj := fun v w =>
  inferInstanceAs (Decidable ((v.isLeft ∧ w.isRight) ∨ (v.isRight ∧ w.isLeft)))

/-! ## Edge counts and exponents -/

theorem card_edgeFinset_K23 : K23.edgeFinset.card = 6 := by decide

theorem card_edgeFinset_K33 : K33.edgeFinset.card = 9 := by decide

theorem card_edgeFinset_C6 : C6.edgeFinset.card = 6 := by decide

theorem card_edgeFinset_heawood : heawood.edgeFinset.card = 21 := by decide

theorem card_edgeFinset_C4 : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by decide

/-- `K₂,₃` at `d = 2`: `θ = 3/5`, exponent `11/10`. -/
theorem expo_K23 : expo K23 2 = 11 / 10 := by
  simp only [expo]
  rw [card_edgeFinset_K23]
  norm_num

/-- `K₃,₃` at `d = 2`: `θ = 1/2`, exponent `9/8`. -/
theorem expo_K33 : expo K33 2 = 9 / 8 := by
  simp only [expo]
  rw [card_edgeFinset_K33]
  norm_num

/-- `C₆` at `d = 4`: `θ = 4/5`, exponent `16/15`. -/
theorem expo_C6 : expo C6 4 = 16 / 15 := by
  simp only [expo]
  rw [card_edgeFinset_C6]
  norm_num

/-- The Heawood graph at `d = 4`: `θ = 3/5`, exponent `17/15`. -/
theorem expo_heawood : expo heawood 4 = 17 / 15 := by
  simp only [expo]
  rw [card_edgeFinset_heawood]
  norm_num [ZMod.card]

/-- Regression: `C₄` at `d = 1` gives the `19/18` of the first four-cycle bound. -/
theorem expo_C4_one : expo (SimpleGraph.cycleGraph 4) 1 = 19 / 18 := by
  simp only [expo]
  rw [card_edgeFinset_C4]
  norm_num

/-- Regression: `C₄` at `d = 2` gives Ta's `13/12`. -/
theorem expo_C4_two : expo (SimpleGraph.cycleGraph 4) 2 = 13 / 12 := by
  simp only [expo]
  rw [card_edgeFinset_C4]
  norm_num

/-- Regression: `C₆` at `d = 2` gives `21/20`. -/
theorem expo_C6_two : expo C6 2 = 21 / 20 := by
  simp only [expo]
  rw [card_edgeFinset_C6]
  norm_num

/-- Regression: `C₆` at `d = 3` gives `53/50`. -/
theorem expo_C6_three : expo C6 3 = 53 / 50 := by
  simp only [expo]
  rw [card_edgeFinset_C6]
  norm_num

/-! ## Tools for the fields of `InterpHyp` -/

section Tools

variable {V : Type}

/-- A graph in which every vertex is within distance three of a root is connected. -/
theorem connected_of_root {G : SimpleGraph V} (r : V)
    (h : ∀ v, r = v ∨ G.Adj r v ∨ (∃ w, G.Adj r w ∧ G.Adj w v) ∨
      ∃ w x, G.Adj r w ∧ G.Adj w x ∧ G.Adj x v) : G.Connected := by
  have hr : ∀ v, G.Reachable r v := fun v => by
    rcases h v with rfl | h1 | ⟨w, h1, h2⟩ | ⟨w, x, h1, h2, h3⟩
    · exact SimpleGraph.Reachable.refl _
    · exact h1.reachable
    · exact h1.reachable.trans h2.reachable
    · exact (h1.reachable.trans h2.reachable).trans h3.reachable
  have : Nonempty V := ⟨r⟩
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

variable [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **Strict 2-balance from its integer form**: with `|V| = a + 2` and `m = b + 1` edges,
`(v − 2)(|J| − 1) < (m − 1)(|supp J| − 2)` is `a|J| + 2b < b|supp J| + a`. -/
theorem strict2bal_of_nat [DecidableEq V] {a b : ℕ} (hv : Fintype.card V = a + 2)
    (hm : H.edgeFinset.card = b + 1)
    (h : ∀ J ⊂ H.edgeFinset, 2 ≤ J.card → a * J.card + 2 * b < b * (support J).card + a) :
    ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) := by
  intro J hJ h2
  have h' : (a : ℝ) * J.card + 2 * b < b * (support J).card + a := by exact_mod_cast h J hJ h2
  rw [hv, hm]
  push_cast
  have hring : ((a : ℝ) + 2 - 2) * ((J.card : ℝ) - 1) - ((b : ℝ) + 1 - 1) *
      (((support J).card : ℝ) - 2) = (a * J.card + 2 * b) - (b * (support J).card + a) := by ring
  linarith

/-- The graph of a set of edges of `H` is a subgraph of `H`. -/
theorem fromEdgeSet_le {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) :
    SimpleGraph.fromEdgeSet (J : Set (Sym2 V)) ≤ H := fun u w h => by
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at h
  have := hJ h.1
  rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this

omit [Fintype V] [DecidableRel H.Adj] in
/-- A cycle in the graph of an edge set `J` has length at most `|J|`: its edges are distinct. -/
theorem length_le_card_of_isCycle {J : Finset (Sym2 V)} {v : V}
    {p : (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).Walk v v} (hp : p.IsCycle) :
    p.length ≤ J.card := by
  classical
  have hsub : p.edges.toFinset ⊆ J := fun e he => by
    rw [List.mem_toFinset] at he
    have := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1
  calc p.length = p.edges.length := p.length_edges.symm
    _ = p.edges.toFinset.card := (List.toFinset_card_of_nodup hp.edges_nodup).symm
    _ ≤ J.card := Finset.card_le_card hsub

/-- In a graph with a proper 2-colouring, every closed walk of a subgraph has even length. -/
theorem even_length_of_coloring (c : H.Coloring Bool) {J : Finset (Sym2 V)}
    (hJ : J ⊆ H.edgeFinset) {v : V} (p : (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).Walk v v) :
    Even p.length :=
  (SimpleGraph.Coloring.even_length_iff_congr
    (c.comp (SimpleGraph.Hom.ofLE (fromEdgeSet_le hJ))) p).2 Iff.rfl

omit [Fintype V] [DecidableRel H.Adj] in
/-- A cycle of length four is a four-cycle. -/
theorem hasFourCycle_of_isCycle {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    (h4 : p.length = 4) : HasFourCycle G := by
  cases p with
  | nil => simp at h4
  | cons h1 p =>
    cases p with
    | nil => simp at h4
    | cons h2 p =>
      cases p with
      | nil => simp at h4
      | cons h3 p =>
        cases p with
        | nil => simp at h4
        | cons h4' p =>
          cases p with
          | cons h5 p => simp at h4
          | nil =>
            have hs := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
              or_false] at hs
            obtain ⟨⟨hab, hac, hav⟩, ⟨hbc, hbv⟩, hcv, -⟩ := hs
            exact ⟨_, _, _, _, G.ne_of_adj h1, Ne.symm hbv, G.ne_of_adj h4'.symm, hab, hac, hbc,
              h1, h2, h3, h4'⟩

omit [Fintype V] [DecidableRel H.Adj] in
/-- Four-cycles in a subgraph are four-cycles of `H`. -/
theorem hasFourCycle_mono {G : SimpleGraph V} (hle : G ≤ H) (hG : HasFourCycle G) :
    HasFourCycle H := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hG
  exact ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, hle h7, hle h8, hle h9, hle h10⟩

/-- **No four-cycle, through common neighbours**: if two distinct vertices never have two common
neighbours, there is no four-cycle (the form checked by `decide`). -/
theorem not_hasFourCycle_of_card
    (h : ∀ u w, u ≠ w → (Finset.univ.filter fun a => H.Adj u a ∧ H.Adj w a).card ≤ 1) :
    ¬ HasFourCycle H := by
  rw [hasFourCycle_iff_commonNeighbors]
  rintro ⟨u, w, huw, a, b, hab, ha, hb⟩
  rw [SimpleGraph.mem_commonNeighbors] at ha hb
  exact hab (Finset.card_le_one.1 (h u w huw) a (by simp [ha.1, ha.2]) b (by simp [hb.1, hb.2]))

/-- **Edge sets of size at most three are forests** in a bipartite graph: a cycle has length at
least three, at most `|J|` and even. -/
theorem acyclic_of_card_le_three (c : H.Coloring Bool) {J : Finset (Sym2 V)}
    (hJ : J ⊆ H.edgeFinset) (hcard : J.card ≤ 3) :
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic := fun v p hp => by
  have h3 := hp.three_le_length
  have hle := length_le_card_of_isCycle hp
  have hev := even_length_of_coloring c hJ p
  have h3' : p.length = 3 := by omega
  rw [h3'] at hev
  exact absurd hev (by decide)

/-- **Edge sets of size at most five are forests** in a bipartite graph without four-cycles: a
cycle has even length between three and five, so it is a four-cycle. -/
theorem acyclic_of_card_le_five (c : H.Coloring Bool) (hC4 : ¬ HasFourCycle H)
    {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (hcard : J.card ≤ 5) :
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic := fun v p hp => by
  have h3 := hp.three_le_length
  have hle := length_le_card_of_isCycle hp
  have hev := even_length_of_coloring c hJ p
  have h4 : p.length = 4 := by
    rcases hev with ⟨k, hk⟩
    omega
  exact hC4 (hasFourCycle_mono (fromEdgeSet_le hJ) (hasFourCycle_of_isCycle hp h4))

end Tools

/-! ## Proper 2-colourings -/

/-- The side colouring of a complete bipartite graph. -/
def sideColoring (α β : Type) : (completeBipartiteGraph α β).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v => v.isRight) fun {v w} h => by
    rcases v with a | b <;> rcases w with a' | b' <;> simp_all

/-- The side colouring of the Heawood graph: points `inl x`, lines `inr y`. -/
def heawoodColoring : heawood.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v => v.isRight) fun {v w} h => by
    rcases v with x | y <;> rcases w with x' | y' <;> simp_all [heawood, heawoodRel]

/-- The parity colouring of the six-cycle. -/
def c6Coloring : C6.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v => decide (v.val % 2 = 1)) fun {v w} h => by
    revert v w
    decide

/-! ## Strict 2-balance from the mask checks -/

namespace Balance

section Generic

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The numbers of the ends of an unordered pair of vertices, smaller first. -/
def pairOf (idx : V → ℕ) : Sym2 V → ℕ × ℕ :=
  Sym2.lift ⟨fun a b => (min (idx a) (idx b), max (idx a) (idx b)), fun _ _ =>
    Prod.ext (min_comm _ _) (max_comm _ _)⟩

/-- The vertex set coded by a mask. -/
def maskSet (idx : V → ℕ) (m : ℕ) : Finset V := Finset.univ.filter fun v => m.testBit (idx v)

variable {k : ℕ} {idx : V → ℕ}

omit [DecidableEq V] in
theorem image_idx (hlt : ∀ v, idx v < k) (hsurj : ∀ i < k, ∃ v, idx v = i) :
    Finset.univ.image idx = Finset.range k := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨v, hv⟩ => hv ▸ hlt v, hsurj i⟩

omit [DecidableEq V] in
/-- A numbering is a bijection onto `{0, …, k − 1}`, so there are `k` vertices. -/
theorem card_eq_of_idx (hlt : ∀ v, idx v < k) (hinj : Function.Injective idx)
    (hsurj : ∀ i < k, ∃ v, idx v = i) : Fintype.card V = k := by
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hinj, image_idx hlt hsurj,
    Finset.card_range]

omit [DecidableEq V] in
theorem card_maskSet (hlt : ∀ v, idx v < k) (hinj : Function.Injective idx)
    (hsurj : ∀ i < k, ∃ v, idx v = i) (m : ℕ) : (maskSet idx m).card = popc k m := by
  rw [popc, ← Finset.card_image_of_injective _ hinj]
  congr 1
  ext i
  simp only [maskSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hlt v, hv⟩
  · rintro ⟨hi, hb⟩
    obtain ⟨v, rfl⟩ := hsurj i hi
    exact ⟨v, hb, rfl⟩

theorem popc_le (m : ℕ) : popc k m ≤ k :=
  (Finset.card_filter_le _ _).trans (Finset.card_range k).le

omit [DecidableEq V] in
theorem maskSet_inj (hsurj : ∀ i < k, ∃ v, idx v = i) {m m' : ℕ} (hm : m < 2 ^ k)
    (hm' : m' < 2 ^ k) (h : maskSet idx m = maskSet idx m') : m = m' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · obtain ⟨v, rfl⟩ := hsurj i hi
    have hv := congrArg (v ∈ ·) h
    simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at hv
    exact Bool.eq_iff_iff.2 hv
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hk),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm' hk)]

omit [DecidableEq V] in
/-- **Every vertex set is coded by a mask** below `2 ^ k`: the masks code distinct sets, and
there are as many masks as sets. -/
theorem exists_mask (hlt : ∀ v, idx v < k) (hinj : Function.Injective idx)
    (hsurj : ∀ i < k, ∃ v, idx v = i) (U : Finset V) : ∃ m < 2 ^ k, maskSet idx m = U := by
  let f : Fin (2 ^ k) → Finset V := fun m => maskSet idx m.val
  have hf : Function.Injective f := fun m m' h => Fin.ext (maskSet_inj hsurj m.2 m'.2 h)
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Finset V) := by
    rw [Fintype.card_fin, Fintype.card_finset, card_eq_of_idx hlt hinj hsurj]
  obtain ⟨m, hm⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩).2 U
  exact ⟨m.val, m.2, hm⟩

omit [Fintype V] [DecidableEq V] in
theorem testBit_pairOf {m : ℕ} {a b : V} (ha : m.testBit (idx a) = true)
    (hb : m.testBit (idx b) = true) :
    (m.testBit (pairOf idx s(a, b)).1 && m.testBit (pairOf idx s(a, b)).2) = true := by
  simp only [pairOf, Sym2.lift_mk, Bool.and_eq_true]
  constructor
  · rcases min_choice (idx a) (idx b) with h | h <;> rw [h] <;> assumption
  · rcases max_choice (idx a) (idx b) with h | h <;> rw [h] <;> assumption

/-- **The edges of `J` are counted by the mask of its support**: they are distinct edges of `H`
with both ends in `supp J`, and `pairOf` sends them injectively to listed pairs. -/
theorem card_le_ecount {H : SimpleGraph V} [DecidableRel H.Adj] {L : List (ℕ × ℕ)}
    (hL : ∀ e ∈ H.edgeFinset, pairOf idx e ∈ L)
    (hLinj : ∀ e₁ ∈ H.edgeFinset, ∀ e₂ ∈ H.edgeFinset, pairOf idx e₁ = pairOf idx e₂ → e₁ = e₂)
    {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) {m : ℕ} (hm : maskSet idx m = support J) :
    J.card ≤ ecount L m := by
  calc J.card ≤ ((L.filter fun p => m.testBit p.1 && m.testBit p.2).toFinset).card := by
        refine Finset.card_le_card_of_injOn (pairOf idx) (fun e he => ?_)
          (fun e₁ he₁ e₂ he₂ => hLinj e₁ (hJ he₁) e₂ (hJ he₂))
        rw [Finset.mem_coe] at he
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
        refine ⟨hL e (hJ he), ?_⟩
        induction e using Sym2.ind with
        | h a b =>
          have hab : ∀ x ∈ s(a, b), m.testBit (idx x) = true := fun x hx => by
            have hx' : x ∈ support J :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, s(a, b), he, hx⟩
            rw [← hm, maskSet, Finset.mem_filter] at hx'
            exact hx'.2
          exact testBit_pairOf (hab a (Sym2.mem_mk_left a b)) (hab b (Sym2.mem_mk_right a b))
    _ ≤ ecount L m := List.toFinset_card_le _

/-- **Strict 2-balance from a mask check.** Given a numbering `idx` of the vertices by
`0, …, k − 1` (`k = a + 2`, `b + 1` edges, `a ≥ 1`) and a list `L` that receives the edges
injectively, a check of `maskOK k L a b` over all masks gives the `strict2bal` field of
`InterpHyp`. A proper edge set `J` whose support is the whole vertex set has at most `b` edges,
and `a b + 2 b < b (a + 2) + a`. -/
theorem strict2bal_of_masks {H : SimpleGraph V} [DecidableRel H.Adj] {a b : ℕ}
    {L : List (ℕ × ℕ)} (hlt : ∀ v, idx v < k) (hinj : ∀ v w, idx v = idx w → v = w)
    (hsurj : ∀ i < k, ∃ v, idx v = i) (hL : ∀ e ∈ H.edgeFinset, pairOf idx e ∈ L)
    (hLinj : ∀ e₁ ∈ H.edgeFinset, ∀ e₂ ∈ H.edgeFinset, pairOf idx e₁ = pairOf idx e₂ → e₁ = e₂)
    (hk : k = a + 2) (hm : H.edgeFinset.card = b + 1) (ha : 1 ≤ a)
    (hcheck : (List.range (2 ^ k)).all (maskOK k L a b) = true) :
    ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) := by
  have hinj' : Function.Injective idx := fun v w h => hinj v w h
  refine strict2bal_of_nat ((card_eq_of_idx hlt hinj' hsurj).trans hk) hm fun J hJ h2 => ?_
  obtain ⟨m, hmk, hmU⟩ := exists_mask hlt hinj' hsurj (support J)
  have hJe := card_le_ecount hL hLinj hJ.subset hmU
  have hpop : (support J).card = popc k m := by rw [← hmU, card_maskSet hlt hinj' hsurj]
  have hJb : J.card ≤ b := by
    have := Finset.card_lt_card hJ
    omega
  have hpk : popc k m ≤ k := popc_le m
  rw [hpop]
  by_cases hu : popc k m < k
  · rcases maskOK_of_all hcheck hmk hu with h | h
    · omega
    · have := Nat.mul_le_mul_left a hJe
      omega
  · have hfull : popc k m = a + 2 := by omega
    have h1 := Nat.mul_le_mul_left a hJb
    have h2 : b * (a + 2) = a * b + 2 * b := by ring
    rw [hfull]
    omega

end Generic

/-- The numbering of `K₂,₃`: `inl i ↦ i`, `inr j ↦ 2 + j`. -/
def k23Idx : Fin 2 ⊕ Fin 3 → ℕ
  | .inl i => i.val
  | .inr j => 2 + j.val

/-- The numbering of `K₃,₃`: `inl i ↦ i`, `inr j ↦ 3 + j`. -/
def k33Idx : Fin 3 ⊕ Fin 3 → ℕ
  | .inl i => i.val
  | .inr j => 3 + j.val

/-- The numbering of `C₆`: `i ↦ i`. -/
def c6Idx : Fin 6 → ℕ := Fin.val

/-- The numbering of the Heawood graph: `inl x ↦ x`, `inr y ↦ 7 + y`. -/
def heawoodIdx : ZMod 7 ⊕ ZMod 7 → ℕ
  | .inl x => x.val
  | .inr y => 7 + y.val

end Balance

open Balance in
theorem strict2bal_K23 : ∀ J ⊂ K23.edgeFinset, 2 ≤ J.card →
    ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - 2) * ((J.card : ℝ) - 1)
      < ((K23.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) :=
  strict2bal_of_masks (idx := k23Idx) (L := k23Pairs) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl card_edgeFinset_K23 (by norm_num) k23_masks

open Balance in
theorem strict2bal_K33 : ∀ J ⊂ K33.edgeFinset, 2 ≤ J.card →
    ((Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) - 2) * ((J.card : ℝ) - 1)
      < ((K33.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) :=
  strict2bal_of_masks (idx := k33Idx) (L := k33Pairs) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl card_edgeFinset_K33 (by norm_num) k33_masks

open Balance in
theorem strict2bal_C6 : ∀ J ⊂ C6.edgeFinset, 2 ≤ J.card →
    ((Fintype.card (Fin 6) : ℝ) - 2) * ((J.card : ℝ) - 1)
      < ((C6.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) :=
  strict2bal_of_masks (idx := c6Idx) (L := c6Pairs) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl card_edgeFinset_C6 (by norm_num) c6_masks

open Balance in
theorem strict2bal_heawood : ∀ J ⊂ heawood.edgeFinset, 2 ≤ J.card →
    ((Fintype.card (ZMod 7 ⊕ ZMod 7) : ℝ) - 2) * ((J.card : ℝ) - 1)
      < ((heawood.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) :=
  strict2bal_of_masks (idx := heawoodIdx) (L := heawoodPairs) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) rfl card_edgeFinset_heawood
    (by norm_num) heawood_masks

/-! ## The hypotheses of the interpolation theorem for the four targets -/

/-- **`K₂,₃` satisfies the hypotheses at `d = 2`.** -/
theorem interpHyp_K23 : InterpHyp K23 2 where
  connected := connected_of_root (.inl 0) (by decide +kernel)
  two_le_degree := by decide +kernel
  strict2bal := strict2bal_K23
  one_le := by norm_num
  acyclic := fun _ hJ hcard => acyclic_of_card_le_three (sideColoring _ _) hJ hcard

/-- **`K₃,₃` satisfies the hypotheses at `d = 2`.** -/
theorem interpHyp_K33 : InterpHyp K33 2 where
  connected := connected_of_root (.inl 0) (by decide +kernel)
  two_le_degree := by decide +kernel
  strict2bal := strict2bal_K33
  one_le := by norm_num
  acyclic := fun _ hJ hcard => acyclic_of_card_le_three (sideColoring _ _) hJ hcard

/-- **`C₆` satisfies the hypotheses at `d = 4`.** -/
theorem interpHyp_C6 : InterpHyp C6 4 where
  connected := SimpleGraph.cycleGraph_connected
  two_le_degree := by decide +kernel
  strict2bal := strict2bal_C6
  one_le := by norm_num
  acyclic := fun _ hJ hcard =>
    acyclic_of_card_le_five c6Coloring (not_hasFourCycle_of_card (by decide +kernel)) hJ hcard

/-- **The Heawood graph satisfies the hypotheses at `d = 4`.** -/
theorem interpHyp_heawood : InterpHyp heawood 4 where
  connected := connected_of_root (.inl 0) (by decide +kernel)
  two_le_degree := by decide +kernel
  strict2bal := strict2bal_heawood
  one_le := by norm_num
  acyclic := fun _ hJ hcard =>
    acyclic_of_card_le_five heawoodColoring (not_hasFourCycle_of_card (by decide +kernel)) hJ
      hcard

/-- A pattern satisfying the hypotheses has no isolated vertex: its minimum degree is at least
two. -/
theorem InterpHyp.noIsolated {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {d : ℕ} (hH : InterpHyp H d) : ∀ u, ∃ w, H.Adj u w := fun u => by
  have h := hH.two_le_degree u
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (H.neighborFinset u).card)
  exact ⟨w, (SimpleGraph.mem_neighborFinset H u w).1 hw⟩

end QuantumQueryProblems.FourCycle.Subgraph
