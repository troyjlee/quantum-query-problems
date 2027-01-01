import QuantumQueryProblems.FourCycle.Subgraph.Hypotheses
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Existence
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: the uniform planting density (A1)

Milestone A1 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, folded into B2 (section "Parallel tracks" of
the loop brief). S1 and S2 already state planting and the moments at a planting exponent `θ`
through `OverlapHyp H θ` (`Subgraph.Laws`) and the gap `OverlapGap H θ γ` (`Subgraph.Tails`), and
specialize to strict 2-balance at `θ = (v − 2)/(m − 1)` (`InterpHyp.overlapHyp`). This module adds
the second density, the uniform choice of `../output/pdf/cyclic-patterns.tex`, page 1, and
the choice of `c_B`.

**The numerical part** (`Room`, `room_strict`, `room_uniform`, from the plan's checked file).
`Room v m a ℓ θ` is the overlap inequality for one edge set `J` with `ℓ` edges and `a` endpoints,
`v − a ≤ θ(m − ℓ)`, strictly when `ℓ ≥ 2`, so `OverlapHyp H θ` is `Room` for every nonempty proper
`J` (`overlapHyp_iff_room`).

**The edge count** (`card_add_le_of_connected`, page 1 of the note). Let `H` be connected with
every degree at least two, and `J` a nonempty proper edge set with `ℓ` edges and `a` endpoints.
Then `m − ℓ ≥ (v − a) + 1`. With `r = v − a` vertices outside the endpoints of `J`: if `r = 0`,
properness gives one edge outside `J`; otherwise, in the graph `H − J`, each of the `r` vertices
keeps its degree, at least two, and some endpoint of `J` keeps an edge to them, by connectivity,
so twice the number `m − ℓ` of edges of `H − J` is at least `2r + 1`. Two distinct edges have at
least three endpoints (`three_le_card_support`).

**The uniform density** `θ = uniformTheta v = (v − 2)/(v − 1)` (`overlapHyp_uniform`). From the
edge count, `θ(m − ℓ) − (v − a) ≥ θ(v − a + 1) − (v − a) = (a − 2)/(v − 1)` (`slack_uniform`),
which is `≥ 0` since `a ≥ 2`, and `≥ 1/(v − 1)` when `ℓ ≥ 2`, since then `a ≥ 3`. So
`OverlapHyp H θ` holds, with the explicit gap `OverlapGap H θ (1/(v − 1))`
(`overlapGap_uniform`), for every connected pattern of minimum degree two, in particular for every
`NoCut` pattern on at least three vertices (`NoCut.overlapHyp_uniform`,
`NoCut.overlapGap_uniform`), with no balance condition. The identity `v − 2 = θ(m − 1)` of the
strict density can fail here, and is not used. `0 < θ < 1` for `v ≥ 3`, and the exponent formula
`1 + (1 − θ) d/(2(d + 2))` at `d = 1` is `1 + 1/(6(v − 1))` (`expo_uniform`), the exponent of
the note's main claim. When `m = v` (a cycle), the two densities agree
(`uniformTheta_eq_of_card_edgeFinset_eq`) and strict 2-balance follows from the edge count
(`strict2bal_of_card_edgeFinset_eq`).

**The choice of `c_B`** (`cB`). S1's planting bound needs `2^{m+v+1} v^v c ≤ 1`
(`half_le_probOf_plantOK`) and S2's moment constant `K = m² 2^{m+v} c` must be at most `1/10`
(`interactionBound_vertWeight`). The constant `c_B = 1/(10(m² + 1) 2^{m+v+1} v^v)` is positive and
at most one (`cB_pos`, `cB_le_one`) and meets both (`plant_cB`, `momentConst_cB_le`); with it
`p d_int ≤ 4K ≤ 2/5` (`p_mul_dInt_le`). Under `OverlapHyp H θ`, for `n ≥ 1` and
`p ≤ c_B n^{−θ}`, planting has probability at least `1/2` (`half_le_probOf_plantOK_cB`), and, when
also `mp ≤ 1/2`, `r_C ≤ 4` (`rC_le_four_cB`). The interaction bound needs more
(`interactionBound_cB`): under `OverlapHyp H θ` and `OverlapGap H θ γ`, for `n ≥ 2`,
`p ≤ c_B n^{−θ}`, the moment threshold `(v k)^v ≤ n^γ` with `k = momentOrder A n` and the degree
threshold `(A + 1) log n + log 4 ≤ np`, the star weights of every set of at most `v` host vertices
satisfy `InteractionBound` with failure probability `n^{−A}`, with S2's degree event and
`d = min(4K/p, vn)` unchanged. The thresholds are not automatic: for small `n` they fail, and so
can the conclusion. At the uniform density `θ = (v − 2)/(v − 1)` the same three statements hold
for every connected pattern of minimum degree two, with the same hypotheses and the gap
`γ = 1/(v − 1)` in the moment threshold (`uniform_half_le_probOf_plantOK`, `uniform_rC_le_four`
with `mp ≤ 1/2`, `uniform_interactionBound`).
-/

open QuantumQueryComplexity

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open Finset

/-! ## The numerical part -/

/-- **The room for one overlap**: an edge set with `ℓ` edges and `a` endpoints of a pattern with
`v` vertices and `m` edges has `v − a ≤ θ(m − ℓ)`, strictly when `ℓ ≥ 2`. -/
def Room (v m a l θ : ℝ) : Prop :=
  v - a ≤ θ * (m - l) ∧ (2 ≤ l → v - a < θ * (m - l))

/-- **The strict density**: with `θ = (v − 2)/(m − 1)`, a single edge has equality, and strict
2-balance gives the strict inequality for `ℓ ≥ 2`. -/
theorem room_strict {v m a l : ℝ} (hm : 1 < m) (ha : 2 ≤ a)
    (hl : l = 1 ∨ 2 ≤ l)
    (hg : 2 ≤ l → (v - 2) * (l - 1) < (m - 1) * (a - 2)) :
    Room v m a l ((v - 2) / (m - 1)) := by
  have h : 0 < m - 1 := by linarith
  rcases hl with rfl | hl
  · rw [Room, div_mul_cancel₀ _ h.ne']
    exact ⟨by linarith, by norm_num⟩
  · have hlt : v - a < (v - 2) / (m - 1) * (m - l) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ h]
      nlinarith [hg hl]
    exact ⟨hlt.le, fun _ => hlt⟩

/-- **The uniform density**: with `θ = (v − 2)/(v − 1)`, the edge count `v − a + 1 ≤ m − ℓ`, and
`a ≥ 3` when `ℓ ≥ 2`, give the room. -/
theorem room_uniform {v m a l : ℝ} (hv : 3 ≤ v) (ha : 2 ≤ a)
    (hs : 2 ≤ l → 2 < a) (he : v - a + 1 ≤ m - l) :
    Room v m a l ((v - 2) / (v - 1)) := by
  have h : 0 < v - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ v - 2 by linarith)
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ h]
    nlinarith
  · intro hl
    rw [div_mul_eq_mul_div, lt_div_iff₀ h]
    nlinarith [hs hl]

/-- **The uniform density** `θ = (v − 2)/(v − 1)`. -/
noncomputable def uniformTheta (v : ℕ) : ℝ := ((v : ℝ) - 2) / ((v : ℝ) - 1)

theorem uniformTheta_pos {v : ℕ} (hv : 3 ≤ v) : 0 < uniformTheta v := by
  have : (3 : ℝ) ≤ v := by exact_mod_cast hv
  unfold uniformTheta
  exact div_pos (by linarith) (by linarith)

theorem uniformTheta_lt_one {v : ℕ} (hv : 2 ≤ v) : uniformTheta v < 1 := by
  have : (2 : ℝ) ≤ v := by exact_mod_cast hv
  unfold uniformTheta
  rw [div_lt_one (by linarith)]
  linarith

/-- **The exponent at the uniform density**: the formula `1 + (1 − θ) d/(2(d + 2))` of `expo`, at
`d = 1` and `θ = (v − 2)/(v − 1)`, is `1 + 1/(6(v − 1))`. -/
theorem expo_uniform {v : ℕ} (hv : 2 ≤ v) :
    1 + (1 - uniformTheta v) * 1 / (2 * (1 + 2)) = 1 + 1 / (6 * ((v : ℝ) - 1)) := by
  have : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hv' : (v : ℝ) - 1 ≠ 0 := by linarith
  unfold uniformTheta
  field_simp
  ring

/-! ## The edge count of a connected pattern of minimum degree two -/

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **`OverlapHyp` is the room of every overlap.** -/
theorem overlapHyp_iff_room (θ : ℝ) :
    OverlapHyp H θ ↔ ∀ J ⊂ H.edgeFinset, J.Nonempty →
      Room (Fintype.card V) H.edgeFinset.card (support J).card J.card θ := by
  unfold OverlapHyp Room
  simp only [Nat.ofNat_le_cast]

theorem support_mono {J J' : Finset (Sym2 V)} (h : J ⊆ J') : support J ⊆ support J' := by
  intro u hu
  simp only [support, mem_filter, mem_univ, true_and] at hu ⊢
  obtain ⟨e, he, hue⟩ := hu
  exact ⟨e, h he, hue⟩

/-- A nonempty edge set has at least two endpoints. -/
theorem two_le_card_support {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (hne : J.Nonempty) :
    2 ≤ (support J).card := by
  obtain ⟨e, he⟩ := hne
  rw [← card_support_singleton (hJ he)]
  exact card_le_card (support_mono (singleton_subset_iff.2 he))

/-- **Two distinct edges have at least three endpoints.** -/
theorem three_le_card_support {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    (h2 : 2 ≤ J.card) : 3 ≤ (support J).card := by
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.1 (by omega : 1 < J.card)
  induction e₁ using Sym2.ind with
  | h a b =>
  induction e₂ using Sym2.ind with
  | h c d =>
  have hab : a ≠ b := H.ne_of_adj (SimpleGraph.mem_edgeFinset.1 (hJ he₁))
  have hcd : c ≠ d := H.ne_of_adj (SimpleGraph.mem_edgeFinset.1 (hJ he₂))
  have mem : ∀ {x : V} {e : Sym2 V}, e ∈ J → x ∈ e → x ∈ support J := fun he hx => by
    simp only [support, mem_filter, mem_univ, true_and]
    exact ⟨_, he, hx⟩
  have ha := mem he₁ (Sym2.mem_mk_left a b)
  have hb := mem he₁ (Sym2.mem_mk_right a b)
  have hc := mem he₂ (Sym2.mem_mk_left c d)
  have hd := mem he₂ (Sym2.mem_mk_right c d)
  rw [Nat.succ_le_iff, two_lt_card_iff]
  by_cases hc' : c ≠ a ∧ c ≠ b
  · exact ⟨a, b, c, ha, hb, hc, hab, hc'.1.symm, hc'.2.symm⟩
  by_cases hd' : d ≠ a ∧ d ≠ b
  · exact ⟨a, b, d, ha, hb, hd, hab, hd'.1.symm, hd'.2.symm⟩
  exfalso
  apply hne
  simp only [not_and_or, not_not] at hc' hd'
  rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
  · exact (hcd rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hcd rfl).elim

/-- A connected pattern of minimum degree two has at least three vertices. -/
theorem three_le_card_of_two_le_degree (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    3 ≤ Fintype.card V := by
  obtain ⟨u⟩ := hc.nonempty
  have := H.degree_lt_card_verts u
  have := hd u
  omega

/-- **The edge count** (page 1 of the cyclic-pattern note): in a connected pattern of minimum
degree two, a nonempty proper edge set `J` with `ℓ` edges and `a` endpoints leaves at least
`v − a + 1` edges, `m − ℓ ≥ (v − a) + 1`. -/
theorem card_add_le_of_connected (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u)
    {J : Finset (Sym2 V)} (hJ : J ⊂ H.edgeFinset) (hne : J.Nonempty) :
    Fintype.card V + 1 + J.card ≤ H.edgeFinset.card + (support J).card := by
  classical
  have hlt := card_lt_card hJ
  set A := support J with hA
  set R := univ \ A with hR
  have hRc : R.card = Fintype.card V - A.card := by
    rw [hR, card_sdiff_of_subset (subset_univ _), card_univ]
  have hAv : A.card ≤ Fintype.card V := card_le_univ A
  rcases R.eq_empty_or_nonempty with hR0 | ⟨y₀, hy₀⟩
  · have : A.card = Fintype.card V := by
      have := hRc
      rw [hR0, card_empty] at this
      omega
    omega
  -- The graph `H − J`.
  have hGcard : (H.deleteEdges (J : Set (Sym2 V))).edgeFinset.card
      = H.edgeFinset.card - J.card := by
    rw [SimpleGraph.edgeFinset_deleteEdges, card_sdiff_of_subset hJ.subset]
  -- An edge at a vertex outside `A` is not in `J`.
  have hout : ∀ {x y : V}, x ∉ A → s(x, y) ∉ J := by
    intro x y hx he
    apply hx
    simp only [hA, support, mem_filter, mem_univ, true_and]
    exact ⟨_, he, Sym2.mem_mk_left x y⟩
  have hdegR : ∀ x ∈ R, 2 ≤ (H.deleteEdges (J : Set (Sym2 V))).degree x := by
    intro x hx
    have hxA : x ∉ A := (mem_sdiff.1 hx).2
    calc 2 ≤ H.degree x := hd x
      _ = (H.neighborFinset x).card := (SimpleGraph.card_neighborFinset_eq_degree H x).symm
      _ ≤ ((H.deleteEdges (J : Set (Sym2 V))).neighborFinset x).card :=
          card_le_card fun y hy => by
            rw [SimpleGraph.mem_neighborFinset] at hy ⊢
            exact (SimpleGraph.deleteEdges_adj).2 ⟨hy, hout hxA⟩
      _ = (H.deleteEdges (J : Set (Sym2 V))).degree x :=
          SimpleGraph.card_neighborFinset_eq_degree _ x
  -- A crossing edge, by connectivity.
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ e₀ := ⟨_, Sym2.out_fst_mem e₀⟩
  have hx₀A : x₀ ∈ A := by
    simp only [hA, support, mem_filter, mem_univ, true_and]
    exact ⟨e₀, he₀, hx₀⟩
  have hy₀A : y₀ ∉ A := (mem_sdiff.1 hy₀).2
  obtain ⟨p⟩ := hc.preconnected x₀ y₀
  obtain ⟨d, -, hdA, hdA'⟩ := p.exists_boundary_dart (A : Set V) hx₀A hy₀A
  have hdx : d.fst ∉ R := fun h => (mem_sdiff.1 h).2 hdA
  have hdeg1 : 1 ≤ (H.deleteEdges (J : Set (Sym2 V))).degree d.fst := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_pos.2 ⟨d.snd, ?_⟩
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
    refine ⟨d.adj, fun h => hout (y := d.fst) hdA' ?_⟩
    rw [Sym2.eq_swap]
    exact h
  -- Twice the edge count of `H − J`.
  have hsum := (H.deleteEdges (J : Set (Sym2 V))).sum_degrees_eq_twice_card_edges
  have hge : 2 * R.card + 1 ≤ ∑ v, (H.deleteEdges (J : Set (Sym2 V))).degree v := by
    calc 2 * R.card + 1 ≤ ∑ v ∈ R, (H.deleteEdges (J : Set (Sym2 V))).degree v
          + (H.deleteEdges (J : Set (Sym2 V))).degree d.fst := by
          have : 2 * R.card ≤ ∑ v ∈ R, (H.deleteEdges (J : Set (Sym2 V))).degree v := by
            rw [mul_comm, ← smul_eq_mul, ← sum_const]
            exact sum_le_sum hdegR
          omega
      _ = ∑ v ∈ insert d.fst R, (H.deleteEdges (J : Set (Sym2 V))).degree v := by
          rw [sum_insert hdx, add_comm]
      _ ≤ ∑ v, (H.deleteEdges (J : Set (Sym2 V))).degree v :=
          sum_le_sum_of_subset (subset_univ _)
  omega

/-- **The slack at the uniform density**: `θ(m − ℓ) − (v − a) ≥ (a − 2)/(v − 1)` for every
nonempty proper edge set of a connected pattern of minimum degree two. -/
theorem slack_uniform (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u)
    {J : Finset (Sym2 V)} (hJ : J ⊂ H.edgeFinset) (hne : J.Nonempty) :
    (((support J).card : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ≤
      uniformTheta (Fintype.card V) * ((H.edgeFinset.card : ℝ) - J.card)
        - ((Fintype.card V : ℝ) - (support J).card) := by
  have hroom := card_add_le_of_connected hc hd hJ hne
  have hv3 := three_le_card_of_two_le_degree hc hd
  have hv : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv3
  have hr : ((Fintype.card V : ℝ) + 1 + J.card) ≤ H.edgeFinset.card + (support J).card := by
    exact_mod_cast hroom
  have h1 : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  unfold uniformTheta
  rw [div_mul_eq_mul_div, div_sub' h1.ne', div_le_div_iff_of_pos_right h1]
  nlinarith

/-- **The uniform density satisfies the overlap hypothesis** for every connected pattern of
minimum degree two: `OverlapHyp H ((v − 2)/(v − 1))`. -/
theorem overlapHyp_uniform (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    OverlapHyp H (uniformTheta (Fintype.card V)) := by
  rw [overlapHyp_iff_room]
  intro J hJ hne
  have hroom := card_add_le_of_connected hc hd hJ hne
  have hv3 := three_le_card_of_two_le_degree hc hd
  have ha2 := two_le_card_support hJ.subset hne
  refine room_uniform (by exact_mod_cast hv3) (by exact_mod_cast ha2) (fun hl => ?_) ?_
  · have : 2 ≤ J.card := by exact_mod_cast hl
    exact_mod_cast three_le_card_support hJ.subset this
  · have : ((Fintype.card V : ℝ) + 1 + J.card) ≤ H.edgeFinset.card + (support J).card := by
      exact_mod_cast hroom
    linarith

/-- **The explicit gap at the uniform density**: `OverlapGap H θ (1/(v − 1))`. -/
theorem overlapGap_uniform (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    OverlapGap H (uniformTheta (Fintype.card V)) (1 / ((Fintype.card V : ℝ) - 1)) := by
  intro J hJ h2
  have hne : J.Nonempty := card_pos.1 (by omega)
  have hs := slack_uniform hc hd hJ hne
  have ha3 : (3 : ℝ) ≤ (support J).card := by exact_mod_cast three_le_card_support hJ.subset h2
  have hv : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast three_le_card_of_two_le_degree hc hd
  have h1 : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have : 1 / ((Fintype.card V : ℝ) - 1)
      ≤ (((support J).card : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by linarith) h1.le
  linarith

/-- **Every `NoCut` pattern on at least three vertices** satisfies the overlap hypothesis at the
uniform density. -/
theorem NoCut.overlapHyp_uniform (hb : NoCut H) (h3 : 3 ≤ Fintype.card V) :
    OverlapHyp H (uniformTheta (Fintype.card V)) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact Blocks.overlapHyp_uniform hb.connected (hb.two_le_degree h3)

theorem NoCut.overlapGap_uniform (hb : NoCut H) (h3 : 3 ≤ Fintype.card V) :
    OverlapGap H (uniformTheta (Fintype.card V)) (1 / ((Fintype.card V : ℝ) - 1)) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact Blocks.overlapGap_uniform hb.connected (hb.two_le_degree h3)

/-- **For a cycle the two densities agree**: if `m = v`, `(v − 2)/(m − 1) = (v − 2)/(v − 1)`. -/
theorem uniformTheta_eq_of_card_edgeFinset_eq (hm : H.edgeFinset.card = Fintype.card V) :
    ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1) = uniformTheta (Fintype.card V) := by
  rw [hm, uniformTheta]

/-- **Strict 2-balance when `m = v`**: for a connected pattern of minimum degree two with as many
edges as vertices, the edge count gives `ℓ ≤ a − 1`, hence `(v − 2)(ℓ − 1) < (m − 1)(a − 2)`. -/
theorem strict2bal_of_card_edgeFinset_eq (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u)
    (hm : H.edgeFinset.card = Fintype.card V) :
    ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) := by
  intro J hJ h2
  have hne : J.Nonempty := card_pos.1 (by omega)
  have hroom := card_add_le_of_connected hc hd hJ hne
  have ha3 := three_le_card_support hJ.subset h2
  have hv3 := three_le_card_of_two_le_degree hc hd
  rw [hm]
  have hl : (J.card : ℝ) ≤ (support J).card - 1 := by
    have : J.card + 1 ≤ (support J).card := by omega
    have : ((J.card : ℕ) : ℝ) + 1 ≤ (support J).card := by exact_mod_cast this
    linarith
  have ha : (3 : ℝ) ≤ (support J).card := by exact_mod_cast ha3
  have hv : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv3
  have hl2 : (2 : ℝ) ≤ J.card := by exact_mod_cast h2
  nlinarith

end Graph

/-! ## The choice of `c_B` -/

section Constant

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The constant `c_B = 1/(10(m² + 1) 2^{m+v+1} v^v)`** of the density `p = c_B n^{−θ}`. -/
noncomputable def cB : ℝ :=
  1 / (10 * ((H.edgeFinset.card : ℝ) ^ 2 + 1) * 2 ^ (H.edgeFinset.card + Fintype.card V + 1)
    * (Fintype.card V : ℝ) ^ Fintype.card V)

private lemma one_le_pow_self (v : ℕ) : (1 : ℝ) ≤ (v : ℝ) ^ v := by
  rcases Nat.eq_zero_or_pos v with h0 | h0
  · simp [h0]
  · exact one_le_pow₀ (by exact_mod_cast h0)

theorem cB_pos : 0 < cB H := by
  have := one_le_pow_self (Fintype.card V)
  unfold cB
  positivity

/-- **Planting**: `2^{m+v+1} v^v c_B ≤ 1`, the hypothesis of `half_le_probOf_plantOK`. -/
theorem plant_cB :
    2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * cB H ≤ 1 := by
  have hv := one_le_pow_self (Fintype.card V)
  have h2 : (0 : ℝ) < 2 ^ (H.edgeFinset.card + Fintype.card V + 1) := by positivity
  have hm : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) ^ 2 := by positivity
  unfold cB
  rw [mul_one_div, div_le_one (by positivity)]
  nlinarith [mul_pos h2 (by linarith : (0 : ℝ) < (Fintype.card V : ℝ) ^ Fintype.card V)]

theorem cB_le_one : cB H ≤ 1 := by
  have hv := one_le_pow_self (Fintype.card V)
  have h2 : (1 : ℝ) ≤ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) := one_le_pow₀ (by norm_num)
  have hp := plant_cB H
  have hc := (cB_pos H).le
  nlinarith [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le h2 hv) hc]

/-- **The moment constant**: `K = m² 2^{m+v} c_B ≤ 1/10`, the hypothesis of
`interactionBound_vertWeight`. -/
theorem momentConst_cB_le : momentConst H (cB H) ≤ 1 / 10 := by
  have hv := one_le_pow_self (Fintype.card V)
  have hX0 : (0 : ℝ) < 2 ^ (H.edgeFinset.card + Fintype.card V) := by positivity
  have hM : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) ^ 2 := by positivity
  have key : (H.edgeFinset.card : ℝ) ^ 2 * 2 ^ (H.edgeFinset.card + Fintype.card V)
      ≤ ((H.edgeFinset.card : ℝ) ^ 2 + 1) * (2 ^ (H.edgeFinset.card + Fintype.card V) * 2)
        * (Fintype.card V : ℝ) ^ Fintype.card V := by
    have h1 := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ)
      ≤ ((H.edgeFinset.card : ℝ) ^ 2 + 1) * (2 ^ (H.edgeFinset.card + Fintype.card V) * 2))
    nlinarith
  unfold momentConst cB
  rw [pow_succ (2 : ℝ) (H.edgeFinset.card + Fintype.card V), mul_one_div,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **The interaction degree**: `p · min(4K/p, w) ≤ 4K ≤ 2/5` at `c = c_B`. -/
theorem p_mul_dInt_le {p : ℝ} (hp : 0 < p) (w : ℝ) :
    p * min (4 * (momentConst H (cB H) / p)) w ≤ 2 / 5 := by
  have hK := momentConst_cB_le H
  calc p * min (4 * (momentConst H (cB H) / p)) w ≤ p * (4 * (momentConst H (cB H) / p)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le
    _ = 4 * momentConst H (cB H) := by field_simp
    _ ≤ 2 / 5 := by linarith

end Constant

/-! ## Planting and the interaction hypotheses at `c_B` -/

section Laws

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]
  (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **Planting at `c_B`**: under `OverlapHyp H θ`, `n ≥ 1` and `p ≤ c_B n^{−θ}`, every copy has
`μ(G_C) ≥ 1/2`. -/
theorem half_le_probOf_plantOK_cB {θ : ℝ} (hθ : OverlapHyp H θ) (hn : 1 ≤ n)
    (hp : q.p ≤ cB H * (n : ℝ) ^ (-θ)) (C : T.Copy H) :
    1 / 2 ≤ (negDist T H hE q).probOf (PlantOK T H C.1) :=
  half_le_probOf_plantOK T H hE q hθ hn (cB_pos H).le (plant_cB H) hp C

/-- **`r_C ≤ 4` at `c_B`**, when also `mp ≤ 1/2`. -/
theorem rC_le_four_cB {θ : ℝ} (hθ : OverlapHyp H θ) (hn : 1 ≤ n)
    (hp : q.p ≤ cB H * (n : ℝ) ^ (-θ)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (C : T.Copy H) : rC T H hE q C ≤ 4 :=
  rC_le_four_of T H hE q hθ hn (cB_pos H).le (plant_cB H) hp hmp C

/-- **The interaction hypotheses at `c_B`**: under `OverlapHyp H θ` and `OverlapGap H θ γ`, for
`n ≥ 2`, `p ≤ c_B n^{−θ}`, the moment threshold `(vk)^v ≤ n^γ` with `k = momentOrder A n` and the
degree threshold, the star weights of every set of at most `v` host vertices satisfy
`InteractionBound` with failure probability `n^{−A}`. -/
theorem interactionBound_cB {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ)
    (hn : 2 ≤ n) (hp : q.p ≤ cB H * (n : ℝ) ^ (-θ)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder A n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) (Fintype.card V * n)
      (Good T H (2 * (momentConst H (cB H) / q.p)) q) ((n : ℝ) ^ A)⁻¹
      (min (4 * (momentConst H (cB H) / q.p)) (Fintype.card V * n)) :=
  interactionBound_vertWeight_pow T hE q hθ hγ hn (cB_pos H).le (cB_le_one H) hp
    (momentConst_cB_le H) A hk hD hU

/-- **Planting at the uniform density**, for every connected pattern of minimum degree two. -/
theorem uniform_half_le_probOf_plantOK (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u)
    (hn : 1 ≤ n) (hp : q.p ≤ cB H * (n : ℝ) ^ (-uniformTheta (Fintype.card V)))
    (C : T.Copy H) :
    1 / 2 ≤ (negDist T H hE q).probOf (PlantOK T H C.1) :=
  half_le_probOf_plantOK_cB T hE q (overlapHyp_uniform hc hd) hn hp C

/-- **`r_C ≤ 4` at the uniform density.** -/
theorem uniform_rC_le_four (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) (hn : 1 ≤ n)
    (hp : q.p ≤ cB H * (n : ℝ) ^ (-uniformTheta (Fintype.card V)))
    (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2) (C : T.Copy H) : rC T H hE q C ≤ 4 :=
  rC_le_four_cB T hE q (overlapHyp_uniform hc hd) hn hp hmp C

/-- **The interaction hypotheses at the uniform density**, with the gap `1/(v − 1)` in the moment
threshold, for every connected pattern of minimum degree two. -/
theorem uniform_interactionBound (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) (hn : 2 ≤ n)
    (hp : q.p ≤ cB H * (n : ℝ) ^ (-uniformTheta (Fintype.card V))) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder A n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ (1 / ((Fintype.card V : ℝ) - 1)))
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) (Fintype.card V * n)
      (Good T H (2 * (momentConst H (cB H) / q.p)) q) ((n : ℝ) ^ A)⁻¹
      (min (4 * (momentConst H (cB H) / q.p)) (Fintype.card V * n)) :=
  interactionBound_cB T hE q (overlapHyp_uniform hc hd) (overlapGap_uniform hc hd) hn hp A hk
    hD hU

end Laws

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
