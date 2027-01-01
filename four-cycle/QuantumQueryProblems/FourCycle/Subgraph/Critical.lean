import QuantumQueryProblems.FourCycle.Subgraph.GeneralTheta
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Applications
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Cyclic
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Room

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: critical sets and the planting parameter

Milestone E0 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`: the combinatorics of the critical
planting density, from the page "At the critical planting density" of the working notes
`cyclic-patterns.tex` (label `critical`). Nothing here is probabilistic; later milestones build the
laws and the interaction bounds at `θ_P` on it.

**The planting parameter** (`thetaP`). For a pattern `H` with `v` vertices and `m` edges and an
edge set `J`, write `v(J) = |support J|`. The nonempty proper edge sets are `properEdgeSets H`, and
`θ_P(H) = max (v − v(J))/(m − |J|)` over them (`overlapRatio`), with `0` by convention when there
are none (`m ≤ 1`). For a connected `H` of minimum degree at least two:
* `0 < θ_P` (`thetaP_pos`): one edge has the ratio `(v − 2)/(m − 1)`, and `v ≥ 3`, `m ≥ v`;
* `θ_P ≤ (v − 2)/(v − 1) < 1` (`thetaP_le_uniformTheta`, `thetaP_lt_one`): the uniform density
  of `Blocks.Room` satisfies `OverlapHyp`, by the edge count `Blocks.card_add_le_of_connected`.

Without hypotheses, `θ_P` satisfies **the weak half of `OverlapHyp`**, `v − v(J) ≤ θ_P (m − |J|)`
for every nonempty proper `J`, stated in exactly that form (`weakOverlap_thetaP`); for `m ≥ 2` it
is the least `θ` that does (`thetaP_le_iff`), so `OverlapHyp H θ` gives `θ_P ≤ θ`
(`thetaP_le_of_overlapHyp`), and under `InterpHypTheta H d θ` the exponent at `θ_P` is at least
that at `θ` (`InterpHypTheta.expoTheta_le_thetaP`). Always `θ_P ≥ (v − 2)/(m − 1) = thetaS H` for
`m ≥ 2` (`thetaS_le_thetaP`), with equality exactly for 2-balanced `H`, ties in the 2-density
allowed (`thetaP_eq_thetaS_iff`, `thetaP_eq_of_balanced`); strictly 2-balanced patterns
(`InterpHyp`) have `θ_P = thetaS H` (`InterpHyp.thetaP_eq`).

**Critical sets** (`weight`, `Critical`). The weight is `w(J) = v(J) − θ|J|`. An edge set `P` of
`H` is critical when it is nonempty and `w(P) = w(H)` at `θ = θ_P`, where `w(H) = w(E(H))`; `H`
itself is critical when it has an edge (`critical_edgeFinset`, hypothesis
`H.edgeFinset.Nonempty`). At `θ_P`, `w(J) ≥ w(H)` for every nonempty edge set `J` of `H`
(`weight_edgeFinset_le`). When `H` has no isolated vertex, `w(H) = v − θm`
(`weight_edgeFinset_eq`), a proper `J` is critical exactly when the weak overlap inequality is
tight (`critical_iff_of_ssubset`), some proper set is critical when `m ≥ 2`
(`exists_critical_ssubset`, a maximizer), and the strict half of `OverlapHyp H θ_P` fails exactly
at the critical proper sets with at least two edges (`overlapHyp_thetaP_iff`).

**The critical gap** (`criticalGap`): the least `w(J) − w(H)` over the finitely many nonempty
proper noncritical `J`, and `1` if there are none. It is positive (`criticalGap_pos`), and
`w(J) ≥ w(H) + γ` for every nonempty noncritical `J` (`weight_add_criticalGap_le`); in the form of
`OverlapGap`, `v − v(J) + γ ≤ θ_P (m − |J|)` for every nonempty proper noncritical `J` when `H` has
no isolated vertex (`add_criticalGap_le`, which reads `w(H) = v − θ_P m`). The cap of the notes is
`L_* = 2^m` (`Lstar`), the number of edge sets of `H` (`card_powerset_edgeFinset`), so at most
`L_*` of them are critical (`card_critical_le`).

**The hypotheses at the critical density** (`EndpointHyp H d`, the structure of section 1 of the
plan): `H` connected, of minimum degree at least two, `1 ≤ d`, and every set of at most `d + 1`
edges a forest, that is, `InterpHypTheta` without the overlap condition. Under it `θ_P ∈ (0, 1)`
and `r(θ_P, d) ≥ 1` (`EndpointHyp.thetaP_pos`, `.thetaP_lt_one`, `.one_le_expoTheta`); it gives
`InterpHypTheta` at the uniform density (`EndpointHyp.interpHypTheta_uniform`), hence the shape
facts `d + 2 ≤ v ≤ m` and no isolated vertex, and at `θ_P` itself when `OverlapHyp H θ_P` holds
(`EndpointHyp.interpHypTheta_thetaP`). Through the girth bridge of `Blocks.Applications`,
`EndpointHyp B d` holds exactly when `B` is connected, of minimum degree at least two, `1 ≤ d` and
`d + 2 ≤ g(B)` (`endpointHyp_iff_girth`); every `NoCut` graph on at least three vertices, in
particular every block of a pattern, satisfies `EndpointHyp B (g(B) − 2)`
(`Blocks.NoCut.endpointHyp_girth`, `Blocks.BlockIn.endpointHyp`), and every finite pattern that is
not a forest has such a block (`Blocks.exists_blockIn_endpointHyp`), `d = g − 2` is the best degree
(`EndpointHyp.expoTheta_le_girth`), and there the exponent is `1 + (1 − θ)(g − 2)/(2g)`
(`expoTheta_girth_sub_two`).

**Two squares sharing an edge** (`squaresSharingEdge`, on `Fin 6`, the squares `0, 1, 2, 3` and
`0, 1, 4, 5`; the same graph as `twoSquares` of `Test/BlockExistence.lean`). `θ_P = 2/3`
(`thetaP_squaresSharingEdge`); among edge sets with at least two edges exactly the two squares and
the whole pattern are critical (`critical_squaresSharingEdge_iff`), and so is every single edge
(`critical_singleton_squaresSharingEdge`); hence `OverlapHyp` fails at `θ_P`
(`not_overlapHyp_thetaP_squaresSharingEdge`), and `GeneralTheta` does not reach the critical
density. The pattern is a block of itself, of girth four, with `EndpointHyp` at `d = 2`, and
`r(θ_P, g − 2) = 13/12` (`expoTheta_thetaP_squaresSharingEdge`). The checks run by kernel
evaluation (`decide +kernel`; `native_decide` is not used) over the `2⁷` sets of edge numbers
`Finset (Fin 7)`, not over sets of `Sym2` edges, whose evaluation in the kernel is too slow: the
numbered list `squaresEdge` covers the edges injectively (`edgeFinset_squaresSharingEdge`), so
every edge set is the image of a set of numbers (`exists_eq_image_listedEdge`) with the ends of the
numbered edges as its support (`support_image_listedEdge`). The numerical criteria are
`thetaP_eq_div_of_nat` and `critical_iff_of_thetaP_eq`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset

/-! ## The planting parameter -/

section Theta

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The nonempty proper edge sets** of `H`, over which `θ_P` is a maximum. -/
def properEdgeSets : Finset (Finset (Sym2 V)) := H.edgeFinset.ssubsets.filter Finset.Nonempty

/-- **The overlap ratio** `(v − v(J))/(m − |J|)` of an edge set `J`, with `v(J) = |supp J|`. -/
noncomputable def overlapRatio (J : Finset (Sym2 V)) : ℝ :=
  ((Fintype.card V : ℝ) - (support J).card) / ((H.edgeFinset.card : ℝ) - J.card)

/-- **The planting parameter** `θ_P(H) = max_{∅ ≠ J ⊊ E(H)} (v − v(J))/(m − |J|)`; `0` by
convention when `H` has at most one edge (then there is no nonempty proper edge set). -/
noncomputable def thetaP : ℝ :=
  if h : (properEdgeSets H).Nonempty then (properEdgeSets H).sup' h (overlapRatio H) else 0

/-- **The weight** `w(J) = v(J) − θ|J|` of an edge set at planting exponent `θ`. -/
noncomputable def weight (θ : ℝ) (J : Finset (Sym2 V)) : ℝ := ((support J).card : ℝ) - θ * J.card

/-- **A critical edge set**: a nonempty edge set `P` of `H` with `w(P) = w(H)` at `θ = θ_P(H)`,
`H` itself included. -/
def Critical (P : Finset (Sym2 V)) : Prop :=
  P ⊆ H.edgeFinset ∧ P.Nonempty ∧ weight (thetaP H) P = weight (thetaP H) H.edgeFinset

noncomputable instance (P : Finset (Sym2 V)) : Decidable (Critical H P) := by
  unfold Critical; infer_instance

/-- **The cap** `L_* = 2^m` on the present critical copies through one edge. -/
def Lstar : ℕ := 2 ^ H.edgeFinset.card

/-- **The critical gap**: the least `w(J) − w(H)` at `θ_P` over the nonempty proper edge sets
that are not critical, and `1` if every nonempty proper edge set is critical. -/
noncomputable def criticalGap : ℝ :=
  if h : ((properEdgeSets H).filter fun J => ¬ Critical H J).Nonempty then
    ((properEdgeSets H).filter fun J => ¬ Critical H J).inf' h
      fun J => weight (thetaP H) J - weight (thetaP H) H.edgeFinset
  else 1

variable {H}

theorem mem_properEdgeSets {J : Finset (Sym2 V)} :
    J ∈ properEdgeSets H ↔ J ⊂ H.edgeFinset ∧ J.Nonempty := by
  rw [properEdgeSets, mem_filter, mem_ssubsets]

/-- `m − |J| > 0` for a proper edge set. -/
theorem sub_card_pos_of_ssubset {J : Finset (Sym2 V)} (hJ : J ⊂ H.edgeFinset) :
    0 < (H.edgeFinset.card : ℝ) - J.card := by
  have : (J.card : ℝ) < H.edgeFinset.card := by exact_mod_cast card_lt_card hJ
  linarith

/-- An edge is a nonempty proper edge set when there are at least two edges. -/
theorem singleton_mem_properEdgeSets (hm : 2 ≤ H.edgeFinset.card) {e : Sym2 V}
    (he : e ∈ H.edgeFinset) : {e} ∈ properEdgeSets H := by
  refine mem_properEdgeSets.2
    ⟨Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 he, fun h => ?_⟩, singleton_nonempty e⟩
  have := congrArg card h
  rw [card_singleton] at this
  omega

theorem properEdgeSets_nonempty (hm : 2 ≤ H.edgeFinset.card) : (properEdgeSets H).Nonempty := by
  obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < H.edgeFinset.card)
  exact ⟨_, singleton_mem_properEdgeSets hm he⟩

/-- The ratio of one edge is `(v − 2)/(m − 1)`. -/
theorem overlapRatio_singleton {e : Sym2 V} (he : e ∈ H.edgeFinset) :
    overlapRatio H {e} = ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1) := by
  rw [overlapRatio, card_support_singleton he, card_singleton]
  push_cast
  rfl

theorem overlapRatio_le_thetaP {J : Finset (Sym2 V)} (hJ : J ∈ properEdgeSets H) :
    overlapRatio H J ≤ thetaP H := by
  rw [thetaP, dite_eq_left ⟨J, hJ⟩]
  exact le_sup' (overlapRatio H) hJ

/-- **The maximum is attained.** -/
theorem exists_overlapRatio_eq_thetaP (hne : (properEdgeSets H).Nonempty) :
    ∃ J ∈ properEdgeSets H, overlapRatio H J = thetaP H := by
  obtain ⟨J, hJ, h⟩ := exists_mem_eq_sup' hne (overlapRatio H)
  exact ⟨J, hJ, by rw [thetaP, dite_eq_left hne, h]⟩

variable (H) in
/-- **The weak overlap condition at `θ_P`**, in the form of the weak half of `OverlapHyp H θ`:
for every nonempty proper edge set `J`, `v − v(J) ≤ θ_P (m − |J|)`. -/
theorem weakOverlap_thetaP : ∀ J ⊂ H.edgeFinset, J.Nonempty →
    (Fintype.card V : ℝ) - (support J).card ≤ thetaP H * ((H.edgeFinset.card : ℝ) - J.card) := by
  intro J hJ hne
  have h := overlapRatio_le_thetaP (mem_properEdgeSets.2 ⟨hJ, hne⟩)
  rwa [overlapRatio, div_le_iff₀ (sub_card_pos_of_ssubset hJ)] at h

/-- **`θ_P` is the least planting exponent with the weak overlap condition**: for `m ≥ 2`,
`θ_P ≤ θ` exactly when `v − v(J) ≤ θ(m − |J|)` for every nonempty proper edge set `J`. -/
theorem thetaP_le_iff (hm : 2 ≤ H.edgeFinset.card) {θ : ℝ} :
    thetaP H ≤ θ ↔ ∀ J ⊂ H.edgeFinset, J.Nonempty →
      (Fintype.card V : ℝ) - (support J).card ≤ θ * ((H.edgeFinset.card : ℝ) - J.card) := by
  constructor
  · intro h J hJ hne
    exact (weakOverlap_thetaP H J hJ hne).trans
      (mul_le_mul_of_nonneg_right h (sub_card_pos_of_ssubset hJ).le)
  · intro h
    rw [thetaP, dite_eq_left (properEdgeSets_nonempty hm)]
    refine sup'_le _ _ fun J hJ => ?_
    obtain ⟨hJs, hne⟩ := mem_properEdgeSets.1 hJ
    rw [overlapRatio, div_le_iff₀ (sub_card_pos_of_ssubset hJs)]
    exact h J hJs hne

/-- **`θ_P ≤ θ` under `OverlapHyp H θ`** (only its weak half is used), for `m ≥ 2`. -/
theorem thetaP_le_of_overlapHyp (hm : 2 ≤ H.edgeFinset.card) {θ : ℝ} (hθ : OverlapHyp H θ) :
    thetaP H ≤ θ :=
  (thetaP_le_iff hm).2 fun J hJ hne => (hθ J hJ hne).1

/-- `v ≤ m` under minimum degree two. -/
theorem card_le_card_edgeFinset_of_two_le_degree (hd : ∀ u, 2 ≤ H.degree u) :
    Fintype.card V ≤ H.edgeFinset.card := by
  have h := H.sum_degrees_eq_twice_card_edges
  have h2 : ∑ _u : V, 2 ≤ ∑ u : V, H.degree u := sum_le_sum fun u _ => hd u
  rw [sum_const, card_univ, smul_eq_mul] at h2
  omega

/-- `m ≥ 3` for a connected pattern of minimum degree two. -/
theorem three_le_card_edgeFinset_of_connected (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    3 ≤ H.edgeFinset.card :=
  (Blocks.three_le_card_of_two_le_degree hc hd).trans (card_le_card_edgeFinset_of_two_le_degree hd)

/-- **`θ_P ≤ (v − 2)/(v − 1)`** (the uniform density of `Blocks.Room`) for a connected pattern of
minimum degree two. -/
theorem thetaP_le_uniformTheta (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    thetaP H ≤ Blocks.uniformTheta (Fintype.card V) :=
  thetaP_le_of_overlapHyp (by have := three_le_card_edgeFinset_of_connected hc hd; omega)
    (Blocks.overlapHyp_uniform hc hd)

/-- **`θ_P < 1`** for a connected pattern of minimum degree two. -/
theorem thetaP_lt_one (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) : thetaP H < 1 :=
  (thetaP_le_uniformTheta hc hd).trans_lt
    (Blocks.uniformTheta_lt_one (by have := Blocks.three_le_card_of_two_le_degree hc hd; omega))

/-- **`θ_P > 0`** for a connected pattern of minimum degree two: one edge has the ratio
`(v − 2)/(m − 1) > 0`. -/
theorem thetaP_pos (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) : 0 < thetaP H := by
  have hv := Blocks.three_le_card_of_two_le_degree hc hd
  have hm := three_le_card_edgeFinset_of_connected hc hd
  obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < H.edgeFinset.card)
  have h := overlapRatio_le_thetaP (singleton_mem_properEdgeSets (by omega) he)
  rw [overlapRatio_singleton he] at h
  have hv' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv
  have hm' : (3 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hm
  exact (div_pos (by linarith) (by linarith)).trans_le h

/-- **`θ_P ≥ (v − 2)/(m − 1)`** for `m ≥ 2`: a single edge has this ratio. -/
theorem thetaS_le_thetaP (hm : 2 ≤ H.edgeFinset.card) : thetaS H ≤ thetaP H := by
  obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < H.edgeFinset.card)
  have h := overlapRatio_le_thetaP (singleton_mem_properEdgeSets hm he)
  rwa [overlapRatio_singleton he] at h

/-- **`θ_P = (v − 2)/(m − 1)` exactly for 2-balanced `H`** (ties in the 2-density allowed), for
`m ≥ 2`. -/
theorem thetaP_eq_thetaS_iff (hm : 2 ≤ H.edgeFinset.card) :
    thetaP H = thetaS H ↔ ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        ≤ ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) := by
  have hm1 : (0 : ℝ) < (H.edgeFinset.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hm
    linarith
  constructor
  · intro h J hJ h2
    have hw := weakOverlap_thetaP H J hJ (card_pos.1 (by omega))
    rw [h, thetaS, div_mul_eq_mul_div, le_div_iff₀ hm1] at hw
    nlinarith
  · intro hb
    refine le_antisymm ((thetaP_le_iff hm).2 fun J hJ hne => ?_) (thetaS_le_thetaP hm)
    rcases Nat.lt_or_ge J.card 2 with h1 | h2
    · have hc1 : J.card = 1 := by
        have := hne.card_pos
        omega
      obtain ⟨e, rfl⟩ := card_eq_one.1 hc1
      rw [card_support_singleton (hJ.1 (mem_singleton_self e)), card_singleton, thetaS]
      push_cast
      exact (div_mul_cancel₀ _ hm1.ne').symm.le
    · have := hb J hJ h2
      rw [thetaS, div_mul_eq_mul_div, le_div_iff₀ hm1]
      nlinarith

/-- **`θ_P = (v − 2)/(m − 1)` for 2-balanced `H`** (ties in the 2-density allowed), for
`m ≥ 2`. -/
theorem thetaP_eq_of_balanced (hm : 2 ≤ H.edgeFinset.card)
    (hb : ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        ≤ ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    thetaP H = ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1) :=
  (thetaP_eq_thetaS_iff hm).2 hb

/-- **Under `InterpHyp`, `θ_P = (v − 2)/(m − 1)`**: strict 2-balance is 2-balance. -/
theorem InterpHyp.thetaP_eq {d : ℕ} (hH : InterpHyp H d) : thetaP H = thetaS H :=
  thetaP_eq_of_balanced hH.two_le_card_edgeFinset fun J hJ h2 => (hH.strict2bal J hJ h2).le

/-- **A criterion for `θ_P = a/b`** in natural numbers, for checking by `decide`: every nonempty
proper `J` has `v b + a|J| ≤ a m + v(J) b`, and some has equality. -/
theorem thetaP_eq_div_of_nat {a b : ℕ} (hb : 0 < b)
    (hle : ∀ J ∈ properEdgeSets H,
      Fintype.card V * b + a * J.card ≤ a * H.edgeFinset.card + (support J).card * b)
    (hex : ∃ J ∈ properEdgeSets H,
      Fintype.card V * b + a * J.card = a * H.edgeFinset.card + (support J).card * b) :
    thetaP H = a / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨J₀, hJ₀, heq⟩ := hex
  apply le_antisymm
  · rw [thetaP, dite_eq_left ⟨J₀, hJ₀⟩]
    refine sup'_le _ _ fun J hJ => ?_
    rw [overlapRatio, div_le_div_iff₀ (sub_card_pos_of_ssubset (mem_properEdgeSets.1 hJ).1) hb']
    have : ((Fintype.card V * b + a * J.card : ℕ) : ℝ)
        ≤ ((a * H.edgeFinset.card + (support J).card * b : ℕ) : ℝ) := by
      exact_mod_cast hle J hJ
    push_cast at this
    linarith
  · have hpos := sub_card_pos_of_ssubset (mem_properEdgeSets.1 hJ₀).1
    have hr : overlapRatio H J₀ = a / b := by
      rw [overlapRatio, div_eq_div_iff hpos.ne' hb'.ne']
      have : ((Fintype.card V * b + a * J₀.card : ℕ) : ℝ)
          = ((a * H.edgeFinset.card + (support J₀).card * b : ℕ) : ℝ) := by
        exact_mod_cast heq
      push_cast at this
      linarith
    rw [← hr]
    exact overlapRatio_le_thetaP hJ₀

end Theta

/-! ## Critical sets and the gap -/

section Critical

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **The weight of `H`** is `v − θ m` when `H` has no isolated vertex. -/
theorem weight_edgeFinset_eq (h : ∀ u, ∃ w, H.Adj u w) (θ : ℝ) :
    weight θ H.edgeFinset = Fintype.card V - θ * H.edgeFinset.card := by
  have hs : support H.edgeFinset = univ := by
    ext u
    simp only [support, mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨w, hw⟩ := h u
    exact ⟨s(u, w), SimpleGraph.mem_edgeFinset.2 ((SimpleGraph.mem_edgeSet H).2 hw),
      Sym2.mem_mk_left u w⟩
  rw [weight, hs, card_univ]

/-- **`w(J) ≥ w(H)` at `θ_P`** for every nonempty edge set `J` of `H`. -/
theorem weight_edgeFinset_le {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (hne : J.Nonempty) :
    weight (thetaP H) H.edgeFinset ≤ weight (thetaP H) J := by
  rcases eq_or_ne J H.edgeFinset with rfl | hJE
  · exact le_rfl
  · have h := weakOverlap_thetaP H J (Finset.ssubset_iff_subset_ne.2 ⟨hJ, hJE⟩) hne
    have hE : ((support H.edgeFinset).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast card_le_univ _
    unfold weight
    nlinarith

/-- `H` itself is critical. -/
theorem critical_edgeFinset (hne : H.edgeFinset.Nonempty) : Critical H H.edgeFinset :=
  ⟨subset_rfl, hne, rfl⟩

/-- **A proper edge set is critical exactly when the weak overlap condition at `θ_P` is tight**,
`v − v(J) = θ_P (m − |J|)`, when `H` has no isolated vertex. -/
theorem critical_iff_of_ssubset (h : ∀ u, ∃ w, H.Adj u w) {J : Finset (Sym2 V)}
    (hJ : J ⊂ H.edgeFinset) (hne : J.Nonempty) :
    Critical H J ↔
      (Fintype.card V : ℝ) - (support J).card = thetaP H * ((H.edgeFinset.card : ℝ) - J.card) := by
  rw [Critical, weight_edgeFinset_eq h, weight]
  constructor
  · rintro ⟨-, -, he⟩
    linarith
  · intro he
    exact ⟨hJ.subset, hne, by linarith⟩

/-- **The strict half of `OverlapHyp` fails at `θ_P` exactly at the proper critical `J` with
`|J| ≥ 2`**: `OverlapHyp H θ_P` holds exactly when no proper edge set with at least two edges is
critical, when `H` has no isolated vertex. -/
theorem overlapHyp_thetaP_iff (h : ∀ u, ∃ w, H.Adj u w) :
    OverlapHyp H (thetaP H) ↔ ∀ P, Critical H P → 2 ≤ P.card → P = H.edgeFinset := by
  constructor
  · intro hθ P hP h2
    by_contra hPE
    have hs : P ⊂ H.edgeFinset := Finset.ssubset_iff_subset_ne.2 ⟨hP.1, hPE⟩
    have h1 := (hθ P hs hP.2.1).2 h2
    have h2' := (critical_iff_of_ssubset h hs hP.2.1).1 hP
    linarith
  · intro hc J hJ hne
    refine ⟨weakOverlap_thetaP H J hJ hne, fun h2 =>
      lt_of_le_of_ne (weakOverlap_thetaP H J hJ hne) fun heq => ?_⟩
    exact (Finset.ssubset_iff_subset_ne.1 hJ).2 (hc J ((critical_iff_of_ssubset h hJ hne).2 heq) h2)

/-- **Some proper edge set is critical** (one attaining the maximum), for `m ≥ 2` and no isolated
vertex. -/
theorem exists_critical_ssubset (hm : 2 ≤ H.edgeFinset.card) (h : ∀ u, ∃ w, H.Adj u w) :
    ∃ J ⊂ H.edgeFinset, Critical H J := by
  obtain ⟨J, hJ, heq⟩ := exists_overlapRatio_eq_thetaP (properEdgeSets_nonempty hm)
  obtain ⟨hs, hne⟩ := mem_properEdgeSets.1 hJ
  refine ⟨J, hs, (critical_iff_of_ssubset h hs hne).2 ?_⟩
  rw [← heq, overlapRatio, div_mul_cancel₀ _ (sub_card_pos_of_ssubset hs).ne']

/-- **The critical gap is positive**: each noncritical nonempty proper `J` has
`w(J) − w(H) > 0`, and there are finitely many. -/
theorem criticalGap_pos : 0 < criticalGap H := by
  unfold criticalGap
  split_ifs with hS
  · rw [lt_inf'_iff]
    intro J hJ
    obtain ⟨hJp, hnc⟩ := mem_filter.1 hJ
    obtain ⟨hs, hne⟩ := mem_properEdgeSets.1 hJp
    have hle := weight_edgeFinset_le hs.subset hne
    have hne' : weight (thetaP H) J ≠ weight (thetaP H) H.edgeFinset :=
      fun heq => hnc ⟨hs.subset, hne, heq⟩
    have := lt_of_le_of_ne hle (Ne.symm hne')
    linarith
  · exact one_pos

/-- **The critical gap**: `w(J) ≥ w(H) + γ` at `θ_P` for every nonempty noncritical edge set `J`
of `H`, with `γ = criticalGap H > 0`. -/
theorem weight_add_criticalGap_le {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    (hne : J.Nonempty) (hnc : ¬ Critical H J) :
    weight (thetaP H) H.edgeFinset + criticalGap H ≤ weight (thetaP H) J := by
  have hJE : J ≠ H.edgeFinset := by
    rintro rfl
    exact hnc ⟨subset_rfl, hne, rfl⟩
  have hmem : J ∈ (properEdgeSets H).filter fun J => ¬ Critical H J :=
    mem_filter.2 ⟨mem_properEdgeSets.2 ⟨Finset.ssubset_iff_subset_ne.2 ⟨hJ, hJE⟩, hne⟩, hnc⟩
  unfold criticalGap
  rw [dite_eq_left ⟨J, hmem⟩]
  have := inf'_le (fun J => weight (thetaP H) J - weight (thetaP H) H.edgeFinset) hmem
  linarith

/-- **The critical gap in the form of `OverlapGap`**: `v − v(J) + γ ≤ θ_P (m − |J|)` for every
nonempty proper noncritical `J`, when `H` has no isolated vertex. -/
theorem add_criticalGap_le (h : ∀ u, ∃ w, H.Adj u w) {J : Finset (Sym2 V)}
    (hJ : J ⊂ H.edgeFinset) (hne : J.Nonempty) (hnc : ¬ Critical H J) :
    (Fintype.card V : ℝ) - (support J).card + criticalGap H
      ≤ thetaP H * ((H.edgeFinset.card : ℝ) - J.card) := by
  have := weight_add_criticalGap_le hJ.subset hne hnc
  rw [weight_edgeFinset_eq h, weight] at this
  linarith

/-- **The edge subsets of `H` number `L_*`**. -/
theorem card_powerset_edgeFinset : H.edgeFinset.powerset.card = Lstar H :=
  card_powerset _

/-- **At most `L_*` edge sets of `H` are critical.** -/
theorem card_critical_le : (H.edgeFinset.powerset.filter (Critical H)).card ≤ Lstar H :=
  (card_filter_le _ _).trans card_powerset_edgeFinset.le

theorem one_le_Lstar : 1 ≤ Lstar H := Nat.one_le_two_pow

/-- **A criterion for criticality** when `θ_P = a/b`, in natural numbers, for checking by
`decide`. -/
theorem critical_iff_of_thetaP_eq {a b : ℕ} (hb : 0 < b) (hθ : thetaP H = a / b)
    {P : Finset (Sym2 V)} :
    Critical H P ↔ P ⊆ H.edgeFinset ∧ P.Nonempty ∧
      (support P).card * b + a * H.edgeFinset.card
        = (support H.edgeFinset).card * b + a * P.card := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have key : weight (thetaP H) P = weight (thetaP H) H.edgeFinset ↔
      (support P).card * b + a * H.edgeFinset.card
        = (support H.edgeFinset).card * b + a * P.card := by
    rw [← @Nat.cast_inj ℝ, weight, weight, hθ]
    push_cast
    constructor
    · intro h
      have := congrArg (· * (b : ℝ)) h
      simp only [sub_mul, div_mul_eq_mul_div, mul_assoc] at this
      field_simp at this
      linarith
    · intro h
      field_simp
      linarith
  rw [Critical, key]

end Critical

/-! ## The hypotheses at the critical density -/

section Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The hypotheses of the interpolation theorem at the critical density** (section 1 of the
plan): those of `InterpHypTheta H d θ` without the overlap condition and the bounds on `θ`, which
at `θ = θ_P` are `weakOverlap_thetaP`, `thetaP_pos` and `thetaP_lt_one`. -/
structure EndpointHyp (d : ℕ) : Prop where
  connected : H.Connected
  two_le_degree : ∀ u, 2 ≤ H.degree u
  one_le : 1 ≤ d
  acyclic : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic

variable {H} {d : ℕ}

/-- The hypotheses at any admissible `θ` give those at the critical density. -/
theorem InterpHypTheta.toEndpointHyp {θ : ℝ} (hH : InterpHypTheta H d θ) : EndpointHyp H d :=
  ⟨hH.connected, hH.two_le_degree, hH.one_le, hH.acyclic⟩

/-- With an overlap condition at `θ ∈ (0, 1)`, the hypotheses at the critical density give those
of `GeneralTheta` at `θ`. -/
theorem EndpointHyp.toInterpHypTheta (hH : EndpointHyp H d) {θ : ℝ} (hθ : OverlapHyp H θ)
    (h0 : 0 < θ) (h1 : θ < 1) : InterpHypTheta H d θ :=
  ⟨hH.connected, hH.two_le_degree, hθ, h0, h1, hH.one_le, hH.acyclic⟩

theorem EndpointHyp.three_le_card (hH : EndpointHyp H d) : 3 ≤ Fintype.card V :=
  Blocks.three_le_card_of_two_le_degree hH.connected hH.two_le_degree

/-- **The hypotheses at the uniform density** `θ = (v − 2)/(v − 1)`, which satisfies the overlap
condition for every connected pattern of minimum degree two (`Blocks.overlapHyp_uniform`). -/
theorem EndpointHyp.interpHypTheta_uniform (hH : EndpointHyp H d) :
    InterpHypTheta H d (Blocks.uniformTheta (Fintype.card V)) :=
  hH.toInterpHypTheta (Blocks.overlapHyp_uniform hH.connected hH.two_le_degree)
    (Blocks.uniformTheta_pos hH.three_le_card)
    (Blocks.uniformTheta_lt_one (by have := hH.three_le_card; omega))

/-- At `θ_P` itself, when the overlap condition holds there with its strict half. -/
theorem EndpointHyp.interpHypTheta_thetaP (hH : EndpointHyp H d)
    (hθ : OverlapHyp H (thetaP H)) : InterpHypTheta H d (thetaP H) :=
  hH.toInterpHypTheta hθ (thetaP_pos hH.connected hH.two_le_degree)
    (thetaP_lt_one hH.connected hH.two_le_degree)

theorem EndpointHyp.not_isAcyclic (hH : EndpointHyp H d) : ¬ H.IsAcyclic :=
  hH.interpHypTheta_uniform.not_isAcyclic

theorem EndpointHyp.add_two_le_card (hH : EndpointHyp H d) : d + 2 ≤ Fintype.card V :=
  hH.interpHypTheta_uniform.add_two_le_card

theorem EndpointHyp.card_le_card_edgeFinset (hH : EndpointHyp H d) :
    Fintype.card V ≤ H.edgeFinset.card :=
  card_le_card_edgeFinset_of_two_le_degree hH.two_le_degree

theorem EndpointHyp.lt_card_edgeFinset (hH : EndpointHyp H d) : d < H.edgeFinset.card :=
  hH.interpHypTheta_uniform.lt_card_edgeFinset

theorem EndpointHyp.three_le_card_edgeFinset (hH : EndpointHyp H d) : 3 ≤ H.edgeFinset.card :=
  three_le_card_edgeFinset_of_connected hH.connected hH.two_le_degree

theorem EndpointHyp.noIsolated (hH : EndpointHyp H d) : ∀ u, ∃ w, H.Adj u w :=
  hH.interpHypTheta_uniform.noIsolated

theorem EndpointHyp.thetaP_pos (hH : EndpointHyp H d) : 0 < thetaP H :=
  Subgraph.thetaP_pos hH.connected hH.two_le_degree

theorem EndpointHyp.thetaP_lt_one (hH : EndpointHyp H d) : thetaP H < 1 :=
  Subgraph.thetaP_lt_one hH.connected hH.two_le_degree

/-- `r(θ_P, d) ≥ 1`. -/
theorem EndpointHyp.one_le_expoTheta (hH : EndpointHyp H d) : 1 ≤ expoTheta (thetaP H) d := by
  unfold expoTheta
  have := hH.thetaP_lt_one
  have h0 : 0 ≤ (1 - thetaP H) * d / (2 * (d + 2)) :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)
  linarith

/-- **`θ_P` is at most every admissible planting exponent**: `θ_P ≤ θ` under
`InterpHypTheta H d θ`. -/
theorem InterpHypTheta.thetaP_le {θ : ℝ} (hH : InterpHypTheta H d θ) : thetaP H ≤ θ :=
  thetaP_le_of_overlapHyp (by have := hH.toEndpointHyp.three_le_card_edgeFinset; omega)
    hH.overlap

/-- **The exponent at `θ_P` is at least the exponent at every admissible `θ`**. -/
theorem InterpHypTheta.expoTheta_le_thetaP {θ : ℝ} (hH : InterpHypTheta H d θ) :
    expoTheta θ d ≤ expoTheta (thetaP H) d := by
  unfold expoTheta
  have h := hH.thetaP_le
  have hpos : (0 : ℝ) < 2 * (d + 2) := by positivity
  rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hpos]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)

end Endpoint

/-! ## The girth -/

section Girth

variable {I : Type} [Fintype I] [DecidableEq I] {B : SimpleGraph I} [DecidableRel B.Adj] {d : ℕ}

/-- **`EndpointHyp` through the girth**: `EndpointHyp B d` holds exactly when `B` is connected, of
minimum degree at least two, `1 ≤ d` and `d + 2 ≤ g(B)`. -/
theorem endpointHyp_iff_girth :
    EndpointHyp B d ↔ B.Connected ∧ (∀ u, 2 ≤ B.degree u) ∧ 1 ≤ d ∧ d + 2 ≤ B.girth := by
  constructor
  · intro hH
    exact ⟨hH.connected, hH.two_le_degree, hH.one_le,
      Blocks.add_two_le_girth_of_acyclic hH.not_isAcyclic hH.acyclic⟩
  · rintro ⟨hc, hdeg, hd, hg⟩
    exact ⟨hc, hdeg, hd, Blocks.acyclic_of_add_two_le_girth hg⟩

/-- `d ≤ g(B) − 2` under `EndpointHyp B d`. -/
theorem EndpointHyp.le_girth_sub_two (hH : EndpointHyp B d) : d ≤ B.girth - 2 := by
  have := (endpointHyp_iff_girth.1 hH).2.2.2
  omega

omit [Fintype I] [DecidableEq I] [DecidableRel B.Adj] in
/-- **The exponent at `d = g − 2`** is `1 + (1 − θ)(g − 2)/(2g)`, for every `B` with a cycle. -/
theorem expoTheta_girth_sub_two (hB : ¬ B.IsAcyclic) (θ : ℝ) :
    expoTheta θ (B.girth - 2) = 1 + (1 - θ) * ((B.girth : ℝ) - 2) / (2 * B.girth) := by
  have hg := SimpleGraph.three_le_girth hB
  unfold expoTheta
  rw [Nat.cast_sub (by omega : 2 ≤ B.girth), Nat.cast_ofNat, sub_add_cancel]

/-- **`d = g − 2` is the best degree**: under `EndpointHyp B d`, for `θ ≤ 1`,
`r(θ, d) ≤ r(θ, g(B) − 2)`. -/
theorem EndpointHyp.expoTheta_le_girth (hH : EndpointHyp B d) {θ : ℝ} (hθ : θ ≤ 1) :
    expoTheta θ d ≤ expoTheta θ (B.girth - 2) := by
  have hd := hH.le_girth_sub_two
  have hde : (d : ℝ) ≤ ((B.girth - 2 : ℕ) : ℝ) := by exact_mod_cast hd
  have key : (d : ℝ) / (2 * (d + 2))
      ≤ ((B.girth - 2 : ℕ) : ℝ) / (2 * ((B.girth - 2 : ℕ) + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold expoTheta
  rw [mul_div_assoc, mul_div_assoc]
  have := mul_le_mul_of_nonneg_left key (sub_nonneg.2 hθ)
  linarith

end Girth

namespace Blocks

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} [Fintype I] [DecidableEq I]
  [DecidableRel B.Adj]

/-- **A `NoCut` graph on at least three vertices satisfies `EndpointHyp B (g(B) − 2)`**: it has a
cycle, so `g(B) ≥ 3`; it is connected and of minimum degree at least two. -/
theorem NoCut.endpointHyp_girth (hb : NoCut B) (h3 : 3 ≤ Fintype.card I) :
    EndpointHyp B (B.girth - 2) := by
  have h3' : 3 ≤ Nat.card I := by rwa [Nat.card_eq_fintype_card]
  have hg := SimpleGraph.three_le_girth (hb.not_isAcyclic h3')
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  exact endpointHyp_iff_girth.2 ⟨hb.connected, hb.two_le_degree h3, by omega, by omega⟩

/-- **Every block `B` of a pattern satisfies `EndpointHyp B (g(B) − 2)`.** -/
theorem BlockIn.endpointHyp (hB : BlockIn B H) : EndpointHyp B (B.girth - 2) :=
  hB.2.1.endpointHyp_girth (by rw [← Nat.card_eq_fintype_card]; exact hB.1)

omit [Fintype I] [DecidableEq I] [DecidableRel B.Adj] in
/-- **Every finite pattern that is not a forest has a block with `EndpointHyp B (g(B) − 2)`**, over
`Fin b` (`exists_hasSize_iff`), whatever the decidability instance of its adjacency. -/
theorem exists_blockIn_endpointHyp [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B H ∧
      ∀ [DecidableRel B.Adj], EndpointHyp B (B.girth - 2) := by
  obtain ⟨b, B, hB⟩ := exists_hasSize_iff.2 h
  exact ⟨b, B, hB, hB.endpointHyp⟩

end Blocks

/-! ## Numbered edge lists, for checks by `decide` -/

section EdgeList

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}

/-- The edge numbered `i` by a list `edge` of ordered pairs. -/
def listedEdge (edge : Fin k → V × V) (i : Fin k) : Sym2 V := s((edge i).1, (edge i).2)

/-- The ends of the edges numbered by `S`. -/
def listedEnds (edge : Fin k → V × V) (S : Finset (Fin k)) : Finset V :=
  S.biUnion fun i => {(edge i).1, (edge i).2}

/-- **The support of a set of numbered edges** is the set of their ends. -/
theorem support_image_listedEdge (edge : Fin k → V × V) (S : Finset (Fin k)) :
    support (S.image (listedEdge edge)) = listedEnds edge S := by
  ext u
  simp only [support, listedEnds, listedEdge, mem_filter, mem_univ, true_and, mem_image,
    mem_biUnion, mem_insert, mem_singleton]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hu⟩
    exact ⟨i, hi, Sym2.mem_iff.1 hu⟩
  · rintro ⟨i, hi, hu⟩
    exact ⟨_, ⟨i, hi, rfl⟩, Sym2.mem_iff.2 hu⟩

/-- **Every edge set of `H` is a set of numbered edges**, when the list numbers all of them. -/
theorem exists_eq_image_listedEdge {edge : Fin k → V × V}
    (hE : H.edgeFinset = univ.image (listedEdge edge)) {J : Finset (Sym2 V)}
    (hJ : J ⊆ H.edgeFinset) : ∃ S : Finset (Fin k), J = S.image (listedEdge edge) := by
  refine ⟨univ.filter fun i => listedEdge edge i ∈ J, ?_⟩
  ext e
  constructor
  · intro he
    have h := hJ he
    rw [hE, mem_image] at h
    obtain ⟨i, -, rfl⟩ := h
    exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩
  · intro he
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    exact (mem_filter.1 hi).2

end EdgeList

/-! ## Two squares sharing an edge -/

section TwoSquares

/-- **Two squares sharing the edge `0 1`**: the squares `0, 1, 2, 3` and `0, 1, 4, 5`, with
`v = 6`, `m = 7`. -/
def squaresSharingEdge : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
      (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 0)

instance : DecidableRel squaresSharingEdge.Adj := fun i j => by
  unfold squaresSharingEdge; infer_instance

/-- The square `0, 1, 2, 3`. -/
def squareA : Finset (Sym2 (Fin 6)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

/-- The square `0, 1, 4, 5`. -/
def squareB : Finset (Sym2 (Fin 6)) := {s(0, 1), s(1, 4), s(4, 5), s(5, 0)}

/-- The seven edges, numbered: the square `0, 1, 2, 3` is `{0, 1, 2, 3}`, the square `0, 1, 4, 5`
is `{0, 4, 5, 6}`. -/
def squaresEdge : Fin 7 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 0)]

theorem edgeFinset_squaresSharingEdge :
    squaresSharingEdge.edgeFinset = univ.image (listedEdge squaresEdge) := by
  decide +kernel

theorem listedEdge_squaresEdge_injective : Function.Injective (listedEdge squaresEdge) := by
  decide +kernel

theorem squareA_eq : squareA = ({0, 1, 2, 3} : Finset (Fin 7)).image (listedEdge squaresEdge) := by
  decide +kernel

theorem squareB_eq : squareB = ({0, 4, 5, 6} : Finset (Fin 7)).image (listedEdge squaresEdge) := by
  decide +kernel

theorem card_edgeFinset_squaresSharingEdge : squaresSharingEdge.edgeFinset.card = 7 := by
  rw [edgeFinset_squaresSharingEdge, card_image_of_injective _ listedEdge_squaresEdge_injective,
    card_univ, Fintype.card_fin]

theorem squaresSharingEdge_connected : squaresSharingEdge.Connected :=
  connected_of_root 0 (by decide +kernel)

theorem two_le_degree_squaresSharingEdge : ∀ u, 2 ≤ squaresSharingEdge.degree u := by
  decide +kernel

/-- The parity colouring. -/
def squaresSharingEdgeColoring : squaresSharingEdge.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v => decide (v.val % 2 = 1)) fun {v w} h => by
    revert v w
    decide

/-- **`EndpointHyp` at `d = 2`**: connected, minimum degree two, and every set of at most three
edges is a forest (the pattern is bipartite). -/
theorem endpointHyp_squaresSharingEdge : EndpointHyp squaresSharingEdge 2 where
  connected := squaresSharingEdge_connected
  two_le_degree := two_le_degree_squaresSharingEdge
  one_le := by norm_num
  acyclic := fun _ hJ hcard => acyclic_of_card_le_three squaresSharingEdgeColoring hJ hcard

/-- **`g = 4`**: at least `2 + 2` by the girth bridge, at most the length of the square
`0, 1, 2, 3`. -/
theorem girth_squaresSharingEdge : squaresSharingEdge.girth = 4 := by
  have h1 := Blocks.add_two_le_girth_of_acyclic endpointHyp_squaresSharingEdge.not_isAcyclic
    endpointHyp_squaresSharingEdge.acyclic
  have hc : (SimpleGraph.Walk.cons (by decide : squaresSharingEdge.Adj 0 1)
      (.cons (by decide : squaresSharingEdge.Adj 1 2)
        (.cons (by decide : squaresSharingEdge.Adj 2 3)
          (.cons (by decide : squaresSharingEdge.Adj 3 0) .nil)))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    exact ⟨by decide, by decide⟩
  have h2 := hc.girth_le_length
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h2
  omega

/-- The Hamiltonian cycle `0, 3, 2, 1, 4, 5`. -/
def squaresSharingEdgeCycle : SimpleGraph.cycleGraph 6 →g squaresSharingEdge :=
  ⟨![0, 3, 2, 1, 4, 5], fun {i j} h => by revert i j; decide⟩

/-- The two squares have no cut: they contain a spanning cycle. -/
theorem Blocks.noCut_squaresSharingEdge : Blocks.NoCut squaresSharingEdge :=
  (Blocks.noCut_cycleGraph 6).of_bijective squaresSharingEdgeCycle (by decide +kernel)

/-- The two squares are a block of themselves. -/
theorem Blocks.blockIn_squaresSharingEdge :
    Blocks.BlockIn squaresSharingEdge squaresSharingEdge :=
  Blocks.noCut_squaresSharingEdge.blockIn_self (by simp)

/-- The overlap inequality at `θ = 2/3` for the numbered edge sets, by `decide`:
`18 + 2|S| ≤ 14 + 3 v(S)` for every nonempty proper `S`. -/
theorem squares_overlap_check : ∀ S : Finset (Fin 7), S.Nonempty → S ≠ univ →
    6 * 3 + 2 * S.card ≤ 2 * 7 + (listedEnds squaresEdge S).card * 3 := by
  decide +kernel

/-- The criticality of the numbered edge sets with at least two edges, by `decide`. -/
theorem squares_critical_check : ∀ S : Finset (Fin 7), 2 ≤ S.card →
    ((listedEnds squaresEdge S).card * 3 + 2 * 7 = 6 * 3 + 2 * S.card ↔
      S = {0, 1, 2, 3} ∨ S = {0, 4, 5, 6} ∨ S = univ) := by
  decide +kernel

theorem squareA_subset : squareA ⊆ squaresSharingEdge.edgeFinset := by
  rw [squareA_eq, edgeFinset_squaresSharingEdge]
  exact image_subset_image (subset_univ _)

theorem squareB_subset : squareB ⊆ squaresSharingEdge.edgeFinset := by
  rw [squareB_eq, edgeFinset_squaresSharingEdge]
  exact image_subset_image (subset_univ _)

/-- **`θ_P = 2/3`**: every nonempty proper `J` has `18 + 2|J| ≤ 14 + 3 v(J)`, with equality at a
single edge. -/
theorem thetaP_squaresSharingEdge : thetaP squaresSharingEdge = 2 / 3 := by
  have hinj := listedEdge_squaresEdge_injective
  have he : s(0, 1) ∈ squaresSharingEdge.edgeFinset := by decide
  have h := thetaP_eq_div_of_nat (H := squaresSharingEdge) (a := 2) (b := 3) (by norm_num)
    (fun J hJ => by
      obtain ⟨hs, hne⟩ := mem_properEdgeSets.1 hJ
      obtain ⟨S, rfl⟩ := exists_eq_image_listedEdge edgeFinset_squaresSharingEdge hs.subset
      rw [card_image_of_injective _ hinj, support_image_listedEdge,
        card_edgeFinset_squaresSharingEdge, Fintype.card_fin]
      refine squares_overlap_check S (image_nonempty.1 hne) fun hS => hs.ne ?_
      rw [hS, edgeFinset_squaresSharingEdge])
    ⟨{s(0, 1)}, singleton_mem_properEdgeSets (by rw [card_edgeFinset_squaresSharingEdge]; omega)
      he, by rw [card_support_singleton he, card_edgeFinset_squaresSharingEdge, card_singleton,
        Fintype.card_fin]⟩
  rw [h]
  norm_num

/-- **Among edge sets with at least two edges, exactly the two squares and the whole pattern are
critical.** -/
theorem critical_squaresSharingEdge_iff {P : Finset (Sym2 (Fin 6))} (h2 : 2 ≤ P.card) :
    Critical squaresSharingEdge P ↔
      P = squareA ∨ P = squareB ∨ P = squaresSharingEdge.edgeFinset := by
  have hinj := listedEdge_squaresEdge_injective
  rw [critical_iff_of_thetaP_eq (a := 2) (b := 3) (by norm_num)
    (by rw [thetaP_squaresSharingEdge]; norm_num)]
  by_cases hP : P ⊆ squaresSharingEdge.edgeFinset
  · obtain ⟨S, rfl⟩ := exists_eq_image_listedEdge edgeFinset_squaresSharingEdge hP
    rw [card_image_of_injective _ hinj] at h2
    have hne : (S.image (listedEdge squaresEdge)).Nonempty :=
      image_nonempty.2 (card_pos.1 (by omega))
    rw [card_image_of_injective _ hinj, support_image_listedEdge, edgeFinset_squaresSharingEdge,
      support_image_listedEdge, squareA_eq, squareB_eq, (image_injective hinj).eq_iff,
      (image_injective hinj).eq_iff, (image_injective hinj).eq_iff,
      ← squares_critical_check S h2, card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
      show (listedEnds squaresEdge univ).card = 6 by decide +kernel]
    exact ⟨fun h => h.2.2, fun h => ⟨by rw [← edgeFinset_squaresSharingEdge]; exact hP, hne, h⟩⟩
  · constructor
    · rintro ⟨h, -⟩
      exact absurd h hP
    · rintro (rfl | rfl | rfl)
      · exact absurd squareA_subset hP
      · exact absurd squareB_subset hP
      · exact absurd subset_rfl hP

/-- **Every single edge is critical** (`w = 2 − 2/3 = 6 − 7 · 2/3`). -/
theorem critical_singleton_squaresSharingEdge {e : Sym2 (Fin 6)}
    (he : e ∈ squaresSharingEdge.edgeFinset) : Critical squaresSharingEdge {e} := by
  rw [critical_iff_of_thetaP_eq (a := 2) (b := 3) (by norm_num)
    (by rw [thetaP_squaresSharingEdge]; norm_num)]
  refine ⟨singleton_subset_iff.2 he, singleton_nonempty e, ?_⟩
  rw [card_support_singleton he, card_singleton, card_edgeFinset_squaresSharingEdge,
    edgeFinset_squaresSharingEdge, support_image_listedEdge,
    show (listedEnds squaresEdge univ).card = 6 by decide +kernel]

/-- **The overlap condition fails at `θ_P`**: the square `0, 1, 2, 3` is critical, so the strict
half of `OverlapHyp` fails, and `GeneralTheta` does not apply at the critical density. -/
theorem not_overlapHyp_thetaP_squaresSharingEdge :
    ¬ OverlapHyp squaresSharingEdge (thetaP squaresSharingEdge) := by
  rw [overlapHyp_thetaP_iff endpointHyp_squaresSharingEdge.noIsolated]
  intro h
  have hA : squareA.card = 4 := by decide
  have hne : squareA ≠ squaresSharingEdge.edgeFinset := fun heq => by
    have := congrArg card heq
    rw [hA, card_edgeFinset_squaresSharingEdge] at this
    omega
  exact hne (h squareA ((critical_squaresSharingEdge_iff (by omega)).2 (Or.inl rfl)) (by omega))

/-- **The exponent at the critical density and `d = g − 2 = 2`** is `13/12`. -/
theorem expoTheta_thetaP_squaresSharingEdge :
    expoTheta (thetaP squaresSharingEdge) (squaresSharingEdge.girth - 2) = 13 / 12 := by
  rw [thetaP_squaresSharingEdge, girth_squaresSharingEdge]
  norm_num [expoTheta]

end TwoSquares

end QuantumQueryProblems.FourCycle.Subgraph
