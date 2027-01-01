import QuantumQueryProblems.FourCycle.Subgraph.Legal
import Mathlib.Data.Fin.Tuple.Finset

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: planting at the critical density

Milestone E2 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`, from the page "At the critical
planting density" of the working notes `cyclic-patterns.tex` (label `critical`, subhead "Modify
the negative law"): planting for the laws of milestone E1a at the family of cap witnesses
`Fc = capFamily T H` of milestone E1b, at the density `p ≤ c n^{−θ_P}`. There the negative law `μ`
is the prior conditioned on legality (no copy of `H`, and every slot in at most `L_* = 2^m` present
critical copies), and the event `G'_C` (`Extra.PlantOK T H (capFamily T H) C`) asks that filling in
the copy `C` leaves `C` the only copy and respects every cap. The notes' argument: *if no critical
copy uses both an edge of `C` and an edge outside `C`, filling `C` is safe starting from a legal
input; indeed there are at most `2^m` edge subsets inside `C`, and counts outside are unchanged.
For each crossing type with intersection `J` the cost is
`O(n^{v(P)−v(J)} p^{e(P)−e(J)}) = O(c^{e(P)−e(J)} n^{w(P)−w(J)}) = O(c)`. Thus `μ(G_C) ≥ 1/2`.*

**Overlap counts for a pattern graph** (`overlapTerm`, `card_labelings_overlapType_le`,
`sum_slotCopies_le_of_types`, `sum_slotCopies_meet_le`, `sum_slotCopies_cross_le`). For any
pattern `G` on a vertex type `U` and any slot set `Y` of the host, the labellings of `G` of overlap
type `J` against `Y` (`overlapType`, of S1) number at most `|V(Y)|^{v(J)} |W|^{v(G) − v(J)}`, since
the endpoints of `J` go to the vertices of `Y`; so the sum of `p^{|S ∖ Y|}` over the copies `S`
meeting `Y` is at most the sum over the nonempty edge sets `J` of `G` of the cost
`M^{v(J)} N^{v(G) − v(J)} p^{e(G) − |J|}` (`M = |V(Y)|`, `N = |W|`), and over the copies crossing
`Y` (meeting it, not inside it) the sum over the nonempty proper `J`. This is the count of S1's
`sum_overlap_le` (private in `Subgraph.Laws`, for `G = H` and `Y` a copy), for any pattern and any
slot set; `plantErr H N p` is its sum at `G = H`, `M = v`, by definition.

**Weak density** (`WeakDense G θ`: every nonempty edge set `J` of `G` has
`v(G) − v(J) ≤ θ(e(G) − |J|)`). Under it, for `|W| ≤ 2n` and `p ≤ c n^{−θ}`, a type costs at most
`M^{v(G)} 2^{v(G)} c^{e(G) − |J|}` (`overlapTerm_le`), so a proper type costs at most
`M^{v(G)} 2^{v(G)} c` for `c ≤ 1` (`overlapTerm_le_of_ssubset`): the two-pattern overlap count of
the notes. With a gap `γ` in the density condition the cost gains `n^{−γ}` (`overlapTerm_le_gap`).
The graph `edgeGraph P` of a critical `P` (E1b, decision E-D3) is weakly dense at `θ_P`
(`weakDense_edgeGraph`): an edge set `J` of it is an edge set of `H` with the same size and
endpoints (`support_image_map`), and `w(J) ≥ w(H) = w(P)` at `θ_P` (`weight_edgeFinset_le` of E0).
When the image of `J` is not critical, E0's critical gap gives `γ = criticalGap H`
(`add_criticalGap_le_edgeGraph`, `overlapTerm_le_gap_critical`): the noncritical crossing types cost
`O(c n^{−γ})`. The gap is not needed for the bound `O(c)`; `w(J) ≥ w(H)` suffices. `H` itself is
weakly dense at `θ_P` when it has no isolated vertex (`weakDense_thetaP`: the weak half of
`OverlapHyp`, which is all that `plantErr_le` reads), so `plantErr ≤ 2^m v^v 2^v c` at the critical
density (`plantErr_le_thetaP`), also where `plantErr_le` itself does not apply: with no isolated
vertex, `OverlapHyp H θ_P` fails exactly when a proper edge set of at least two edges is critical
(`overlapHyp_thetaP_iff`; it holds, for instance, for `K_{3,3}`, and fails for two squares sharing
an edge).

**Crossing critical copies** (`crossCopies T H C`: the critical copies meeting `C` and not inside
it; `crossErr T H C p = ∑ p^{|S ∖ C|}` over them). The crossing error is at most the sum of the
costs of the nonempty proper types of the critical patterns (`crossErr_le_sum`), and at the
critical density, for a copy `C` (so `|V(C)| ≤ v`), `0 ≤ c ≤ 1` and `0 ≤ p ≤ c n^{−θ_P}`, at most
`2^{2m} v^v 2^v c` (`crossErr_le`): at most `2^m` critical sets, each with at most `2^m` types.

**Filling from a legal input** (`critCount_setC_le`, `plantOK_capFamily_of_noCross`). If every
slot of `x` lies in at most `L_*` present critical copies, `|C| ≤ m`, and no critical copy crossing
`C` is present after filling `C`, the caps still hold: at a slot of `C` the present critical copies
lie inside `C` (at most `2^{|C|} ≤ L_*`), and at a slot outside `C` they avoid `C`, so they were
present in `x`. For a legal `x`, a copy `C`, and `H` with an edge and no isolated vertex, `G'_C`
then holds: a further copy after filling would meet `C` (the legal `x` has none), would not lie
inside it, and is a critical copy (E1b's `slotCopies_subset_critCopies`), so it would cross `C`.
So the failure of uniqueness needs no separate term. This is an inclusion of events, not a numerical
domination: the event "some crossing critical copy has its slots outside `C` set" contains the
failure of uniqueness, while the number `plantErr` need not be at most `crossErr` (for `K_{3,3}`
planted in itself `crossErr = 0 < plantErr`).

**Planting** (`one_sub_crossErr_le`, `half_le_probOf_plantOK_capFamily`, `rC_le_four_capFamily`).
For `H` with an edge and no isolated vertex and every copy `C`, `μ(G'_C) ≥ 1 − crossErr`: on the
support of `μ` the input is legal, so if `G'_C` fails some crossing critical copy has its slots
outside `C` set, an increasing event; domination (`CondBern.probOf_le_prior`) and a union bound
give `crossErr`. At the critical density, for `n ≥ 1`, `p ≤ c n^{−θ_P}` and
`2^{2m+v+1} v^v c ≤ 1`, `μ(G'_C) ≥ 1/2`, and with `mp ≤ 1/2` also `r_C ≤ 4` (through E1a's
`Extra.rC_le_four`). These are the forms of `half_le_probOf_plantOK` and `rC_le_four_of` at
`Fc = ∅`, with `2^{2m}` in place of `2^m` and `θ_P` with no `OverlapHyp`.

**The planting error of the cap family** (`famErr_capFamily_le`, `famErr_capFamily_le_of`). E1a's
planting bound `Extra.one_sub_plantErr_le` carries the term
`Extra.famErr Fc C p = ∑_{S ∈ Fc, S ∩ C ≠ ∅} p^{|S ∖ C|}`. At the cap family it is `O(c)` too,
with a much larger constant: `famErr ≤ m K((L_* + 2) m)^{L_*} crossErr`, where
`K(s) = 2^{2m} (2s)^v 2^v` (`capK`). Every cap witness meeting `C` is `S' ∪ t₁ ∪ ⋯ ∪ t_{L_*}` with
`S'` a critical copy crossing `C`, `a` a slot of `S'` and the `tᵢ` critical copies through `a`
(`capWitnesses_meet_subset`; of the `L_* + 1` copies of the witness, all through one slot, one
crosses `C`, since `C` has only `2^{|C|} ≤ L_*` subsets); the critical copies through a slot of a
set `X` have `∑ p^{|S ∖ X|} ≤ K(|X|)` (`sum_critCopiesAt_le`: they meet `X`, whose `≤ 2|X|`
vertices take the endpoints of the type); and the tuples are counted one copy at a time against
the growing set `C ∪ S' ∪ t₁ ∪ ⋯` (`sum_tupleUnion_le`, `tupleUnion`). With `plantErr_le_thetaP`
this makes E1a's bound usable at the critical density (`one_sub_le_probOf_plantOK_capFamily`).
The route of the notes through `crossErr` gives the better constant and is the one E6 reads.

**Departures from the plan.** The planting inequality is `μ(G'_C) ≥ 1 − crossErr`, not E1a's
`1 − plantErr − famErr`: the notes' safety argument needs no term for the caps beyond the crossing
copies, and, with no isolated vertex, none for further copies of `H`. E1a's form is bounded as
well, so both are available. The hypotheses are an edge and no isolated vertex, which E0's
`EndpointHyp` gives (`EndpointHyp.noIsolated`); neither connectivity nor the minimum degree is used.
-/

open QuantumQueryComplexity Finset

namespace QuantumQueryProblems.FourCycle.Subgraph

open Host

/-! ## Finset helpers -/

section Helpers

/-- A sum over a union of finsets is at most the sum of the sums, for a nonnegative summand. -/
private theorem sum_biUnion_le_of_nonneg {α β : Type} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    calc ∑ x ∈ t a ∪ s.biUnion t, f x
        ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun x _ => hf x)
      _ ≤ _ := add_le_add le_rfl ih

variable {ι : Type} [DecidableEq ι]

/-- The slots of `S ∪ R` outside `X`: those of `S`, then those of `R` outside `X ∪ S`. -/
theorem card_union_sdiff_eq (S R X : Finset ι) :
    ((S ∪ R) \ X).card = (S \ X).card + (R \ (X ∪ S)).card := by
  have h : (S ∪ R) \ X = (S \ X) ∪ (R \ (X ∪ S)) := by
    ext i
    simp only [mem_sdiff, mem_union]
    tauto
  rw [h, card_union_of_disjoint]
  rw [disjoint_left]
  intro i hi hi'
  simp only [mem_sdiff, mem_union] at hi hi'
  tauto

end Helpers

/-- **A slot set spans at most twice as many vertices as it has slots.** -/
theorem Host.card_verts_le_two_mul {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W]
    [DecidableEq W] {n : ℕ} (T : Host ι W n) (X : Finset ι) :
    (T.verts X).card ≤ 2 * X.card := by
  calc (T.verts X).card ≤ (X.biUnion fun i => (T.ends i).toFinset).card := by
        refine card_le_card fun w hw => ?_
        obtain ⟨i, hi, hwi⟩ := T.mem_verts.1 hw
        exact mem_biUnion.2 ⟨i, hi, Sym2.mem_toFinset.2 hwi⟩
    _ ≤ ∑ i ∈ X, (T.ends i).toFinset.card := card_biUnion_le
    _ = ∑ _i ∈ X, 2 :=
        sum_congr rfl fun i _ => Sym2.card_toFinset_of_not_isDiag _ (T.not_isDiag i)
    _ = 2 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-! ## Overlap counts for a pattern graph -/

section Overlap

variable {ι W U : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype U] [DecidableEq U] (T : Host ι W n) (G : SimpleGraph U) [DecidableRel G.Adj]

/-- **The cost of an overlap type** `J` of the pattern `G`, against a slot set spanning at most `M`
vertices in a host with `N` vertices: `M^{v(J)} N^{v(G) − v(J)} p^{e(G) − |J|}`, where `v(J)` is the
number of endpoints of `J`. It is the summand of `plantErr` with `M` in place of `v`. -/
noncomputable def overlapTerm (M N : ℕ) (p : ℝ) (J : Finset (Sym2 U)) : ℝ :=
  (M : ℝ) ^ (support J).card * (N : ℝ) ^ (Fintype.card U - (support J).card)
    * p ^ (G.edgeFinset.card - J.card)

theorem overlapTerm_nonneg (M N : ℕ) {p : ℝ} (hp : 0 ≤ p) (J : Finset (Sym2 U)) :
    0 ≤ overlapTerm G M N p J := by
  unfold overlapTerm
  positivity

theorem overlapTerm_mono {M M' : ℕ} (hM : M ≤ M') (N : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (J : Finset (Sym2 U)) : overlapTerm G M N p J ≤ overlapTerm G M' N p J := by
  unfold overlapTerm
  gcongr

/-- **The labellings of one overlap type**: the labellings of `G` in the full host graph whose
overlap type against `Y` is `J` number at most `|V(Y)|^{v(J)} |W|^{v(G) − v(J)}`, since the
endpoints of `J` go to vertices of `Y`. -/
theorem card_labelings_overlapType_le (Y : Finset ι) (J : Finset (Sym2 U)) :
    ((labelings G T.top).filter fun f => overlapType T G Y f = J).card
      ≤ (T.verts Y).card ^ (support J).card
        * Fintype.card W ^ (Fintype.card U - (support J).card) := by
  classical
  have hinj : ((labelings G T.top).filter fun f => overlapType T G Y f = J).card
      ≤ (Fintype.piFinset fun u => if u ∈ support J then T.verts Y else univ).card := by
    refine card_le_card_of_injOn (fun f => ⇑f) (fun f hf => ?_)
      fun f _ f' _ h => DFunLike.coe_injective h
    rw [mem_coe, mem_filter] at hf
    rw [mem_coe, Fintype.mem_piFinset]
    intro u
    split_ifs with hu
    · exact map_mem_verts_of_mem_support_overlapType T G (by rw [hf.2]; exact hu)
    · exact mem_univ _
  have hs1 : (univ.filter fun u : U => u ∈ support J) = support J := by
    ext u
    simp
  have hs2 : (univ.filter fun u : U => ¬ u ∈ support J).card
      = Fintype.card U - (support J).card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset U))
      (p := fun u => u ∈ support J)
    rw [hs1, card_univ] at this
    omega
  have hprod : (Fintype.piFinset fun u => if u ∈ support J then T.verts Y else univ).card
      = (T.verts Y).card ^ (support J).card
        * Fintype.card W ^ (Fintype.card U - (support J).card) := by
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_univ]
    rw [prod_ite, prod_const, prod_const, hs1, hs2]
  exact hinj.trans hprod.le

/-- **The overlap count** for a pattern `G` and a slot set `Y`: the sum of `p^{|S ∖ Y|}` over the
copies `S` of `G` with a property `Q` is at most the sum of the costs of the overlap types in `𝒥`,
when every labelling whose copy has the property has its type in `𝒥`. -/
theorem sum_slotCopies_le_of_types (Y : Finset ι) {p : ℝ} (hp : 0 ≤ p)
    (Q : Finset ι → Prop) [DecidablePred Q] (𝒥 : Finset (Finset (Sym2 U)))
    (hQ : ∀ f ∈ labelings G T.top, Q (T.pull (copyOf G f)) → overlapType T G Y f ∈ 𝒥) :
    ∑ S ∈ (T.slotCopies G).filter Q, p ^ (S \ Y).card
      ≤ ∑ J ∈ 𝒥, overlapTerm G (T.verts Y).card (Fintype.card W) p J := by
  classical
  set L := labelings G T.top with hL
  set g : (U ↪ W) → Finset ι := fun f => T.pull (copyOf G f) with hg
  have hslot : T.slotCopies G = L.image g := by
    rw [slotCopies, copies_eq_image, image_image]
    rfl
  have hm : ∀ f ∈ L, (g f).card = G.edgeFinset.card := fun f hf => by
    rw [hg, card_pull (mem_copies.2 ⟨f, hf, rfl⟩), card_copyOf]
  have hdiff : ∀ f ∈ L, (g f \ Y).card = G.edgeFinset.card - (overlapType T G Y f).card := by
    intro f hf
    have h := card_sdiff_add_card_inter (g f) Y
    rw [card_pull_inter_eq_card_overlapType T G Y f, hm f hf] at h
    omega
  have htype : ∀ f ∈ L.filter (fun f => Q (g f)), overlapType T G Y f ∈ 𝒥 := fun f hf =>
    hQ f (mem_filter.1 hf).1 (mem_filter.1 hf).2
  have hfib : ∀ J ∈ 𝒥,
      (((L.filter fun f => Q (g f)).filter fun f => overlapType T G Y f = J).card : ℝ)
        ≤ ((T.verts Y).card : ℝ) ^ (support J).card
          * (Fintype.card W : ℝ) ^ (Fintype.card U - (support J).card) := by
    intro J _
    have h1 : ((L.filter fun f => Q (g f)).filter fun f => overlapType T G Y f = J).card
        ≤ (L.filter fun f => overlapType T G Y f = J).card :=
      card_le_card fun f hf => by
        simp only [mem_filter] at hf ⊢
        exact ⟨hf.1.1, hf.2⟩
    have h2 := card_labelings_overlapType_le T G Y J
    exact_mod_cast h1.trans h2
  have hw : ∀ S ∈ (L.filter fun f => Q (g f)).image g, 0 ≤ p ^ (S \ Y).card :=
    fun _ _ => pow_nonneg hp _
  have hfil : (T.slotCopies G).filter Q = (L.filter fun f => Q (g f)).image g := by
    rw [hslot, filter_image]
  calc ∑ S ∈ (T.slotCopies G).filter Q, p ^ (S \ Y).card
      = ∑ S ∈ (L.filter fun f => Q (g f)).image g, p ^ (S \ Y).card := by rw [hfil]
    _ ≤ ∑ f ∈ L.filter (fun f => Q (g f)), p ^ (g f \ Y).card := sum_image_le_of_nonneg hw
    _ = ∑ f ∈ L.filter (fun f => Q (g f)),
          p ^ (G.edgeFinset.card - (overlapType T G Y f).card) :=
        sum_congr rfl fun f hf => by rw [hdiff f (mem_filter.1 hf).1]
    _ = ∑ J ∈ 𝒥, ∑ f ∈ (L.filter fun f => Q (g f)).filter (fun f => overlapType T G Y f = J),
          p ^ (G.edgeFinset.card - (overlapType T G Y f).card) :=
        (sum_fiberwise_of_maps_to htype _).symm
    _ = ∑ J ∈ 𝒥, (((L.filter fun f => Q (g f)).filter fun f => overlapType T G Y f = J).card : ℝ)
          * p ^ (G.edgeFinset.card - J.card) := by
        refine sum_congr rfl fun J _ => ?_
        rw [sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ J ∈ 𝒥, ((T.verts Y).card : ℝ) ^ (support J).card
          * (Fintype.card W : ℝ) ^ (Fintype.card U - (support J).card)
          * p ^ (G.edgeFinset.card - J.card) :=
        sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right (hfib J hJ) (pow_nonneg hp _)
    _ = ∑ J ∈ 𝒥, overlapTerm G (T.verts Y).card (Fintype.card W) p J := rfl

/-- **The overlap count of the copies meeting `Y`**: their overlap types are the nonempty edge
sets of `G`. -/
theorem sum_slotCopies_meet_le (Y : Finset ι) {p : ℝ} (hp : 0 ≤ p) :
    ∑ S ∈ (T.slotCopies G).filter (fun S => (S ∩ Y).Nonempty), p ^ (S \ Y).card
      ≤ ∑ J ∈ G.edgeFinset.powerset.filter Finset.Nonempty,
          overlapTerm G (T.verts Y).card (Fintype.card W) p J := by
  refine sum_slotCopies_le_of_types T G Y hp _ _ fun f _ hmeet => ?_
  rw [mem_filter, mem_powerset]
  refine ⟨filter_subset _ _, ?_⟩
  rw [← card_pos, ← card_pull_inter_eq_card_overlapType T G Y f]
  exact card_pos.2 hmeet

/-- **The overlap count of the copies crossing `Y`** (meeting `Y` without lying inside it): their
overlap types are the nonempty proper edge sets of `G`. -/
theorem sum_slotCopies_cross_le (Y : Finset ι) {p : ℝ} (hp : 0 ≤ p) :
    ∑ S ∈ (T.slotCopies G).filter (fun S => (S ∩ Y).Nonempty ∧ ¬ S ⊆ Y), p ^ (S \ Y).card
      ≤ ∑ J ∈ G.edgeFinset.ssubsets.filter Finset.Nonempty,
          overlapTerm G (T.verts Y).card (Fintype.card W) p J := by
  refine sum_slotCopies_le_of_types T G Y hp _ _ fun f hf hQ => ?_
  obtain ⟨hmeet, hnot⟩ := hQ
  have hc := card_pull_inter_eq_card_overlapType T G Y f
  have hm : (T.pull (copyOf G f)).card = G.edgeFinset.card := by
    rw [card_pull (mem_copies.2 ⟨f, hf, rfl⟩), card_copyOf]
  rw [mem_filter, mem_ssubsets]
  refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun heq => hnot ?_⟩, ?_⟩
  · have h1 : T.pull (copyOf G f) ∩ Y = T.pull (copyOf G f) :=
      eq_of_subset_of_card_le inter_subset_left (by rw [hc, heq, hm])
    rw [← h1]
    exact inter_subset_right
  · exact card_pos.1 (hc ▸ card_pos.2 hmeet)

/-! ### The weak density condition and the cost of one type -/

/-- **The weak density condition at `θ`** for a pattern `G`: every nonempty edge set `J` of `G`
has `v(G) − v(J) ≤ θ (e(G) − |J|)`. At `J = E(G)` it says that `G` has no isolated vertex. -/
def WeakDense (θ : ℝ) : Prop :=
  ∀ J ⊆ G.edgeFinset, J.Nonempty →
    (Fintype.card U : ℝ) - (support J).card ≤ θ * ((G.edgeFinset.card : ℝ) - J.card)

/-- **The cost of one overlap type, with a gap**: if `v(G) − v(J) + γ ≤ θ (e(G) − |J|)`, the host
has at most `2n` vertices and `p ≤ c n^{−θ}`, the type costs at most
`M^{v(G)} 2^{v(G)} c^{e(G) − |J|} n^{−γ}`. -/
theorem overlapTerm_le_gap {θ γ : ℝ} {M N : ℕ} (hM : 1 ≤ M) (hN : N ≤ 2 * n) (hn : 1 ≤ n)
    {c p : ℝ} (hc0 : 0 ≤ c) (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-θ))
    {J : Finset (Sym2 U)} (hJ : J ⊆ G.edgeFinset)
    (hγ : (Fintype.card U : ℝ) - (support J).card + γ
      ≤ θ * ((G.edgeFinset.card : ℝ) - J.card)) :
    overlapTerm G M N p J
      ≤ (M : ℝ) ^ Fintype.card U * 2 ^ Fintype.card U * c ^ (G.edgeFinset.card - J.card)
        * (n : ℝ) ^ (-γ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set a := (support J).card with ha
  set ℓ := J.card with hl
  set v := Fintype.card U with hv
  set m := G.edgeFinset.card with hm
  have hav : a ≤ v := card_le_univ _
  have hlm : ℓ ≤ m := card_le_card hJ
  have hexp : (n : ℝ) ^ (v - a) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ) ≤ (n : ℝ) ^ (-γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    have h1 : ((v - a : ℕ) : ℝ) = (v : ℝ) - a := Nat.cast_sub hav
    have h2 : ((m - ℓ : ℕ) : ℝ) = (m : ℝ) - ℓ := Nat.cast_sub hlm
    rw [h1, h2]
    linarith
  have hpow : p ^ (m - ℓ) ≤ c ^ (m - ℓ) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hp0 hp _
  have hNp : (N : ℝ) ^ (v - a) ≤ 2 ^ (v - a) * (n : ℝ) ^ (v - a) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hN) _
  have hva : (M : ℝ) ^ a ≤ (M : ℝ) ^ v := pow_le_pow_right₀ (by exact_mod_cast hM) hav
  have h2 : (2 : ℝ) ^ (v - a) ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) (Nat.sub_le v a)
  have hnn : 0 ≤ (n : ℝ) ^ (-θ) := Real.rpow_nonneg hn0.le _
  calc overlapTerm G M N p J = (M : ℝ) ^ a * (N : ℝ) ^ (v - a) * p ^ (m - ℓ) := rfl
    _ ≤ (M : ℝ) ^ v * (2 ^ (v - a) * (n : ℝ) ^ (v - a))
          * (c ^ (m - ℓ) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ)) := by gcongr
    _ = (M : ℝ) ^ v * 2 ^ (v - a) * c ^ (m - ℓ)
          * ((n : ℝ) ^ (v - a) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ)) := by ring
    _ ≤ (M : ℝ) ^ v * 2 ^ v * c ^ (m - ℓ) * (n : ℝ) ^ (-γ) := by gcongr

/-- **The cost of one overlap type**: under the weak density condition, for `|W| ≤ 2n` and
`p ≤ c n^{−θ}`, a nonempty type `J` costs at most `M^{v(G)} 2^{v(G)} c^{e(G) − |J|}`: the powers of
`n` cancel, `n^{v(G) − v(J)} n^{−θ(e(G) − |J|)} ≤ 1`. -/
theorem overlapTerm_le {θ : ℝ} (hG : WeakDense G θ) {M N : ℕ} (hM : 1 ≤ M) (hN : N ≤ 2 * n)
    (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-θ))
    {J : Finset (Sym2 U)} (hJ : J ⊆ G.edgeFinset) (hne : J.Nonempty) :
    overlapTerm G M N p J
      ≤ (M : ℝ) ^ Fintype.card U * 2 ^ Fintype.card U * c ^ (G.edgeFinset.card - J.card) := by
  have h := overlapTerm_le_gap G (γ := 0) hM hN hn hc0 hp0 hp hJ (by
    rw [add_zero]
    exact hG J hJ hne)
  rwa [neg_zero, Real.rpow_zero, mul_one] at h

/-- **A crossing type costs `O(c)`**: under the weak density condition, for `c ≤ 1`, a nonempty
proper type costs at most `M^{v(G)} 2^{v(G)} c`. -/
theorem overlapTerm_le_of_ssubset {θ : ℝ} (hG : WeakDense G θ) {M N : ℕ} (hM : 1 ≤ M)
    (hN : N ≤ 2 * n) (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-θ)) {J : Finset (Sym2 U)} (hJ : J ⊂ G.edgeFinset)
    (hne : J.Nonempty) :
    overlapTerm G M N p J ≤ (M : ℝ) ^ Fintype.card U * 2 ^ Fintype.card U * c := by
  refine (overlapTerm_le G hG hM hN hn hc0 hp0 hp hJ.subset hne).trans ?_
  have hc : c ^ (G.edgeFinset.card - J.card) ≤ c :=
    pow_le_of_le_one hc0 hc1 (by have := card_lt_card hJ; omega)
  gcongr

end Overlap


/-! ## Critical patterns are weakly dense -/

section Critical

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The endpoints of the image of an edge set under an embedding are the images of its
endpoints. -/
theorem support_image_map {U : Type} [Fintype U] [DecidableEq U] (g : U ↪ V)
    (J : Finset (Sym2 U)) : support (J.image (Sym2.map g)) = (support J).map g := by
  ext u
  simp only [support, mem_filter, mem_univ, true_and, mem_map, mem_image]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, hu⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hu
    exact ⟨a, ⟨e', he', ha⟩, rfl⟩
  · rintro ⟨a, ⟨e', he', ha⟩, rfl⟩
    exact ⟨Sym2.map g e', ⟨e', he', rfl⟩, Sym2.mem_map.2 ⟨a, ha, rfl⟩⟩

/-- An edge set `J` of the graph of `P`, carried to `V`: it lies in `P`, and it has the size and
the number of endpoints of `J`. -/
private theorem image_edgeGraph_facts {P : Finset (Sym2 V)} (hP : P ⊆ H.edgeFinset)
    {J : Finset (Sym2 (support P))} (hJ : J ⊆ (edgeGraph P).edgeFinset) :
    J.image (Sym2.map Subtype.val) ⊆ P ∧ (J.image (Sym2.map Subtype.val)).card = J.card ∧
      (support (J.image (Sym2.map Subtype.val))).card = (support J).card ∧
      Fintype.card (support P) = (support P).card ∧
      (edgeGraph P).edgeFinset.card = P.card := by
  have hdiag := not_isDiag_of_subset hP
  refine ⟨?_, card_image_of_injective _ (Sym2.map.injective Subtype.val_injective), ?_,
    Fintype.card_coe _, card_edgeFinset_edgeGraph hdiag⟩
  · exact (image_subset_image hJ).trans (image_edgeFinset_edgeGraph hdiag).subset
  · have h := support_image_map (Function.Embedding.subtype (· ∈ support P)) J
    rw [Function.Embedding.coe_subtype] at h
    rw [h, card_map]

/-- **A critical pattern is weakly dense at `θ_P`**: for a critical `P` and a nonempty edge set
`J` of its graph, `v(P) − v(J) ≤ θ_P (|P| − |J|)`, since `w(J) ≥ w(H) = w(P)` at `θ_P`
(`weight_edgeFinset_le`). -/
theorem weakDense_edgeGraph {P : Finset (Sym2 V)} (hP : Critical H P) :
    WeakDense (edgeGraph P) (thetaP H) := by
  intro J hJ hne
  obtain ⟨hJP, hcard, hsupp, hU, hEP⟩ := image_edgeGraph_facts hP.1 hJ
  have hle := weight_edgeFinset_le (hJP.trans hP.1) (hne.image _)
  have hcrit := hP.2.2
  unfold weight at hle hcrit
  rw [hU, hEP, ← hsupp, ← hcard]
  linarith

/-- **The critical gap for the graph of a critical pattern**: for a critical `P` and a nonempty
edge set `J` of its graph whose image in `H` is not critical,
`v(P) − v(J) + γ ≤ θ_P (|P| − |J|)` with `γ = criticalGap H`. -/
theorem add_criticalGap_le_edgeGraph {P : Finset (Sym2 V)} (hP : Critical H P)
    {J : Finset (Sym2 (support P))} (hJ : J ⊆ (edgeGraph P).edgeFinset) (hne : J.Nonempty)
    (hnc : ¬ Critical H (J.image (Sym2.map Subtype.val))) :
    (Fintype.card (support P) : ℝ) - (support J).card + criticalGap H
      ≤ thetaP H * (((edgeGraph P).edgeFinset.card : ℝ) - J.card) := by
  obtain ⟨hJP, hcard, hsupp, hU, hEP⟩ := image_edgeGraph_facts hP.1 hJ
  have hle := weight_add_criticalGap_le (hJP.trans hP.1) (hne.image _) hnc
  have hcrit := hP.2.2
  unfold weight at hle hcrit
  rw [hU, hEP, ← hsupp, ← hcard]
  linarith

end Critical

/-! ## Crossing critical copies -/

section Cross

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The critical copies crossing `C`**: the critical copies that use a slot of `C` and a slot
outside it. -/
noncomputable def crossCopies (C : Finset ι) : Finset (Finset ι) :=
  (critCopies T H).filter fun S => (S ∩ C).Nonempty ∧ ¬ S ⊆ C

/-- **The crossing error** of `C`: `∑ p^{|S ∖ C|}` over the critical copies `S` crossing `C`, the
prior probability that the slots of `S` outside `C` are set, summed. -/
noncomputable def crossErr (C : Finset ι) (p : ℝ) : ℝ :=
  ∑ S ∈ crossCopies T H C, p ^ (S \ C).card

variable {T H}

theorem mem_crossCopies {C S : Finset ι} :
    S ∈ crossCopies T H C ↔ S ∈ critCopies T H ∧ (S ∩ C).Nonempty ∧ ¬ S ⊆ C :=
  mem_filter

theorem crossErr_nonneg (C : Finset ι) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ crossErr T H C p :=
  sum_nonneg fun _ _ => pow_nonneg hp _

variable (T H)

/-- **The crossing error is at most the sum of the crossing types**: over the critical sets `P`
and the nonempty proper edge sets `J` of the graph of `P`, the cost of `J` against `C`. -/
theorem crossErr_le_sum (C : Finset ι) {p : ℝ} (hp : 0 ≤ p) :
    crossErr T H C p
      ≤ ∑ P ∈ critSets H, ∑ J ∈ (edgeGraph P).edgeFinset.ssubsets.filter Finset.Nonempty,
          overlapTerm (edgeGraph P) (T.verts C).card (Fintype.card W) p J := by
  have hcc : crossCopies T H C = (critSets H).biUnion fun P =>
      (T.slotCopies (edgeGraph P)).filter fun S => (S ∩ C).Nonempty ∧ ¬ S ⊆ C := by
    rw [crossCopies, critCopies, filter_biUnion]
  rw [crossErr, hcc]
  exact (sum_biUnion_le_of_nonneg _ _ fun S => pow_nonneg hp _).trans
    (sum_le_sum fun P _ => sum_slotCopies_cross_le T (edgeGraph P) C hp)

/-- The sum over the critical sets of a bounded sum over edge sets of their graphs: at most
`2^m · 2^m` terms. -/
private theorem sum_critSets_le {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (𝒥 : ∀ P : Finset (Sym2 V), Finset (Finset (Sym2 (support P))))
    (h𝒥 : ∀ P ∈ critSets H, 𝒥 P ⊆ (edgeGraph P).edgeFinset.powerset)
    (g : ∀ P : Finset (Sym2 V), Finset (Sym2 (support P)) → ℝ)
    (hg : ∀ P ∈ critSets H, ∀ J ∈ 𝒥 P, g P J ≤ K₀) :
    ∑ P ∈ critSets H, ∑ J ∈ 𝒥 P, g P J ≤ 2 ^ (2 * H.edgeFinset.card) * K₀ := by
  have hcard : ∀ P ∈ critSets H, ((𝒥 P).card : ℝ) ≤ 2 ^ H.edgeFinset.card := by
    intro P hP
    have hPc := mem_critSets.1 hP
    have h1 := card_le_card (h𝒥 P hP)
    rw [card_powerset, card_edgeFinset_edgeGraph (not_isDiag_of_subset hPc.1)] at h1
    have h2 : 2 ^ P.card ≤ 2 ^ H.edgeFinset.card :=
      Nat.pow_le_pow_right (by norm_num) (card_le_card hPc.1)
    exact_mod_cast h1.trans h2
  have hcrit : ((critSets H).card : ℝ) ≤ 2 ^ H.edgeFinset.card := by
    have := card_critical_le (H := H)
    rw [Lstar] at this
    exact_mod_cast this
  calc ∑ P ∈ critSets H, ∑ J ∈ 𝒥 P, g P J
      ≤ ∑ P ∈ critSets H, ∑ _J ∈ 𝒥 P, K₀ :=
        sum_le_sum fun P hP => sum_le_sum fun J hJ => hg P hP J hJ
    _ = ∑ P ∈ critSets H, ((𝒥 P).card : ℝ) * K₀ := by
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ _P ∈ critSets H, (2 : ℝ) ^ H.edgeFinset.card * K₀ :=
        sum_le_sum fun P hP => mul_le_mul_of_nonneg_right (hcard P hP) hK₀
    _ = ((critSets H).card : ℝ) * (2 ^ H.edgeFinset.card * K₀) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ H.edgeFinset.card * (2 ^ H.edgeFinset.card * K₀) :=
        mul_le_mul_of_nonneg_right hcrit (by positivity)
    _ = 2 ^ (2 * H.edgeFinset.card) * K₀ := by
        rw [two_mul, pow_add]
        ring

/-- **The crossing error at the critical density** ([notes, p. `critical`]: "for each crossing type
with intersection `J` the cost is `O(n^{v(P) − v(J)} p^{e(P) − e(J)}) = O(c)`"): for a copy `C` of
`H`, `n ≥ 1`, `0 ≤ c ≤ 1` and `0 ≤ p ≤ c n^{−θ_P}`, `crossErr ≤ 2^{2m} v^v 2^v c`. -/
theorem crossErr_le (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    crossErr T H C p
      ≤ 2 ^ (2 * H.edgeFinset.card) * (Fintype.card V : ℝ) ^ Fintype.card V
        * 2 ^ Fintype.card V * c := by
  have hK : 0 ≤ (Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c := by positivity
  refine (crossErr_le_sum T H C hp0).trans ?_
  rw [mul_assoc, mul_assoc, ← mul_assoc ((Fintype.card V : ℝ) ^ Fintype.card V)]
  refine sum_critSets_le H hK _ (fun P _ => (filter_subset _ _).trans
    fun J hJ => mem_powerset.2 (mem_ssubsets.1 hJ).subset) _ fun P hP J hJ => ?_
  have hPc := mem_critSets.1 hP
  obtain ⟨hJs, hJne⟩ := mem_filter.1 hJ
  have hv1 : 1 ≤ Fintype.card V := by
    obtain ⟨e, -⟩ := hPc.2.1
    induction e using Sym2.ind with
    | h u _ => exact Fintype.card_pos_iff.2 ⟨u⟩
  have hUV : Fintype.card (support P) ≤ Fintype.card V := by
    rw [Fintype.card_coe]
    exact card_le_univ _
  have hv1' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv1
  calc overlapTerm (edgeGraph P) (T.verts C).card (Fintype.card W) p J
      ≤ overlapTerm (edgeGraph P) (Fintype.card V) (Fintype.card W) p J :=
        overlapTerm_mono _ (card_verts_le hC) _ hp0 J
    _ ≤ (Fintype.card V : ℝ) ^ Fintype.card (support P) * 2 ^ Fintype.card (support P) * c :=
        overlapTerm_le_of_ssubset _ (weakDense_edgeGraph hPc) hv1 T.card_vert_le hn hc0 hc1 hp0
          hp (mem_ssubsets.1 hJs) hJne
    _ ≤ (Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c := by
        have h1 := pow_le_pow_right₀ hv1' hUV
        have h2 := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hUV
        gcongr

variable {H} in
/-- **A noncritical crossing type is negligible** (the critical gap of E0): for a critical `P`, a
nonempty edge set `J` of its graph whose image in `H` is not critical costs at most
`M^{v(P)} 2^{v(P)} c^{|P| − |J|} n^{−γ}`, `γ = criticalGap H > 0`. -/
theorem overlapTerm_le_gap_critical {P : Finset (Sym2 V)} (hP : Critical H P) {M N : ℕ}
    (hM : 1 ≤ M) (hN : N ≤ 2 * n) (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {J : Finset (Sym2 (support P))}
    (hJ : J ⊆ (edgeGraph P).edgeFinset) (hne : J.Nonempty)
    (hnc : ¬ Critical H (J.image (Sym2.map Subtype.val))) :
    overlapTerm (edgeGraph P) M N p J
      ≤ (M : ℝ) ^ Fintype.card (support P) * 2 ^ Fintype.card (support P)
        * c ^ ((edgeGraph P).edgeFinset.card - J.card) * (n : ℝ) ^ (-criticalGap H) :=
  overlapTerm_le_gap _ hM hN hn hc0 hp0 hp hJ (add_criticalGap_le_edgeGraph hP hJ hne hnc)

/-! ## Filling a copy from a legal input -/

/-- **Filling `C` keeps the caps** ([notes, p. `critical`]: "if no critical copy uses both an edge
of `C` and an edge outside `C`, filling `C` is safe starting from a legal input. Indeed there are
at most `2^m` edge subsets inside `C`, and counts outside are unchanged"): if every slot of `x` lies
in at most `L_*` present critical copies, `C` has at most `m` slots, and no critical copy crossing
`C` is present after filling `C`, then every slot of the filled input lies in at most `L_*`
present critical copies. -/
theorem critCount_setC_le {C : Finset ι} (hC : C.card ≤ H.edgeFinset.card) {x : ι → Bool}
    (hx : ∀ a, critCount T H x a ≤ Lstar H)
    (hcross : ∀ S ∈ crossCopies T H C, ¬ Present S (setC C C x)) (a : ι) :
    critCount T H (setC C C x) a ≤ Lstar H := by
  by_cases ha : a ∈ C
  · calc critCount T H (setC C C x) a ≤ C.powerset.card := by
          refine card_le_card fun S hS => ?_
          obtain ⟨hSa, hP⟩ := mem_filter.1 hS
          obtain ⟨hScrit, haS⟩ := mem_critCopiesAt.1 hSa
          rw [mem_powerset]
          by_contra hsub
          exact hcross S (mem_crossCopies.2 ⟨hScrit, ⟨a, mem_inter.2 ⟨haS, ha⟩⟩, hsub⟩) hP
      _ = 2 ^ C.card := card_powerset C
      _ ≤ 2 ^ H.edgeFinset.card := Nat.pow_le_pow_right (by norm_num) hC
      _ = Lstar H := rfl
  · refine le_trans (card_le_card fun S hS => ?_) (hx a)
    obtain ⟨hSa, hP⟩ := mem_filter.1 hS
    obtain ⟨hScrit, haS⟩ := mem_critCopiesAt.1 hSa
    have hdisj : ∀ i ∈ S, i ∉ C := fun i hiS hiC =>
      hcross S (mem_crossCopies.2 ⟨hScrit, ⟨i, mem_inter.2 ⟨hiS, hiC⟩⟩,
        fun hsub => ha (hsub haS)⟩) hP
    refine mem_filter.2 ⟨hSa, fun i hi => ?_⟩
    have := hP i hi
    rwa [setC_of_not_mem (hdisj i hi)] at this

/-- **Filling a copy from a legal input succeeds when no crossing critical copy appears**: for a
pattern with an edge and no isolated vertex, a copy `C`, a legal input `x`, and no critical copy
crossing `C` present after filling `C`, the event `G_C` of the laws at the cap witnesses holds.
The caps hold by `critCount_setC_le`; `C` stays the only copy, since a further copy would meet `C`
(the legal `x` has none), would not lie inside it (it has as many slots), and is a critical copy
(`slotCopies_subset_critCopies`), so it would cross `C`. -/
theorem plantOK_capFamily_of_noCross (hE : H.edgeFinset.Nonempty) (h : ∀ u, ∃ w, H.Adj u w)
    {C : Finset ι} (hC : C ∈ T.slotCopies H) {x : ι → Bool} (hx : Legal T H x)
    (hcross : ∀ S ∈ crossCopies T H C, ¬ Present S (setC C C x)) :
    Extra.PlantOK T H (capFamily T H) C x := by
  rw [plantOK_capFamily_iff]
  refine ⟨fun C' hC' => ⟨fun hP => ?_, fun h' => h' ▸ present_setC_self C x⟩,
    critCount_setC_le T H (card_of_mem_slotCopies hC).le hx.2 hcross⟩
  by_contra hne
  by_cases hsub : C' ⊆ C
  · exact hne (eq_of_subset_of_mem hC hC' hsub)
  by_cases hmeet : (C' ∩ C).Nonempty
  · exact hcross C' (mem_crossCopies.2 ⟨slotCopies_subset_critCopies hE h hC', hmeet, hsub⟩) hP
  · refine hx.1 C' hC' fun i hi => ?_
    have hiC : i ∉ C := fun hiC => hmeet ⟨i, mem_inter.2 ⟨hi, hiC⟩⟩
    have := hP i hi
    rwa [setC_of_not_mem hiC] at this

/-! ## Planting for the laws at the cap witnesses -/

/-- **Planting at the cap witnesses** ([notes, p. `critical`], "Modify the negative law"): for a
pattern with an edge and no isolated vertex and every copy `C`, `μ(G_C) ≥ 1 − crossErr`, where `μ`
is the negative law at the cap witnesses (the prior conditioned on legality). Under `μ` the input
is legal, so if `G_C` fails then some critical copy crossing `C` has its slots outside `C` set
(`plantOK_capFamily_of_noCross`); domination bounds the `μ`-probability of this increasing event
by its prior probability, and a union bound gives `crossErr`. -/
theorem one_sub_crossErr_le (hE : H.edgeFinset.Nonempty) (h : ∀ u, ∃ w, H.Adj u w)
    (q : Density) (C : T.Copy H) :
    1 - crossErr T H C.1 q.p
      ≤ (Extra.negDist T H hE (capFamily T H) q).probOf
          (Extra.PlantOK T H (capFamily T H) C.1) := by
  classical
  set N := crossCopies T H C.1 with hN
  have ha : ∀ x, 0 < (Extra.negDist T H hE (capFamily T H) q).mass x →
      ¬ Extra.PlantOK T H (capFamily T H) C.1 x → ∃ S ∈ N, ∀ i ∈ S \ C.1, x i = true := by
    intro x hx hok
    have hleg := (mass_pos_negDist_capFamily_iff hE q).1 hx
    by_contra hcon
    push Not at hcon
    refine hok (plantOK_capFamily_of_noCross T H hE h C.2 hleg fun S hS hP => ?_)
    obtain ⟨i, hi, hxi⟩ := hcon S hS
    rw [mem_sdiff] at hi
    have := hP i hi.1
    rw [setC_of_not_mem hi.2] at this
    exact hxi this
  have hup : IsUpperSet {x : ι → Bool | ∃ S ∈ N, ∀ i ∈ S \ C.1, x i = true} := by
    intro a b hab hamem
    obtain ⟨S, hS, hE'⟩ := hamem
    refine ⟨S, hS, fun i hi => ?_⟩
    have := hab i
    rw [hE' i hi] at this
    exact top_le_iff.mp this
  have hpow : ∀ S : Finset ι, (prior T H hE q).probOf
      (fun x => ∀ i ∈ S \ C.1, x i = true) = q.p ^ (S \ C.1).card := fun S =>
    sum_bernMass_eq_pow_card q.p _ _ fun _ => Iff.rfl
  have hν : (prior T H hE q).probOf (fun x => ∃ S ∈ N, ∀ i ∈ S \ C.1, x i = true)
      ≤ crossErr T H C.1 q.p :=
    calc _ ≤ ∑ S ∈ N, (prior T H hE q).probOf (fun x => ∀ i ∈ S \ C.1, x i = true) :=
          FinDist.probOf_le_sum (prior T H hE q) N
            (fun S x => ∀ i ∈ S \ C.1, x i = true) fun _ hx => hx
      _ = crossErr T H C.1 q.p := sum_congr rfl fun S _ => hpow S
  have hμ : (Extra.negDist T H hE (capFamily T H) q).probOf
        (fun x => ∃ S ∈ N, ∀ i ∈ S \ C.1, x i = true)
      ≤ (prior T H hE q).probOf (fun x => ∃ S ∈ N, ∀ i ∈ S \ C.1, x i = true) :=
    (Extra.subCB T H hE (capFamily T H) q).probOf_le_prior _ hup
  have hnot := FinDist.probOf_le_of_imp (Extra.negDist T H hE (capFamily T H) q) ha
  rw [FinDist.probOf_not] at hnot
  linarith

/-- **`μ(G'_C) ≥ 1/2` at the critical density**: for a pattern with an edge and no isolated
vertex, `n ≥ 1`, `p ≤ c n^{−θ_P}` and `2^{2m+v+1} v^v c ≤ 1`, the event `G_C` of the laws at the
cap witnesses has `μ`-probability at least `1/2` for every copy `C` (the form of
`half_le_probOf_plantOK`, with `2^{2m}` in place of `2^m`). -/
theorem half_le_probOf_plantOK_capFamily (hE : H.edgeFinset.Nonempty) (h : ∀ u, ∃ w, H.Adj u w)
    (q : Density) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (C : T.Copy H) :
    1 / 2 ≤ (Extra.negDist T H hE (capFamily T H) q).probOf
      (Extra.PlantOK T H (capFamily T H) C.1) := by
  have hvv : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
    · simp [h0]
    · exact one_le_pow₀ (by exact_mod_cast h0)
  have h2 : (1 : ℝ) ≤ 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1) :=
    one_le_pow₀ (by norm_num)
  have hAB : (1 : ℝ) ≤ 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V := one_le_mul_of_one_le_of_one_le h2 hvv
  have hc1 : c ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hAB hc0]
  have hx := crossErr_le T H hn hc0 hc1 q.pos.le hp C.2
  have hbig : 2 ^ (2 * H.edgeFinset.card) * (Fintype.card V : ℝ) ^ Fintype.card V
      * 2 ^ Fintype.card V * c
      = (2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
          * (Fintype.card V : ℝ) ^ Fintype.card V * c) / 2 := by
    rw [pow_succ, pow_add]
    ring
  have := one_sub_crossErr_le T H hE h q C
  linarith

/-- **`r_C ≤ 4` at the critical density**, for the laws at the cap witnesses: under the
hypotheses of `half_le_probOf_plantOK_capFamily` and `mp ≤ 1/2` (the form of `rC_le_four_of`). -/
theorem rC_le_four_capFamily (hE : H.edgeFinset.Nonempty) (h : ∀ u, ∃ w, H.Adj u w)
    (q : Density) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 2 ^ (2 * H.edgeFinset.card + Fintype.card V + 1)
      * (Fintype.card V : ℝ) ^ Fintype.card V * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (C : T.Copy H) : Extra.rC T H hE (capFamily T H) q C ≤ 4 :=
  Extra.rC_le_four T H hE (capFamily T H) q C
    (half_le_probOf_plantOK_capFamily T H hE h q hn hc0 hc hp C) hmp

end Cross

/-! ## The planting error of the cap family -/

section FamErr

/-- **The union of a tuple of slot sets.** -/
def tupleUnion {ι : Type} [DecidableEq ι] {k : ℕ} (t : Fin k → Finset ι) : Finset ι :=
  univ.biUnion t

section Tuples

variable {ι : Type} [DecidableEq ι]

theorem tupleUnion_cons {k : ℕ} (S : Finset ι) (t : Fin k → Finset ι) :
    tupleUnion (Fin.cons S t : Fin (k + 1) → Finset ι) = S ∪ tupleUnion t := by
  ext i
  simp [tupleUnion, Fin.exists_fin_succ]

theorem tupleUnion_zero (t : Fin 0 → Finset ι) : tupleUnion t = ∅ := by
  simp [tupleUnion]

/-- A sum over the tuples of length `k + 1` from `A` is a sum over the first entry and the
tuples of length `k`. -/
private theorem sum_piFinset_succ {k : ℕ} (A : Finset (Finset ι))
    (f : (Fin (k + 1) → Finset ι) → ℝ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin (k + 1) => A), f t
      = ∑ S ∈ A, ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), f (Fin.cons S t) := by
  have h := Finset.filter_piFinset_eq_map_consEquiv (fun _ : Fin (k + 1) => A) (fun _ => True)
  rw [filter_true_of_mem fun _ _ => trivial, filter_true_of_mem fun _ _ => trivial] at h
  rw [h, sum_map, sum_product]
  rfl

/-- **The union bound over tuples of sets through one slot**: if every set of `A` has at most `m`
slots and, for every slot set `X` containing `a`, `∑_{S ∈ A} p^{|S ∖ X|} ≤ K(|X|)` with `K`
nonnegative and monotone, then for every `X ∋ a` the tuples `t` of `k` sets of `A` have
`∑_t p^{|⋃t ∖ X|} ≤ K(|X| + km)^k`: each new set `S` costs `p^{|S ∖ X|}`, and the later ones are
counted against `X ∪ S`, which still contains `a`. -/
theorem sum_tupleUnion_le (A : Finset (Finset ι)) (a : ι) {p : ℝ} (hp : 0 ≤ p) {K : ℕ → ℝ}
    (hK0 : ∀ s, 0 ≤ K s) (hKm : Monotone K) {m : ℕ} (hAm : ∀ S ∈ A, S.card ≤ m)
    (hA : ∀ X : Finset ι, a ∈ X → ∑ S ∈ A, p ^ (S \ X).card ≤ K X.card) :
    ∀ (k : ℕ) (X : Finset ι), a ∈ X →
      ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), p ^ (tupleUnion t \ X).card
        ≤ K (X.card + k * m) ^ k := by
  intro k
  induction k with
  | zero =>
    intro X _
    rw [sum_congr rfl fun t _ => by rw [tupleUnion_zero, empty_sdiff, card_empty, pow_zero],
      sum_const, Fintype.card_piFinset]
    simp
  | succ k ih =>
    intro X ha
    rw [sum_piFinset_succ]
    have hstep : ∀ S ∈ A, ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A),
        p ^ (tupleUnion (Fin.cons S t : Fin (k + 1) → Finset ι) \ X).card
          ≤ p ^ (S \ X).card * K (X.card + (k + 1) * m) ^ k := by
      intro S hS
      have h1 : ∀ t : Fin k → Finset ι,
          p ^ (tupleUnion (Fin.cons S t : Fin (k + 1) → Finset ι) \ X).card
            = p ^ (S \ X).card * p ^ (tupleUnion t \ (X ∪ S)).card := fun t => by
        rw [tupleUnion_cons, card_union_sdiff_eq, pow_add]
      rw [sum_congr rfl fun t _ => h1 t, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ((ih (X ∪ S) (mem_union_left _ ha)).trans ?_)
        (pow_nonneg hp _)
      refine pow_le_pow_left₀ (hK0 _) (hKm ?_) k
      have h3 : (X ∪ S).card ≤ X.card + m :=
        (card_union_le X S).trans (Nat.add_le_add_left (hAm S hS) _)
      calc (X ∪ S).card + k * m ≤ X.card + m + k * m := Nat.add_le_add_right h3 _
        _ = X.card + (k + 1) * m := by ring
    calc ∑ S ∈ A, ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A),
          p ^ (tupleUnion (Fin.cons S t : Fin (k + 1) → Finset ι) \ X).card
        ≤ ∑ S ∈ A, p ^ (S \ X).card * K (X.card + (k + 1) * m) ^ k := sum_le_sum hstep
      _ = (∑ S ∈ A, p ^ (S \ X).card) * K (X.card + (k + 1) * m) ^ k := by rw [sum_mul]
      _ ≤ K X.card * K (X.card + (k + 1) * m) ^ k :=
          mul_le_mul_of_nonneg_right (hA X ha) (pow_nonneg (hK0 _) _)
      _ ≤ K (X.card + (k + 1) * m) * K (X.card + (k + 1) * m) ^ k :=
          mul_le_mul_of_nonneg_right (hKm (Nat.le_add_right _ _)) (pow_nonneg (hK0 _) _)
      _ = K (X.card + (k + 1) * m) ^ (k + 1) := by rw [pow_succ']

end Tuples

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The constant of the union bound through one slot**: `K(s) = 2^{2m} (2s)^v 2^v`, a bound on
`∑ p^{|S ∖ X|}` over the critical copies `S` through a slot of a set `X` of `s` slots. -/
noncomputable def capK (s : ℕ) : ℝ :=
  2 ^ (2 * H.edgeFinset.card) * (2 * (s : ℝ)) ^ Fintype.card V * 2 ^ Fintype.card V

theorem capK_nonneg (s : ℕ) : 0 ≤ capK H s := by
  unfold capK
  positivity

theorem capK_mono : Monotone (capK H) := fun a b h => by
  unfold capK
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  gcongr

/-- **The critical copies through one slot of `X`**: at the critical density, for `c ≤ 1`, the
critical copies `S` through a slot `a ∈ X` have `∑ p^{|S ∖ X|} ≤ K(|X|)`. Each meets `X`; its
overlap type with `X` has its endpoints among the at most `2|X|` vertices of `X` and costs at most
`(2|X|)^v 2^v` (`overlapTerm_le`, with `c^{|P| − |J|} ≤ 1`). -/
theorem sum_critCopiesAt_le (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {a : ι} {X : Finset ι} (ha : a ∈ X) :
    ∑ S ∈ critCopiesAt T H a, p ^ (S \ X).card ≤ capK H X.card := by
  have hsub : critCopiesAt T H a ⊆ (critCopies T H).filter fun S => (S ∩ X).Nonempty :=
    fun S hS => by
      obtain ⟨hS, haS⟩ := mem_critCopiesAt.1 hS
      exact mem_filter.2 ⟨hS, ⟨a, mem_inter.2 ⟨haS, ha⟩⟩⟩
  have hcc : (critCopies T H).filter (fun S => (S ∩ X).Nonempty) = (critSets H).biUnion fun P =>
      (T.slotCopies (edgeGraph P)).filter fun S => (S ∩ X).Nonempty := by
    rw [critCopies, filter_biUnion]
  have hX1 : 1 ≤ 2 * X.card := by
    have := card_pos.2 ⟨a, ha⟩
    omega
  have hM1 : (1 : ℝ) ≤ 2 * (X.card : ℝ) := by exact_mod_cast hX1
  calc ∑ S ∈ critCopiesAt T H a, p ^ (S \ X).card
      ≤ ∑ S ∈ (critCopies T H).filter (fun S => (S ∩ X).Nonempty), p ^ (S \ X).card :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _
    _ ≤ ∑ P ∈ critSets H, ∑ J ∈ (edgeGraph P).edgeFinset.powerset.filter Finset.Nonempty,
          overlapTerm (edgeGraph P) (T.verts X).card (Fintype.card W) p J := by
        rw [hcc]
        exact (sum_biUnion_le_of_nonneg _ _ fun S => pow_nonneg hp0 _).trans
          (sum_le_sum fun P _ => sum_slotCopies_meet_le T (edgeGraph P) X hp0)
    _ ≤ 2 ^ (2 * H.edgeFinset.card)
          * ((2 * (X.card : ℝ)) ^ Fintype.card V * 2 ^ Fintype.card V) := by
        refine sum_critSets_le H (by positivity) _ (fun P _ => filter_subset _ _) _
          fun P hP J hJ => ?_
        have hPc := mem_critSets.1 hP
        obtain ⟨hJs, hJne⟩ := mem_filter.1 hJ
        have hUV : Fintype.card (support P) ≤ Fintype.card V := by
          rw [Fintype.card_coe]
          exact card_le_univ _
        calc overlapTerm (edgeGraph P) (T.verts X).card (Fintype.card W) p J
            ≤ overlapTerm (edgeGraph P) (2 * X.card) (Fintype.card W) p J :=
              overlapTerm_mono _ (T.card_verts_le_two_mul X) _ hp0 J
          _ ≤ ((2 * X.card : ℕ) : ℝ) ^ Fintype.card (support P) * 2 ^ Fintype.card (support P)
                * c ^ ((edgeGraph P).edgeFinset.card - J.card) :=
              overlapTerm_le _ (weakDense_edgeGraph hPc) hX1 T.card_vert_le hn hc0 hp0 hp
                (mem_powerset.1 hJs) hJne
          _ ≤ (2 * (X.card : ℝ)) ^ Fintype.card V * 2 ^ Fintype.card V * 1 := by
              push_cast
              have h1 := pow_le_pow_right₀ hM1 hUV
              have h2 := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hUV
              have h3 : c ^ ((edgeGraph P).edgeFinset.card - J.card) ≤ 1 := pow_le_one₀ hc0 hc1
              gcongr
          _ = _ := mul_one _
    _ = capK H X.card := by
        unfold capK
        ring

variable {T H} in
/-- **Every cap witness meeting `C` is a crossing critical copy with `L_*` more critical copies
through one of its slots**: it is `S' ∪ t₁ ∪ ⋯ ∪ t_{L_*}` for a critical copy `S'` crossing `C`, a
slot `a ∈ S'` and critical copies `tᵢ` through `a`. Of the `L_* + 1` critical copies of the witness,
all through one slot `a`, one meets `C`; if none crossed `C`, that one would lie inside `C`, so
`a ∈ C`, every one would meet and so lie inside `C`, and `C` has only `2^{|C|} ≤ L_*` subsets. -/
theorem capWitnesses_meet_subset {C : Finset ι} (hC : C.card ≤ H.edgeFinset.card) :
    (capWitnesses T H).filter (fun U => (U ∩ C).Nonempty) ⊆
      (crossCopies T H C).biUnion fun S' => S'.biUnion fun a =>
        (Fintype.piFinset fun _ : Fin (Lstar H) => critCopiesAt T H a).image
          fun t => S' ∪ tupleUnion t := by
  intro U hU
  obtain ⟨hUw, hmeet⟩ := mem_filter.1 hU
  obtain ⟨a, 𝒮, h𝒮, hcard, rfl⟩ := mem_capWitnesses.1 hUw
  obtain ⟨S', hS'𝒮, hS'meet, hS'sub⟩ : ∃ S' ∈ 𝒮, (S' ∩ C).Nonempty ∧ ¬ S' ⊆ C := by
    by_contra hno
    push Not at hno
    obtain ⟨b, hb⟩ := hmeet
    obtain ⟨hbU, hbC⟩ := mem_inter.1 hb
    obtain ⟨S₀, hS₀, hbS₀⟩ := mem_biUnion.1 hbU
    have haC : a ∈ C :=
      hno S₀ hS₀ ⟨b, mem_inter.2 ⟨hbS₀, hbC⟩⟩ (mem_critCopiesAt.1 (h𝒮 hS₀)).2
    have hsub : 𝒮 ⊆ C.powerset := fun S hS =>
      mem_powerset.2 (hno S hS ⟨a, mem_inter.2 ⟨(mem_critCopiesAt.1 (h𝒮 hS)).2, haC⟩⟩)
    have h1 := card_le_card hsub
    rw [card_powerset, hcard] at h1
    have h2 : 2 ^ C.card ≤ 2 ^ H.edgeFinset.card := Nat.pow_le_pow_right (by norm_num) hC
    have h3 : Lstar H = 2 ^ H.edgeFinset.card := rfl
    omega
  have haS' : a ∈ S' := (mem_critCopiesAt.1 (h𝒮 hS'𝒮)).2
  have hS'crit : S' ∈ critCopies T H := (mem_critCopiesAt.1 (h𝒮 hS'𝒮)).1
  have hcard' : (𝒮.erase S').card = Lstar H := by
    rw [card_erase_of_mem hS'𝒮, hcard]
    rfl
  let e := (𝒮.erase S').equivFinOfCardEq hcard'
  let t : Fin (Lstar H) → Finset ι := fun i => (e.symm i).1
  refine mem_biUnion.2 ⟨S', mem_crossCopies.2 ⟨hS'crit, hS'meet, hS'sub⟩,
    mem_biUnion.2 ⟨a, haS', mem_image.2 ⟨t, ?_, ?_⟩⟩⟩
  · rw [Fintype.mem_piFinset]
    intro i
    exact h𝒮 (mem_of_mem_erase (e.symm i).2)
  · have ht : tupleUnion t = (𝒮.erase S').biUnion id := by
      ext j
      simp only [tupleUnion, mem_biUnion, mem_univ, true_and, id]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨(e.symm i).1, (e.symm i).2, hi⟩
      · rintro ⟨S, hS, hjS⟩
        exact ⟨e ⟨S, hS⟩, by simpa [t] using hjS⟩
    rw [ht]
    conv_rhs => rw [← insert_erase hS'𝒮]
    rw [biUnion_insert]
    rfl

/-- **The planting error of the cap family at the critical density** (the term `Extra.famErr` of
E1a's planting bound at `Fc = capFamily T H`): for a copy `C`, `n ≥ 1`, `0 ≤ c ≤ 1` and
`0 ≤ p ≤ c n^{−θ_P}`, `famErr ≤ m K((L_* + 2)m)^{L_*} crossErr`. Each cap witness meeting `C` is
`S' ∪ t₁ ∪ ⋯ ∪ t_{L_*}` (`capWitnesses_meet_subset`), with `S'` crossing `C` (weight
`p^{|S' ∖ C|}`), one of its `≤ m` slots `a`, and `L_*` critical copies through `a`, counted against
`C ∪ S'` by `sum_tupleUnion_le` and `sum_critCopiesAt_le`. -/
theorem famErr_capFamily_le (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    Extra.famErr (capFamily T H) C p
      ≤ H.edgeFinset.card * capK H ((Lstar H + 2) * H.edgeFinset.card) ^ Lstar H
        * crossErr T H C p := by
  classical
  set m := H.edgeFinset.card with hm
  set L := Lstar H with hL
  set K := capK H ((L + 2) * m) with hK
  have hnn : ∀ U : Finset ι, 0 ≤ p ^ (U \ C).card := fun _ => pow_nonneg hp0 _
  have hCm : C.card = m := card_of_mem_slotCopies hC
  have hK0 : 0 ≤ K := capK_nonneg H _
  have htup : ∀ S' ∈ crossCopies T H C, ∀ a ∈ S',
      ∑ t ∈ Fintype.piFinset (fun _ : Fin L => critCopiesAt T H a),
        p ^ (tupleUnion t \ (C ∪ S')).card ≤ K ^ L := by
    intro S' hS' a ha
    have hS'm : S'.card ≤ m := card_le_of_mem_critCopies (mem_crossCopies.1 hS').1
    refine (sum_tupleUnion_le (critCopiesAt T H a) a hp0 (capK_nonneg H) (capK_mono H)
      (fun S hS => card_le_of_mem_critCopies (mem_critCopiesAt.1 hS).1)
      (fun X hX => sum_critCopiesAt_le T H hn hc0 hc1 hp0 hp hX) L (C ∪ S')
      (mem_union_right _ ha)).trans ?_
    refine pow_le_pow_left₀ (capK_nonneg H _) (capK_mono H ?_) L
    have h1 : (C ∪ S').card ≤ m + m := (card_union_le C S').trans (by omega)
    calc (C ∪ S').card + L * m ≤ m + m + L * m := Nat.add_le_add_right h1 _
      _ = (L + 2) * m := by ring
  calc Extra.famErr (capFamily T H) C p
      = ∑ U ∈ (capWitnesses T H).filter (fun U => (U ∩ C).Nonempty), p ^ (U \ C).card := rfl
    _ ≤ ∑ U ∈ (crossCopies T H C).biUnion (fun S' => S'.biUnion fun a =>
          (Fintype.piFinset fun _ : Fin L => critCopiesAt T H a).image
            fun t => S' ∪ tupleUnion t), p ^ (U \ C).card :=
        sum_le_sum_of_subset_of_nonneg (capWitnesses_meet_subset hCm.le) fun U _ _ => hnn U
    _ ≤ ∑ S' ∈ crossCopies T H C, ∑ a ∈ S',
          ∑ t ∈ Fintype.piFinset (fun _ : Fin L => critCopiesAt T H a),
            p ^ ((S' ∪ tupleUnion t) \ C).card := by
        refine (sum_biUnion_le_of_nonneg _ _ hnn).trans (sum_le_sum fun S' _ => ?_)
        refine (sum_biUnion_le_of_nonneg _ _ hnn).trans (sum_le_sum fun a _ => ?_)
        exact sum_image_le_of_nonneg fun U _ => hnn U
    _ = ∑ S' ∈ crossCopies T H C, ∑ a ∈ S', p ^ (S' \ C).card *
          ∑ t ∈ Fintype.piFinset (fun _ : Fin L => critCopiesAt T H a),
            p ^ (tupleUnion t \ (C ∪ S')).card := by
        refine sum_congr rfl fun S' _ => sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by rw [card_union_sdiff_eq, pow_add]
    _ ≤ ∑ S' ∈ crossCopies T H C, ∑ _a ∈ S', p ^ (S' \ C).card * K ^ L :=
        sum_le_sum fun S' hS' => sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_left (htup S' hS' a ha) (hnn S')
    _ = ∑ S' ∈ crossCopies T H C, (S'.card : ℝ) * (p ^ (S' \ C).card * K ^ L) := by
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ S' ∈ crossCopies T H C, (m : ℝ) * (p ^ (S' \ C).card * K ^ L) := by
        refine sum_le_sum fun S' hS' =>
          mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hnn S') (pow_nonneg hK0 _))
        exact_mod_cast card_le_of_mem_critCopies (mem_crossCopies.1 hS').1
    _ = m * K ^ L * crossErr T H C p := by
        rw [crossErr, mul_sum]
        exact sum_congr rfl fun S' _ => by ring

/-- **The planting error of the cap family is `O(c)`**: under the hypotheses of
`famErr_capFamily_le`, `famErr ≤ m K((L_* + 2)m)^{L_*} · 2^{2m} v^v 2^v c` (`crossErr_le`). -/
theorem famErr_capFamily_le_of (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 ≤ p) (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {C : Finset ι}
    (hC : C ∈ T.slotCopies H) :
    Extra.famErr (capFamily T H) C p
      ≤ H.edgeFinset.card * capK H ((Lstar H + 2) * H.edgeFinset.card) ^ Lstar H
        * (2 ^ (2 * H.edgeFinset.card) * (Fintype.card V : ℝ) ^ Fintype.card V
          * 2 ^ Fintype.card V * c) :=
  (famErr_capFamily_le T H hn hc0 hc1 hp0 hp hC).trans
    (mul_le_mul_of_nonneg_left (crossErr_le T H hn hc0 hc1 hp0 hp hC)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (capK_nonneg H _) _)))

/-! ### E1a's planting bound at the cap witnesses -/

variable {H} in
/-- **`H` is weakly dense at `θ_P`** when it has no isolated vertex: the weak half of `OverlapHyp`
at `θ_P` (`weakOverlap_thetaP`), and `v(H) = v` at `J = E(H)`. -/
theorem weakDense_thetaP (h : ∀ u, ∃ w, H.Adj u w) : WeakDense H (thetaP H) := by
  intro J hJ hne
  rcases eq_or_ne J H.edgeFinset with rfl | hJE
  · rw [support_edgeFinset h, card_univ, sub_self, sub_self, mul_zero]
  · exact weakOverlap_thetaP H J (Finset.ssubset_iff_subset_ne.2 ⟨hJ, hJE⟩) hne

variable {H} in
/-- **The planting error at the critical density**: `plantErr ≤ 2^m v^v 2^v c` for `p ≤ c n^{−θ_P}`,
`0 ≤ c ≤ 1`, `|W| ≤ 2n` and `H` with an edge and no isolated vertex. This is `plantErr_le` with
the weak half of `OverlapHyp` only, which is all it uses; `OverlapHyp H θ_P` itself can fail, and
with no isolated vertex it fails exactly when a proper edge set of at least two edges is critical
(`overlapHyp_thetaP_iff`). -/
theorem plantErr_le_thetaP (hE : H.edgeFinset.Nonempty) (h : ∀ u, ∃ w, H.Adj u w) {N : ℕ}
    (hN : N ≤ 2 * n) (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) :
    plantErr H N p
      ≤ 2 ^ H.edgeFinset.card * (Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c := by
  have hv1 : 1 ≤ Fintype.card V := by
    obtain ⟨e, -⟩ := hE
    induction e using Sym2.ind with
    | h u _ => exact Fintype.card_pos_iff.2 ⟨u⟩
  have hcard : ((H.edgeFinset.ssubsets.filter Finset.Nonempty).card : ℝ)
      ≤ 2 ^ H.edgeFinset.card := by
    have h1 : (H.edgeFinset.ssubsets.filter Finset.Nonempty).card
        ≤ H.edgeFinset.powerset.card :=
      (card_filter_le _ _).trans
        (card_le_card fun J hJ => mem_powerset.2 (mem_ssubsets.1 hJ).subset)
    rw [card_powerset] at h1
    exact_mod_cast h1
  calc plantErr H N p
      = ∑ J ∈ H.edgeFinset.ssubsets.filter Finset.Nonempty,
          overlapTerm H (Fintype.card V) N p J := rfl
    _ ≤ ∑ _J ∈ H.edgeFinset.ssubsets.filter Finset.Nonempty,
          (Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c :=
        sum_le_sum fun J hJ => overlapTerm_le_of_ssubset H (weakDense_thetaP h) hv1 hN hn hc0 hc1
          hp0 hp (mem_ssubsets.1 (mem_filter.1 hJ).1) (mem_filter.1 hJ).2
    _ = ((H.edgeFinset.ssubsets.filter Finset.Nonempty).card : ℝ)
          * ((Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ H.edgeFinset.card * ((Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- **E1a's planting bound at the cap witnesses and the critical density**: with
`plantErr_le_thetaP` and `famErr_capFamily_le_of`, `Extra.one_sub_plantErr_le` gives
`μ(G_C) ≥ 1 − O(c)` directly, with a far larger constant than `one_sub_crossErr_le`. -/
theorem one_sub_le_probOf_plantOK_capFamily (hE : H.edgeFinset.Nonempty)
    (h : ∀ u, ∃ w, H.Adj u w) (q : Density) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (C : T.Copy H) :
    1 - 2 ^ H.edgeFinset.card * (Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V * c
      - H.edgeFinset.card * capK H ((Lstar H + 2) * H.edgeFinset.card) ^ Lstar H
        * (2 ^ (2 * H.edgeFinset.card) * (Fintype.card V : ℝ) ^ Fintype.card V
          * 2 ^ Fintype.card V * c)
      ≤ (Extra.negDist T H hE (capFamily T H) q).probOf
          (Extra.PlantOK T H (capFamily T H) C.1) := by
  have h0 := Extra.one_sub_plantErr_le T H hE (capFamily T H) q C
  have h1 := plantErr_le_thetaP hE h T.card_vert_le hn hc0 hc1 q.pos.le hp
  have h2 := famErr_capFamily_le_of T H hn hc0 hc1 q.pos.le hp C.2
  linarith

end FamErr

end QuantumQueryProblems.FourCycle.Subgraph
