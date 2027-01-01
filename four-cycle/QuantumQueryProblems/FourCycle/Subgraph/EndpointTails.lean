import QuantumQueryProblems.FourCycle.Subgraph.Legal
import QuantumQueryProblems.FourCycle.Subgraph.Hypotheses

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the completion tails at the critical density

Milestone E4 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`, from the page "At the critical
planting density" of the working notes `cyclic-patterns.tex` (label `critical`, subhead "Control
partial copies through one edge"): *for every slot `a` with `x + a` legal, the set `T_a(x)` of the
slots `j ≠ a` such that some critical pattern uses `a, j` and has every other edge present in `x`
has `|T_a(x)| = O(1/p)`, outside a set of probability `n^{−ω(1)}`.* Throughout, `m = |E(H)|`,
`v = |V|`, `θ_P = thetaP H`, `γ = criticalGap H > 0` and `L_* = Lstar H = 2^m` (milestone E0),
and the critical copies and the legal event are those of milestone E1b.

**The moment of a family of required sets** (`reqCount`, `reqPrefixSum`,
`moment_le_of_reqPrefixSum_le`). For a finite family `A` with required slot sets `rs a`,
`Z(x) = #{a ∈ A : rs a present in x}` and `Φ(U) = ∑_a p^{|rs a ∖ U|}`. If every `rs a` spans at
most `b` vertices and `Φ(U) ≤ κ` whenever `|V(U)| + b ≤ B`, then
`E_π[1[U set] Z^k] ≤ p^{|U|} κ^k` whenever `|V(U)| + bk ≤ B`. This is `moment_le_of_prefixSum_le`
of `Subgraph.Tails` for an arbitrary family: S2's count `Y_i` and its prefix sum are the family of
pairs at a slot (`yCount_eq_reqCount`, `prefixSum_eq_reqPrefixSum`). Markov's inequality at twice
the level follows (`probOf_two_mul_lt_le_of_moment`).

**Partial labellings** (`Sends`, `IsLab`, `labSlots`). A labelling of an edge set `P` in the host
is a map `F : V → Option W`, `none` exactly off the support of `P`, injective on it, that sends
each edge of `P` to the two ends of a slot (`Sends T F g k`); `labSlots T F Q` is the set of slots
of the edges of `Q`. Option-valued maps keep every labelling of every edge set in one type, so the
union bound below runs over a single finite type. The copies of `edgeGraph P` (milestone E1b) are
exactly the slot sets of the labellings of `P` when `P` has no loop
(`mem_slotCopies_edgeGraph_iff`), and restricting a labelling of `P` to the support of `R ⊆ P`
gives a labelling of `R` (`IsLab.restrictLab`).

**Roles and root sets** (`roles`, `rootSet`). A role is a critical `P` with two distinct edges
`e, e'` of `P` (the roles of `a` and `j`); there are at most `2^m m²` (`card_roles_le`). Its root
set `R₀ = rootSet H P e e'` is a critical `R ⊆ P` with `e ∈ R`, `e' ∉ R` and the most edges, or
`{e}` if there is none (`critical_rootSet_or`). It is inclusion-maximal
(`eq_rootSet_of_critical`), so `w(R₀) ≥ w(H)` (`weight_le_weight_rootSet`) and every `J` with
`R₀ ⊊ J ⊆ P`, `e' ∉ J` has `w(J) ≥ w(H) + γ` (`weight_add_criticalGap_le_of_rootSet_ssubset`).

**Placements and completions** (`placements`, `completions`, `compReq`, `compCount`). A placement
of a role is a labelling of `R₀`; a completion of a placement `Φ` is a labelling of `P` that agrees
with `Φ` on the support of `R₀`, and its required slots are those of `P ∖ (R₀ ∪ {e'})`. The
completion count `compCount T H r Φ x` counts the completions of `Φ` whose required slots are
present in `x`; it increases with `x`. Grouping the completions by their type
`J = R₀ ∪ {g ∈ P ∖ (R₀ ∪ {e'}) : F(g) ∈ U}` (`compType`: the root set and the required edges that
`F` sends into `U`; `e'` never counts, even when its slot lies in `U`; `card_compReq_sdiff`) and
bounding the number of each type (`card_completions_type_le`) and its cost
(`completion_cost_le`), the prefix sums are at most
`K_c/p`, `K_c = completionConst H c = 2^{m+v} c`, for `0 < p ≤ c n^{−θ_P}`, `0 ≤ c ≤ 1`, `n ≥ 1`
and `U` spanning at most `L` vertices with `L^v ≤ n^γ` (`prefixSum_completions_le`: the moment
proof of the notes with `H` replaced by `P` and `J` by `R₀ ∪ S`).

**The moment bound and the union bound** (`prior_moment_compCount_le`, `CompGood`,
`Extra.negDist_probOf_not_compGood_le`). Under the product law, `E_π Z^k ≤ (K_c/p)^k` for every
placement of every role when `(vk)^v ≤ n^γ`, so `π(Z > 2K_c/p) ≤ 2^{−k}`. A role has at most
`(2n)^v` placements (`card_placements_le`), all taken before the ones present are selected
(decision E-D4). By domination (each count increases with the input), under the negative law with
any extra family `Fc`, `μ(some count exceeds 2K_c/p) ≤ 2^m m² (2n)^v / 2^k`.

**The partners** (`critPartners`, `card_placementsAt_le`, `card_critPartners_le_of_compGood`).
`critPartners T H x a` is the set `T_a(x)`. The deterministic step: if at most `L_*` critical
copies through `a` are present in `y + a`, a role has at most `L_* v^v` placements through `a`
present in `y + a` (`card_placementsAt_le`: their slot sets are present critical copies through
`a`, or `{a}` when `R₀ = {e}`). Each `j ∈ T_a(y)` is the image of `e'` under a completion, with
required slots present in `y`, of such a placement (`critPartners_subset`), so on the completion
event at level `κ` in `x`, `|T_a(y)| ≤ |roles| L_* v^v κ` for every `y ≤ x`.

**The partner tail** (`PartnersGood`, `Extra.negDist_probOf_not_partnersGood_le`,
`Extra.negDist_probOf_not_partnersGood_le_pow`,
`negDist_capFamily_probOf_not_partnersGood_le_pow`).
`PartnersGood T H κ x` says `|T_a(y)| ≤ κ` for every `y ≤ x` and every slot `a` with `y + a`
(`Function.update y a true`) legal. With the partner constant
`K_T = partnerConst H c = 2 · 2^m m² · L_* v^v · K_c`, it fails at level `K_T/p` with probability
at most `2^m m² (2n)^v / 2^k` under `Extra.negDist T H hE Fc q`, for every extra family, and so
at most `2^{m+v} m² / n^{A+3}` at the moment order
`k = (A + v + 3)⌈log₂ n⌉ = momentOrder (A + v) n` of decision E-D4, when `(vk)^v ≤ n^γ`. The
last theorem reads it at the cap witnesses (`Fc = capFamily T H`), where the negative law is the
prior conditioned on legality.

**The form milestone E5 uses.** The event quantifies over every `y ≤ x`, not only over `x`: the
vacant case of the notes ("The cap can create additional interactions") reads `T_i(z)` and
`T_a(z)` at `z = x ∖ {i}`, with `z + i` legal and, for `a ∈ x` with `a ≠ i`, `z + a = z` legal
(for `a = i` the input `z + a` is `z + i`, which need not be `z`). Legality of
`y + a` is used only through the cap at `a` (`card_critPartners_le_of_compGood` takes just that).
The moment threshold `(vk)^v ≤ n^γ` is a hypothesis, in the form of
`interactionBound_vertWeight_pow` (`Subgraph.Hypotheses`, there with the order `momentOrder A n`
and the gap of the overlap condition): at fixed `A` it holds for all large `n`, by
`moment_threshold_order` of `Subgraph.ParametersD` at `A + v`.
-/

open QuantumQueryComplexity Finset

namespace QuantumQueryProblems.FourCycle.Subgraph

open Host

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-! ## The moment of a family of required sets -/

section Required

variable {α : Type} (A : Finset α) (rs : α → Finset ι)

/-- **The count of present required sets** `Z(x) = #{a ∈ A : rs a is present in x}`: for the
pairs at a slot with their required slots, this is `Y_i` (`yCount_eq_reqCount`). -/
noncomputable def reqCount (x : ι → Bool) : ℕ := (A.filter fun a => Present (rs a) x).card

/-- **The prefix sum** `Φ(U) = ∑_{a ∈ A} p^{|rs a ∖ U|}` of a family of required sets: under the
product law, the expected number of members completed once the slots of `U` are set. -/
noncomputable def reqPrefixSum (p : ℝ) (U : Finset ι) : ℝ := ∑ a ∈ A, p ^ (rs a \ U).card

variable {A rs}

/-- The count as a sum of indicators. -/
theorem reqCount_eq_sum (x : ι → Bool) :
    (reqCount A rs x : ℝ) = ∑ a ∈ A, if Present (rs a) x then 1 else 0 := by
  rw [reqCount, sum_boole]

/-- The count increases with the input. -/
theorem reqCount_mono {x y : ι → Bool} (hxy : x ≤ y) : reqCount A rs x ≤ reqCount A rs y := by
  refine card_le_card fun a ha => ?_
  rw [mem_filter] at ha ⊢
  refine ⟨ha.1, fun k hk => ?_⟩
  have := hxy k
  rw [ha.2 k hk] at this
  exact top_le_iff.mp this

/-- **`Y_i` is the count of the pairs at `i`** with their required slots. -/
theorem yCount_eq_reqCount (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (i : ι)
    (x : ι → Bool) : yCount T H i x = reqCount (pairs T H i) (req i) x := rfl

/-- **`Φ_i` is the prefix sum of the pairs at `i`** with their required slots. -/
theorem prefixSum_eq_reqPrefixSum (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (i : ι) (p : ℝ) (U : Finset ι) :
    prefixSum T H i p U = reqPrefixSum (pairs T H i) (req i) p U := rfl

/-- The product-law mass of a cylinder: `E_π 1[U set] = p^{|U|}`. -/
private lemma sum_bernMass_present' (p : ℝ) (U : Finset ι) :
    ∑ x : ι → Bool, bernMass p x * (if Present U x then 1 else 0) = p ^ U.card := by
  rw [← sum_bernMass_eq_pow_card p U (Present U) fun _ => Iff.rfl]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **The moment recursion for any family of required sets** (the generalization of
`moment_le_of_prefixSum_le`, which is the family of pairs at a slot). If every required set spans
at most `b` vertices and `Φ(U) ≤ κ` whenever `|V(U)| + b ≤ B`, then
`E_π[1[U set] Z^k] ≤ p^{|U|} κ^k` whenever `|V(U)| + bk ≤ B`: expanding one factor of `Z` gives
`∑_{a ∈ A} E_π[1[U ∪ rs a set] Z^{k−1}]`, and each required set adds at most `b` vertices. -/
theorem moment_le_of_reqPrefixSum_le (T : Host ι W n) {p κ : ℝ} (hp0 : 0 ≤ p) (hκ : 0 ≤ κ)
    (b B : ℕ) (hb : ∀ a ∈ A, (T.verts (rs a)).card ≤ b)
    (hΦ : ∀ U : Finset ι, (T.verts U).card + b ≤ B → reqPrefixSum A rs p U ≤ κ) :
    ∀ (k : ℕ) (U : Finset ι), (T.verts U).card + b * k ≤ B →
      ∑ x : ι → Bool, bernMass p x * ((if Present U x then 1 else 0) * (reqCount A rs x : ℝ) ^ k)
        ≤ p ^ U.card * κ ^ k := by
  intro k
  induction k with
  | zero =>
    intro U _
    simp only [pow_zero, mul_one]
    rw [sum_bernMass_present']
  | succ k ih =>
    intro U hU
    have hind : ∀ x : ι → Bool, (if Present U x then (1 : ℝ) else 0)
        * (reqCount A rs x : ℝ) ^ (k + 1)
        = ∑ a ∈ A, (if Present (U ∪ rs a) x then 1 else 0) * (reqCount A rs x : ℝ) ^ k := by
      intro x
      rw [pow_succ, ← sum_mul]
      conv_lhs => rw [mul_comm ((reqCount A rs x : ℝ) ^ k), ← mul_assoc]
      congr 1
      conv_lhs => rw [reqCount_eq_sum x, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      by_cases hUx : Present U x <;> by_cases hRx : Present (rs a) x <;>
        simp [hUx, hRx, present_union]
    have hverts : ∀ a ∈ A, (T.verts (U ∪ rs a)).card + b * k ≤ B := by
      intro a ha
      have hU' : (T.verts (U ∪ rs a)).card ≤ (T.verts U).card + b := by
        rw [T.verts_union]
        exact (card_union_le _ _).trans (Nat.add_le_add_left (hb a ha) _)
      nlinarith
    have hΦU : reqPrefixSum A rs p U ≤ κ := hΦ U (by nlinarith)
    calc ∑ x : ι → Bool, bernMass p x * ((if Present U x then 1 else 0)
          * (reqCount A rs x : ℝ) ^ (k + 1))
        = ∑ a ∈ A, ∑ x : ι → Bool, bernMass p x
            * ((if Present (U ∪ rs a) x then 1 else 0) * (reqCount A rs x : ℝ) ^ k) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [hind x, mul_sum]
      _ ≤ ∑ a ∈ A, p ^ (U ∪ rs a).card * κ ^ k :=
          sum_le_sum fun a ha => ih _ (hverts a ha)
      _ = p ^ U.card * κ ^ k * reqPrefixSum A rs p U := by
          rw [reqPrefixSum, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [union_comm, ← card_sdiff_add_card, pow_add]
          ring
      _ ≤ p ^ U.card * κ ^ k * κ := mul_le_mul_of_nonneg_left hΦU (by positivity)
      _ = p ^ U.card * κ ^ (k + 1) := by ring

/-- **Markov at `2κ`**: a `k`-th moment at most `κ^k` gives `ρ(Z > 2κ) ≤ 2^{−k}`. -/
theorem probOf_two_mul_lt_le_of_moment (ρ : FinDist (ι → Bool)) (Z : (ι → Bool) → ℕ) {κ : ℝ}
    (hκ : 0 < κ) (k : ℕ) (hm : ∑ x : ι → Bool, ρ.mass x * (Z x : ℝ) ^ k ≤ κ ^ k) :
    ρ.probOf (fun x => 2 * κ < Z x) ≤ (2 ^ k)⁻¹ := by
  have hpt : ∀ x : ι → Bool, (if 2 * κ < (Z x : ℝ) then ρ.mass x else 0)
      ≤ ρ.mass x * (Z x : ℝ) ^ k / (2 * κ) ^ k := by
    intro x
    have hm0 := ρ.mass_nonneg x
    split_ifs with h
    · rw [mul_div_assoc]
      refine le_mul_of_one_le_right hm0 ?_
      rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) h.le k
    · positivity
  calc ρ.probOf (fun x => 2 * κ < Z x)
      ≤ ∑ x : ι → Bool, ρ.mass x * (Z x : ℝ) ^ k / (2 * κ) ^ k := sum_le_sum fun x _ => hpt x
    _ = (∑ x : ι → Bool, ρ.mass x * (Z x : ℝ) ^ k) / (2 * κ) ^ k := by rw [sum_div]
    _ ≤ κ ^ k / (2 * κ) ^ k := div_le_div_of_nonneg_right hm (by positivity)
    _ = (2 ^ k)⁻¹ := by
        rw [mul_pow]
        field_simp

end Required

/-! ## Partial labellings of an edge set -/

section Labellings

variable (T : Host ι W n)

/-- **`F` sends the pattern edge `g` to the slot `k`**: a partial map `F : V → Option W` carries
the endpoints of `g` to those of `k`. -/
def Sends (F : V → Option W) (g : Sym2 V) (k : ι) : Prop := Sym2.map F g = Sym2.map some (T.ends k)

instance (F : V → Option W) (g : Sym2 V) (k : ι) : Decidable (Sends T F g k) := by
  unfold Sends; infer_instance

/-- **A partial labelling of the edge set `P`** in the host: `F` is defined (`≠ none`) exactly on
the support of `P`, injective there, and sends every edge of `P` to a slot. These are the
labellings of the graph `edgeGraph P` on the support (decision E-D3) in the full host graph,
written as maps on all of `V` (`mem_slotCopies_edgeGraph_iff`), so that the labellings of all the
sub-patterns of `H` have one type. -/
def IsLab (P : Finset (Sym2 V)) (F : V → Option W) : Prop :=
  (∀ u, F u = none ↔ u ∉ support P) ∧
    (∀ u ∈ support P, ∀ u' ∈ support P, F u = F u' → u = u') ∧ ∀ g ∈ P, ∃ k, Sends T F g k

instance (P : Finset (Sym2 V)) : DecidablePred (IsLab T P) := fun _ => by
  unfold IsLab; infer_instance

/-- **The slots of the image of `Q`** under a partial map `F`. -/
noncomputable def labSlots (F : V → Option W) (Q : Finset (Sym2 V)) : Finset ι :=
  univ.filter fun k => ∃ g ∈ Q, Sends T F g k

/-- A map on the support of `P`, as a partial map on `V`. -/
def optLab {P : Finset (Sym2 V)} (f : support P → W) : V → Option W :=
  fun u => if h : u ∈ support P then some (f ⟨u, h⟩) else none

/-- **The restriction** of a partial map to the support of `R`. -/
def restrictLab (R : Finset (Sym2 V)) (F : V → Option W) : V → Option W :=
  fun u => if u ∈ support R then F u else none

variable {T}

theorem mem_labSlots {F : V → Option W} {Q : Finset (Sym2 V)} {k : ι} :
    k ∈ labSlots T F Q ↔ ∃ g ∈ Q, Sends T F g k := by
  simp [labSlots]

/-- **An edge goes to at most one slot.** -/
theorem Sends.slot_unique {F : V → Option W} {g : Sym2 V} {k k' : ι} (h : Sends T F g k)
    (h' : Sends T F g k') : k = k' :=
  T.ends_injective (Sym2.map.injective (Option.some_injective W) (h.symm.trans h'))

/-- `Sym2.map` is injective on the pairs inside a set on which the map is injective. -/
theorem sym2_map_injOn {β : Type} {F : V → β} {S : Finset V}
    (hF : ∀ u ∈ S, ∀ u' ∈ S, F u = F u' → u = u') {g g' : Sym2 V} (hg : ∀ u ∈ g, u ∈ S)
    (hg' : ∀ u ∈ g', u ∈ S) (h : Sym2.map F g = Sym2.map F g') : g = g' := by
  induction g using Sym2.ind with
  | h a b =>
    induction g' using Sym2.ind with
    | h a' b' =>
      have ha := hg a (Sym2.mem_mk_left a b)
      have hb := hg b (Sym2.mem_mk_right a b)
      have ha' := hg' a' (Sym2.mem_mk_left a' b')
      have hb' := hg' b' (Sym2.mem_mk_right a' b')
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
      rw [Sym2.eq_iff]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hF a ha a' ha' h1, hF b hb b' hb' h2⟩
      · exact Or.inr ⟨hF a ha b' hb' h1, hF b hb a' ha' h2⟩

/-- **Distinct edges of `P` go to distinct slots** under a partial labelling of `P`. -/
theorem IsLab.edge_unique {P : Finset (Sym2 V)} {F : V → Option W} (hF : IsLab T P F)
    {g g' : Sym2 V} (hg : g ∈ P) (hg' : g' ∈ P) {k : ι} (h : Sends T F g k)
    (h' : Sends T F g' k) : g = g' :=
  sym2_map_injOn hF.2.1 (fun _ hu => mem_support_of_mem hg hu)
    (fun _ hu => mem_support_of_mem hg' hu) (h.trans h'.symm)

/-- The endpoints of an edge go to the endpoints of its slot. -/
theorem Sends.exists_of_mem {F : V → Option W} {g : Sym2 V} {k : ι} (h : Sends T F g k) {u : V}
    (hu : u ∈ g) : ∃ w ∈ T.ends k, F u = some w := by
  have hmem : F u ∈ Sym2.map F g := Sym2.mem_map.2 ⟨u, hu, rfl⟩
  rw [h] at hmem
  obtain ⟨w, hw, hwu⟩ := Sym2.mem_map.1 hmem
  exact ⟨w, hw, hwu.symm⟩

/-- **The slots of an image span at most `v` vertices.** -/
theorem card_verts_labSlots_le (F : V → Option W) (Q : Finset (Sym2 V)) :
    (T.verts (labSlots T F Q)).card ≤ Fintype.card V := by
  calc (T.verts (labSlots T F Q)).card ≤ (univ.image F).card := by
        refine card_le_card_of_injOn some (fun w hw => ?_) (fun w _ w' _ h => Option.some_inj.1 h)
        obtain ⟨k, hk, hwk⟩ := T.mem_verts.1 (mem_coe.1 hw)
        obtain ⟨g, -, hg⟩ := mem_labSlots.1 hk
        have hmem : some w ∈ Sym2.map F g := by
          rw [hg]
          exact Sym2.mem_map.2 ⟨w, hwk, rfl⟩
        obtain ⟨u, -, hu⟩ := Sym2.mem_map.1 hmem
        exact mem_coe.2 (mem_image.2 ⟨u, mem_univ _, hu⟩)
    _ ≤ (univ : Finset V).card := card_image_le
    _ = Fintype.card V := card_univ

/-! ### Labellings of `edgeGraph P` as partial labellings -/

theorem optLab_val {P : Finset (Sym2 V)} (f : support P → W) (u : support P) :
    optLab f u.1 = some (f u) := by
  simp [optLab, u.2]

/-- The image of a lifted edge under `optLab f`. -/
theorem map_optLab_map_val {P : Finset (Sym2 V)} (f : support P → W) (g' : Sym2 (support P)) :
    Sym2.map (optLab f) (Sym2.map Subtype.val g') = Sym2.map some (Sym2.map f g') := by
  rw [Sym2.map_map, Sym2.map_map]
  congr 1
  funext u
  exact optLab_val f u

/-- An edge of a loopless `P` is the image of an edge of `edgeGraph P`. -/
theorem exists_lift_of_mem {P : Finset (Sym2 V)} (hP : ∀ e ∈ P, ¬ e.IsDiag) {g : Sym2 V}
    (hg : g ∈ P) : ∃ g' ∈ (edgeGraph P).edgeFinset, Sym2.map Subtype.val g' = g := by
  rw [← image_edgeFinset_edgeGraph hP] at hg
  exact mem_image.1 hg

/-- An edge of `edgeGraph P`, carried to `V`, is an edge of `P`. -/
theorem map_val_mem_of_mem_edgeFinset {P : Finset (Sym2 V)} {g' : Sym2 (support P)}
    (hg' : g' ∈ (edgeGraph P).edgeFinset) : Sym2.map Subtype.val g' ∈ P := by
  induction g' using Sym2.ind with
  | h a b =>
    rw [Sym2.map_mk]
    exact (edgeGraph_adj.1 (SimpleGraph.mem_edgeFinset.1 hg')).2

/-- **The slots of the image of `P` under a map on its support** are the slots of the copy. -/
theorem labSlots_optLab {P : Finset (Sym2 V)} (hP : ∀ e ∈ P, ¬ e.IsDiag) (f : support P ↪ W) :
    labSlots T (optLab f) P = T.pull (copyOf (edgeGraph P) f) := by
  ext k
  rw [mem_labSlots, mem_pull, copyOf_eq, mem_image]
  constructor
  · rintro ⟨g, hg, hk⟩
    obtain ⟨g', hg', rfl⟩ := exists_lift_of_mem hP hg
    refine ⟨g', hg', ?_⟩
    rw [Sends, map_optLab_map_val] at hk
    exact Sym2.map.injective (Option.some_injective W) hk
  · rintro ⟨g', hg', hk⟩
    refine ⟨Sym2.map Subtype.val g', map_val_mem_of_mem_edgeFinset hg', ?_⟩
    rw [Sends, map_optLab_map_val, hk]

/-- **A labelling of `edgeGraph P` is a partial labelling of `P`.** -/
theorem isLab_optLab {P : Finset (Sym2 V)} (hP : ∀ e ∈ P, ¬ e.IsDiag) {f : support P ↪ W}
    (hf : f ∈ labelings (edgeGraph P) T.top) : IsLab T P (optLab f) := by
  refine ⟨fun u => ?_, fun u hu u' hu' h => ?_, fun g hg => ?_⟩
  · by_cases hu : u ∈ support P <;> simp [optLab, hu]
  · rw [show u = (⟨u, hu⟩ : support P).1 from rfl, show u' = (⟨u', hu'⟩ : support P).1 from rfl,
      optLab_val, optLab_val, Option.some_inj] at h
    exact congrArg Subtype.val (f.injective h)
  · obtain ⟨g', hg', rfl⟩ := exists_lift_of_mem hP hg
    have hadj : ∀ a b : support P, (edgeGraph P).Adj a b → ∃ k, T.ends k = s(f a, f b) :=
      fun a b h => T.top_adj.1 (mem_labelings.1 hf a b h)
    induction g' using Sym2.ind with
    | h a b =>
      obtain ⟨k, hk⟩ := hadj a b ((SimpleGraph.mem_edgeFinset.1 hg'))
      refine ⟨k, ?_⟩
      rw [Sends, map_optLab_map_val, hk, Sym2.map_mk]

/-- A partial labelling of `P` is `optLab` of a map on the support. -/
theorem IsLab.exists_eq_optLab {P : Finset (Sym2 V)} {F : V → Option W} (hF : IsLab T P F) :
    ∃ f : support P ↪ W, F = optLab f := by
  have hs : ∀ u : support P, (F u.1).isSome := fun u =>
    Option.isSome_iff_ne_none.2 fun h => ((hF.1 u.1).1 h) u.2
  refine ⟨⟨fun u => (F u.1).get (hs u), fun u u' h => ?_⟩, ?_⟩
  · have h' : F u.1 = F u'.1 := by
      rw [← Option.some_get (hs u), ← Option.some_get (hs u')]
      exact congrArg some h
    exact Subtype.ext (hF.2.1 u.1 u.2 u'.1 u'.2 h')
  · funext u
    by_cases hu : u ∈ support P
    · rw [optLab, dite_eq_left hu]
      exact (Option.some_get (hs ⟨u, hu⟩)).symm
    · simp only [optLab, hu, dite_false]
      exact (hF.1 u).2 hu

/-- **The copies of the graph of `P` are the slot sets of the partial labellings of `P`**, for a
loopless `P` (in particular for every edge set of `H`). -/
theorem mem_slotCopies_edgeGraph_iff {P : Finset (Sym2 V)} (hP : ∀ e ∈ P, ¬ e.IsDiag)
    {S : Finset ι} :
    S ∈ T.slotCopies (edgeGraph P) ↔ ∃ F, IsLab T P F ∧ labSlots T F P = S := by
  rw [mem_slotCopies]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨optLab f, isLab_optLab hP hf, labSlots_optLab hP f⟩
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨f, rfl⟩ := hF.exists_eq_optLab
    refine ⟨f, mem_labelings.2 fun a b hab => ?_, (labSlots_optLab hP f).symm⟩
    obtain ⟨k, hk⟩ := hF.2.2 (Sym2.map Subtype.val s(a, b))
      (map_val_mem_of_mem_edgeFinset (SimpleGraph.mem_edgeFinset.2 hab))
    rw [Sends, map_optLab_map_val] at hk
    exact T.top_adj.2 ⟨k, (Sym2.map.injective (Option.some_injective W) hk).symm.trans
      (Sym2.map_mk _ _ _)⟩

/-! ### Restrictions -/

theorem restrictLab_of_mem {R : Finset (Sym2 V)} {F : V → Option W} {u : V}
    (hu : u ∈ support R) : restrictLab R F u = F u := by
  simp [restrictLab, hu]

theorem map_restrictLab {R : Finset (Sym2 V)} {F : V → Option W} {g : Sym2 V} (hg : g ∈ R) :
    Sym2.map (restrictLab R F) g = Sym2.map F g :=
  Sym2.map_congr fun _ hu => restrictLab_of_mem (mem_support_of_mem hg hu)

theorem sends_restrictLab_iff {R : Finset (Sym2 V)} {F : V → Option W} {g : Sym2 V}
    (hg : g ∈ R) {k : ι} : Sends T (restrictLab R F) g k ↔ Sends T F g k := by
  rw [Sends, Sends, map_restrictLab hg]

/-- **The restriction of a partial labelling of `P` to `R ⊆ P` is one of `R`.** -/
theorem IsLab.restrictLab {P R : Finset (Sym2 V)} {F : V → Option W} (hF : IsLab T P F)
    (hRP : R ⊆ P) : IsLab T R (restrictLab R F) := by
  refine ⟨fun u => ?_, fun u hu u' hu' h => ?_, fun g hg => ?_⟩
  · by_cases hu : u ∈ support R
    · rw [restrictLab_of_mem hu, hF.1 u]
      exact ⟨fun h => absurd (Blocks.support_mono hRP hu) h, fun h => absurd hu h⟩
    · simp [Subgraph.restrictLab, hu]
  · rw [restrictLab_of_mem hu, restrictLab_of_mem hu'] at h
    exact hF.2.1 u (Blocks.support_mono hRP hu) u' (Blocks.support_mono hRP hu') h
  · obtain ⟨k, hk⟩ := hF.2.2 g (hRP hg)
    exact ⟨k, (sends_restrictLab_iff hg).2 hk⟩

theorem labSlots_restrictLab {R Q : Finset (Sym2 V)} (F : V → Option W) (hQ : Q ⊆ R) :
    labSlots T (restrictLab R F) Q = labSlots T F Q := by
  ext k
  simp only [mem_labSlots]
  exact exists_congr fun g => and_congr_right fun hg => sends_restrictLab_iff (hQ hg)

end Labellings

/-! ## Roles and root sets -/

section Roots

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The critical sets between two roles**: the critical `R ⊆ P` with `e ∈ R` and `e' ∉ R`. -/
noncomputable def critBetween (P : Finset (Sym2 V)) (e e' : Sym2 V) : Finset (Finset (Sym2 V)) :=
  P.powerset.filter fun R => Critical H R ∧ e ∈ R ∧ e' ∉ R

/-- **The root set** `R₀(P, e, e')` of the notes: a critical `R ⊆ P` with `e ∈ R` and `e' ∉ R` of
largest size, hence inclusion-maximal among them (`eq_rootSet_of_critical`), or `{e}` if there is
none. -/
noncomputable def rootSet (P : Finset (Sym2 V)) (e e' : Sym2 V) : Finset (Sym2 V) :=
  if h : (critBetween H P e e').Nonempty then
    Classical.choose ((critBetween H P e e').exists_max_image card h)
  else {e}

/-- **The roles** of two slots in a critical copy: a critical edge set `P` of `H` and two distinct
edges `e ≠ e'` of `P`, the pattern edges of the two slots. -/
noncomputable def roles : Finset (Finset (Sym2 V) × Sym2 V × Sym2 V) :=
  (critSets H ×ˢ (H.edgeFinset ×ˢ H.edgeFinset)).filter fun r =>
    r.2.1 ∈ r.1 ∧ r.2.2 ∈ r.1 ∧ r.2.1 ≠ r.2.2

variable {H}

theorem mem_critBetween {P R : Finset (Sym2 V)} {e e' : Sym2 V} :
    R ∈ critBetween H P e e' ↔ R ⊆ P ∧ Critical H R ∧ e ∈ R ∧ e' ∉ R := by
  rw [critBetween, mem_filter, mem_powerset]

theorem rootSet_spec {P : Finset (Sym2 V)} {e e' : Sym2 V} (h : (critBetween H P e e').Nonempty) :
    rootSet H P e e' ∈ critBetween H P e e' ∧
      ∀ J ∈ critBetween H P e e', J.card ≤ (rootSet H P e e').card := by
  rw [rootSet, dite_eq_left h]
  exact Classical.choose_spec ((critBetween H P e e').exists_max_image card h)

theorem rootSet_of_not_nonempty {P : Finset (Sym2 V)} {e e' : Sym2 V}
    (h : ¬ (critBetween H P e e').Nonempty) : rootSet H P e e' = {e} := by
  rw [rootSet, dite_eq_right h]

/-- The root set contains the role `e`. -/
theorem mem_rootSet (P : Finset (Sym2 V)) (e e' : Sym2 V) : e ∈ rootSet H P e e' := by
  by_cases h : (critBetween H P e e').Nonempty
  · exact (mem_critBetween.1 (rootSet_spec h).1).2.2.1
  · rw [rootSet_of_not_nonempty h]
    exact mem_singleton_self e

/-- The root set avoids the role `e' ≠ e`. -/
theorem notMem_rootSet {P : Finset (Sym2 V)} {e e' : Sym2 V} (hne : e ≠ e') :
    e' ∉ rootSet H P e e' := by
  by_cases h : (critBetween H P e e').Nonempty
  · exact (mem_critBetween.1 (rootSet_spec h).1).2.2.2
  · rw [rootSet_of_not_nonempty h, mem_singleton]
    exact Ne.symm hne

theorem rootSet_nonempty (P : Finset (Sym2 V)) (e e' : Sym2 V) : (rootSet H P e e').Nonempty :=
  ⟨e, mem_rootSet P e e'⟩

/-- The root set lies in `P` when `e ∈ P`. -/
theorem rootSet_subset {P : Finset (Sym2 V)} {e e' : Sym2 V} (he : e ∈ P) :
    rootSet H P e e' ⊆ P := by
  by_cases h : (critBetween H P e e').Nonempty
  · exact (mem_critBetween.1 (rootSet_spec h).1).1
  · rw [rootSet_of_not_nonempty h]
    exact singleton_subset_iff.2 he

/-- The root set is critical, or it is the single edge `{e}`. -/
theorem critical_rootSet_or (P : Finset (Sym2 V)) (e e' : Sym2 V) :
    Critical H (rootSet H P e e') ∨ rootSet H P e e' = {e} := by
  by_cases h : (critBetween H P e e').Nonempty
  · exact Or.inl (mem_critBetween.1 (rootSet_spec h).1).2.1
  · exact Or.inr (rootSet_of_not_nonempty h)

/-- **The root set is inclusion-maximal**: a critical `J ⊆ P` containing the root set and avoiding
`e'` is the root set. -/
theorem eq_rootSet_of_critical {P J : Finset (Sym2 V)} {e e' : Sym2 V}
    (hRJ : rootSet H P e e' ⊆ J) (hJP : J ⊆ P) (hJ : e' ∉ J) (hc : Critical H J) :
    J = rootSet H P e e' := by
  have hJm : J ∈ critBetween H P e e' :=
    mem_critBetween.2 ⟨hJP, hc, hRJ (mem_rootSet P e e'), hJ⟩
  have hne : (critBetween H P e e').Nonempty := ⟨J, hJm⟩
  exact (eq_of_subset_of_card_le hRJ ((rootSet_spec hne).2 J hJm)).symm

/-- A critical set of strictly largest size among the critical sets between `e` and `e'` is the
root set. -/
theorem rootSet_eq_of_forall_card_lt {P R : Finset (Sym2 V)} {e e' : Sym2 V}
    (hR : R ∈ critBetween H P e e')
    (hmax : ∀ J ∈ critBetween H P e e', J ≠ R → J.card < R.card) : rootSet H P e e' = R := by
  have hne : (critBetween H P e e').Nonempty := ⟨R, hR⟩
  obtain ⟨hmem, hle⟩ := rootSet_spec hne
  by_contra h
  exact (hmax _ hmem h).not_ge (hle R hR)

/-- **The root set has weight at least `w(H)`** at `θ_P`, for `e ∈ P ⊆ E(H)`. -/
theorem weight_le_weight_rootSet {P : Finset (Sym2 V)} (hP : P ⊆ H.edgeFinset) {e e' : Sym2 V}
    (he : e ∈ P) :
    weight (thetaP H) H.edgeFinset ≤ weight (thetaP H) (rootSet H P e e') :=
  weight_edgeFinset_le ((rootSet_subset he).trans hP) (rootSet_nonempty P e e')

/-- **The critical gap above the root set**: every `J` with `R₀ ⊊ J ⊆ P ⊆ E(H)` and `e' ∉ J` is
noncritical, so `w(J) ≥ w(H) + γ` with `γ = criticalGap H > 0`. -/
theorem weight_add_criticalGap_le_of_rootSet_ssubset {P J : Finset (Sym2 V)}
    (hP : P ⊆ H.edgeFinset) {e e' : Sym2 V} (hRJ : rootSet H P e e' ⊂ J) (hJP : J ⊆ P)
    (hJ : e' ∉ J) :
    weight (thetaP H) H.edgeFinset + criticalGap H ≤ weight (thetaP H) J := by
  refine weight_add_criticalGap_le (hJP.trans hP) ?_ fun hc => ?_
  · exact (rootSet_nonempty P e e').mono hRJ.subset
  · exact hRJ.ne (eq_rootSet_of_critical hRJ.subset hJP hJ hc).symm

theorem mem_roles {r : Finset (Sym2 V) × Sym2 V × Sym2 V} :
    r ∈ roles H ↔ Critical H r.1 ∧ r.2.1 ∈ r.1 ∧ r.2.2 ∈ r.1 ∧ r.2.1 ≠ r.2.2 := by
  rw [roles, mem_filter, mem_product, mem_product, mem_critSets]
  constructor
  · rintro ⟨⟨hP, -, -⟩, h⟩
    exact ⟨hP, h⟩
  · rintro ⟨hP, he, he', hne⟩
    exact ⟨⟨hP, hP.1 he, hP.1 he'⟩, he, he', hne⟩

/-- **At most `2^m m²` roles.** -/
theorem card_roles_le : (roles H).card ≤ 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 := by
  calc (roles H).card ≤ (critSets H ×ˢ (H.edgeFinset ×ˢ H.edgeFinset)).card := card_filter_le _ _
    _ = (critSets H).card * (H.edgeFinset.card * H.edgeFinset.card) := by
        rw [card_product, card_product]
    _ ≤ 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ card_critical_le

end Roots

/-! ## Placements, completions and the prefix sums -/

section Completions

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The root set of a role `r = (P, e, e')`. -/
noncomputable abbrev roleRoot (r : Finset (Sym2 V) × Sym2 V × Sym2 V) : Finset (Sym2 V) :=
  rootSet H r.1 r.2.1 r.2.2

/-- **The placements of a role** `r = (P, e, e')`: all partial labellings of its root set `R₀` in
the host. The union bound runs over all of them, before the ones present are selected (the notes;
decision E-D4 of the plan). -/
noncomputable def placements (r : Finset (Sym2 V) × Sym2 V × Sym2 V) : Finset (V → Option W) :=
  univ.filter (IsLab T (roleRoot H r))

/-- **The completions of a placement** `Φ` of the role `r = (P, e, e')`: the partial labellings of
`P` that agree with `Φ` on the support of `R₀`. -/
noncomputable def completions (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (Φ : V → Option W) :
    Finset (V → Option W) :=
  univ.filter fun F => IsLab T r.1 F ∧ ∀ u ∈ support (roleRoot H r), F u = Φ u

/-- **The required slots of a completion** `F` of the role `(P, e, e')`: the slots of the edges of
`P` outside `R₀ ∪ {e'}`. -/
noncomputable def compReq (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (F : V → Option W) : Finset ι :=
  labSlots T F (r.1 \ insert r.2.2 (roleRoot H r))

/-- **The completion count** of a placement `Φ` in `x`: the completions of `Φ` whose required slots
are present in `x`. -/
noncomputable def compCount (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (Φ : V → Option W)
    (x : ι → Bool) : ℕ :=
  reqCount (completions T H r Φ) (compReq T H r) x

/-- **The type of a completion** `F` against a slot set `U`: the root set together with the edges
of `P` outside `R₀ ∪ {e'}` that `F` sends into `U`. -/
noncomputable def compType (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (U : Finset ι)
    (F : V → Option W) : Finset (Sym2 V) :=
  roleRoot H r ∪ (r.1 \ insert r.2.2 (roleRoot H r)).filter fun g => ∃ k ∈ U, Sends T F g k

/-- **The completion constant** `K_c = 2^{m+v} c`. -/
noncomputable def completionConst (c : ℝ) : ℝ := 2 ^ (H.edgeFinset.card + Fintype.card V) * c

variable {T H}

theorem mem_placements {r : Finset (Sym2 V) × Sym2 V × Sym2 V} {Φ : V → Option W} :
    Φ ∈ placements T H r ↔ IsLab T (roleRoot H r) Φ := by
  simp [placements]

theorem mem_completions {r : Finset (Sym2 V) × Sym2 V × Sym2 V} {Φ F : V → Option W} :
    F ∈ completions T H r Φ ↔ IsLab T r.1 F ∧ ∀ u ∈ support (roleRoot H r), F u = Φ u := by
  simp [completions]

/-- The completion count increases with the input. -/
theorem compCount_mono (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (Φ : V → Option W)
    {x y : ι → Bool} (hxy : x ≤ y) : compCount T H r Φ x ≤ compCount T H r Φ y :=
  reqCount_mono hxy

/-- The required slots of a completion span at most `v` vertices. -/
theorem card_verts_compReq_le (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (F : V → Option W) :
    (T.verts (compReq T H r F)).card ≤ Fintype.card V :=
  card_verts_labSlots_le F _

/-- The completion constant is positive for `c > 0`. -/
theorem completionConst_pos {c : ℝ} (hc : 0 < c) : 0 < completionConst H c := by
  unfold completionConst
  positivity

/-- **The exponent of a completion**: `|req F ∖ U| = |P| − 1 − |J|` for the type `J` of `F`. -/
theorem card_compReq_sdiff {r : Finset (Sym2 V) × Sym2 V × Sym2 V} (hr : r ∈ roles H)
    {F : V → Option W} (hF : IsLab T r.1 F) (U : Finset ι) :
    (compReq T H r F \ U).card = r.1.card - 1 - (compType T H r U F).card := by
  classical
  obtain ⟨-, he, he', hne⟩ := mem_roles.1 hr
  set P := r.1
  set R := roleRoot H r with hR
  have hRP : R ⊆ P := rootSet_subset he
  have he'R : r.2.2 ∉ R := notMem_rootSet hne
  set D := P \ insert r.2.2 R with hD
  set Qc := D.filter fun g => ∃ k ∈ U, Sends T F g k with hQc
  set Q := D.filter fun g => ¬ ∃ k ∈ U, Sends T F g k with hQ
  have hDP : ∀ g ∈ D, g ∈ P := fun g hg => (mem_sdiff.1 hg).1
  -- the slots of the edges outside `U` are the required slots outside `U`
  have h1 : (compReq T H r F \ U).card ≤ Q.card := by
    refine card_le_card_of_forall_subsingleton (fun k g => Sends T F g k) (fun k hk => ?_)
      fun g _ k₁ hk₁ k₂ hk₂ => ?_
    · obtain ⟨hk, hkU⟩ := mem_sdiff.1 hk
      obtain ⟨g, hg, hgk⟩ := mem_labSlots.1 hk
      refine ⟨g, mem_filter.2 ⟨hg, fun ⟨k', hk', hgk'⟩ => ?_⟩, hgk⟩
      exact hkU (hgk.slot_unique hgk' ▸ hk')
    · exact hk₁.2.slot_unique hk₂.2
  have h2 : Q.card ≤ (compReq T H r F \ U).card := by
    refine card_le_card_of_forall_subsingleton (fun g k => Sends T F g k) (fun g hg => ?_)
      fun k _ g₁ hg₁ g₂ hg₂ => ?_
    · obtain ⟨hgD, hgU⟩ := mem_filter.1 hg
      obtain ⟨k, hk⟩ := hF.2.2 g (hDP g hgD)
      exact ⟨k, mem_sdiff.2 ⟨mem_labSlots.2 ⟨g, hgD, hk⟩, fun hkU => hgU ⟨k, hkU, hk⟩⟩, hk⟩
    · exact hF.edge_unique (hDP g₁ (mem_filter.1 hg₁.1).1) (hDP g₂ (mem_filter.1 hg₂.1).1)
        hg₁.2 hg₂.2
  have h3 : Qc.card + Q.card = D.card := card_filter_add_card_filter_not _
  have h4 : D.card + (insert r.2.2 R).card = P.card :=
    card_sdiff_add_card_eq_card (insert_subset he' hRP)
  have h5 : (insert r.2.2 R).card = R.card + 1 := card_insert_of_notMem he'R
  have h6 : (compType T H r U F).card = R.card + Qc.card := by
    refine card_union_of_disjoint (disjoint_left.2 fun g hgR hg => ?_)
    exact (mem_sdiff.1 (mem_filter.1 hg).1).2 (mem_insert_of_mem hgR)
  omega

/-- A product with four levels: `∏_u (1 on S₁, a on S₂ ∖ S₁, b on S₃ ∖ S₂, 1 off S₃)`. -/
private lemma prod_ite_four {S₁ S₂ S₃ : Finset V} (h₁ : S₁ ⊆ S₂) (h₂ : S₂ ⊆ S₃) (a b : ℕ) :
    ∏ u, (if u ∈ S₁ then 1 else if u ∈ S₂ then a else if u ∈ S₃ then b else 1)
      = a ^ (S₂.card - S₁.card) * b ^ (S₃.card - S₂.card) := by
  have h : ∀ u, (if u ∈ S₁ then 1 else if u ∈ S₂ then a else if u ∈ S₃ then b else 1)
      = (if u ∈ S₂ \ S₁ then a else 1) * (if u ∈ S₃ \ S₂ then b else 1) := by
    intro u
    by_cases hu1 : u ∈ S₁
    · simp [hu1, h₁ hu1]
    · by_cases hu2 : u ∈ S₂
      · simp [hu1, hu2]
      · by_cases hu3 : u ∈ S₃ <;> simp [hu1, hu2, hu3]
  rw [prod_congr rfl fun u _ => h u, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter,
    univ_inter, prod_const, prod_const, card_sdiff_of_subset h₁, card_sdiff_of_subset h₂]

/-- **The completions of one type** `J` number at most `L^{v(J) − v(R₀)} |W|^{v(P) − v(J)}` when
`U` spans at most `L` vertices: the vertices of `R₀` are fixed by the placement, those of
`J ∖ R₀` go to the vertices of `U`, and the others anywhere. -/
theorem card_completions_type_le {r : Finset (Sym2 V) × Sym2 V × Sym2 V} (Φ : V → Option W)
    {U : Finset ι} {L : ℕ} (hUL : (T.verts U).card ≤ L)
    {J : Finset (Sym2 V)} (hRJ : roleRoot H r ⊆ J) (hJP : J ⊆ r.1) :
    ((completions T H r Φ).filter fun F => compType T H r U F = J).card
      ≤ L ^ ((support J).card - (support (roleRoot H r)).card)
        * Fintype.card W ^ ((support r.1).card - (support J).card) := by
  classical
  set R := roleRoot H r with hR
  set P := r.1
  set B : V → Finset (Option W) := fun u =>
    if u ∈ support R then {Φ u} else if u ∈ support J then (T.verts U).image some
    else if u ∈ support P then univ.image some else {none} with hB
  have hsub : (completions T H r Φ).filter (fun F => compType T H r U F = J)
      ⊆ Fintype.piFinset B := by
    intro F hF
    obtain ⟨hFc, hFJ⟩ := mem_filter.1 hF
    obtain ⟨hFl, hFΦ⟩ := mem_completions.1 hFc
    rw [Fintype.mem_piFinset]
    intro u
    simp only [hB]
    split_ifs with hu1 hu2 hu3
    · rw [hFΦ u hu1, mem_singleton]
    · obtain ⟨g, hgJ, hug⟩ := mem_support_iff.1 hu2
      have hgR : g ∉ R := fun hgR => hu1 (mem_support_of_mem hgR hug)
      rw [← hFJ] at hgJ
      obtain ⟨k, hkU, hk⟩ := (mem_filter.1 ((mem_union.1 hgJ).resolve_left hgR)).2
      obtain ⟨w, hw, hFu⟩ := hk.exists_of_mem hug
      rw [hFu]
      exact mem_image_of_mem _ (T.mem_verts.2 ⟨k, hkU, hw⟩)
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 fun h => ((hFl.1 u).1 h) hu3
      rw [hw]
      exact mem_image_of_mem _ (mem_univ w)
    · rw [(hFl.1 u).2 hu3, mem_singleton]
  have hRsJ : support R ⊆ support J := Blocks.support_mono hRJ
  have hJsP : support J ⊆ support P := Blocks.support_mono hJP
  calc ((completions T H r Φ).filter fun F => compType T H r U F = J).card
      ≤ (Fintype.piFinset B).card := card_le_card hsub
    _ = ∏ u, (B u).card := Fintype.card_piFinset B
    _ ≤ ∏ u, (if u ∈ support R then 1 else if u ∈ support J then L
          else if u ∈ support P then Fintype.card W else 1) := by
        refine prod_le_prod fun u _ => ?_
        simp only [hB]
        split_ifs
        · exact (card_singleton _).le
        · exact card_image_le.trans hUL
        · exact card_image_le.trans card_univ.le
        · exact (card_singleton _).le
    _ = L ^ ((support J).card - (support R).card)
          * Fintype.card W ^ ((support P).card - (support J).card) :=
        prod_ite_four hRsJ hJsP _ _

/-- The numerical core of the cost of one completion type. -/
private lemma cost_core {n L N a b l v : ℕ} {c p θ : ℝ} (hn : 1 ≤ n) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 < p) (hp : p ≤ c * (n : ℝ) ^ (-θ)) (hN : N ≤ 2 * n) (hav : a ≤ v)
    (hX : (L : ℝ) ^ b * (n : ℝ) ^ ((a : ℝ) - θ * ((l + 1 : ℕ) : ℝ)) ≤ 1) :
    (L : ℝ) ^ b * (N : ℝ) ^ a * p ^ l ≤ 2 ^ v * c / p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : 0 ≤ (n : ℝ) ^ (-θ) := Real.rpow_nonneg hn0.le _
  have hrw : (n : ℝ) ^ a * ((n : ℝ) ^ (-θ)) ^ (l + 1)
      = (n : ℝ) ^ ((a : ℝ) - θ * ((l + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
    congr 1
    ring
  have hpow : p ^ (l + 1) ≤ c ^ (l + 1) * ((n : ℝ) ^ (-θ)) ^ (l + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hp0.le hp _
  have hNp : (N : ℝ) ^ a ≤ 2 ^ a * (n : ℝ) ^ a := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hN) _
  have h2a : (2 : ℝ) ^ a ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) hav
  have hc : c ^ (l + 1) ≤ c := pow_le_of_le_one hc0 hc1 (by omega)
  have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ b := by positivity
  rw [le_div_iff₀ hp0]
  calc (L : ℝ) ^ b * (N : ℝ) ^ a * p ^ l * p = (L : ℝ) ^ b * (N : ℝ) ^ a * p ^ (l + 1) := by
        rw [pow_succ]
        ring
    _ ≤ (L : ℝ) ^ b * (2 ^ a * (n : ℝ) ^ a) * (c ^ (l + 1) * ((n : ℝ) ^ (-θ)) ^ (l + 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hNp hL0) hpow (by positivity) ?_
        positivity
    _ = 2 ^ a * c ^ (l + 1) * ((L : ℝ) ^ b * (n : ℝ) ^ ((a : ℝ) - θ * ((l + 1 : ℕ) : ℝ))) := by
        rw [← hrw]
        ring
    _ ≤ 2 ^ v * c * 1 := by
        refine mul_le_mul (mul_le_mul h2a hc (by positivity) (by positivity)) hX ?_ (by positivity)
        have := Real.rpow_nonneg hn0.le ((a : ℝ) - θ * ((l + 1 : ℕ) : ℝ))
        positivity
    _ = 2 ^ v * c := mul_one _

/-- **The cost of one completion type** `J`, `R₀ ⊆ J ⊆ P`, `|J| < |P|`:
`L^{v(J) − v(R₀)} N^{v(P) − v(J)} p^{|P| − 1 − |J|} ≤ 2^v c / p`. With `p ≤ c n^{−θ_P}` the powers
of `n` and `p` leave `c n^{w(P) − w(J)}/p`, and `w(P) = w(H)` as `P` is critical; for `J = R₀`
this is at most `c/p` as `w(R₀) ≥ w(H)`, and for `J ≠ R₀` the critical gap leaves `n^{−γ}`, which
absorbs `L^{v(J) − v(R₀)} ≤ L^v ≤ n^γ`. -/
theorem completion_cost_le (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {N L : ℕ} (hN : N ≤ 2 * n) (hL1 : 1 ≤ L)
    (hLn : (L : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H) {P R J : Finset (Sym2 V)}
    (hP : Critical H P) (hRJ : R ⊆ J) (hJP : J ⊆ P) (hJlt : J.card < P.card)
    (hR : weight (thetaP H) H.edgeFinset ≤ weight (thetaP H) R)
    (hgap : J ≠ R → weight (thetaP H) H.edgeFinset + criticalGap H ≤ weight (thetaP H) J) :
    (L : ℝ) ^ ((support J).card - (support R).card)
        * (N : ℝ) ^ ((support P).card - (support J).card) * p ^ (P.card - 1 - J.card)
      ≤ 2 ^ Fintype.card V * c / p := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsJP : (support J).card ≤ (support P).card := card_le_card (Blocks.support_mono hJP)
  have hsRJ : (support R).card ≤ (support J).card := card_le_card (Blocks.support_mono hRJ)
  have hsP : (support P).card ≤ Fintype.card V := card_le_univ _
  have hl : P.card - 1 - J.card + 1 = P.card - J.card := by omega
  -- the exponent of `n` is `w(P) − w(J)`, and `w(P) = w(H)`
  have hexp : (((support P).card - (support J).card : ℕ) : ℝ)
      - thetaP H * ((P.card - 1 - J.card + 1 : ℕ) : ℝ)
      = weight (thetaP H) H.edgeFinset - weight (thetaP H) J := by
    rw [hl, Nat.cast_sub hsJP, Nat.cast_sub hJlt.le, ← hP.2.2, weight, weight]
    ring
  refine cost_core hn hc0 hc1 hp0 hp hN (hsP.trans' (Nat.sub_le _ _)) ?_
  rw [hexp]
  by_cases hJR : J = R
  · subst hJR
    rw [Nat.sub_self, pow_zero, one_mul]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  · have h1 : (n : ℝ) ^ (weight (thetaP H) H.edgeFinset - weight (thetaP H) J)
        ≤ (n : ℝ) ^ (-criticalGap H) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hgap hJR])
    have h2 : (L : ℝ) ^ ((support J).card - (support R).card) ≤ (n : ℝ) ^ criticalGap H :=
      (pow_le_pow_right₀ (by exact_mod_cast hL1)
        ((Nat.sub_le _ _).trans ((card_le_card (Blocks.support_mono hJP)).trans hsP))).trans hLn
    calc (L : ℝ) ^ ((support J).card - (support R).card)
          * (n : ℝ) ^ (weight (thetaP H) H.edgeFinset - weight (thetaP H) J)
        ≤ (n : ℝ) ^ criticalGap H * (n : ℝ) ^ (-criticalGap H) := by
          refine mul_le_mul h2 h1 (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hn0.le _)
      _ = 1 := by rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]

/-- **The prefix sums of the completions are at most `K_c/p`** (the moment proof of the notes with
`H` replaced by `P` and `J` by `R₀ ∪ S`). For a role `(P, e, e')`, a placement `Φ` and a slot set
`U` spanning at most `L` vertices, with `L^v ≤ n^γ`, `γ = criticalGap H`, `n ≥ 1`, `0 ≤ c ≤ 1` and
`0 < p ≤ c n^{−θ_P}`, `∑_F p^{|req F ∖ U|} ≤ K_c/p` with `K_c = 2^{m+v} c`: group the completions
by their type `J` (`R₀ ⊆ J ⊆ P ∖ {e'}`, at most `2^m` of them), count each type
(`card_completions_type_le`) and bound its cost (`completion_cost_le`), with `w(R₀) ≥ w(H)` for
`J = R₀` and the critical gap for `J ⊋ R₀` (`weight_add_criticalGap_le_of_rootSet_ssubset`, by the
maximality of `R₀`). -/
theorem prefixSum_completions_le (hn : 1 ≤ n) {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) {r : Finset (Sym2 V) × Sym2 V × Sym2 V}
    (hr : r ∈ roles H) (Φ : V → Option W) (U : Finset ι) {L : ℕ} (hUL : (T.verts U).card ≤ L)
    (hL1 : 1 ≤ L) (hLn : (L : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H) :
    reqPrefixSum (completions T H r Φ) (compReq T H r) p U ≤ completionConst H c / p := by
  classical
  obtain ⟨hPc, he, he', hne⟩ := mem_roles.1 hr
  set P := r.1
  set R := roleRoot H r with hR
  have hRP : R ⊆ P := rootSet_subset he
  have he'R : r.2.2 ∉ R := notMem_rootSet hne
  set 𝒥 := P.powerset.filter fun J => R ⊆ J ∧ r.2.2 ∉ J with h𝒥
  have hmaps : ∀ F ∈ completions T H r Φ, compType T H r U F ∈ 𝒥 := by
    intro F _
    refine mem_filter.2 ⟨mem_powerset.2 (union_subset hRP fun g hg =>
      (mem_sdiff.1 (mem_filter.1 hg).1).1), subset_union_left, fun h => ?_⟩
    rcases mem_union.1 h with h | h
    · exact he'R h
    · exact (mem_sdiff.1 (mem_filter.1 h).1).2 (mem_insert_self _ _)
  have hterm : 0 ≤ (2 : ℝ) ^ Fintype.card V * c / p := by positivity
  have h𝒥card : (𝒥.card : ℝ) ≤ 2 ^ H.edgeFinset.card := by
    have h1 : 𝒥.card ≤ P.powerset.card := card_filter_le _ _
    rw [card_powerset] at h1
    have h2 : 2 ^ P.card ≤ 2 ^ H.edgeFinset.card :=
      Nat.pow_le_pow_right (by norm_num) (card_le_card hPc.1)
    exact_mod_cast h1.trans h2
  calc reqPrefixSum (completions T H r Φ) (compReq T H r) p U
      = ∑ J ∈ 𝒥, ∑ F ∈ (completions T H r Φ).filter (fun F => compType T H r U F = J),
          p ^ (compReq T H r F \ U).card :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ J ∈ 𝒥, (((completions T H r Φ).filter fun F => compType T H r U F = J).card : ℝ)
          * p ^ (P.card - 1 - J.card) := by
        refine sum_congr rfl fun J _ => ?_
        rw [sum_congr rfl fun F hF => by
          rw [card_compReq_sdiff hr (mem_completions.1 (mem_filter.1 hF).1).1 U,
            (mem_filter.1 hF).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ J ∈ 𝒥, (L : ℝ) ^ ((support J).card - (support R).card)
          * (Fintype.card W : ℝ) ^ ((support P).card - (support J).card)
          * p ^ (P.card - 1 - J.card) := by
        refine sum_le_sum fun J hJ => ?_
        obtain ⟨hJs, hRJ, -⟩ := mem_filter.1 hJ
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0.le _)
        exact_mod_cast card_completions_type_le Φ hUL hRJ (mem_powerset.1 hJs)
    _ ≤ ∑ _J ∈ 𝒥, (2 : ℝ) ^ Fintype.card V * c / p := by
        refine sum_le_sum fun J hJ => ?_
        obtain ⟨hJs, hRJ, he'J⟩ := mem_filter.1 hJ
        have hJP : J ⊆ P := mem_powerset.1 hJs
        refine completion_cost_le hn hc0 hc1 hp0 hp T.card_vert_le hL1 hLn hPc hRJ hJP
          (card_lt_card (ssubset_of_subset_of_ne hJP fun h => he'J (h ▸ he')))
          (weight_le_weight_rootSet hPc.1 he) fun hJR => ?_
        exact weight_add_criticalGap_le_of_rootSet_ssubset hPc.1
          (ssubset_of_subset_of_ne hRJ (Ne.symm hJR)) hJP he'J
    _ = (𝒥.card : ℝ) * ((2 : ℝ) ^ Fintype.card V * c / p) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ H.edgeFinset.card * ((2 : ℝ) ^ Fintype.card V * c / p) :=
        mul_le_mul_of_nonneg_right h𝒥card hterm
    _ = completionConst H c / p := by
        rw [completionConst, pow_add]
        ring

end Completions

/-! ## The moment and the tail of one completion count -/

/-- A nonempty pattern has at least two vertices. -/
theorem two_le_card_of_edgeFinset_nonempty {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) : 2 ≤ Fintype.card V := by
  obtain ⟨e, he⟩ := hE
  rw [← card_support_singleton he]
  exact card_le_univ _

section Moment

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- `c > 0` once `0 < p ≤ c n^{−θ}`. -/
theorem pos_of_le_mul_rpow {θ c : ℝ} (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) : 0 < c := by
  by_contra h
  have h' : c ≤ 0 := le_of_not_gt h
  have hn : 0 ≤ (n : ℝ) ^ (-θ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have := q.pos
  nlinarith

/-- **The moment of a completion count**: `E_π Z^k ≤ (K_c/p)^k`, `K_c = 2^{m+v} c`, for every
placement `Φ` of every role, when `n ≥ 1`, `0 ≤ c ≤ 1`, `p ≤ c n^{−θ_P}` and the moment threshold
`(vk)^v ≤ n^γ`, `γ = criticalGap H`, holds. From `moment_le_of_reqPrefixSum_le` with `b = v` and
`prefixSum_completions_le` at `L = vk`. -/
theorem prior_moment_compCount_le (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H)
    {r : Finset (Sym2 V) × Sym2 V × Sym2 V} (hr : r ∈ roles H) (Φ : V → Option W) :
    ∑ x : ι → Bool, (prior T H hE q).mass x * (compCount T H r Φ x : ℝ) ^ k
      ≤ (completionConst H c / q.p) ^ k := by
  have hv2 := two_le_card_of_edgeFinset_nonempty hE
  have hκ : 0 ≤ completionConst H c / q.p :=
    div_nonneg (completionConst_pos (pos_of_le_mul_rpow q hp)).le q.pos.le
  have hΦ : ∀ U : Finset ι, (T.verts U).card + Fintype.card V ≤ Fintype.card V * k →
      reqPrefixSum (completions T H r Φ) (compReq T H r) q.p U ≤ completionConst H c / q.p := by
    intro U hU
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        omega
      · exact h0
    exact prefixSum_completions_le hn hc0 hc1 q.pos hp hr Φ U (L := Fintype.card V * k)
      (by nlinarith) (Nat.one_le_iff_ne_zero.2 (by positivity)) hk
  have h := moment_le_of_reqPrefixSum_le T q.pos.le hκ (Fintype.card V) (Fintype.card V * k)
    (fun F _ => card_verts_compReq_le r F) hΦ k ∅ (by simp)
  simp only [card_empty, pow_zero, one_mul] at h
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) h
  simp [prior_mass, Present, compCount]

/-- **Markov at `2K_c/p`**: `π(Z > 2K_c/p) ≤ 2^{−k}` for one completion count. -/
theorem prior_probOf_compCount_gt (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H)
    {r : Finset (Sym2 V) × Sym2 V × Sym2 V} (hr : r ∈ roles H) (Φ : V → Option W) :
    (prior T H hE q).probOf (fun x => 2 * (completionConst H c / q.p) < compCount T H r Φ x)
      ≤ (2 ^ k)⁻¹ :=
  probOf_two_mul_lt_le_of_moment _ _
    (div_pos (completionConst_pos (pos_of_le_mul_rpow q hp)) q.pos) k
    (prior_moment_compCount_le hE q hn hc0 hc1 hp k hk hr Φ)

end Moment

/-! ## The completion event and the union bound over placements -/

section Union

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The completion event** at level `κ`: every placement of every role has at most `κ` completions
whose required slots are present. -/
def CompGood (κ : ℝ) (x : ι → Bool) : Prop :=
  ∀ r ∈ roles H, ∀ Φ ∈ placements T H r, (compCount T H r Φ x : ℝ) ≤ κ

noncomputable instance (κ : ℝ) : DecidablePred (CompGood T H κ) := fun _ => by
  unfold CompGood; infer_instance

variable {T H}

/-- **At most `(2n)^v` placements of a role**: a placement is a map from the support of `R₀` to the
at most `2n` vertices, and `none` elsewhere. -/
theorem card_placements_le (hn : 1 ≤ n) (r : Finset (Sym2 V) × Sym2 V × Sym2 V) :
    (placements T H r).card ≤ (2 * n) ^ Fintype.card V := by
  classical
  set R := roleRoot H r
  set B : V → Finset (Option W) := fun u =>
    if u ∈ support R then univ.image some else {none} with hB
  have hsub : placements T H r ⊆ Fintype.piFinset B := by
    intro Φ hΦ
    have hl := mem_placements.1 hΦ
    rw [Fintype.mem_piFinset]
    intro u
    simp only [hB]
    split_ifs with hu
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 fun h => ((hl.1 u).1 h) hu
      rw [hw]
      exact mem_image_of_mem _ (mem_univ w)
    · rw [(hl.1 u).2 hu, mem_singleton]
  calc (placements T H r).card ≤ (Fintype.piFinset B).card := card_le_card hsub
    _ = ∏ u, (B u).card := Fintype.card_piFinset B
    _ ≤ ∏ u, (if u ∈ support R then Fintype.card W else 1) := by
        refine prod_le_prod fun u _ => ?_
        simp only [hB]
        split_ifs
        · exact card_image_le.trans card_univ.le
        · exact (card_singleton _).le
    _ = Fintype.card W ^ (support R).card := by
        rw [prod_ite_mem, univ_inter, prod_const]
    _ ≤ (2 * n) ^ (support R).card := Nat.pow_le_pow_left T.card_vert_le _
    _ ≤ (2 * n) ^ Fintype.card V := Nat.pow_le_pow_right (by omega) (card_le_univ _)

namespace Extra

variable (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H) (q : Density)

/-- **The union bound over placements** (decision E-D4): under the law `μ` with any extra family,
`μ(some completion count exceeds 2K_c/p) ≤ 2^m m² (2n)^v / 2^k`. Each completion count increases
with the input, so domination by the product law applies to it (`prior_probOf_compCount_gt`);
there are at most `2^m m²` roles (`card_roles_le`) and `(2n)^v` placements of each
(`card_placements_le`), all taken before the ones present are selected. -/
theorem negDist_probOf_not_compGood_le (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H) :
    (negDist T H hE Fc q).probOf (fun x => ¬ CompGood T H (2 * (completionConst H c / q.p)) x)
      ≤ 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 * (2 * n) ^ Fintype.card V / 2 ^ k := by
  set κ := 2 * (completionConst H c / q.p) with hκ
  have hup : ∀ r Φ, IsUpperSet {x : ι → Bool | κ < compCount T H r Φ x} := by
    intro r Φ a b hab ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact ha.trans_le (Nat.cast_le.mpr (compCount_mono r Φ hab))
  have hone : ∀ r ∈ roles H, ∀ Φ ∈ placements T H r,
      (negDist T H hE Fc q).probOf (fun x => κ < compCount T H r Φ x) ≤ (2 ^ k)⁻¹ :=
    fun r hr Φ _ => ((subCB T H hE Fc q).probOf_le_prior _ (hup r Φ)).trans
      (prior_probOf_compCount_gt hE q hn hc0 hc1 hp k hk hr Φ)
  have hrole : ∀ r ∈ roles H, (negDist T H hE Fc q).probOf
      (fun x => ∃ Φ ∈ placements T H r, κ < compCount T H r Φ x)
        ≤ (2 * n : ℝ) ^ Fintype.card V * (2 ^ k)⁻¹ := by
    intro r hr
    calc (negDist T H hE Fc q).probOf (fun x => ∃ Φ ∈ placements T H r, κ < compCount T H r Φ x)
        ≤ ∑ Φ ∈ placements T H r, (negDist T H hE Fc q).probOf
            (fun x => κ < compCount T H r Φ x) :=
          FinDist.probOf_le_sum _ _ (fun Φ x => κ < compCount T H r Φ x) fun _ h => h
      _ ≤ ∑ _Φ ∈ placements T H r, ((2 : ℝ) ^ k)⁻¹ := sum_le_sum fun Φ hΦ => hone r hr Φ hΦ
      _ = ((placements T H r).card : ℝ) * (2 ^ k)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * n : ℝ) ^ Fintype.card V * (2 ^ k)⁻¹ := by
          gcongr
          exact_mod_cast card_placements_le hn r
  have hroles : ((roles H).card : ℝ) ≤ 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 := by
    exact_mod_cast card_roles_le
  calc (negDist T H hE Fc q).probOf (fun x => ¬ CompGood T H κ x)
      ≤ ∑ r ∈ roles H, (negDist T H hE Fc q).probOf
          (fun x => ∃ Φ ∈ placements T H r, κ < compCount T H r Φ x) := by
        refine FinDist.probOf_le_sum _ _ (fun r x => ∃ Φ ∈ placements T H r,
          κ < compCount T H r Φ x) fun x hx => ?_
        simp only [CompGood, not_forall, not_le] at hx
        obtain ⟨r, hr, Φ, hΦ, h⟩ := hx
        exact ⟨r, hr, Φ, hΦ, h⟩
    _ ≤ ∑ _r ∈ roles H, (2 * n : ℝ) ^ Fintype.card V * (2 ^ k)⁻¹ := sum_le_sum hrole
    _ = ((roles H).card : ℝ) * ((2 * n : ℝ) ^ Fintype.card V * (2 ^ k)⁻¹) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2) * ((2 * n : ℝ) ^ Fintype.card V
          * (2 ^ k)⁻¹) := by gcongr
    _ = 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 * (2 * n) ^ Fintype.card V / 2 ^ k := by
        rw [div_eq_mul_inv]
        ring

end Extra

end Union

/-! ## The partners of a slot -/

section Partners

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The partners of a slot** `a` in `x`, the set `T_a(x)` of the notes: the slots `j ≠ a` such
that some critical copy contains `a` and `j` and has all its other slots present in `x`. -/
noncomputable def critPartners (x : ι → Bool) (a : ι) : Finset ι :=
  (univ.erase a).filter fun j =>
    ∃ S ∈ critCopies T H, a ∈ S ∧ j ∈ S ∧ ∀ k ∈ S, k ≠ a → k ≠ j → x k = true

/-- **The placements through `a` present in `z`**: the placements of the role `(P, e, e')` that send
`e` to `a` and whose slots are all present in `z`. -/
noncomputable def placementsAt (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (a : ι) (z : ι → Bool) :
    Finset (V → Option W) :=
  (placements T H r).filter fun Φ => Sends T Φ r.2.1 a ∧ Present (labSlots T Φ (roleRoot H r)) z

/-- **The partner constant** `K_T = 2 · 2^m m² · L_* v^v · K_c`, with `K_c = 2^{m+v} c`. -/
noncomputable def partnerConst (c : ℝ) : ℝ :=
  2 * (2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 * (Lstar H * Fintype.card V ^ Fintype.card V))
    * completionConst H c

/-- **The partner event** at level `κ`: for every input `y ≤ x` and every slot `a` such that `y`
with `a` set is legal, `|T_a(y)| ≤ κ`. Milestone E5 reads it at `y = x` and at inputs obtained
from `x` by clearing slots, as the non-product fibres of the notes require. -/
def PartnersGood (κ : ℝ) (x : ι → Bool) : Prop :=
  ∀ y ≤ x, ∀ a, Legal T H (Function.update y a true) → ((critPartners T H y a).card : ℝ) ≤ κ

noncomputable instance (κ : ℝ) : DecidablePred (PartnersGood T H κ) := fun _ => by
  unfold PartnersGood; infer_instance

variable {T H}

theorem mem_critPartners {x : ι → Bool} {a j : ι} :
    j ∈ critPartners T H x a ↔ j ≠ a ∧
      ∃ S ∈ critCopies T H, a ∈ S ∧ j ∈ S ∧ ∀ k ∈ S, k ≠ a → k ≠ j → x k = true := by
  simp [critPartners]

/-- **Through one slot, the cap bounds the placements**: if at most `L_*` critical copies through
`a` are present in `z`, a role has at most `L_* v^v` placements through `a` present in `z`. When
`R₀` is critical, the slots of such a placement form a present critical copy through `a`, and each
slot set has at most `v^v` placements; when `R₀ = {e}`, the slot set is `{a}`. -/
theorem card_placementsAt_le {r : Finset (Sym2 V) × Sym2 V × Sym2 V} (hr : r ∈ roles H) {a : ι}
    {z : ι → Bool} (hcap : critCount T H z a ≤ Lstar H) :
    (placementsAt T H r a z).card ≤ Lstar H * Fintype.card V ^ Fintype.card V := by
  classical
  obtain ⟨hPc, he, -, -⟩ := mem_roles.1 hr
  have hv1 : 1 ≤ Fintype.card V :=
    le_trans (by norm_num) (two_le_card_of_edgeFinset_nonempty ⟨r.2.1, hPc.1 he⟩)
  set R := roleRoot H r with hR
  set 𝒮 := (placementsAt T H r a z).image fun Φ => labSlots T Φ R with h𝒮
  have hmem : ∀ Φ ∈ placementsAt T H r a z,
      IsLab T R Φ ∧ Sends T Φ r.2.1 a ∧ Present (labSlots T Φ R) z := by
    intro Φ hΦ
    obtain ⟨hΦp, h⟩ := mem_filter.1 hΦ
    exact ⟨mem_placements.1 hΦp, h⟩
  -- at most `L_*` slot sets
  have h𝒮card : 𝒮.card ≤ Lstar H := by
    rcases critical_rootSet_or (H := H) r.1 r.2.1 r.2.2 with hc | hsing
    · refine (card_le_card fun S hS => ?_).trans hcap
      obtain ⟨Φ, hΦ, rfl⟩ := mem_image.1 hS
      obtain ⟨hl, hs, hpr⟩ := hmem Φ hΦ
      refine mem_filter.2 ⟨mem_critCopiesAt.2 ⟨mem_critCopies.2 ⟨R, hc, ?_⟩, ?_⟩, hpr⟩
      · exact (mem_slotCopies_edgeGraph_iff (not_isDiag_of_subset hc.1)).2 ⟨Φ, hl, rfl⟩
      · exact mem_labSlots.2 ⟨r.2.1, mem_rootSet _ _ _, hs⟩
    · refine (card_le_card (t := {{a}}) fun S hS => ?_).trans (by simpa using one_le_Lstar)
      obtain ⟨Φ, hΦ, rfl⟩ := mem_image.1 hS
      obtain ⟨-, hs, -⟩ := hmem Φ hΦ
      rw [mem_singleton]
      ext k
      rw [mem_labSlots, mem_singleton, show R = {r.2.1} from hsing]
      simp only [mem_singleton, exists_eq_left]
      exact ⟨fun h => h.slot_unique hs, fun h => h ▸ hs⟩
  -- at most `v^v` placements with one slot set
  have hfib : ∀ S ∈ 𝒮, ((placementsAt T H r a z).filter fun Φ => labSlots T Φ R = S).card
      ≤ Fintype.card V ^ Fintype.card V := by
    intro S hS
    obtain ⟨Φ₀, -, rfl⟩ := mem_image.1 hS
    set B : V → Finset (Option W) := fun u =>
      if u ∈ support R then (T.verts (labSlots T Φ₀ R)).image some else {none} with hB
    have hsub : ((placementsAt T H r a z).filter fun Φ => labSlots T Φ R = labSlots T Φ₀ R)
        ⊆ Fintype.piFinset B := by
      intro Φ hΦ
      obtain ⟨hΦa, hΦS⟩ := mem_filter.1 hΦ
      obtain ⟨hl, -, -⟩ := hmem Φ hΦa
      rw [Fintype.mem_piFinset]
      intro u
      simp only [hB]
      split_ifs with hu
      · obtain ⟨g, hg, hug⟩ := mem_support_iff.1 hu
        obtain ⟨k, hk⟩ := hl.2.2 g hg
        obtain ⟨w, hw, hΦu⟩ := hk.exists_of_mem hug
        rw [hΦu, ← hΦS]
        exact mem_image_of_mem _ (T.mem_verts.2 ⟨k, mem_labSlots.2 ⟨g, hg, hk⟩, hw⟩)
      · rw [(hl.1 u).2 hu, mem_singleton]
    calc _ ≤ (Fintype.piFinset B).card := card_le_card hsub
      _ = ∏ u, (B u).card := Fintype.card_piFinset B
      _ ≤ ∏ u, (if u ∈ support R then Fintype.card V else 1) := by
          refine prod_le_prod fun u _ => ?_
          simp only [hB]
          split_ifs
          · exact card_image_le.trans (card_verts_labSlots_le Φ₀ R)
          · exact (card_singleton _).le
      _ = Fintype.card V ^ (support R).card := by rw [prod_ite_mem, univ_inter, prod_const]
      _ ≤ Fintype.card V ^ Fintype.card V := Nat.pow_le_pow_right hv1 (card_le_univ _)
  calc (placementsAt T H r a z).card ≤ Fintype.card V ^ Fintype.card V * 𝒮.card :=
        card_le_mul_card_image _ _ hfib
    _ ≤ Fintype.card V ^ Fintype.card V * Lstar H := Nat.mul_le_mul_left _ h𝒮card
    _ = Lstar H * Fintype.card V ^ Fintype.card V := Nat.mul_comm _ _

/-- The completions of a placement that complete a partner: the slots `k` to which some completion
whose required slots are present in `y` sends `e'`. -/
private noncomputable def partnersVia (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (Φ : V → Option W)
    (y : ι → Bool) : Finset ι :=
  univ.filter fun k => ∃ F ∈ completions T H r Φ, Present (compReq T H r F) y ∧ Sends T F r.2.2 k

/-- Each completion completes at most one partner. -/
private lemma card_partnersVia_le (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (Φ : V → Option W)
    (y : ι → Bool) : (partnersVia (T := T) (H := H) r Φ y).card ≤ compCount T H r Φ y := by
  refine card_le_card_of_forall_subsingleton (fun k F => Sends T F r.2.2 k) (fun k hk => ?_)
    fun F _ k₁ hk₁ k₂ hk₂ => hk₁.2.slot_unique hk₂.2 |>.symm.symm
  obtain ⟨F, hF, hpr, hs⟩ := (mem_filter.1 hk).2
  exact ⟨F, mem_filter.2 ⟨hF, hpr⟩, hs⟩

/-- **Every partner is completed through a placement present at `a`**: if `j ∈ T_a(y)`, some
critical copy `S ∋ a, j` has its other slots present in `y`; its labelling gives a role
`(P, e, e')`, the restriction `Φ` to `R₀` is a placement through `a` present in `y + a`, and the
labelling itself is a completion of `Φ` with its required slots present in `y` that sends `e'` to
`j`. -/
private lemma critPartners_subset (y : ι → Bool) (a : ι) :
    critPartners T H y a ⊆ (roles H).biUnion fun r =>
      (placementsAt T H r a (Function.update y a true)).biUnion fun Φ =>
        partnersVia (T := T) (H := H) r Φ y := by
  intro j hj
  obtain ⟨hja, S, hS, haS, hjS, hrest⟩ := mem_critPartners.1 hj
  obtain ⟨P, hPc, hSP⟩ := mem_critCopies.1 hS
  obtain ⟨F, hF, rfl⟩ := (mem_slotCopies_edgeGraph_iff (not_isDiag_of_subset hPc.1)).1 hSP
  obtain ⟨e, he, hea⟩ := mem_labSlots.1 haS
  obtain ⟨e', he', hej⟩ := mem_labSlots.1 hjS
  have hne : e ≠ e' := fun h => hja (hej.slot_unique (h ▸ hea))
  have hr : (P, e, e') ∈ roles H := mem_roles.2 ⟨hPc, he, he', hne⟩
  set R := rootSet H P e e' with hR
  have hRP : R ⊆ P := rootSet_subset he
  have heR : e ∈ R := mem_rootSet P e e'
  have he'R : e' ∉ R := notMem_rootSet hne
  -- a slot of the copy other than `a` and `j` is present in `y`
  have hy : ∀ g ∈ P, ∀ k, Sends T F g k → g ≠ e → g ≠ e' → y k = true := by
    intro g hg k hk hge hge'
    refine hrest k (mem_labSlots.2 ⟨g, hg, hk⟩) (fun hka => ?_) fun hkj => ?_
    · exact hge (hF.edge_unique hg he hk (hka ▸ hea))
    · exact hge' (hF.edge_unique hg he' hk (hkj ▸ hej))
  refine mem_biUnion.2 ⟨(P, e, e'), hr, mem_biUnion.2 ⟨restrictLab R F, ?_, ?_⟩⟩
  · refine mem_filter.2 ⟨mem_placements.2 (hF.restrictLab hRP), (sends_restrictLab_iff heR).2 hea,
      fun k hk => ?_⟩
    rw [labSlots_restrictLab F subset_rfl] at hk
    obtain ⟨g, hg, hgk⟩ := mem_labSlots.1 hk
    by_cases hka : k = a
    · rw [hka, Function.update_self]
    · rw [Function.update_of_ne hka]
      refine hy g (hRP hg) k hgk (fun hge => hka ?_) fun hge' => he'R (hge' ▸ hg)
      exact hgk.slot_unique (hge ▸ hea)
  · refine mem_filter.2 ⟨mem_univ _, F, mem_completions.2 ⟨hF, fun u hu =>
      (restrictLab_of_mem hu).symm⟩, fun k hk => ?_, hej⟩
    obtain ⟨g, hg, hgk⟩ := mem_labSlots.1 hk
    obtain ⟨hgP, hgn⟩ := mem_sdiff.1 hg
    refine hy g hgP k hgk (fun hge => hgn (mem_insert_of_mem (by rw [hge]; exact heR)))
      fun hge' => hgn (by rw [hge']; exact mem_insert_self _ _)

/-- **The partner bound on the completion event**: if every completion count is at most `κ ≥ 0` in
`x`, then for every `y ≤ x` and every slot `a` through which at most `L_*` critical copies are
present in `y + a`, `|T_a(y)| ≤ |roles| · L_* v^v · κ`. -/
theorem card_critPartners_le_of_compGood {κ : ℝ} (hκ : 0 ≤ κ) {x y : ι → Bool}
    (hx : CompGood T H κ x) (hyx : y ≤ x) {a : ι}
    (hcap : critCount T H (Function.update y a true) a ≤ Lstar H) :
    ((critPartners T H y a).card : ℝ)
      ≤ (roles H).card * (Lstar H * Fintype.card V ^ Fintype.card V) * κ := by
  have h1 := card_le_card (critPartners_subset (T := T) (H := H) y a)
  have h2 : ∀ r ∈ roles H, ∀ Φ ∈ placementsAt T H r a (Function.update y a true),
      ((partnersVia (T := T) (H := H) r Φ y).card : ℝ) ≤ κ := by
    intro r hr Φ hΦ
    calc ((partnersVia (T := T) (H := H) r Φ y).card : ℝ) ≤ compCount T H r Φ y := by
          exact_mod_cast card_partnersVia_le r Φ y
      _ ≤ compCount T H r Φ x := by exact_mod_cast compCount_mono r Φ hyx
      _ ≤ κ := hx r hr Φ (mem_filter.1 hΦ).1
  calc ((critPartners T H y a).card : ℝ)
      ≤ (((roles H).biUnion fun r => (placementsAt T H r a (Function.update y a true)).biUnion
          fun Φ => partnersVia (T := T) (H := H) r Φ y).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ r ∈ roles H, ∑ Φ ∈ placementsAt T H r a (Function.update y a true),
          ((partnersVia (T := T) (H := H) r Φ y).card : ℝ) := by
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        push_cast
        exact sum_le_sum fun r _ => by exact_mod_cast card_biUnion_le
    _ ≤ ∑ r ∈ roles H, ∑ _Φ ∈ placementsAt T H r a (Function.update y a true), κ :=
        sum_le_sum fun r hr => sum_le_sum fun Φ hΦ => h2 r hr Φ hΦ
    _ = ∑ r ∈ roles H, ((placementsAt T H r a (Function.update y a true)).card : ℝ) * κ := by
        simp_rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ _r ∈ roles H, ((Lstar H * Fintype.card V ^ Fintype.card V : ℕ) : ℝ) * κ := by
        refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ hκ
        exact_mod_cast card_placementsAt_le hr hcap
    _ = (roles H).card * (Lstar H * Fintype.card V ^ Fintype.card V) * κ := by
        rw [sum_const, nsmul_eq_mul]
        push_cast
        ring

/-- **The completion event gives the partner event**: at level `κ = 2K_c/p`, `|T_a(y)| ≤ K_T/p`
for every `y ≤ x` and every `a` with `y + a` legal (which caps the critical copies through `a`). -/
theorem partnersGood_of_compGood {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) {x : ι → Bool}
    (hx : CompGood T H (2 * (completionConst H c / p)) x) :
    PartnersGood T H (partnerConst H c / p) x := by
  intro y hyx a hleg
  have hκ : 0 ≤ 2 * (completionConst H c / p) := by
    unfold completionConst
    positivity
  refine (card_critPartners_le_of_compGood hκ hx hyx (hleg.2 a)).trans ?_
  have hroles : ((roles H).card : ℝ) ≤ 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 := by
    exact_mod_cast card_roles_le
  calc ((roles H).card : ℝ) * (Lstar H * Fintype.card V ^ Fintype.card V)
        * (2 * (completionConst H c / p))
      ≤ (2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2)
          * (Lstar H * Fintype.card V ^ Fintype.card V) * (2 * (completionConst H c / p)) := by
        gcongr
    _ = partnerConst H c / p := by
        rw [partnerConst]
        ring

end Partners

/-! ## The partner tail -/

namespace Extra

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The partner tail** (the claim of the notes, "Control partial copies through one edge"):
under the law `μ` with any extra family, in particular at the cap witnesses, with probability at
least `1 − 2^m m² (2n)^v / 2^k` every input `y ≤ x` and every slot `a` with `y + a` legal have
`|T_a(y)| ≤ K_T/p`, when `n ≥ 1`, `0 ≤ c ≤ 1`, `p ≤ c n^{−θ_P}` and `(vk)^v ≤ n^γ`,
`γ = criticalGap H`. -/
theorem negDist_probOf_not_partnersGood_le (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H) :
    (negDist T H hE Fc q).probOf (fun x => ¬ PartnersGood T H (partnerConst H c / q.p) x)
      ≤ 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 * (2 * n) ^ Fintype.card V / 2 ^ k := by
  refine le_trans ?_ (negDist_probOf_not_compGood_le hE Fc q hn hc0 hc1 hp k hk)
  refine sum_le_sum fun x _ => ?_
  by_cases hx : PartnersGood T H (partnerConst H c / q.p) x
  · rw [ite_eq_right (not_not.2 hx)]
    split_ifs
    exacts [(negDist T H hE Fc q).mass_nonneg x, le_rfl]
  · have hx' : ¬ CompGood T H (2 * (completionConst H c / q.p)) x :=
      fun h => hx (partnersGood_of_compGood hc0 q.pos h)
    rw [ite_eq_left hx, ite_eq_left hx']

/-- **The partner tail with failure probability `O(n^{−(A+3)})`** (decision E-D4): with
`k = (A + v + 3)⌈log₂ n⌉` moments (`momentOrder (A + v) n`), the failure probability is at most
`2^{m+v} m² / n^{A+3}`; the moment threshold `(vk)^v ≤ n^γ` holds for large `n` at fixed `A`. -/
theorem negDist_probOf_not_partnersGood_le_pow (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) :
    (negDist T H hE Fc q).probOf (fun x => ¬ PartnersGood T H (partnerConst H c / q.p) x)
      ≤ 2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3) := by
  refine (negDist_probOf_not_partnersGood_le hE Fc q hn hc0 hc1 hp _ hk).trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set v := Fintype.card V
  have hpow : (n : ℝ) ^ (A + v + 3) ≤ 2 ^ momentOrder (A + v) n := by
    have h' : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
    calc (n : ℝ) ^ (A + v + 3) ≤ (2 ^ Nat.clog 2 n) ^ (A + v + 3) := pow_le_pow_left₀ hn0.le h' _
      _ = 2 ^ momentOrder (A + v) n := by rw [← pow_mul, momentOrder, mul_comm]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (2 : ℝ) ^ H.edgeFinset.card * (H.edgeFinset.card : ℝ) ^ 2 * (2 * (n : ℝ)) ^ v
        * (n : ℝ) ^ (A + 3)
      = (2 : ℝ) ^ (H.edgeFinset.card + v) * (H.edgeFinset.card : ℝ) ^ 2
          * (n : ℝ) ^ (A + v + 3) := by
        rw [mul_pow, pow_add, show A + v + 3 = v + (A + 3) by ring, pow_add]
        ring
    _ ≤ (2 : ℝ) ^ (H.edgeFinset.card + v) * (H.edgeFinset.card : ℝ) ^ 2
          * 2 ^ momentOrder (A + v) n := by
        gcongr

end Extra

/-- **The partner tail at the critical density, for the law conditioned on legality**
(`Fc = capFamily T H`, milestone E1b): under `μ = Extra.negDist T H hE (capFamily T H) q`, with
probability at least `1 − 2^{m+v} m² / n^{A+3}`, every `y ≤ x` and every slot `a` with `y + a` legal
have `|T_a(y)| ≤ K_T/p`. -/
theorem negDist_capFamily_probOf_not_partnersGood_le_pow {T : Host ι W n} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) :
    (Extra.negDist T H hE (capFamily T H) q).probOf
        (fun x => ¬ PartnersGood T H (partnerConst H c / q.p) x)
      ≤ 2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3) :=
  Extra.negDist_probOf_not_partnersGood_le_pow hE (capFamily T H) q hn hc0 hc1 hp A hk

end QuantumQueryProblems.FourCycle.Subgraph
