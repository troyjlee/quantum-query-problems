import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Search
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.RandomHost
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Bicliques
import QuantumQueryProblems.FourCycle.Subgraph.Transport

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option synthInstance.maxSize 1600

/-!
# The lower bound for high-girth patterns

Items 2 and 3 of G2 (`four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, section 7) and
`high-girth-certificates.tex`, pp. 1–3.

## Low sets and crossings

On the square host the slots are the pairs `Fin n × Fin n`, and a set of slots is a matching
when no two of its slots share a left or a right vertex (`IsMatching`). The **low sets** of a
certificate `C` are its subsets with no matching of `h` edges (`lowSets h C`). They form
nonempty downward-closed families, and every low set has at most `d = (h − 1)Δ` edges when every
vertex meets at most `Δ` slots of `C` (`lowFamilies_lowSets`, by König's theorem
`card_le_of_forall_matching_lt`); a copy of `H` meets at most `Δ` slots at each vertex when the
degrees of `H` are at most `Δ` (`card_star_copy_le`). A certificate crossing at `j` (low on `S`,
high on `S ∪ {j}`) contains a matching of `h` edges through `j` whose other `h − 1` edges lie in
`S` (`card_crossing_le`), so at most `δ binom(|S|, h−1)` certificates cross when every matching of
`h` edges lies in at most `δ` certificates.

## The bound

`girth_square_lower`: for every `ξ > 0` there are `c > 0` and `n₀` such that every XOR decider
for the promised square instance (at most one copy, `PromisedCopies H n n`) with error `1/3`
makes at least `c n^{γ − ξ}` queries for `n ≥ n₀`, `γ = girthExpo H h Δ B`. The proof:

* fix a good host `g` (`eventually_exists_goodHost` with `ξ₁ = (h + 1) ξ'/2`,
  `ξ' = min ξ γ`): the certificates `F = F(g)` are the copies present in `g`, with
  `|F| ≥ n^B / K₁`, at most `δ = n^{ξ₁}` certificates through each matching of `h` edges, and
  overlap sum at most `1/8` at `p̃ = K₁^{1/m} n^{−B/m}`;
* `p = |F|^{−1/m} ≤ p̃` has `|F| p^m = 1` and `W(F, p) ≤ W(F, p̃) ≤ 1/8`;
* some thinning `y` keeps exactly one certificate one with probability at least `1/8`
  (`exists_mask_unique`), and the masked edge finder at `s = g ∧ y` then succeeds on average
  with probability at least `σ₀ = (9/4)·4^{−v}/8` (`le_avgXorSuccessProb_edgeFinder`) after
  `192(v + 2)t + v²` XOR queries;
* the search theorem `certificate_search_lower` (G1) with `q = m`, `d = (h − 1)Δ` gives
  `192(v + 2)t + v² ≥ c₁ (δ p^{m − d + (h−1)/2})^{−1/(h+1)} ≥ c₁ c₃ n^{γ − ξ'/2}`, since
  `γ = B(m − d + (h − 1)/2)/(m(h + 1))` (`girthExpo_eq`).

The constants `c₁`, `p₀` of G1 are chosen before `n`; the host, the thinning and `p` depend on
`n`. `girth_bipLowerBound` is the bound with a public bipartition on `N` vertices
(`BipLowerBound`, by `BipLowerBound.of_square` with `n = ⌊N/2⌋ ≥ N/3`), and the derived forms
(value oracle, without the promise, detection) follow from the `BipLowerBound` API.

## Bicliques

`biclique_bipLowerBound` is the bound for `K_{r,s}`, `1 ≤ h < r ≤ s`, at
`B = r + s − α r s`, `α = (r + s − 2h)/(rs − h²)`, `Δ = s` (`girthHyp_biclique`);
`biclique_self_bipLowerBound` is the balanced case, with the exponent of GZ Theorem 5.4, and
`biclique_K100_7_bipLowerBound` is `r = 100`, `h = 7`, exponent `65821/42800 − ξ`.

## Departures from the plan

* The plan's finder by capped binary splitting (a polylogarithmic factor) is replaced by the
  masked finder of the subgraph track (`Subgraph.Finder`), a constant factor
  (`Certificates.Uniqueness`).
* `δ = n^{ξ₁}` with a fixed number `k` of moments replaces `δ = (log n)^{v+2}` with
  `z = ⌈log n⌉` moments: the slack `ξ > 0` absorbs it (`Certificates.RandomHost`).
* `h ≥ 1` suffices (the plan has `h ≥ 2`), `Δ` is any bound on the degrees, and neither
  connectedness, `2h ≤ v` nor `B < v` is used (`GirthHyp`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open QuantumQueryComplexity Finset

/-! ## Degrees in copies -/

section Degrees

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {Δ : ℕ}

/-- **A copy meets at most `Δ` slots at a vertex** when the degrees of `H` are at most `Δ`. -/
theorem card_star_copy_le (T : Host ι W n) (hΔ : ∀ u, H.degree u ≤ Δ) {C : Finset ι}
    (hC : C ∈ T.slotCopies H) (w : W) : (C.filter fun i => w ∈ T.ends i).card ≤ Δ := by
  obtain ⟨f, -, rfl⟩ := Host.mem_slotCopies.1 hC
  by_cases hw : ∃ u, f u = w
  · obtain ⟨u, rfl⟩ := hw
    calc ((T.pull (copyOf H f)).filter fun i => f u ∈ T.ends i).card
        ≤ ((H.incidenceFinset u).image (Sym2.map f)).card := by
          refine card_le_card_of_injOn T.ends (fun i hi => ?_) T.ends_injective.injOn
          rw [mem_coe, mem_filter] at hi
          obtain ⟨e', he', hmap⟩ := mem_copyOf.1 (T.mem_pull.1 hi.1)
          rw [mem_coe, mem_image]
          refine ⟨e', SimpleGraph.mem_incidenceFinset.2 ⟨he', ?_⟩, hmap⟩
          have h2 := hi.2
          rw [← hmap] at h2
          obtain ⟨u', hu', hfu⟩ := Sym2.mem_map.1 h2
          rwa [f.injective hfu] at hu'
      _ ≤ (H.incidenceFinset u).card := card_image_le
      _ = H.degree u := H.card_incidenceFinset_eq_degree u
      _ ≤ Δ := hΔ u
  · have h0 : ((T.pull (copyOf H f)).filter fun i => w ∈ T.ends i) = ∅ := by
      rw [filter_eq_empty_iff]
      intro i hi hwi
      obtain ⟨e', -, hmap⟩ := mem_copyOf.1 (T.mem_pull.1 hi)
      rw [← hmap] at hwi
      obtain ⟨u, -, hu⟩ := Sym2.mem_map.1 hwi
      exact hw ⟨u, hu⟩
    rw [h0, card_empty]
    exact Nat.zero_le _

/-- On the square host, a copy has at most `Δ` slots at each left vertex. -/
theorem card_filter_fst_le (hΔ : ∀ u, H.degree u ≤ Δ) {C : Finset (Fin n × Fin n)}
    (hC : C ∈ (Host.square n).slotCopies H) (a : Fin n) :
    (C.filter fun e => e.1 = a).card ≤ Δ := by
  refine le_trans (card_le_card fun i hi => ?_) (card_star_copy_le _ hΔ hC (Sum.inl a))
  rw [mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  rw [Host.square_ends, crossEdge, ← hi.2]
  exact Sym2.mem_mk_left _ _

/-- On the square host, a copy has at most `Δ` slots at each right vertex. -/
theorem card_filter_snd_le (hΔ : ∀ u, H.degree u ≤ Δ) {C : Finset (Fin n × Fin n)}
    (hC : C ∈ (Host.square n).slotCopies H) (b : Fin n) :
    (C.filter fun e => e.2 = b).card ≤ Δ := by
  refine le_trans (card_le_card fun i hi => ?_) (card_star_copy_le _ hΔ hC (Sum.inr b))
  rw [mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  rw [Host.square_ends, crossEdge, ← hi.2]
  exact Sym2.mem_mk_right _ _

end Degrees

/-! ## Low sets and crossings -/

section Low

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- **The low sets** of a certificate `C`: its subsets with no matching of `h` edges. -/
noncomputable def lowSets (h : ℕ) (C : Finset (α × β)) : Finset (Finset (α × β)) :=
  C.powerset.filter fun A => ∀ M ∈ A.powerset, IsMatching M → M.card < h

theorem mem_lowSets {h : ℕ} {C A : Finset (α × β)} :
    A ∈ lowSets h C ↔ A ⊆ C ∧ ∀ M ⊆ A, IsMatching M → M.card < h := by
  simp only [lowSets, mem_filter, mem_powerset]

/-- **The low sets form low families with `d = (h − 1)Δ`** when every certificate has at most
`Δ` slots at each vertex: a low set has no matching of `h` edges, so König's theorem bounds it
by `(h − 1)Δ` slots. -/
theorem lowFamilies_lowSets (F : Finset (Finset (α × β))) {h Δ : ℕ} (hh : 1 ≤ h)
    (h₁ : ∀ C ∈ F, ∀ a, (C.filter fun e => e.1 = a).card ≤ Δ)
    (h₂ : ∀ C ∈ F, ∀ b, (C.filter fun e => e.2 = b).card ≤ Δ) :
    LowFamilies F (lowSets h) ((h - 1) * Δ) where
  nonempty C _ := ⟨∅, mem_lowSets.2 ⟨empty_subset _, fun M hM _ => by
    rw [subset_empty.1 hM, card_empty]
    omega⟩⟩
  down C _ A hA A' hA' := mem_lowSets.2 ⟨hA'.trans (mem_lowSets.1 hA).1,
    fun M hM => (mem_lowSets.1 hA).2 M (hM.trans hA')⟩
  card_le C hC A hA := card_le_of_forall_matching_lt A (mem_lowSets.1 hA).2
    (fun a => (card_le_card (filter_subset_filter _ (mem_lowSets.1 hA).1)).trans (h₁ C hC a))
    (fun b => (card_le_card (filter_subset_filter _ (mem_lowSets.1 hA).1)).trans (h₂ C hC b))

/-- **The crossing bound**: if every matching of `h` edges lies in at most `δ` certificates,
then for `j ∉ S` at most `δ binom(|S|, h−1)` certificates cross at `j`. A crossing certificate
contains a matching of `h` edges through `j` whose other `h − 1` edges lie in `S`. -/
theorem card_crossing_le (F : Finset (Finset (α × β))) {h : ℕ} (hh : 1 ≤ h) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hF : ∀ M : Finset (α × β), M.card = h → IsMatching M →
      ((F.filter fun C => M ⊆ C).card : ℝ) ≤ δ)
    (j : α × β) (S : Finset (α × β)) (hj : j ∉ S) :
    ((crossing F (lowSets h) j S).card : ℝ) ≤ δ * (S.card.choose (h - 1)) := by
  set G : Finset (α × β) → Finset (Finset (α × β)) := fun T₀ =>
    F.filter fun C => insert j T₀ ⊆ C ∧ IsMatching (insert j T₀) with hG
  have hsub : crossing F (lowSets h) j S ⊆ (S.powersetCard (h - 1)).biUnion G := by
    intro C hC
    rw [crossing, mem_filter] at hC
    obtain ⟨hCF, hlow, hhigh⟩ := hC
    rw [mem_lowSets] at hlow hhigh
    have hex : ∃ M ⊆ insert j S ∩ C, IsMatching M ∧ h ≤ M.card := by
      by_contra hno
      simp only [not_exists, not_and, not_le] at hno
      exact hhigh ⟨inter_subset_right, hno⟩
    obtain ⟨M, hMsub, hMm, hMh⟩ := hex
    have hjM : j ∈ M := by
      by_contra hjM
      have hMS : M ⊆ S ∩ C := fun i hi => by
        have hi' := mem_inter.1 (hMsub hi)
        rcases mem_insert.1 hi'.1 with h' | h'
        · exact absurd (h' ▸ hi) hjM
        · exact mem_inter.2 ⟨h', hi'.2⟩
      exact absurd (hlow.2 M hMS hMm) (not_lt.2 hMh)
    have hcard : h - 1 ≤ (M.erase j).card := by
      rw [card_erase_of_mem hjM]
      omega
    obtain ⟨T₀, hT₀, hT₀c⟩ := exists_subset_card_eq hcard
    have hT₀S : T₀ ⊆ S := fun i hi => by
      have hiM := mem_erase.1 (hT₀ hi)
      rcases mem_insert.1 (mem_inter.1 (hMsub hiM.2)).1 with h' | h'
      · exact absurd h' hiM.1
      · exact h'
    have hins : insert j T₀ ⊆ M := insert_subset hjM (hT₀.trans (erase_subset _ _))
    exact mem_biUnion.2 ⟨T₀, mem_powersetCard.2 ⟨hT₀S, hT₀c⟩,
      mem_filter.2 ⟨hCF, hins.trans (hMsub.trans inter_subset_right), hMm.subset hins⟩⟩
  have hper : ∀ T₀ ∈ S.powersetCard (h - 1), ((G T₀).card : ℝ) ≤ δ := by
    intro T₀ hT₀
    rw [mem_powersetCard] at hT₀
    by_cases hm : IsMatching (insert j T₀)
    · have hjT : j ∉ T₀ := fun h' => hj (hT₀.1 h')
      refine le_trans ?_ (hF (insert j T₀) (by rw [card_insert_of_notMem hjT, hT₀.2]; omega) hm)
      have hsubG : G T₀ ⊆ F.filter fun C => insert j T₀ ⊆ C := fun C hC => by
        rw [hG, mem_filter] at hC
        exact mem_filter.2 ⟨hC.1, hC.2.1⟩
      exact_mod_cast card_le_card hsubG
    · have h0 : G T₀ = ∅ := filter_eq_empty_iff.2 fun C _ hC => hm hC.2
      rw [h0, card_empty, Nat.cast_zero]
      exact hδ
  calc ((crossing F (lowSets h) j S).card : ℝ)
      ≤ (((S.powersetCard (h - 1)).biUnion G).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ T₀ ∈ S.powersetCard (h - 1), ((G T₀).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _T₀ ∈ S.powersetCard (h - 1), δ := sum_le_sum hper
    _ = δ * (S.card.choose (h - 1)) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

end Low

/-! ## The bound -/

section Bound

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {h Δ : ℕ} {B : ℝ}

/-- `p̃ = (n^B / K₁)^{−1/m}`. -/
theorem thinDensity_eq {n : ℕ} (hn : 0 < n) :
    thinDensity H B n = ((n : ℝ) ^ B / copyConst V) ^ (-(H.edgeFinset.card : ℝ)⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.div_rpow (Real.rpow_nonneg hn'.le _) copyConst_pos.le, ← Real.rpow_mul hn'.le,
    Real.rpow_neg copyConst_pos.le, div_inv_eq_mul, thinDensity, mul_comm]
  congr 2
  ring

/-- `(n^{ξ₁} (K^{1/m} n^{−B/m})^e)^{−1/k} = K^{−e/(mk)} n^{(Be/m − ξ₁)/k}`. -/
theorem rpow_bound_eq {K n : ℝ} (hK : 0 < K) (hn : 0 < n) (m e ξ₁ B k : ℝ) :
    (n ^ ξ₁ * (K ^ m⁻¹ * n ^ (-(B / m))) ^ e) ^ (-1 / k)
      = K ^ (-(m⁻¹ * e / k)) * n ^ ((B / m * e - ξ₁) / k) := by
  have h1 : (K ^ m⁻¹ * n ^ (-(B / m))) ^ e = K ^ (m⁻¹ * e) * n ^ (-(B / m) * e) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hn.le _),
      ← Real.rpow_mul hK.le, ← Real.rpow_mul hn.le]
  rw [h1, mul_left_comm, ← Real.rpow_add hn,
    Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hn.le _),
    ← Real.rpow_mul hK.le, ← Real.rpow_mul hn.le]
  congr 1 <;> (congr 1; ring)

theorem present_and {ι : Type} {C : Finset ι} {g y : ι → Bool} :
    Present C (fun i => g i && y i) ↔ Present C g ∧ Present C y := by
  simp only [Present, Bool.and_eq_true]
  constructor
  · intro hC
    exact ⟨fun i hi => (hC i hi).1, fun i hi => (hC i hi).2⟩
  · rintro ⟨h1, h2⟩ i hi
    exact ⟨h1 i hi, h2 i hi⟩

theorem overlapSum_mono {ι : Type} [DecidableEq ι] (F : Finset (Finset ι)) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) : overlapSum F p ≤ overlapSum F q :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => pow_le_pow_left₀ hp hpq _

/-- **The lower bound on the promised square instance**: for every `ξ > 0` there are `c > 0`
and `n₀` such that for `n ≥ n₀` every XOR decider for `PromisedCopies H n n` (the bipartite
graphs on `Fin n ⊕ Fin n` with at most one copy of `H`) with error at most `1/3` makes at least
`c n^{γ − ξ}` queries, `γ = girthExpo H h Δ B`. -/
theorem girth_square_lower (hH : GirthHyp H h Δ B) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {X : Type} [Fintype X] [DecidableEq X]
      (A : QAlg (Fin n × Fin n) Bool Bool X) (t : ℕ),
      XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
        (fun x => answer H (bipGraph x.1)) (1 / 3) →
      c * (n : ℝ) ^ (girthExpo H h Δ B - ξ) ≤ t := by
  have hm0 : 0 < H.edgeFinset.card := hH.card_edgeFinset_pos
  have hmR : (0 : ℝ) < H.edgeFinset.card := by exact_mod_cast hm0
  have hγ : 0 < girthExpo H h Δ B := hH.girthExpo_pos
  set γ := girthExpo H h Δ B with hγdef
  set ξ' := min ξ γ with hξ'def
  have hξ' : 0 < ξ' := lt_min hξ hγ
  have hξ'ξ : ξ' ≤ ξ := min_le_left _ _
  have hξ'γ : ξ' ≤ γ := min_le_right _ _
  set ξ₁ : ℝ := ((h : ℝ) + 1) * ξ' / 2 with hξ₁
  have hξ₁0 : 0 < ξ₁ := by positivity
  set σ₀ : ℝ := 9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V / 8 with hσ₀
  obtain ⟨c₁, hc₁, p₀, hp₀, HG1⟩ :=
    certificate_search_lower H.edgeFinset.card ((h - 1) * Δ) h hH.low_lt hH.one_le σ₀
      (by positivity)
  set e₀ : ℝ := (H.edgeFinset.card : ℝ) - (((h - 1) * Δ : ℕ) : ℝ) + ((h : ℝ) - 1) / 2 with he₀
  have hd : (((h - 1) * Δ : ℕ) : ℝ) = ((h : ℝ) - 1) * Δ := by
    rw [Nat.cast_mul, Nat.cast_sub hH.one_le, Nat.cast_one]
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hH.one_le
  have he₀0 : 0 < e₀ := by
    have : (((h - 1) * Δ : ℕ) : ℝ) < H.edgeFinset.card := by exact_mod_cast hH.low_lt
    rw [he₀]
    linarith
  have hγe : γ = B / H.edgeFinset.card * e₀ / ((h : ℝ) + 1) := by
    rw [hγdef, girthExpo_eq h Δ B hm0.ne', he₀, hd]
    field_simp
  set c₃ : ℝ := copyConst V ^ (-((H.edgeFinset.card : ℝ)⁻¹ * e₀ / ((h : ℝ) + 1))) with hc₃
  have hc₃0 : 0 < c₃ := Real.rpow_pos_of_pos copyConst_pos _
  have hc₁₃ : 0 < c₁ * c₃ := mul_pos hc₁ hc₃0
  refine ⟨c₁ * c₃ / (384 * ((Fintype.card V : ℝ) + 2)), by positivity, ?_⟩
  -- the conditions on `n`
  have hthin : Filter.Tendsto (fun n : ℕ => thinDensity H B n) Filter.atTop (nhds 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (div_pos hH.B_pos hmR)).comp
      tendsto_natCast_atTop_atTop).const_mul (copyConst V ^ ((H.edgeFinset.card : ℝ)⁻¹))
    rw [mul_zero] at h0
    exact h0
  have hgrow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (γ - ξ' / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
    ((eventually_exists_goodHost hH hξ₁0).and
      ((hthin.eventually (gt_mem_nhds one_pos)).and
        ((hthin.eventually (gt_mem_nhds hp₀)).and
          ((hgrow.eventually_ge_atTop (2 * (Fintype.card V : ℝ) ^ 2 / (c₁ * c₃))).and
            (Filter.eventually_ge_atTop 1)))))
  refine ⟨n₀, fun n hn X _ _ A t hA => ?_⟩
  obtain ⟨⟨g, hg1, hg2, hg3⟩, hp1, hpp₀, hgr, hn1⟩ := hn₀ n hn
  have hn0 : 0 < n := hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set T := Host.square n
  set F := presentCopies T H g with hFdef
  -- the density
  have hFpos : (0 : ℝ) < F.card :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hn' _) copyConst_pos) hg1
  set p : ℝ := (F.card : ℝ) ^ (-(H.edgeFinset.card : ℝ)⁻¹) with hpdef
  have hp0 : 0 < p := Real.rpow_pos_of_pos hFpos _
  have hpp : p ≤ thinDensity H B n := by
    rw [thinDensity_eq hn0]
    exact Real.rpow_le_rpow_of_nonpos (div_pos (Real.rpow_pos_of_pos hn' _) copyConst_pos) hg1
      (neg_nonpos.2 (inv_nonneg.2 hmR.le))
  have hp1' : p < 1 := hpp.trans_lt hp1
  have hFp : (F.card : ℝ) * p ^ H.edgeFinset.card = 1 := by
    rw [hpdef, ← Real.rpow_natCast, ← Real.rpow_mul hFpos.le, neg_mul, inv_mul_cancel₀ hmR.ne',
      Real.rpow_neg_one, mul_inv_cancel₀ hFpos.ne']
  have hFq : ∀ C ∈ F, C.card = H.edgeFinset.card := fun C hC =>
    Host.card_of_mem_slotCopies (mem_filter.1 hC).1
  -- the thinning
  obtain ⟨y, hy⟩ := exists_mask_unique hm0.ne' hFq hp0.le hp1'.le hFp
  have hW : overlapSum F p ≤ 1 / 8 := (overlapSum_mono F hp0.le hpp).trans hg3
  set s : Fin n × Fin n → Bool := fun i => g i && y i with hs
  have hcount : ∀ x, bothCount (T.slotCopies H) x s = bothCount F x y := by
    intro x
    rw [bothCount, bothCount, hFdef, presentCopies, filter_filter]
    congr 1
    refine filter_congr fun C _ => ?_
    rw [hs, present_and]
    tauto
  -- the masked edge finder
  have hE : H.edgeFinset.Nonempty := card_pos.1 hm0
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn0⟩, ⟨0, hn0⟩)⟩
  have hsucc := le_avgXorSuccessProb_edgeFinder hE A t (Host.xorComputes_square hA) s F
    (fun C hC hCs => mem_filter.2 ⟨hC, (present_and.1 hCs).1⟩) hp0.le hp1'.le
  have hlow₀ : σ₀ ≤ 9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V * ∑ x : Fin n × Fin n → Bool,
      bernMass p x * (if bothCount (T.slotCopies H) x s = 1 then (1 : ℝ) else 0) := by
    have hq : (0 : ℝ) ≤ 9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V := by positivity
    rw [sum_congr rfl fun x _ => by rw [hcount x]]
    calc σ₀ = 9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V * (1 / 4 - 1 / 8) := by rw [hσ₀]; ring
      _ ≤ 9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V * (1 / 4 - overlapSum F p) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hq
  have hσ := hlow₀.trans hsucc
  -- the hypotheses of the search theorem
  have hcross : ∀ j S, j ∉ S → ((crossing F (lowSets h) j S).card : ℝ)
      ≤ (n : ℝ) ^ ξ₁ * (S.card.choose (h - 1)) := fun j S hj =>
    card_crossing_le F hH.one_le (Real.rpow_nonneg hn'.le _) (fun M hM hMm => hg2 M hM hMm) j S hj
  have hL := lowFamilies_lowSets F hH.one_le
    (fun C hC a => card_filter_fst_le hH.degree_le (mem_filter.1 hC).1 a)
    (fun C hC b => card_filter_snd_le hH.degree_le (mem_filter.1 hC).1 b)
  have hmain := HG1 F (lowSets h) ((n : ℝ) ^ ξ₁) p _ (edgeQueries (Fintype.card V) t) hp0 hp1'
    hFq hL (Real.rpow_pos_of_pos hn' _) hcross hFp (hpp.trans hpp₀.le) hσ
  -- from `p ≤ p̃` to `n^{γ − ξ'/2}`
  have hk : -1 / ((h : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hmono : ((n : ℝ) ^ ξ₁ * thinDensity H B n ^ e₀) ^ (-1 / ((h : ℝ) + 1))
      ≤ ((n : ℝ) ^ ξ₁ * p ^ e₀) ^ (-1 / ((h : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos hn' _)
      (Real.rpow_pos_of_pos hp0 _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp0.le hpp he₀0.le)
        (Real.rpow_nonneg hn'.le _)) hk
  have heq : ((n : ℝ) ^ ξ₁ * thinDensity H B n ^ e₀) ^ (-1 / ((h : ℝ) + 1))
      = c₃ * (n : ℝ) ^ (γ - ξ' / 2) := by
    rw [thinDensity, rpow_bound_eq copyConst_pos hn', hc₃, hγe, hξ₁]
    congr 2
    field_simp
  have hT : ((edgeQueries (Fintype.card V) t : ℕ) : ℝ)
      = 192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2 := by
    unfold edgeQueries
    push_cast
    ring
  have hlow : c₁ * c₃ * (n : ℝ) ^ (γ - ξ' / 2) ≤ 192 * ((Fintype.card V : ℝ) + 2) * t
      + (Fintype.card V : ℝ) ^ 2 := by
    rw [← hT]
    calc c₁ * c₃ * (n : ℝ) ^ (γ - ξ' / 2)
        = c₁ * ((n : ℝ) ^ ξ₁ * thinDensity H B n ^ e₀) ^ (-1 / ((h : ℝ) + 1)) := by
          rw [heq]; ring
      _ ≤ c₁ * ((n : ℝ) ^ ξ₁ * p ^ e₀) ^ (-1 / ((h : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hmono hc₁.le
      _ ≤ _ := hmain
  have hv2 : (Fintype.card V : ℝ) ^ 2 ≤ c₁ * c₃ / 2 * (n : ℝ) ^ (γ - ξ' / 2) := by
    rw [div_le_iff₀ hc₁₃] at hgr
    linarith
  have hexp : (n : ℝ) ^ (γ - ξ) ≤ (n : ℝ) ^ (γ - ξ' / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  have hv0 : (0 : ℝ) < 384 * ((Fintype.card V : ℝ) + 2) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hv0]
  have h1 := mul_le_mul_of_nonneg_left hexp hc₁₃.le
  linarith

/-- **The bound with a public bipartition** (`BipLowerBound`): for every `ξ > 0` there are
`c > 0` and `N₀` such that for `N ≥ N₀` every XOR decider for the promised bipartite instance on
`N` vertices with error `1/3` makes at least `c N^{γ − ξ}` queries. -/
theorem girth_bipLowerBound (hH : GirthHyp H h Δ B) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      BipLowerBound H N (c * (N : ℝ) ^ (girthExpo H h Δ B - ξ)) := by
  obtain ⟨c, hc, n₀, hsq⟩ := girth_square_lower hH hξ
  set e := girthExpo H h Δ B - ξ with he
  refine ⟨c * (3 : ℝ) ^ (-|e|), by positivity, 2 * n₀ + 3, fun N hN =>
    BipLowerBound.of_square hH.noIsolated fun A t hA => ?_⟩
  refine le_trans ?_ (hsq (N / 2) (by omega) A t hA)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hN2 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
  have hNle : ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N 2
  have hN0 : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 2)
  rcases le_or_gt 0 e with he0 | he0
  · rw [abs_of_nonneg he0]
    calc (3 : ℝ) ^ (-e) * (N : ℝ) ^ e = ((N : ℝ) / 3) ^ e := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num)]
          ring
      _ ≤ ((N / 2 : ℕ) : ℝ) ^ e := Real.rpow_le_rpow (by positivity) (by linarith) he0
  · calc (3 : ℝ) ^ (-|e|) * (N : ℝ) ^ e ≤ 1 * (N : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (neg_nonpos.2 (abs_nonneg e))) (Real.rpow_nonneg (by positivity) _)
      _ = (N : ℝ) ^ e := one_mul _
      _ ≤ ((N / 2 : ℕ) : ℝ) ^ e := Real.rpow_le_rpow_of_nonpos hN0 hNle he0.le

end Bound

/-! ## Bicliques -/

/-- **The unbalanced biclique** `K_{r,s}`, `1 ≤ h < r ≤ s`: for every `ξ > 0`, a bound
`c N^{γ − ξ}` with `γ = B/(h + 1) · (1 − (h − 1)(s − 1/2)/(rs))`, `B = r + s − α r s`,
`α = (r + s − 2h)/(rs − h²)`. -/
theorem biclique_bipLowerBound {r s h : ℕ} (hh : 1 ≤ h) (hhr : h < r) (hrs : r ≤ s) {ξ : ℝ}
    (hξ : 0 < ξ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, BipLowerBound (completeBipartiteGraph (Fin r) (Fin s)) N
      (c * (N : ℝ) ^ (bicliqueB r s h / ((h : ℝ) + 1)
        * (1 - ((h : ℝ) - 1) * ((s : ℝ) - 1 / 2) / ((r : ℝ) * s)) - ξ)) := by
  have hb := girth_bipLowerBound (girthHyp_biclique hh hhr hrs) hξ
  rwa [girthExpo_biclique] at hb

/-- **The balanced biclique** `K_{r,r}`, `1 ≤ h < r`: the exponent of GZ Theorem 5.4,
`2hr/((h + 1)(r + h)) · (1 − (h − 1)/r + (h − 1)/(2r²))`, less any `ξ > 0`. -/
theorem biclique_self_bipLowerBound {r h : ℕ} (hh : 1 ≤ h) (hhr : h < r) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, BipLowerBound (completeBipartiteGraph (Fin r) (Fin r)) N
      (c * (N : ℝ) ^ (2 * h * r / (((h : ℝ) + 1) * ((r : ℝ) + h))
        * (1 - ((h : ℝ) - 1) / r + ((h : ℝ) - 1) / (2 * (r : ℝ) ^ 2)) - ξ)) := by
  have hb := girth_bipLowerBound (girthHyp_biclique hh hhr le_rfl) hξ
  rwa [girthExpo_biclique_self hhr] at hb

/-- **`K_{100,100}` at `h = 7`**: exponent `65821/42800 − ξ` for every `ξ > 0`. -/
theorem biclique_K100_7_bipLowerBound {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, BipLowerBound (completeBipartiteGraph (Fin 100) (Fin 100)) N
      (c * (N : ℝ) ^ ((65821 / 42800 : ℝ) - ξ)) := by
  have hb := girth_bipLowerBound (girthHyp_biclique (h := 7) (by norm_num) (by norm_num)
    (le_refl 100)) hξ
  rwa [girthExpo_K100_7] at hb

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
