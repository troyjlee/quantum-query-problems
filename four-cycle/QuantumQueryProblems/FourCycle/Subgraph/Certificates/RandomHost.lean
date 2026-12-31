import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Pattern
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Konig
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Uniqueness

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The random host

Item 1 of G2 (`four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, section 7) and
`high-girth-certificates.tex`, p. 2, "Many copies with few extensions" and the overlap sum of
"Retaining exactly one copy". The plan's `(log n)^{v+2}` extensions with `⌈log n⌉` moments are
replaced by `n^{ξ₁}` extensions with a fixed number `k` of moments, for any `ξ₁ > 0`: the
exported bound has the slack `n^{−ξ}` anyway.

The host is a random subgraph `g` of the square bipartite host `K_{n,n}` (`Host.square n`,
slots `Fin n × Fin n`): every slot is kept independently with probability `ρ = n^{−α}`,
`α = (v − B)/m` (`hostDensity`, `hostExpo`). The certificates are the copies of `H` present in
`g` (`presentCopies (Host.square n) H g`, the slot sets of the copies of `H` in `K_{n,n}` all of
whose slots are kept).

## The counting lemma

Every estimate below is a sum over copies `C'` of a weight `β^{|C' ∖ S|}` for a slot set `S`
whose vertices lie in a vertex set `R`. Sums over copies are at most sums over labellings `f`
(`sum_hostFilter_le`). Group the labellings by the set `U = f^{−1}(R)` of pattern vertices sent
into `R` (`preIn f R`): at most `|R|^{|U|} |W|^{v−|U|}` labellings have a given `U`
(`card_filter_preIn_le`), and at most `e(U)` slots of the copy of `f` lie in `S`
(`card_inter_le_eIn`), so `|C_f ∖ S| ≥ m − e(U)`. Hence, for `0 ≤ β ≤ 1`,
`∑_{C'} β^{|C' ∖ S|} ≤ ∑_U |R|^{|U|} |W|^{v−|U|} β^{m − e*(U)}` whenever the copies summed over
have `Q(U)` and `|C_f ∖ S| ≥ m − e*(U)` (`sum_pow_sdiff_le`).

On the square host, with `|W| = 2n`, the term of `U` at `β = n^{−a}` is
`|R|^{|U|} 2^{v−|U|} n^{(v − |U|) − a(m − e)}` (`square_term`); at `a = α` the exponent is
`B − (|U| − α e(U))` (`term_expo`).

## The random host

Under `Bern(ρ)` on the slots, `E 1[S ⊆ g] = ρ^{|S|}`, so `E |F(g)| = ∑_C ρ^{|C|}`,
`E |F(g)|² = ∑_{C,C'} ρ^{|C ∪ C'|}` and `E W(F(g), p) = ∑_{C ≠ C' overlapping} (ρp)^{|C ∪ C'|}`
(`sum_card_presentCopies`, `sum_card_presentCopies_sq`, `sum_overlapSum`). The number
`Y_M(g)` of present copies through `M` (`extCount`) has the moments
`E[1[S ⊆ g] Y_M^k] ≤ ρ^{|S|} ∏_{j<k} κ(r + v j)` for `S ⊇ M` with at most `r` vertices, whenever
`κ(r)` bounds `∑_{C ⊇ M} ρ^{|C ∖ S|}` (`moment_le`; each factor `Y_M` adds a copy, and so at most
`v` vertices). On the square host at `ρ = n^{−α}`:

* (P1) `Pr[|F(g)| < n^B/K₁] ≤ ∑_{e(U) ≥ 1} c_U n^{−(|U| − α e(U))}`, `K₁ = 2^{v+1} v!`, by
  Chebyshev: `E|F(g)| ≥ n^B/(2^v v!)` for `n ≥ 2v`, and the variance is at most the sum over
  overlapping pairs (`prob_few_le`);
* (P2) `Pr[some matching M of h slots has Y_M > δ] ≤ (n²)^h ∏_{j<k} κ(2h + v j)/δ^k`, by `k`
  moments, Markov and a union bound; here `κ(r) = ∑_U r^{|U|} 2^{v−|U|}`, as the extension
  condition (1) makes every term with `|U| ≥ 2h` at most `r^{|U|} 2^{v−|U|}`
  (`prob_many_ext_le`);
* (P3) `Pr[W(F(g), p̃) > 1/8] ≤ ∑_{e(U) ≥ 1} c'_U n^{−(|U| − v e*(U)/m)}`,
  `p̃ = K₁^{1/m} n^{−B/m}`, by Markov, as `ρ p̃ = K₁^{1/m} n^{−v/m}` (`prob_overlap_le`).

The exponents are positive by `GirthHyp.ext_pos` and `GirthHyp.overlap_pos`, so the three
bounds tend to zero; with `k ξ₁ ≥ 2h + 1` and `δ = n^{ξ₁}`, some host avoids all three for all
large `n` (`eventually_exists_goodHost`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open QuantumQueryComplexity Finset

/-! ## The counting lemma -/

section Counting

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The pattern vertices that a labelling `f` sends into `R`. -/
def preIn (f : V ↪ W) (R : Finset W) : Finset V := univ.filter fun u => f u ∈ R

theorem mem_preIn {f : V ↪ W} {R : Finset W} {u : V} : u ∈ preIn f R ↔ f u ∈ R := by
  simp [preIn]

/-- **At most `e(U)` slots of the copy of `f` lie in `S`**, where `U = f^{−1}(R)` and the
vertices of `S` lie in `R`. -/
theorem card_inter_le_eIn (f : V ↪ W) {S : Finset ι} {R : Finset W} (hSR : T.verts S ⊆ R) :
    (T.pull (copyOf H f) ∩ S).card ≤ eIn H (preIn f R) := by
  calc (T.pull (copyOf H f) ∩ S).card = ((T.pull (copyOf H f) ∩ S).image T.ends).card :=
        (card_image_of_injective _ T.ends_injective).symm
    _ ≤ ((edgesIn H (preIn f R)).image (Sym2.map f)).card := by
        refine card_le_card fun e he => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        rw [mem_inter] at hi
        obtain ⟨e', he', hmap⟩ := mem_copyOf.1 (T.mem_pull.1 hi.1)
        refine mem_image.2 ⟨e', mem_edgesIn.2 ⟨SimpleGraph.mem_edgeFinset.2 he', fun u hu => ?_⟩,
          hmap⟩
        rw [mem_preIn]
        refine hSR (T.mem_verts.2 ⟨i, hi.2, ?_⟩)
        rw [← hmap]
        exact Sym2.mem_map.2 ⟨u, hu, rfl⟩
    _ ≤ (edgesIn H (preIn f R)).card := card_image_le
    _ = eIn H (preIn f R) := rfl

/-- A product over `V` of a value on `U` and another off `U`. -/
private lemma prod_ite_mem_eq (U : Finset V) (a b : ℕ) :
    ∏ u : V, (if u ∈ U then a else b) = a ^ U.card * b ^ (Fintype.card V - U.card) := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
  congr 2
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ U),
    card_univ]

/-- **The number of labellings with a given `U = f^{−1}(R)`** is at most
`|R|^{|U|} |W|^{v−|U|}`. -/
theorem card_filter_preIn_le (s : Finset (V ↪ W)) (R : Finset W) (U : Finset V) :
    (s.filter fun f => preIn f R = U).card
      ≤ R.card ^ U.card * Fintype.card W ^ (Fintype.card V - U.card) := by
  classical
  calc (s.filter fun f => preIn f R = U).card
      ≤ (Fintype.piFinset fun u : V => if u ∈ U then R else univ).card := by
        refine card_le_card_of_injOn (fun f : V ↪ W => (f : V → W)) (fun f hf => ?_)
          (fun f _ g _ h => DFunLike.coe_injective h)
        rw [mem_coe, mem_filter] at hf
        rw [mem_coe, Fintype.mem_piFinset]
        intro u
        by_cases hu : u ∈ U
        · simp only [hu, ↓reduceIte]
          exact mem_preIn.1 (hf.2 ▸ hu)
        · simp only [hu, ↓reduceIte]
          exact mem_univ _
    _ = ∏ u : V, (if u ∈ U then R.card else Fintype.card W) := by
        rw [Fintype.card_piFinset]
        exact prod_congr rfl fun u _ => by split_ifs <;> simp
    _ = R.card ^ U.card * Fintype.card W ^ (Fintype.card V - U.card) := prod_ite_mem_eq U _ _

/-- **Grouping by `U = f^{−1}(R)`**: a sum over labellings of weights bounded by `φ(U)` is at most
`∑_U |R|^{|U|} |W|^{v−|U|} φ(U)`. -/
theorem sum_le_sum_preIn (s : Finset (V ↪ W)) (R : Finset W) (w : (V ↪ W) → ℝ)
    (φ : Finset V → ℝ) (hφ : ∀ U, 0 ≤ φ U) (hw : ∀ f ∈ s, w f ≤ φ (preIn f R)) :
    ∑ f ∈ s, w f ≤ ∑ U : Finset V,
      (R.card : ℝ) ^ U.card * (Fintype.card W : ℝ) ^ (Fintype.card V - U.card) * φ U := by
  calc ∑ f ∈ s, w f ≤ ∑ f ∈ s, φ (preIn f R) := sum_le_sum hw
    _ = ∑ U : Finset V, ∑ f ∈ s.filter (fun f => preIn f R = U), φ U := by
        rw [← sum_fiberwise s (fun f => preIn f R) (fun f => φ (preIn f R))]
        refine sum_congr rfl fun U _ => sum_congr rfl fun f hf => ?_
        rw [(mem_filter.1 hf).2]
    _ = ∑ U : Finset V, ((s.filter fun f => preIn f R = U).card : ℝ) * φ U := by
        simp_rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_right ?_ (hφ U)
        exact_mod_cast card_filter_preIn_le s R U

/-- The slot set of a labelling's copy. -/
noncomputable abbrev slotsOf (T : Host ι W n) (H : SimpleGraph V) (f : V ↪ W) : Finset ι :=
  T.pull (copyOf H f)

theorem slotCopies_eq_image (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] :
    T.slotCopies H = (labelings H T.top).image (slotsOf T H) := by
  ext C
  rw [Host.mem_slotCopies, mem_image]

theorem card_slotsOf {f : V ↪ W} (hf : f ∈ labelings H T.top) :
    (slotsOf T H f).card = H.edgeFinset.card := by
  rw [slotsOf, Host.card_pull (mem_copies.2 ⟨f, hf, rfl⟩), Host.card_copyOf]

/-- **Sums over copies are at most sums over labellings** (nonnegative weights). -/
theorem sum_hostFilter_le (P : Finset ι → Prop) [DecidablePred P] (g : Finset ι → ℝ)
    (hg : ∀ C, 0 ≤ g C) :
    ∑ C ∈ (T.slotCopies H).filter P, g C
      ≤ ∑ f ∈ (labelings H T.top).filter (fun f => P (slotsOf T H f)), g (slotsOf T H f) := by
  rw [slotCopies_eq_image, filter_image]
  exact sum_image_le_of_nonneg fun C _ => hg C

/-- **The counting lemma.** Let the vertices of `S` lie in `R` and `0 ≤ β ≤ 1`. If every
labelling whose copy satisfies `P` has `Q(U)` and `m − e*(U) ≤ |C_f ∖ S|` for `U = f^{−1}(R)`, then
`∑_{C' ∈ copies, P C'} β^{|C' ∖ S|} ≤ ∑_{U, Q U} |R|^{|U|} |W|^{v−|U|} β^{m − e*(U)}`. -/
theorem sum_pow_sdiff_le (S : Finset ι) (R : Finset W) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (P : Finset ι → Prop) [DecidablePred P] (Q : Finset V → Prop) [DecidablePred Q]
    (e : Finset V → ℕ)
    (hPQ : ∀ f ∈ labelings H T.top, P (slotsOf T H f) →
      Q (preIn f R) ∧ H.edgeFinset.card - e (preIn f R) ≤ (slotsOf T H f \ S).card) :
    ∑ C ∈ (T.slotCopies H).filter P, β ^ (C \ S).card
      ≤ ∑ U ∈ univ.filter Q, (R.card : ℝ) ^ U.card *
          (Fintype.card W : ℝ) ^ (Fintype.card V - U.card) * β ^ (H.edgeFinset.card - e U) := by
  refine (sum_hostFilter_le P _ fun C => pow_nonneg hβ0 _).trans ?_
  refine (sum_le_sum_preIn _ R _ (fun U => if Q U then β ^ (H.edgeFinset.card - e U) else 0)
    (fun U => by split_ifs <;> positivity) fun f hf => ?_).trans_eq ?_
  · rw [mem_filter] at hf
    obtain ⟨hQ, he⟩ := hPQ f hf.1 hf.2
    simp only [hQ, ↓reduceIte]
    exact pow_le_pow_of_le_one hβ0 hβ1 he
  · rw [sum_filter]
    refine sum_congr rfl fun U _ => ?_
    split_ifs <;> simp

/-- The slots of a labelling's copy outside `S`: `|C_f ∖ S| = m − |C_f ∩ S|`. -/
theorem card_slotsOf_sdiff {f : V ↪ W} (hf : f ∈ labelings H T.top) (S : Finset ι) :
    (slotsOf T H f \ S).card = H.edgeFinset.card - (slotsOf T H f ∩ S).card := by
  rw [← card_slotsOf hf, ← card_sdiff_add_card_inter (slotsOf T H f) S, Nat.add_sub_cancel]

/-- `m − e(f^{−1}(R)) ≤ |C_f ∖ S|` when the vertices of `S` lie in `R`. -/
theorem sub_eIn_le_card_sdiff {f : V ↪ W} (hf : f ∈ labelings H T.top) {S : Finset ι}
    {R : Finset W} (hSR : T.verts S ⊆ R) :
    H.edgeFinset.card - eIn H (preIn f R) ≤ (slotsOf T H f \ S).card := by
  rw [card_slotsOf_sdiff hf]
  exact Nat.sub_le_sub_left (card_inter_le_eIn f hSR) _

/-- A copy overlapping `S` has `e(f^{−1}(R)) ≥ 1`. -/
theorem one_le_eIn_of_inter {f : V ↪ W} {S : Finset ι} {R : Finset W} (hSR : T.verts S ⊆ R)
    (h : (S ∩ slotsOf T H f).Nonempty) : 1 ≤ eIn H (preIn f R) := by
  refine le_trans ?_ (card_inter_le_eIn f hSR)
  rw [inter_comm] at h
  exact card_pos.2 h

/-- The copy of `f` lies over the image of `f`: its vertices are images of pattern vertices,
and those met by `S ⊆ R` lie in `f(f^{−1}(R))`. -/
theorem verts_subset_image_preIn {f : V ↪ W} {M : Finset ι} (hM : M ⊆ slotsOf T H f)
    {R : Finset W} (hMR : T.verts M ⊆ R) : T.verts M ⊆ (preIn f R).image f := by
  intro w hw
  obtain ⟨i, hi, hwi⟩ := T.mem_verts.1 hw
  obtain ⟨e', -, hmap⟩ := mem_copyOf.1 (T.mem_pull.1 (hM hi))
  rw [← hmap] at hwi
  obtain ⟨u, -, rfl⟩ := Sym2.mem_map.1 hwi
  exact mem_image.2 ⟨u, mem_preIn.2 (hMR hw), rfl⟩

end Counting

/-! ## Expectations under the random host -/

section Expectations

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The certificates of the random host** `g`: the copies of `H` present in `g`. -/
noncomputable def presentCopies (g : ι → Bool) : Finset (Finset ι) :=
  (T.slotCopies H).filter fun C => Present C g

/-- **The extensions of `M`** in the random host `g`: the present copies containing `M`. -/
noncomputable def extCount (M : Finset ι) (g : ι → Bool) : ℕ :=
  ((presentCopies T H g).filter fun C => M ⊆ C).card

variable {T H}

theorem ind_mul_ind (S C : Finset ι) (g : ι → Bool) :
    (if Present S g then (1 : ℝ) else 0) * (if Present C g then (1 : ℝ) else 0)
      = if Present (S ∪ C) g then (1 : ℝ) else 0 := by
  by_cases h1 : Present S g <;> by_cases h2 : Present C g <;> simp [h1, h2, present_union_iff]

theorem card_presentCopies_eq (g : ι → Bool) :
    ((presentCopies T H g).card : ℝ)
      = ∑ C ∈ T.slotCopies H, (if Present C g then (1 : ℝ) else 0) := by
  rw [presentCopies, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun C _ => by split_ifs <;> simp

theorem extCount_eq (M : Finset ι) (g : ι → Bool) :
    (extCount T H M g : ℝ)
      = ∑ C ∈ (T.slotCopies H).filter (fun C => M ⊆ C), (if Present C g then (1 : ℝ) else 0) := by
  rw [extCount, presentCopies, filter_comm, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun C _ => by split_ifs <;> simp

/-- An average of a sum of indicators of presence. -/
theorem sum_bernMass_sum_ind {α : Type} (ρ : ℝ) (s : Finset α) (S : α → Finset ι) (c : α → ℝ) :
    ∑ g : ι → Bool, bernMass ρ g * ∑ a ∈ s, c a * (if Present (S a) g then (1 : ℝ) else 0)
      = ∑ a ∈ s, c a * ρ ^ (S a).card := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_bernMass_present ρ (S a), mul_sum]
  exact sum_congr rfl fun g _ => by ring

/-- `E |F(g)| = ∑_C ρ^{|C|}`. -/
theorem sum_card_presentCopies (ρ : ℝ) :
    ∑ g : ι → Bool, bernMass ρ g * ((presentCopies T H g).card : ℝ)
      = ∑ C ∈ T.slotCopies H, ρ ^ C.card := by
  have := sum_bernMass_sum_ind ρ (T.slotCopies H) id (fun _ => 1)
  simp only [one_mul, id] at this
  simp_rw [card_presentCopies_eq]
  exact this

/-- `E |F(g)|² = ∑_{C, C'} ρ^{|C ∪ C'|}`. -/
theorem sum_card_presentCopies_sq (ρ : ℝ) :
    ∑ g : ι → Bool, bernMass ρ g * ((presentCopies T H g).card : ℝ) ^ 2
      = ∑ C ∈ T.slotCopies H, ∑ C' ∈ T.slotCopies H, ρ ^ (C ∪ C').card := by
  have h : ∀ g : ι → Bool, ((presentCopies T H g).card : ℝ) ^ 2
      = ∑ p ∈ T.slotCopies H ×ˢ T.slotCopies H,
          1 * (if Present (p.1 ∪ p.2) g then (1 : ℝ) else 0) := by
    intro g
    rw [card_presentCopies_eq, sq, sum_mul_sum, sum_product]
    exact sum_congr rfl fun C _ => sum_congr rfl fun C' _ => by rw [one_mul, ind_mul_ind]
  simp_rw [h]
  have e := sum_bernMass_sum_ind ρ (T.slotCopies H ×ˢ T.slotCopies H) (fun p => p.1 ∪ p.2)
    (fun _ => 1)
  rw [e, sum_product]
  simp

/-- `E W(F(g), p) = ∑_{C ≠ C', C ∩ C' ≠ ∅} (ρ p)^{|C ∪ C'|}`. -/
theorem sum_overlapSum (ρ p : ℝ) :
    ∑ g : ι → Bool, bernMass ρ g * overlapSum (presentCopies T H g) p
      = ∑ C ∈ T.slotCopies H, ∑ C' ∈ (T.slotCopies H).filter
          (fun C' => C' ≠ C ∧ (C ∩ C').Nonempty), (ρ * p) ^ (C ∪ C').card := by
  set P := (T.slotCopies H).sigma fun C => (T.slotCopies H).filter
    (fun C' => C' ≠ C ∧ (C ∩ C').Nonempty) with hP
  have h : ∀ g : ι → Bool, overlapSum (presentCopies T H g) p
      = ∑ q ∈ P, p ^ (q.1 ∪ q.2).card * (if Present (q.1 ∪ q.2) g then (1 : ℝ) else 0) := by
    intro g
    rw [overlapSum, hP, sum_sigma, presentCopies, sum_filter]
    refine sum_congr rfl fun C _ => ?_
    rw [filter_comm, filter_filter, sum_filter, sum_filter]
    by_cases h1 : Present C g
    · simp only [h1, ↓reduceIte]
      refine sum_congr rfl fun C' _ => ?_
      by_cases h2 : Present C' g <;> by_cases h3 : (C' ≠ C ∧ (C ∩ C').Nonempty) <;>
        simp [h1, h2, h3, present_union_iff]
    · simp only [h1, ↓reduceIte]
      symm
      refine sum_eq_zero fun C' _ => ?_
      simp [h1, present_union_iff]
  simp_rw [h]
  have e := sum_bernMass_sum_ind ρ P (fun q => q.1 ∪ q.2) (fun q => p ^ (q.1 ∪ q.2).card)
  rw [e, hP, sum_sigma]
  exact sum_congr rfl fun C _ => sum_congr rfl fun C' _ => by rw [mul_pow, mul_comm]

/-- `|S ∪ C| = |S| + |C ∖ S|`. -/
theorem card_union_eq_add_sdiff (S C : Finset ι) : (S ∪ C).card = S.card + (C \ S).card := by
  rw [union_comm, ← card_sdiff_add_card C S, add_comm]

theorem verts_union (S C : Finset ι) : T.verts (S ∪ C) = T.verts S ∪ T.verts C := by
  ext w
  simp only [Host.mem_verts, mem_union]
  constructor
  · rintro ⟨i, hi | hi, hw⟩
    exacts [Or.inl ⟨i, hi, hw⟩, Or.inr ⟨i, hi, hw⟩]
  · rintro (⟨i, hi, hw⟩ | ⟨i, hi, hw⟩)
    exacts [⟨i, Or.inl hi, hw⟩, ⟨i, Or.inr hi, hw⟩]

theorem verts_mono {S S' : Finset ι} (h : S ⊆ S') : T.verts S ⊆ T.verts S' := fun w hw => by
  obtain ⟨i, hi, hwi⟩ := T.mem_verts.1 hw
  exact T.mem_verts.2 ⟨i, h hi, hwi⟩

/-- **The moments of the number of extensions.** Let `κ r` bound, for every `S ⊇ M` with at
most `r` vertices, the sum `∑_{C ⊇ M} ρ^{|C ∖ S|}` over copies. Then for every `S ⊇ M` with at
most `r` vertices, `E[1[S ⊆ g] Y_M^k] ≤ ρ^{|S|} ∏_{j < k} κ(r + v j)`. -/
theorem moment_le (M : Finset ι) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (κ : ℕ → ℝ) (hκ0 : ∀ r, 0 ≤ κ r)
    (hκ : ∀ S r, M ⊆ S → (T.verts S).card ≤ r →
      ∑ C ∈ (T.slotCopies H).filter (fun C => M ⊆ C), ρ ^ (C \ S).card ≤ κ r) :
    ∀ k S r, M ⊆ S → (T.verts S).card ≤ r →
      ∑ g : ι → Bool, bernMass ρ g *
          ((if Present S g then (1 : ℝ) else 0) * (extCount T H M g : ℝ) ^ k)
        ≤ ρ ^ S.card * ∏ j ∈ range k, κ (r + Fintype.card V * j) := by
  intro k
  induction k with
  | zero =>
    intro S r _ _
    simp only [pow_zero, mul_one, prod_range_zero]
    exact (sum_bernMass_present ρ S).le
  | succ k ih =>
    intro S r hMS hSr
    set CM := (T.slotCopies H).filter (fun C => M ⊆ C) with hCM
    have hexp : ∀ g : ι → Bool, (if Present S g then (1 : ℝ) else 0) *
        (extCount T H M g : ℝ) ^ (k + 1) = ∑ C ∈ CM,
          (if Present (S ∪ C) g then (1 : ℝ) else 0) * (extCount T H M g : ℝ) ^ k := by
      intro g
      rw [pow_succ, ← mul_assoc, mul_comm _ (extCount T H M g : ℝ), ← mul_assoc,
        mul_comm (extCount T H M g : ℝ), extCount_eq, mul_sum, sum_mul]
      exact sum_congr rfl fun C _ => by rw [ind_mul_ind]
    have hstep : ∀ C ∈ CM, ∑ g : ι → Bool, bernMass ρ g *
        ((if Present (S ∪ C) g then (1 : ℝ) else 0) * (extCount T H M g : ℝ) ^ k)
        ≤ ρ ^ (S ∪ C).card * ∏ j ∈ range k, κ ((r + Fintype.card V) + Fintype.card V * j) := by
      intro C hC
      rw [mem_filter] at hC
      refine ih (S ∪ C) (r + Fintype.card V) (hMS.trans subset_union_left) ?_
      rw [verts_union]
      exact (card_union_le _ _).trans (add_le_add hSr (Host.card_verts_le hC.1))
    set P' := ∏ j ∈ range k, κ ((r + Fintype.card V) + Fintype.card V * j) with hP'
    have hP0 : 0 ≤ P' := prod_nonneg fun j _ => hκ0 _
    calc ∑ g : ι → Bool, bernMass ρ g *
          ((if Present S g then (1 : ℝ) else 0) * (extCount T H M g : ℝ) ^ (k + 1))
        = ∑ C ∈ CM, ∑ g : ι → Bool, bernMass ρ g *
          ((if Present (S ∪ C) g then (1 : ℝ) else 0) * (extCount T H M g : ℝ) ^ k) := by
          simp_rw [hexp, mul_sum]
          exact sum_comm
      _ ≤ ∑ C ∈ CM, ρ ^ (S ∪ C).card * P' := sum_le_sum hstep
      _ = ρ ^ S.card * P' * ∑ C ∈ CM, ρ ^ (C \ S).card := by
          rw [mul_sum]
          exact sum_congr rfl fun C _ => by rw [card_union_eq_add_sdiff, pow_add]; ring
      _ ≤ ρ ^ S.card * P' * κ r :=
          mul_le_mul_of_nonneg_left (hκ S r hMS hSr) (mul_nonneg (pow_nonneg hρ0 _) hP0)
      _ = ρ ^ S.card * ∏ j ∈ range (k + 1), κ (r + Fintype.card V * j) := by
          rw [prod_range_succ', hP']
          simp only [mul_zero, add_zero]
          have : ∀ j, r + Fintype.card V * (j + 1) = (r + Fintype.card V) + Fintype.card V * j :=
            fun j => by ring
          simp_rw [this]
          ring

/-- For `k ≥ 1`, `Y_M^k = 1[M ⊆ g] Y_M^k`: an extension of `M` contains `M`. -/
theorem extCount_pow_eq (M : Finset ι) (g : ι → Bool) {k : ℕ} (hk : k ≠ 0) :
    (extCount T H M g : ℝ) ^ k
      = (if Present M g then (1 : ℝ) else 0) * (extCount T H M g : ℝ) ^ k := by
  by_cases hM : Present M g
  · simp [hM]
  · have h0 : extCount T H M g = 0 := by
      rw [extCount, card_eq_zero, filter_eq_empty_iff]
      intro C hC hMC
      rw [presentCopies, mem_filter] at hC
      exact hM fun i hi => hC.2 i (hMC hi)
    simp [h0, hk]

end Expectations

/-! ## The three inner sums -/

section InnerSums

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The counting lemma with `R = V(S)` and a bound `r` on its size. -/
theorem sum_pow_sdiff_le_of_card (S : Finset ι) {r : ℕ} (hr : (T.verts S).card ≤ r) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (P : Finset ι → Prop) [DecidablePred P] (Q : Finset V → Prop)
    [DecidablePred Q] (e : Finset V → ℕ)
    (hPQ : ∀ f ∈ labelings H T.top, P (slotsOf T H f) →
      Q (preIn f (T.verts S)) ∧
        H.edgeFinset.card - e (preIn f (T.verts S)) ≤ (slotsOf T H f \ S).card) :
    ∑ C ∈ (T.slotCopies H).filter P, β ^ (C \ S).card
      ≤ ∑ U ∈ univ.filter Q, (r : ℝ) ^ U.card *
          (Fintype.card W : ℝ) ^ (Fintype.card V - U.card) * β ^ (H.edgeFinset.card - e U) := by
  refine (sum_pow_sdiff_le S (T.verts S) hβ0 hβ1 P Q e hPQ).trans
    (sum_le_sum fun U _ => ?_)
  gcongr

/-- **Copies overlapping a copy `C`**:
`∑_{C' ∩ C ≠ ∅} β^{|C' ∖ C|} ≤ ∑_{e(U) ≥ 1} v^{|U|} |W|^{v−|U|} β^{m − e(U)}`. -/
theorem sum_overlap_le {C : Finset ι} (hC : C ∈ T.slotCopies H) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    ∑ C' ∈ (T.slotCopies H).filter (fun C' => (C ∩ C').Nonempty), β ^ (C' \ C).card
      ≤ ∑ U ∈ univ.filter (fun U : Finset V => 1 ≤ eIn H U), (Fintype.card V : ℝ) ^ U.card *
          (Fintype.card W : ℝ) ^ (Fintype.card V - U.card) * β ^ (H.edgeFinset.card - eIn H U) :=
  sum_pow_sdiff_le_of_card C (Host.card_verts_le hC) hβ0 hβ1 _ _ _ fun _f hf hP =>
    ⟨one_le_eIn_of_inter subset_rfl hP, sub_eIn_le_card_sdiff hf subset_rfl⟩

/-- The edge count `e*(U)` of the overlap sum: `m − 1` for `U = V`, `e(U)` otherwise. -/
def eStar (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : ℕ :=
  if U = univ then H.edgeFinset.card - 1 else eIn H U

/-- **Other copies overlapping a copy `C`**:
`∑_{C' ≠ C, C' ∩ C ≠ ∅} β^{|C' ∖ C|} ≤ ∑_{e(U) ≥ 1} v^{|U|} |W|^{v−|U|} β^{m − e*(U)}`. -/
theorem sum_overlap_ne_le {C : Finset ι} (hC : C ∈ T.slotCopies H) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    ∑ C' ∈ (T.slotCopies H).filter (fun C' => C' ≠ C ∧ (C ∩ C').Nonempty), β ^ (C' \ C).card
      ≤ ∑ U ∈ univ.filter (fun U : Finset V => 1 ≤ eIn H U), (Fintype.card V : ℝ) ^ U.card *
          (Fintype.card W : ℝ) ^ (Fintype.card V - U.card) *
            β ^ (H.edgeFinset.card - eStar H U) := by
  refine sum_pow_sdiff_le_of_card C (Host.card_verts_le hC) hβ0 hβ1 _ _ _ fun f hf hP => ?_
  refine ⟨one_le_eIn_of_inter subset_rfl hP.2, ?_⟩
  rw [eStar]
  split_ifs with hU
  · have hne : (slotsOf T H f \ C).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
      intro hsub
      exact hP.1 (eq_of_subset_of_card_le hsub
        (by rw [Host.card_of_mem_slotCopies hC, card_slotsOf hf]))
    have := card_pos.2 hne
    omega
  · exact sub_eIn_le_card_sdiff hf subset_rfl

/-- **Extensions of `M`**: if `M ⊆ S`, `M` has at least `a` vertices and `S` at most `r`, then
`∑_{C' ⊇ M} β^{|C' ∖ S|} ≤ ∑_{|U| ≥ a} r^{|U|} |W|^{v−|U|} β^{m − e(U)}`. -/
theorem sum_ext_le {M S : Finset ι} (hMS : M ⊆ S) {a r : ℕ} (ha : a ≤ (T.verts M).card)
    (hr : (T.verts S).card ≤ r) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∑ C' ∈ (T.slotCopies H).filter (fun C' => M ⊆ C'), β ^ (C' \ S).card
      ≤ ∑ U ∈ univ.filter (fun U : Finset V => a ≤ U.card), (r : ℝ) ^ U.card *
          (Fintype.card W : ℝ) ^ (Fintype.card V - U.card) * β ^ (H.edgeFinset.card - eIn H U) := by
  refine sum_pow_sdiff_le_of_card S hr hβ0 hβ1 _ _ _ fun f hf hP => ?_
  refine ⟨?_, sub_eIn_le_card_sdiff hf subset_rfl⟩
  calc a ≤ (T.verts M).card := ha
    _ ≤ ((preIn f (T.verts S)).image f).card :=
        card_le_card (verts_subset_image_preIn hP (verts_mono hMS))
    _ ≤ (preIn f (T.verts S)).card := card_image_le

end InnerSums

/-! ## Averages, Markov and Chebyshev -/

section Averages

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ}

/-- **Markov's inequality**: `Pr[a < Z] ≤ E Z / a` for `Z ≥ 0`, `a > 0`. -/
theorem sum_ind_lt_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (Z : (ι → Bool) → ℝ) (hZ : ∀ g, 0 ≤ Z g)
    {a : ℝ} (ha : 0 < a) :
    ∑ g : ι → Bool, bernMass ρ g * (if a < Z g then (1 : ℝ) else 0)
      ≤ (∑ g : ι → Bool, bernMass ρ g * Z g) / a := by
  rw [sum_div]
  refine sum_le_sum fun g _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (bernMass_nonneg hρ0 hρ1 g)
  split_ifs with h
  · rw [le_div_iff₀ ha, one_mul]
    exact h.le
  · exact div_nonneg (hZ g) ha.le

/-- **Chebyshev's inequality**: for `a = E X > 0` and `b ≤ a/2`,
`Pr[X < b] ≤ 4 (E X² − a²)/a²`. -/
theorem sum_ind_lt_half_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (X : (ι → Bool) → ℝ) {a b : ℝ}
    (ha : 0 < a) (hX : ∑ g : ι → Bool, bernMass ρ g * X g = a) (hb : b ≤ a / 2) :
    ∑ g : ι → Bool, bernMass ρ g * (if X g < b then (1 : ℝ) else 0)
      ≤ 4 * (∑ g : ι → Bool, bernMass ρ g * X g ^ 2 - a ^ 2) / a ^ 2 := by
  have hpt : ∀ g, (if X g < b then (1 : ℝ) else 0) ≤ 4 / a ^ 2 * (X g - a) ^ 2 := by
    intro g
    split_ifs with h
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      nlinarith
    · positivity
  have hsum : ∑ g : ι → Bool, bernMass ρ g * (4 / a ^ 2 * (X g - a) ^ 2)
      = 4 * (∑ g : ι → Bool, bernMass ρ g * X g ^ 2 - a ^ 2) / a ^ 2 := by
    have e : ∀ g : ι → Bool, bernMass ρ g * (4 / a ^ 2 * (X g - a) ^ 2)
        = 4 / a ^ 2 * (bernMass ρ g * X g ^ 2 - 2 * a * (bernMass ρ g * X g)
          + a ^ 2 * bernMass ρ g) := fun g => by ring
    simp_rw [e]
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hX, sum_bernMass]
    field_simp
    ring
  rw [← hsum]
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpt g) (bernMass_nonneg hρ0 hρ1 g)

/-- **A good point exists** if three bad events have total probability below one. -/
theorem exists_not_of_sum_lt (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (P₁ P₂ P₃ : (ι → Bool) → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (h : ∑ g : ι → Bool, bernMass ρ g * (if P₁ g then (1 : ℝ) else 0)
      + ∑ g : ι → Bool, bernMass ρ g * (if P₂ g then (1 : ℝ) else 0)
      + ∑ g : ι → Bool, bernMass ρ g * (if P₃ g then (1 : ℝ) else 0) < 1) :
    ∃ g, ¬ P₁ g ∧ ¬ P₂ g ∧ ¬ P₃ g := by
  by_contra hno
  simp only [not_exists, not_and_or, not_not] at hno
  rw [← sum_add_distrib, ← sum_add_distrib] at h
  have : (1 : ℝ) ≤ ∑ g : ι → Bool, (bernMass ρ g * (if P₁ g then (1 : ℝ) else 0)
      + bernMass ρ g * (if P₂ g then (1 : ℝ) else 0)
      + bernMass ρ g * (if P₃ g then (1 : ℝ) else 0)) := by
    refine (sum_bernMass (ι := ι) ρ).symm.le.trans (sum_le_sum fun g _ => ?_)
    have h0 := bernMass_nonneg hρ0 hρ1 g
    rcases hno g with h1 | h2 | h3
    · have : (if P₁ g then (1 : ℝ) else 0) = 1 := by simp [h1]
      rw [this]
      have : 0 ≤ (if P₂ g then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have : 0 ≤ (if P₃ g then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      nlinarith
    · have : (if P₂ g then (1 : ℝ) else 0) = 1 := by simp [h2]
      rw [this]
      have : 0 ≤ (if P₁ g then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have : 0 ≤ (if P₃ g then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      nlinarith
    · have : (if P₃ g then (1 : ℝ) else 0) = 1 := by simp [h3]
      rw [this]
      have : 0 ≤ (if P₁ g then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have : 0 ≤ (if P₂ g then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      nlinarith
  linarith

end Averages

/-! ## The variance -/

section Variance

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **The variance of the number of copies** is at most the sum over overlapping pairs:
`E X² − (E X)² ≤ ∑_C ∑_{C' ∩ C ≠ ∅} ρ^{|C ∪ C'|}`. -/
theorem sum_sq_sub_sq_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    ∑ g : ι → Bool, bernMass ρ g * ((presentCopies T H g).card : ℝ) ^ 2
        - (∑ C ∈ T.slotCopies H, ρ ^ C.card) ^ 2
      ≤ ∑ C ∈ T.slotCopies H, ∑ C' ∈ (T.slotCopies H).filter (fun C' => (C ∩ C').Nonempty),
          ρ ^ (C ∪ C').card := by
  rw [sum_card_presentCopies_sq, sq, sum_mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun C _ => ?_
  rw [← sum_sub_distrib, sum_filter]
  refine sum_le_sum fun C' _ => ?_
  split_ifs with hCC
  · have : 0 ≤ ρ ^ C.card * ρ ^ C'.card := by positivity
    linarith
  · rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hCC)),
      pow_add, sub_self]

end Variance

/-! ## The square host -/

/-- Matchings are decided classically, so that the bad events below have one indicator. -/
noncomputable instance {α β : Type} [DecidableEq α] [DecidableEq β] (M : Finset (α × β)) :
    Decidable (IsMatching M) :=
  Classical.dec _

section Square

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {h Δ : ℕ} {B : ℝ}

variable (V) in
/-- `K₁ = 2^{v+1} v!`: the random host has at least `n^B / K₁` copies with high probability. -/
noncomputable def copyConst : ℝ := 2 ^ (Fintype.card V + 1) * (Fintype.card V).factorial

variable (H B) in
/-- **The host density** `ρ = n^{−α}`, `α = (v − B)/m`. -/
noncomputable def hostDensity (n : ℕ) : ℝ := (n : ℝ) ^ (-hostExpo H B)

variable (H B) in
/-- **The density bound** `p̃ = (n^B / K₁)^{−1/m} = K₁^{1/m} n^{−B/m}`: a family of at least
`n^B / K₁` sets of size `m` has `|F| p^m = 1` at some `p ≤ p̃`. -/
noncomputable def thinDensity (n : ℕ) : ℝ :=
  copyConst V ^ ((H.edgeFinset.card : ℝ)⁻¹) * (n : ℝ) ^ (-(B / H.edgeFinset.card))

theorem copyConst_pos : 0 < copyConst V := by
  unfold copyConst
  positivity

theorem one_le_copyConst : 1 ≤ copyConst V := by
  unfold copyConst
  have h1 : (1 : ℝ) ≤ 2 ^ (Fintype.card V + 1) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (Fintype.card V).factorial := by exact_mod_cast Nat.factorial_pos _
  nlinarith

theorem hostDensity_nonneg (n : ℕ) : 0 ≤ hostDensity H B n := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem hostDensity_le_one (hH : GirthHyp H h Δ B) {n : ℕ} (hn : 0 < n) :
    hostDensity H B n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.2 hH.hostExpo_nonneg)

/-- **A matching of `K_{n,n}` with `h` edges has `2h` vertices.** -/
theorem card_verts_square {n : ℕ} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) :
    ((Host.square n).verts M).card = 2 * M.card := by
  have e : (Host.square n).verts M = M.image (fun i => (Sum.inl i.1 : Fin n ⊕ Fin n)) ∪
      M.image (fun i => (Sum.inr i.2 : Fin n ⊕ Fin n)) := by
    ext w
    simp only [Host.mem_verts, Host.square_ends, crossEdge, Sym2.mem_iff, mem_union, mem_image]
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩
      exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, hi, rfl⟩]
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      exacts [⟨i, hi, Or.inl rfl⟩, ⟨i, hi, Or.inr rfl⟩]
  rw [e, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, two_mul]
  · exact fun i hi j hj hij => hM.2 hi hj (Sum.inr_injective hij)
  · exact fun i hi j hj hij => hM.1 hi hj (Sum.inl_injective hij)
  · rw [disjoint_left]
    intro w hw1 hw2
    obtain ⟨i, -, rfl⟩ := mem_image.1 hw1
    obtain ⟨j, -, hj⟩ := mem_image.1 hw2
    exact Sum.inr_ne_inl hj

theorem card_sum_fin (n : ℕ) : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n := by
  simp [two_mul]

/-- **A term of the counting lemma on the square host**:
`(2n)^{v−u} (n^{−a})^j = 2^{v−u} n^{(v−u) − a j}`. -/
theorem square_term {n : ℕ} (hn : 0 < n) {u v : ℕ} (huv : u ≤ v) (a : ℝ) (j : ℕ) :
    (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ (v - u) * ((n : ℝ) ^ (-a)) ^ j
      = 2 ^ (v - u) * (n : ℝ) ^ (((v : ℝ) - u) - a * j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [card_sum_fin, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-a)) j, ← Real.rpow_mul hn'.le,
    ← Real.rpow_natCast (n : ℝ) (v - u), mul_assoc, ← Real.rpow_add hn', Nat.cast_sub huv]
  congr 2
  ring

/-- `ρ^m = n^{B − v}`. -/
theorem hostDensity_pow (hH : GirthHyp H h Δ B) (n : ℕ) :
    hostDensity H B n ^ H.edgeFinset.card = (n : ℝ) ^ (B - Fintype.card V) := by
  rw [hostDensity, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  linarith [hH.card_sub_hostExpo_mul]

/-- The exponent of a term: `(v − |U|) − α(m − e(U)) = B − (|U| − α e(U))`. -/
theorem term_expo (hH : GirthHyp H h Δ B) (U : Finset V) :
    ((Fintype.card V : ℝ) - U.card) - hostExpo H B * ((H.edgeFinset.card - eIn H U : ℕ) : ℝ)
      = B - ((U.card : ℝ) - hostExpo H B * eIn H U) := by
  rw [Nat.cast_sub (eIn_le U)]
  linarith [hH.card_sub_hostExpo_mul]

/-- `E X = |copies| ρ^m ≥ n^B / (2^v v!)` on the square host with `n ≥ 2v`. -/
theorem le_mean (hH : GirthHyp H h Δ B) {n : ℕ} (hn : 2 * Fintype.card V ≤ n) (hn0 : 0 < n) :
    (n : ℝ) ^ B / (2 ^ Fintype.card V * (Fintype.card V).factorial)
      ≤ ∑ C ∈ (Host.square n).slotCopies H, hostDensity H B n ^ C.card := by
  rw [sum_congr rfl fun C hC => by rw [Host.card_of_mem_slotCopies hC], sum_const, nsmul_eq_mul,
    hostDensity_pow hH]
  obtain ⟨c⟩ := hH.coloring
  have hb := (Host.card_slotCopies_square_bounds c hH.noIsolated hn).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hb' : ((n : ℝ) ^ (Fintype.card V : ℝ))
      ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial * ((Host.square n).slotCopies H).card := by
    rw [Real.rpow_natCast]
    exact_mod_cast hb
  rw [div_le_iff₀ (by positivity)]
  calc (n : ℝ) ^ B = (n : ℝ) ^ (Fintype.card V : ℝ) * (n : ℝ) ^ (B - Fintype.card V) := by
        rw [← Real.rpow_add hn']
        congr 1
        ring
    _ ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial * ((Host.square n).slotCopies H).card *
          (n : ℝ) ^ (B - Fintype.card V) :=
        mul_le_mul_of_nonneg_right hb' (Real.rpow_nonneg hn'.le _)
    _ = _ := by ring

/-- **Few copies are unlikely**: on the square host with `n ≥ 2v`,
`Pr[|F(g)| < n^B / K₁] ≤ ∑_{e(U) ≥ 1} 4 · 2^v v! · v^{|U|} 2^{v−|U|} · n^{−(|U| − α e(U))}`. -/
theorem prob_few_le (hH : GirthHyp H h Δ B) {n : ℕ} (hn : 2 * Fintype.card V ≤ n) (hn0 : 0 < n) :
    ∑ g : Fin n × Fin n → Bool, bernMass (hostDensity H B n) g *
        (if ((presentCopies (Host.square n) H g).card : ℝ) < (n : ℝ) ^ B / copyConst V
          then (1 : ℝ) else 0)
      ≤ ∑ U ∈ univ.filter (fun U : Finset V => 1 ≤ eIn H U),
          4 * (2 ^ Fintype.card V * (Fintype.card V).factorial) *
            ((Fintype.card V : ℝ) ^ U.card * 2 ^ (Fintype.card V - U.card)) *
            (n : ℝ) ^ (-((U.card : ℝ) - hostExpo H B * eIn H U)) := by
  set ρ := hostDensity H B n with hρ
  have hρ0 : 0 ≤ ρ := hostDensity_nonneg n
  have hρ1 : ρ ≤ 1 := hostDensity_le_one hH hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set T := Host.square n
  set a := ∑ C ∈ T.slotCopies H, ρ ^ C.card with ha
  set D : ℝ := 2 ^ Fintype.card V * (Fintype.card V).factorial with hD
  have hD0 : 0 < D := by positivity
  have ha0 : (n : ℝ) ^ B / D ≤ a := le_mean hH hn hn0
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha0
  set κ := ∑ U ∈ univ.filter (fun U : Finset V => 1 ≤ eIn H U), (Fintype.card V : ℝ) ^ U.card *
    (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ (Fintype.card V - U.card) *
    ρ ^ (H.edgeFinset.card - eIn H U) with hκ
  have hκ0 : 0 ≤ κ := sum_nonneg fun U _ => by positivity
  -- the variance bound
  have hvar : ∑ g : Fin n × Fin n → Bool, bernMass ρ g * ((presentCopies T H g).card : ℝ) ^ 2
      - a ^ 2 ≤ a * κ := by
    refine (sum_sq_sub_sq_le hρ0).trans ?_
    rw [ha, sum_mul]
    refine sum_le_sum fun C hC => ?_
    calc ∑ C' ∈ (T.slotCopies H).filter (fun C' => (C ∩ C').Nonempty), ρ ^ (C ∪ C').card
        = ρ ^ C.card * ∑ C' ∈ (T.slotCopies H).filter (fun C' => (C ∩ C').Nonempty),
            ρ ^ (C' \ C).card := by
          rw [mul_sum]
          exact sum_congr rfl fun C' _ => by rw [card_union_eq_add_sdiff, pow_add]
      _ ≤ ρ ^ C.card * κ :=
          mul_le_mul_of_nonneg_left (sum_overlap_le hC hρ0 hρ1) (pow_nonneg hρ0 _)
  have hcheb := sum_ind_lt_half_le hρ0 hρ1 (fun g => ((presentCopies T H g).card : ℝ)) hapos
    (by rw [sum_card_presentCopies]) (b := (n : ℝ) ^ B / copyConst V) (by
      rw [copyConst, pow_succ, mul_comm _ (2 : ℝ), mul_assoc, ← div_div, ← hD]
      calc (n : ℝ) ^ B / 2 / D = ((n : ℝ) ^ B / D) / 2 := by ring
        _ ≤ a / 2 := by linarith)
  refine hcheb.trans ?_
  calc 4 * (∑ g : Fin n × Fin n → Bool, bernMass ρ g * ((presentCopies T H g).card : ℝ) ^ 2
        - a ^ 2) / a ^ 2
      ≤ 4 * (a * κ) / a ^ 2 := by gcongr
    _ = 4 * κ / a := by field_simp
    _ ≤ 4 * κ / ((n : ℝ) ^ B / D) := by gcongr
    _ = 4 * D * (κ * ((n : ℝ) ^ B)⁻¹) := by field_simp
    _ = _ := by
      rw [hκ, sum_mul, mul_sum]
      refine sum_congr rfl fun U hU => ?_
      rw [hρ, hostDensity, mul_assoc ((Fintype.card V : ℝ) ^ U.card),
        square_term hn0 (card_le_univ U), term_expo hH, Real.rpow_sub hn', Real.rpow_neg hn'.le]
      have h1 : (n : ℝ) ^ B ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
      have h2 : (n : ℝ) ^ ((U.card : ℝ) - hostExpo H B * eIn H U) ≠ 0 :=
        (Real.rpow_pos_of_pos hn' _).ne'
      field_simp

/-- The extension constant `κ(r) = ∑_U r^{|U|} 2^{v−|U|}`. -/
noncomputable def extConst (V : Type) [Fintype V] (r : ℕ) : ℝ :=
  ∑ U : Finset V, (r : ℝ) ^ U.card * 2 ^ (Fintype.card V - U.card)

theorem extConst_nonneg (r : ℕ) : 0 ≤ extConst V r :=
  sum_nonneg fun _ _ => by positivity

/-- **The extensions of an `h`-matching**: on the square host, for `M ⊆ S` with `M` a matching
with `h` edges and `S` with at most `r` vertices, `∑_{C ⊇ M} ρ^{|C ∖ S|} ≤ κ(r)`, by the
extension condition (1) (`GirthHyp.ext`). -/
theorem sum_ext_le_extConst (hH : GirthHyp H h Δ B) {n : ℕ} (hn0 : 0 < n)
    {M S : Finset (Fin n × Fin n)} (hM : IsMatching M) (hMh : M.card = h) (hMS : M ⊆ S) {r : ℕ}
    (hr : ((Host.square n).verts S).card ≤ r) :
    ∑ C ∈ ((Host.square n).slotCopies H).filter (fun C => M ⊆ C),
        hostDensity H B n ^ (C \ S).card ≤ extConst V r := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  refine (sum_ext_le hMS (a := 2 * h) (by rw [card_verts_square hM, hMh]) hr
    (hostDensity_nonneg n) (hostDensity_le_one hH hn0)).trans ?_
  refine (sum_le_sum fun U hU => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U _ _ => by positivity)
  rw [mem_filter] at hU
  rw [hostDensity, mul_assoc, square_term hn0 (card_le_univ U), term_expo hH]
  have hle : (n : ℝ) ^ (B - ((U.card : ℝ) - hostExpo H B * eIn H U)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith [hH.ext U hU.2])
  have : (0 : ℝ) ≤ (r : ℝ) ^ U.card * 2 ^ (Fintype.card V - U.card) := by positivity
  calc (r : ℝ) ^ U.card * (2 ^ (Fintype.card V - U.card) *
        (n : ℝ) ^ (B - ((U.card : ℝ) - hostExpo H B * eIn H U)))
      = (r : ℝ) ^ U.card * 2 ^ (Fintype.card V - U.card) *
        (n : ℝ) ^ (B - ((U.card : ℝ) - hostExpo H B * eIn H U)) := by ring
    _ ≤ (r : ℝ) ^ U.card * 2 ^ (Fintype.card V - U.card) * 1 :=
        mul_le_mul_of_nonneg_left hle this
    _ = _ := mul_one _

/-- **Many extensions are unlikely**: on the square host, for `δ > 0` and `k ≥ 1`,
`Pr[some h-matching M has more than δ extensions] ≤ (n²)^h ∏_{j<k} κ(2h + v j) / δ^k`. -/
theorem prob_many_ext_le (hH : GirthHyp H h Δ B) {n : ℕ} (hn0 : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : k ≠ 0) :
    ∑ g : Fin n × Fin n → Bool, bernMass (hostDensity H B n) g *
        (if ∃ M ∈ (univ : Finset (Fin n × Fin n)).powersetCard h,
          IsMatching M ∧ δ < (extCount (Host.square n) H M g : ℝ) then (1 : ℝ) else 0)
      ≤ ((n * n : ℕ) : ℝ) ^ h *
          (∏ j ∈ range k, extConst V (2 * h + Fintype.card V * j)) / δ ^ k := by
  set ρ := hostDensity H B n with hρ
  have hρ0 : 0 ≤ ρ := hostDensity_nonneg n
  have hρ1 : ρ ≤ 1 := hostDensity_le_one hH hn0
  set T := Host.square n
  set s := (univ : Finset (Fin n × Fin n)).powersetCard h
  set K := ∏ j ∈ range k, extConst V (2 * h + Fintype.card V * j) with hK
  have hK0 : 0 ≤ K := prod_nonneg fun _ _ => extConst_nonneg _
  have hδk : 0 < δ ^ k := pow_pos hδ k
  -- the union bound
  have hunion : ∀ g : Fin n × Fin n → Bool,
      (if ∃ M ∈ s, IsMatching M ∧ δ < (extCount T H M g : ℝ) then (1 : ℝ) else 0)
        ≤ ∑ M ∈ s, (if IsMatching M ∧ δ < (extCount T H M g : ℝ) then (1 : ℝ) else 0) := by
    intro g
    split_ifs with hex
    · obtain ⟨M, hM, hP⟩ := hex
      refine le_trans ?_ (single_le_sum (fun M _ => by split_ifs <;> norm_num) hM)
      simp [hP]
    · exact sum_nonneg fun M _ => by split_ifs <;> norm_num
  -- one matching
  have hone : ∀ M ∈ s, ∑ g : Fin n × Fin n → Bool, bernMass ρ g *
      (if IsMatching M ∧ δ < (extCount T H M g : ℝ) then (1 : ℝ) else 0) ≤ K / δ ^ k := by
    intro M hMs
    rw [mem_powersetCard] at hMs
    by_cases hM : IsMatching M
    · calc ∑ g : Fin n × Fin n → Bool, bernMass ρ g *
            (if IsMatching M ∧ δ < (extCount T H M g : ℝ) then (1 : ℝ) else 0)
          ≤ ∑ g : Fin n × Fin n → Bool, bernMass ρ g *
            (if δ ^ k < (extCount T H M g : ℝ) ^ k then (1 : ℝ) else 0) := by
            refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (bernMass_nonneg hρ0 hρ1 g)
            split_ifs with h1 h2 <;> try norm_num
            exact h2 (pow_lt_pow_left₀ h1.2 hδ.le hk)
        _ ≤ (∑ g : Fin n × Fin n → Bool, bernMass ρ g * (extCount T H M g : ℝ) ^ k) / δ ^ k :=
            sum_ind_lt_le hρ0 hρ1 _ (fun g => by positivity) hδk
        _ ≤ K / δ ^ k := by
            refine div_le_div_of_nonneg_right ?_ hδk.le
            rw [sum_congr rfl fun g _ => congrArg (bernMass ρ g * ·) (extCount_pow_eq M g hk)]
            refine (moment_le M hρ0 (extConst V) extConst_nonneg
              (fun S r hMS hr => sum_ext_le_extConst hH hn0 hM hMs.2 hMS hr) k M (2 * h)
              subset_rfl (by rw [card_verts_square hM, hMs.2])).trans ?_
            calc ρ ^ M.card * K ≤ 1 * K :=
                  mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0 hρ1) hK0
              _ = K := one_mul K
    · simp only [hM, false_and, ↓reduceIte, mul_zero, sum_const_zero]
      positivity
  calc ∑ g : Fin n × Fin n → Bool, bernMass ρ g *
        (if ∃ M ∈ s, IsMatching M ∧ δ < (extCount T H M g : ℝ) then (1 : ℝ) else 0)
      ≤ ∑ g : Fin n × Fin n → Bool, bernMass ρ g * ∑ M ∈ s,
          (if IsMatching M ∧ δ < (extCount T H M g : ℝ) then (1 : ℝ) else 0) :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hunion g) (bernMass_nonneg hρ0 hρ1 g)
    _ = ∑ M ∈ s, ∑ g : Fin n × Fin n → Bool, bernMass ρ g *
          (if IsMatching M ∧ δ < (extCount T H M g : ℝ) then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]
        exact sum_comm
    _ ≤ ∑ _M ∈ s, K / δ ^ k := sum_le_sum hone
    _ = (s.card : ℝ) * (K / δ ^ k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n * n : ℕ) : ℝ) ^ h * (K / δ ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hK0 hδk.le)
        have : s.card ≤ (n * n) ^ h := by
          rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin]
          exact Nat.choose_le_pow _ _
        exact_mod_cast this
    _ = _ := by ring

theorem thinDensity_nonneg (n : ℕ) : 0 ≤ thinDensity H B n :=
  mul_nonneg (Real.rpow_nonneg copyConst_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- `ρ p̃ = K₁^{1/m} n^{−v/m}`. -/
theorem hostDensity_mul_thinDensity (hH : GirthHyp H h Δ B) {n : ℕ} (hn0 : 0 < n) :
    hostDensity H B n * thinDensity H B n = copyConst V ^ ((H.edgeFinset.card : ℝ)⁻¹) *
      (n : ℝ) ^ (-((Fintype.card V : ℝ) / H.edgeFinset.card)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hm : (H.edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hH.card_edgeFinset_pos.ne'
  rw [hostDensity, thinDensity, mul_left_comm, ← Real.rpow_add hn', hostExpo]
  congr 2
  field_simp
  ring

/-- The exponent of an overlap term:
`(v − |U|) − (v/m)(m − e*(U)) = −(|U| − v e*(U)/m)`. -/
theorem eStar_expo (hH : GirthHyp H h Δ B) (U : Finset V) :
    ((Fintype.card V : ℝ) - U.card) - (Fintype.card V : ℝ) / H.edgeFinset.card *
        ((H.edgeFinset.card - eStar H U : ℕ) : ℝ)
      = -((U.card : ℝ) - (Fintype.card V : ℝ) *
          (if U = univ then (H.edgeFinset.card : ℝ) - 1 else eIn H U) / H.edgeFinset.card) := by
  have hm0 := hH.card_edgeFinset_pos
  have hm : (H.edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hle : eStar H U ≤ H.edgeFinset.card := by
    unfold eStar
    split_ifs
    · omega
    · exact eIn_le U
  rw [Nat.cast_sub hle]
  unfold eStar
  split_ifs
  · rw [Nat.cast_sub (by omega : 1 ≤ H.edgeFinset.card), Nat.cast_one]
    field_simp
    ring
  · field_simp
    ring

/-- **A large overlap sum is unlikely**: on the square host with `n ≥ 2v` and `n ≥ K₁`,
`Pr[W(F(g), p̃) > 1/8] ≤ ∑_{e(U) ≥ 1} 8 · 2^v K₁ · v^{|U|} K₁ 2^{v−|U|} n^{−(|U| − v e*(U)/m)}`. -/
theorem prob_overlap_le (hH : GirthHyp H h Δ B) {n : ℕ} (hn : 2 * Fintype.card V ≤ n)
    (hn0 : 0 < n) (hK : copyConst V ≤ n) :
    ∑ g : Fin n × Fin n → Bool, bernMass (hostDensity H B n) g *
        (if 1 / 8 < overlapSum (presentCopies (Host.square n) H g) (thinDensity H B n)
          then (1 : ℝ) else 0)
      ≤ ∑ U ∈ univ.filter (fun U : Finset V => 1 ≤ eIn H U),
          8 * (2 ^ Fintype.card V * copyConst V) *
            ((Fintype.card V : ℝ) ^ U.card * copyConst V * 2 ^ (Fintype.card V - U.card)) *
            (n : ℝ) ^ (-((U.card : ℝ) - (Fintype.card V : ℝ) *
              (if U = univ then (H.edgeFinset.card : ℝ) - 1 else eIn H U) /
                H.edgeFinset.card)) := by
  set ρ := hostDensity H B n with hρ
  have hρ0 : 0 ≤ ρ := hostDensity_nonneg n
  have hρ1 : ρ ≤ 1 := hostDensity_le_one hH hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  set T := Host.square n
  set m := H.edgeFinset.card with hmdef
  have hm0 : 0 < m := hH.card_edgeFinset_pos
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  set K₁ := copyConst V with hK₁
  set c := K₁ ^ ((m : ℝ)⁻¹) with hc
  set b := (n : ℝ) ^ (-((Fintype.card V : ℝ) / m)) with hb
  set β := ρ * thinDensity H B n with hβ
  have hβcb : β = c * b := hostDensity_mul_thinDensity hH hn0
  have hc1 : 1 ≤ c := Real.one_le_rpow one_le_copyConst (inv_nonneg.2 (Nat.cast_nonneg _))
  have hb0 : 0 ≤ b := Real.rpow_nonneg hn'.le _
  have hβ0 : 0 ≤ β := by rw [hβcb]; positivity
  have hcm : c ^ m = K₁ := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul copyConst_pos.le, inv_mul_cancel₀ hm,
      Real.rpow_one]
  have hbm : b ^ m = ((n : ℝ) ^ Fintype.card V)⁻¹ := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, neg_mul, div_mul_cancel₀ _ hm,
      Real.rpow_neg hn'.le, Real.rpow_natCast]
  have hv1 : 1 ≤ Fintype.card V := by
    obtain ⟨e, -⟩ := card_pos.1 hm0
    induction e using Sym2.ind with
    | h u _ => exact Fintype.card_pos_iff.2 ⟨u⟩
  have hnv : (n : ℝ) ≤ (n : ℝ) ^ Fintype.card V := by
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ Fintype.card V := pow_le_pow_right₀ hn1 hv1
  have hnv0 : 0 < (n : ℝ) ^ Fintype.card V := by positivity
  have hβm : β ^ m = K₁ * ((n : ℝ) ^ Fintype.card V)⁻¹ := by rw [hβcb, mul_pow, hcm, hbm]
  have hβ1 : β ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg hβ0 hm0.ne', hβm, mul_inv_le_iff₀ hnv0, one_mul]
    linarith
  set κ := ∑ U ∈ univ.filter (fun U : Finset V => 1 ≤ eIn H U), (Fintype.card V : ℝ) ^ U.card *
    (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ (Fintype.card V - U.card) *
    β ^ (m - eStar H U) with hκ
  have hκ0 : 0 ≤ κ := sum_nonneg fun U _ => by positivity
  -- the expectation
  have hE : ∑ g : Fin n × Fin n → Bool, bernMass ρ g *
      overlapSum (presentCopies T H g) (thinDensity H B n) ≤ 2 ^ Fintype.card V * K₁ * κ := by
    rw [sum_overlapSum, ← hβ]
    have hMc : ((T.slotCopies H).card : ℝ) ≤ 2 ^ Fintype.card V * (n : ℝ) ^ Fintype.card V := by
      obtain ⟨col⟩ := hH.coloring
      exact_mod_cast (Host.card_slotCopies_square_bounds col hH.noIsolated hn).2
    calc ∑ C ∈ T.slotCopies H, ∑ C' ∈ (T.slotCopies H).filter
          (fun C' => C' ≠ C ∧ (C ∩ C').Nonempty), β ^ (C ∪ C').card
        ≤ ∑ C ∈ T.slotCopies H, β ^ m * κ := by
          refine sum_le_sum fun C hC => ?_
          rw [sum_congr rfl fun C' _ => by rw [card_union_eq_add_sdiff, pow_add], ← mul_sum,
            Host.card_of_mem_slotCopies hC]
          exact mul_le_mul_of_nonneg_left (sum_overlap_ne_le hC hβ0 hβ1) (pow_nonneg hβ0 _)
      _ = ((T.slotCopies H).card : ℝ) * (β ^ m * κ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ Fintype.card V * (n : ℝ) ^ Fintype.card V * (β ^ m * κ) :=
          mul_le_mul_of_nonneg_right hMc (by positivity)
      _ = 2 ^ Fintype.card V * K₁ * κ := by
          rw [hβm]
          field_simp
  have hW0 : ∀ g, 0 ≤ overlapSum (presentCopies T H g) (thinDensity H B n) := fun g =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg (thinDensity_nonneg n) _
  refine (sum_ind_lt_le hρ0 hρ1 _ hW0 (by norm_num : (0 : ℝ) < 1 / 8)).trans ?_
  calc (∑ g : Fin n × Fin n → Bool, bernMass ρ g *
        overlapSum (presentCopies T H g) (thinDensity H B n)) / (1 / 8)
      ≤ (2 ^ Fintype.card V * K₁ * κ) / (1 / 8) := by gcongr
    _ = 8 * (2 ^ Fintype.card V * K₁) * κ := by ring
    _ ≤ _ := by
      rw [hκ, mul_sum]
      refine sum_le_sum fun U hU => ?_
      have hj : m - eStar H U ≤ m := Nat.sub_le _ _
      have hβj : β ^ (m - eStar H U) ≤ K₁ * b ^ (m - eStar H U) := by
        rw [hβcb, mul_pow, ← hcm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 hj) (pow_nonneg hb0 _)
      have hterm : (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ (Fintype.card V - U.card) *
          b ^ (m - eStar H U) = 2 ^ (Fintype.card V - U.card) * (n : ℝ) ^
            (-((U.card : ℝ) - (Fintype.card V : ℝ) *
              (if U = univ then (m : ℝ) - 1 else eIn H U) / m)) := by
        rw [hb, square_term hn0 (card_le_univ U), eStar_expo hH]
      have hpos : 0 ≤ 8 * (2 ^ Fintype.card V * K₁) :=
        mul_nonneg (by norm_num) (mul_nonneg (by positivity) copyConst_pos.le)
      calc 8 * (2 ^ Fintype.card V * K₁) * ((Fintype.card V : ℝ) ^ U.card *
            (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ (Fintype.card V - U.card) *
            β ^ (m - eStar H U))
          ≤ 8 * (2 ^ Fintype.card V * K₁) * ((Fintype.card V : ℝ) ^ U.card *
            (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ (Fintype.card V - U.card) *
            (K₁ * b ^ (m - eStar H U))) := by gcongr
        _ = 8 * (2 ^ Fintype.card V * K₁) * ((Fintype.card V : ℝ) ^ U.card * K₁ *
            ((Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ (Fintype.card V - U.card) *
              b ^ (m - eStar H U))) := by ring
        _ = _ := by rw [hterm]; ring

/-! ## A good host exists -/

/-- A finite sum of decaying powers of `n` tends to zero. -/
theorem tendsto_sum_rpow_neg {α : Type} (s : Finset α) (c ε : α → ℝ) (hε : ∀ a ∈ s, 0 < ε a) :
    Filter.Tendsto (fun n : ℕ => ∑ a ∈ s, c a * (n : ℝ) ^ (-ε a)) Filter.atTop (nhds 0) := by
  have : Filter.Tendsto (fun n : ℕ => ∑ a ∈ s, c a * (n : ℝ) ^ (-ε a)) Filter.atTop
      (nhds (∑ a ∈ s, c a * 0)) :=
    tendsto_finsetSum s fun a ha =>
      ((tendsto_rpow_neg_atTop (hε a ha)).comp tendsto_natCast_atTop_atTop).const_mul (c a)
  simpa using this

/-- **A good host exists for all large `n`** (`high-girth-certificates.tex`, p. 2): for every
`ξ₁ > 0`, for all large `n` some subgraph `g` of `K_{n,n}` has
(P1) at least `n^B / K₁` copies of `H`,
(P2) at most `n^{ξ₁}` copies through every matching with `h` edges, and
(P3) overlap sum `W(F(g), p̃) ≤ 1/8` at `p̃ = K₁^{1/m} n^{−B/m}`. The random host at density
`n^{−α}` fails each with probability below `1/3` (`prob_few_le`, `prob_many_ext_le` with `k`
moments, `k ξ₁ ≥ 2h + 1`, and `prob_overlap_le`). -/
theorem eventually_exists_goodHost (hH : GirthHyp H h Δ B) {ξ₁ : ℝ} (hξ : 0 < ξ₁) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ g : Fin n × Fin n → Bool,
      (n : ℝ) ^ B / copyConst V ≤ (presentCopies (Host.square n) H g).card ∧
      (∀ M : Finset (Fin n × Fin n), M.card = h → IsMatching M →
        (extCount (Host.square n) H M g : ℝ) ≤ (n : ℝ) ^ ξ₁) ∧
      overlapSum (presentCopies (Host.square n) H g) (thinDensity H B n) ≤ 1 / 8 := by
  set k := ⌈(2 * (h : ℝ) + 1) / ξ₁⌉₊ with hk
  have hk0 : k ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
  have hkξ : 2 * (h : ℝ) + 1 ≤ k * ξ₁ := (div_le_iff₀ hξ).1 (Nat.le_ceil _)
  set K := ∏ j ∈ range k, extConst V (2 * h + Fintype.card V * j) with hK
  have hK0 : 0 ≤ K := prod_nonneg fun _ _ => extConst_nonneg _
  have h1 := tendsto_sum_rpow_neg (univ.filter (fun U : Finset V => 1 ≤ eIn H U))
    (fun U => 4 * (2 ^ Fintype.card V * (Fintype.card V).factorial) *
      ((Fintype.card V : ℝ) ^ U.card * 2 ^ (Fintype.card V - U.card)))
    (fun U => (U.card : ℝ) - hostExpo H B * eIn H U)
    (fun U hU => hH.ext_pos (mem_filter.1 hU).2)
  have h2 : Filter.Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop).const_mul K
  have h3 := tendsto_sum_rpow_neg (univ.filter (fun U : Finset V => 1 ≤ eIn H U))
    (fun U => 8 * (2 ^ Fintype.card V * copyConst V) *
      ((Fintype.card V : ℝ) ^ U.card * copyConst V * 2 ^ (Fintype.card V - U.card)))
    (fun U => (U.card : ℝ) - (Fintype.card V : ℝ) *
      (if U = univ then (H.edgeFinset.card : ℝ) - 1 else eIn H U) / H.edgeFinset.card)
    (fun U hU => hH.overlap_pos (mem_filter.1 hU).2)
  filter_upwards [Filter.eventually_ge_atTop (2 * Fintype.card V + ⌈copyConst V⌉₊ + 1),
    h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with n hn e1 e2 e3
  have hn0 : 0 < n := by omega
  have hn2 : 2 * Fintype.card V ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hKn : copyConst V ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈copyConst V⌉₊ ≤ n))
  have hδ : 0 < (n : ℝ) ^ ξ₁ := Real.rpow_pos_of_pos hn' _
  have p1 := prob_few_le hH hn2 hn0
  have p2 := prob_many_ext_le hH hn0 hδ hk0
  have p3 := prob_overlap_le hH hn2 hn0 hKn
  have p2' : ((n * n : ℕ) : ℝ) ^ h * K / ((n : ℝ) ^ ξ₁) ^ k ≤ K * (n : ℝ) ^ (-(1 : ℝ)) := by
    have f1 : ((n * n : ℕ) : ℝ) ^ h = (n : ℝ) ^ ((2 * h : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_mul, ← sq, ← pow_mul]
    have f2 : ((n : ℝ) ^ ξ₁) ^ k = (n : ℝ) ^ (ξ₁ * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    rw [f1, f2, mul_comm, mul_div_assoc, ← Real.rpow_sub hn']
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) hK0
    push_cast
    linarith
  obtain ⟨g, g1, g2, g3⟩ := exists_not_of_sum_lt (hostDensity_nonneg n)
    (hostDensity_le_one hH hn0)
    (fun g => ((presentCopies (Host.square n) H g).card : ℝ) < (n : ℝ) ^ B / copyConst V)
    (fun g => ∃ M ∈ (univ : Finset (Fin n × Fin n)).powersetCard h,
      IsMatching M ∧ (n : ℝ) ^ ξ₁ < (extCount (Host.square n) H M g : ℝ))
    (fun g => 1 / 8 < overlapSum (presentCopies (Host.square n) H g) (thinDensity H B n))
    (by linarith)
  refine ⟨g, not_lt.1 g1, fun M hM hMm => ?_, not_lt.1 g3⟩
  by_contra hlt
  exact g2 ⟨M, mem_powersetCard.2 ⟨subset_univ _, hM⟩, hMm, not_le.1 hlt⟩

end Square

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
