import QuantumQueryProblems.FourCycle.Lower.Rectangles
import QuantumQueryComplexity.Quantum.Records.Domination

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The rectangle-free and planted input laws

The input distributions of the four-cycle lower bound live on the `m = n²` possible edges
`I = Fin n × Fin n` of `K_{n,n}` (rows `L`, columns `U`). For an edge density `0 < p ≤ 1/2`
(`Density`):

* `prior n q` is the product law `ν = Bernoulli(p)^{⊗I}`;
* `negDist n q` is the **negative law** `μ = ν( · | x has no rectangle)`. It is the library's
  conditioned Bernoulli distribution `negCB n q`, whose forbidden sets are the edge sets of the
  `M = C(n,2)²` rectangles (`rectSets n`), so the library's resampling results (Lemmas 4.2, 4.5,
  4.6 of [CGZ] and domination) apply to it;
* `posDist n q C` is the **planted law** `μ_C` of a rectangle `C`: sample the coordinates outside
  `C` from their product law conditioned on `G_C`, then fill in the four edges of `C`. The event
  `G_C` (`PlantOK n C`) says that filling in `C` gives an input whose unique rectangle is `C`. We
  define `μ_C` as `ν` conditioned on "`C` is the unique rectangle present" (`UniqueRect n C`), and
  `posDist_mass` recovers the paper's formula `μ_C(z, C) = ν_{I∖C}(z) / Z_C`;
* `posMix n q` is the **labelled positive law** `μ⁺`: `C` uniform among the rectangles, then
  `y ∼ μ_C`, with `C` kept as a hidden label.

The allowed strings of `negCB n q` are exactly the inputs whose bipartite graph has no four-cycle
(`avoids_negCB_iff`), and two coordinates **interact** at `x` (the library's `CondBern.Interact`,
[CGZ, (4.16)]) exactly when some rectangle contains both and has its other edges present in `x`
(`interact_negCB_iff`).

The normalizing constants are `Z = ν(no rectangle)`, `Z_C = ν_{I∖C}(G_C)` (computed as `ν(G_C)`,
since `G_C` ignores the coordinates of `C`), and `r_C = Z / ((1 − p)⁴ Z_C)`. The input `(z, U)`
of the paper, with outside coordinates `z` and present edges `U ⊆ C`, is `setC n C U x`.

## Main results

* `mass_pos_negDist_iff`, `mass_pos_posDist_iff` — the supports of `μ` and `μ_C`.
* `Z_pos`, `ZC_pos`, `probOf_uniqueRect_pos` — the conditioning denominators are positive.
* `posDist_mass` — `μ_C` agrees with the paper's definition.
* `one_sub_le_probOf_plantOK` — **Lemma "Planting"**: `μ(G_C) ≥ 1 − 4(n − 1)²p³ − 4(n − 1)p²`.
  Under `μ` no rectangle is present, so if filling `C` creates a second rectangle, that rectangle
  shares an edge with `C` and has all its edges outside `C` present. Domination bounds `μ` of this
  increasing event ("some rectangle `C' ≠ C` sharing an edge with `C` has all its edges outside
  `C` present") by its `ν`-probability, and a union bound over the `4(n − 2)²` rectangles sharing
  one edge with `C` (three outside edges each) and the `4(n − 2)` sharing two (two outside edges
  each) finishes the proof.
* `probOf_plantOK_eq`, `rC_eq`, `rC_le` — the identities in the proof of Lemma "local": on `G_C`
  exactly the fifteen proper subsets of `C` give negative inputs, so `μ(G_C) = (1 − p⁴) Z_C / Z`
  and `r_C = (1 − p⁴) / ((1 − p)⁴ μ(G_C))`; in the parameter range `np ≥ 1`, `1000 n²p³ ≤ 1` of
  the lower bound, `r_C ≤ 17`.
* `mass_pos_negDist_setC` — every proper `U ⊊ C` gives a negative input `(z, U)`; in particular
  the five inputs `(z, ∅)` and `(z, {i})`.
* `posDist_mass_eq` — the **mass identity** `μ_C(z, C) = r_C μ(z, ∅)`.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity Finset

/-- **The edge density** of the input laws, `0 < p ≤ 1/2`. -/
structure Density where
  /-- The probability of each edge. -/
  p : ℝ
  pos : 0 < p
  le_half : p ≤ 1 / 2

variable (n : ℕ) (q : Density)

/-- **The forbidden sets**: the edge sets of the rectangles of `K_{n,n}`. -/
def rectSets : Finset (Finset (Fin n × Fin n)) := univ.image Rect.edges

theorem mem_rectSets {S : Finset (Fin n × Fin n)} :
    S ∈ rectSets n ↔ ∃ C : Rect (Fin n) (Fin n), C.edges = S := by
  simp [rectSets]

/-- **Bernoulli(p) inputs conditioned to have no rectangle**, as a conditioned Bernoulli
distribution whose forbidden sets are the rectangles' edge sets ([CGZ, Section 4.3]). -/
noncomputable def negCB : CondBern (Fin n × Fin n) where
  forbidden := rectSets n
  forbidden_nonempty := by
    intro S hS
    obtain ⟨C, rfl⟩ := (mem_rectSets n).mp hS
    exact card_pos.mp (by rw [Rect.card_edges]; norm_num)
  p := q.p
  p_pos := q.pos
  p_le_half := q.le_half

/-- **The product law** `ν = Bernoulli(p)^{⊗I}`. -/
noncomputable def prior : FinDist (Fin n × Fin n → Bool) := (negCB n q).prior

/-- **The negative law** `μ = ν( · | x has no rectangle)`. -/
noncomputable def negDist : FinDist (Fin n × Fin n → Bool) := (negCB n q).dist

/-- The allowed strings of `negCB` are exactly the inputs whose bipartite graph has no
four-cycle. -/
theorem avoids_negCB_iff (x : Fin n × Fin n → Bool) :
    Avoids (negCB n q).forbidden x ↔ ¬ HasFourCycle (bipGraph x) := by
  rw [hasFourCycle_bipGraph_iff, not_exists]
  change Avoids (rectSets n) x ↔ _
  constructor
  · intro h C hC
    obtain ⟨k, hk, hxk⟩ := h _ ((mem_rectSets n).mpr ⟨C, rfl⟩)
    rw [hC k hk] at hxk
    exact Bool.noConfusion hxk
  · intro h S hS
    obtain ⟨C, rfl⟩ := (mem_rectSets n).mp hS
    by_contra! hcon
    exact h C fun e he => by simpa using hcon e he

/-- **Interacting coordinates** of the rectangle law: some rectangle contains `i` and `j` and has
its other edges present in `x`. -/
theorem interact_negCB_iff (i j : Fin n × Fin n) (x : Fin n × Fin n → Bool) :
    (negCB n q).Interact i j x ↔ ∃ C : Rect (Fin n) (Fin n), i ∈ C.edges ∧ j ∈ C.edges ∧
      ∀ k ∈ C.edges, k ≠ i → k ≠ j → x k = true := by
  constructor
  · rintro ⟨S, hS, hi, hj, h⟩
    obtain ⟨C, rfl⟩ := (mem_rectSets n).mp hS
    exact ⟨C, hi, hj, h⟩
  · rintro ⟨C, hi, hj, h⟩
    exact ⟨C.edges, (mem_rectSets n).mpr ⟨C, rfl⟩, hi, hj, h⟩

/-! ## Helpers: events, products and the coordinates of a rectangle -/

section Helpers

variable {Ω ι J : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]

private lemma probOf_congr (ρ : FinDist Ω) {s t : Ω → Prop} [DecidablePred s] [DecidablePred t]
    (h : ∀ ω, s ω ↔ t ω) : ρ.probOf s = ρ.probOf t := by
  unfold FinDist.probOf
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hs : s ω
  · rw [ite_eq_left hs, ite_eq_left ((h ω).mp hs)]
  · rw [ite_eq_right hs, ite_eq_right (mt (h ω).mpr hs)]

private lemma probOf_pos_of_mem (ρ : FinDist Ω) {s : Ω → Prop} [DecidablePred s] {ω : Ω}
    (hs : s ω) (hω : 0 < ρ.mass ω) : 0 < ρ.probOf s := by
  refine Finset.sum_pos' (fun ω' _ => ?_) ⟨ω, Finset.mem_univ _, by rwa [ite_eq_left hs]⟩
  split_ifs
  exacts [ρ.mass_nonneg ω', le_rfl]

private lemma probOf_not (ρ : FinDist Ω) (s : Ω → Prop) [DecidablePred s] :
    ρ.probOf (fun ω => ¬ s ω) = 1 - ρ.probOf s := by
  rw [eq_sub_iff_add_eq, ← ρ.sum_mass]
  unfold FinDist.probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hs : s ω <;> simp [hs]

/-- Monotonicity of probabilities, on the support. -/
private lemma probOf_le_of_imp (ρ : FinDist Ω) {s t : Ω → Prop} [DecidablePred s]
    [DecidablePred t] (h : ∀ ω, 0 < ρ.mass ω → s ω → t ω) : ρ.probOf s ≤ ρ.probOf t := by
  unfold FinDist.probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hs : s ω
  · rcases (ρ.mass_nonneg ω).eq_or_lt with h0 | h0
    · rw [ite_eq_left hs, ← h0]
      split_ifs <;> exact le_rfl
    · rw [ite_eq_left hs, ite_eq_left (h ω h0 hs)]
  · rw [ite_eq_right hs]
    split_ifs
    exacts [ρ.mass_nonneg ω, le_rfl]

/-- The union bound. -/
private lemma probOf_le_sum (ρ : FinDist Ω) (N : Finset J) (E : J → Ω → Prop)
    [∀ j, DecidablePred (E j)] {s : Ω → Prop} [DecidablePred s]
    (hs : ∀ ω, s ω → ∃ j ∈ N, E j ω) : ρ.probOf s ≤ ∑ j ∈ N, ρ.probOf (E j) := by
  unfold FinDist.probOf
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hnn : ∀ j ∈ N, 0 ≤ if E j ω then ρ.mass ω else 0 := fun j _ => by
    split_ifs
    exacts [ρ.mass_nonneg ω, le_rfl]
  split_ifs with h
  · obtain ⟨j, hj, hE⟩ := hs ω h
    calc ρ.mass ω = if E j ω then ρ.mass ω else 0 := (ite_eq_left hE).symm
      _ ≤ _ := Finset.single_le_sum hnn hj
  · exact Finset.sum_nonneg hnn

/-- **Independence** under the product measure: an event depending only on the coordinates in
`S` and an event depending only on the coordinates outside `S` are independent. The proof
reindexes pairs of strings by swapping their coordinates outside `S`. -/
private lemma sum_bernMass_and (p : ℝ) (S : Finset ι) (a b : (ι → Bool) → Prop)
    [DecidablePred a] [DecidablePred b]
    (ha : ∀ x y, (∀ i ∈ S, x i = y i) → (a x ↔ a y))
    (hb : ∀ x y, (∀ i ∉ S, x i = y i) → (b x ↔ b y)) :
    (∑ x, if a x ∧ b x then bernMass p x else 0)
      = (∑ x, if a x then bernMass p x else 0) * ∑ x, if b x then bernMass p x else 0 := by
  let σ : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) := fun z =>
    (fun i => if i ∈ S then z.1 i else z.2 i, fun i => if i ∈ S then z.2 i else z.1 i)
  have hσ : Function.Involutive σ := fun z => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases hi : i ∈ S <;> simp [σ, hi]
  have hm : ∀ z, bernMass p (σ z).1 * bernMass p (σ z).2 = bernMass p z.1 * bernMass p z.2 := by
    intro z
    simp only [bernMass, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [σ, hi]
    · simp [σ, hi, mul_comm]
  have key : ∀ z, ((if a (σ z).1 then bernMass p (σ z).1 else 0) *
      if b (σ z).2 then bernMass p (σ z).2 else 0)
      = (if a z.1 ∧ b z.1 then bernMass p z.1 else 0) * bernMass p z.2 := by
    intro z
    have h1 : a (σ z).1 ↔ a z.1 := ha _ _ fun i hi => by simp [σ, hi]
    have h2 : b (σ z).2 ↔ b z.1 := hb _ _ fun i hi => by simp [σ, hi]
    by_cases ha' : a z.1 <;> by_cases hb' : b z.1 <;> simp [h1, h2, ha', hb', hm z]
  calc (∑ x, if a x ∧ b x then bernMass p x else 0)
      = ∑ x, ∑ y, (if a x ∧ b x then bernMass p x else 0) * bernMass p y := by
        simp [← Finset.mul_sum, sum_bernMass]
    _ = ∑ z : (ι → Bool) × (ι → Bool),
          (if a z.1 ∧ b z.1 then bernMass p z.1 else 0) * bernMass p z.2 :=
        (Fintype.sum_prod_type' (fun x y =>
          (if a x ∧ b x then bernMass p x else 0) * bernMass p y)).symm
    _ = ∑ z : (ι → Bool) × (ι → Bool), ((if a (σ z).1 then bernMass p (σ z).1 else 0) *
          if b (σ z).2 then bernMass p (σ z).2 else 0) :=
        Finset.sum_congr rfl fun z _ => (key z).symm
    _ = ∑ z : (ι → Bool) × (ι → Bool), ((if a z.1 then bernMass p z.1 else 0) *
          if b z.2 then bernMass p z.2 else 0) :=
        Equiv.sum_comp hσ.toPerm (fun z => (if a z.1 then bernMass p z.1 else 0) *
          if b z.2 then bernMass p z.2 else 0)
    _ = _ := by
        rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type' (fun x y =>
          (if a x then bernMass p x else 0) * if b y then bernMass p y else 0)]

/-- Under the product measure, all coordinates of `S` are present with probability `p^|S|`. -/
private lemma sum_bernMass_allTrue (p : ℝ) (S : Finset ι) (s : (ι → Bool) → Prop)
    [DecidablePred s] (hs : ∀ x, s x ↔ ∀ i ∈ S, x i = true) :
    (∑ x, if s x then bernMass p x else 0) = p ^ S.card := by
  have h : ∀ x : ι → Bool, (if s x then bernMass p x else 0)
      = ∏ i, if i ∈ S then (if x i then p else 0) else (if x i then p else 1 - p) := by
    intro x
    by_cases hx : s x
    · rw [ite_eq_left hx, bernMass]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [hi, (hs x).mp hx i hi]
      · simp [hi]
    · rw [ite_eq_right hx]
      obtain ⟨i, hi, hxi⟩ : ∃ i ∈ S, x i = false := by
        by_contra! hcon
        exact hx ((hs x).mpr fun i hi => by simpa using hcon i hi)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hxi])).symm
  have h2 : ∀ i, (∑ b : Bool, if i ∈ S then (if b then p else 0) else (if b then p else 1 - p))
      = if i ∈ S then p else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [Finset.sum_congr rfl fun x _ => h x, ← Fintype.prod_sum
    (fun i (b : Bool) => if i ∈ S then (if b then p else 0) else (if b then p else 1 - p)),
    Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

private lemma condBern_mass_of_avoids (μ : CondBern ι) {x : ι → Bool}
    (h : Avoids μ.forbidden x) : μ.dist.mass x = bernMass μ.p x / μ.normConst := by
  change μ.rawMass x = _
  rw [CondBern.rawMass, ite_eq_left h]

end Helpers

private lemma density_one_sub_pos : 0 < 1 - q.p := by linarith [q.le_half]

private lemma density_one_sub_pow_four_pos : 0 < 1 - q.p ^ 4 :=
  sub_pos.mpr (pow_lt_one₀ q.pos.le (by linarith [q.le_half]) (by norm_num))

private lemma bernMass_density_pos {ι : Type} [Fintype ι] (x : ι → Bool) :
    0 < bernMass q.p x :=
  Finset.prod_pos fun i _ => by
    split_ifs
    exacts [q.pos, density_one_sub_pos q]

private lemma prior_mass (x : Fin n × Fin n → Bool) : (prior n q).mass x = bernMass q.p x := rfl

private lemma prior_mass_pos (x : Fin n × Fin n → Bool) : 0 < (prior n q).mass x :=
  bernMass_density_pos q x

/-- The allowed strings of `negCB` are the inputs with no rectangle present. -/
private lemma avoids_negCB_iff_rect (x : Fin n × Fin n → Bool) :
    Avoids (negCB n q).forbidden x ↔ ∀ C : Rect (Fin n) (Fin n), ¬ C.Present x := by
  rw [avoids_negCB_iff, hasFourCycle_bipGraph_iff, not_exists]

private lemma rect_edges_nonempty (C : Rect (Fin n) (Fin n)) : C.edges.Nonempty :=
  card_pos.mp (by rw [Rect.card_edges]; norm_num)

/-- A rectangle whose edges lie among those of `C` is `C`. -/
private lemma rect_eq_of_subset {C C' : Rect (Fin n) (Fin n)} (h : C'.edges ⊆ C.edges) :
    C' = C :=
  Rect.eq_of_three_le_card_inter (by rw [inter_eq_left.mpr h, Rect.card_edges]; norm_num)

private lemma present_mono {C : Rect (Fin n) (Fin n)} {x y : Fin n × Fin n → Bool}
    (h : ∀ i, x i = true → y i = true) (hx : C.Present x) : C.Present y :=
  fun i hi => h i (hx i hi)

private lemma present_congr (C : Rect (Fin n) (Fin n)) {x y : Fin n × Fin n → Bool}
    (h : ∀ i ∈ C.edges, x i = y i) : C.Present x ↔ C.Present y := by
  unfold Rect.Present
  exact forall₂_congr fun i hi => by rw [h i hi]

private lemma probOf_prior_and (C : Rect (Fin n) (Fin n)) (a b : (Fin n × Fin n → Bool) → Prop)
    [DecidablePred a] [DecidablePred b]
    (ha : ∀ x y, (∀ i ∈ C.edges, x i = y i) → (a x ↔ a y))
    (hb : ∀ x y, (∀ i ∉ C.edges, x i = y i) → (b x ↔ b y)) :
    (prior n q).probOf (fun x => a x ∧ b x) = (prior n q).probOf a * (prior n q).probOf b :=
  sum_bernMass_and q.p C.edges a b ha hb

private lemma probOf_prior_allTrue (S : Finset (Fin n × Fin n))
    (s : (Fin n × Fin n → Bool) → Prop) [DecidablePred s]
    (hs : ∀ x, s x ↔ ∀ i ∈ S, x i = true) :
    (prior n q).probOf s = q.p ^ S.card :=
  sum_bernMass_allTrue q.p S s hs

private lemma probOf_present (C : Rect (Fin n) (Fin n)) :
    (prior n q).probOf C.Present = q.p ^ 4 := by
  rw [probOf_prior_allTrue n q C.edges C.Present fun _ => Iff.rfl, Rect.card_edges]

/-- The support of `μ` is the set of rectangle-free inputs. -/
theorem mass_pos_negDist_iff (x : Fin n × Fin n → Bool) :
    0 < (negDist n q).mass x ↔ ∀ C : Rect (Fin n) (Fin n), ¬ C.Present x :=
  ((negCB n q).mass_pos_iff x).trans (avoids_negCB_iff_rect n q x)

/-! ## The planted distributions -/

/-- `x` with the coordinates of `C` replaced by the indicator of `U`: the input `(z, U)` of the
paper, where `z` is the restriction of `x` to the coordinates outside `C`. Coordinates outside
`C` are unchanged. -/
def setC (C : Rect (Fin n) (Fin n)) (U : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) :
    Fin n × Fin n → Bool :=
  fun i => if i ∈ C.edges then decide (i ∈ U) else x i

/-- `C` is **the unique rectangle present** in `y`. -/
def UniqueRect (C : Rect (Fin n) (Fin n)) (y : Fin n × Fin n → Bool) : Prop :=
  ∀ C' : Rect (Fin n) (Fin n), C'.Present y ↔ C' = C

instance (C : Rect (Fin n) (Fin n)) : DecidablePred (UniqueRect n C) := fun _ => by
  unfold UniqueRect; infer_instance

/-- **The event `G_C`**: filling in the four edges of `C` gives an input whose unique rectangle
is `C`. It depends only on the coordinates outside `C`. -/
def PlantOK (C : Rect (Fin n) (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  UniqueRect n C (setC n C C.edges x)

instance (C : Rect (Fin n) (Fin n)) : DecidablePred (PlantOK n C) := fun _ => by
  unfold PlantOK; infer_instance

private lemma setC_self_of_present {C : Rect (Fin n) (Fin n)} {y : Fin n × Fin n → Bool}
    (h : C.Present y) : setC n C C.edges y = y := by
  funext i
  by_cases hi : i ∈ C.edges
  · simp [setC, hi, h i hi]
  · simp [setC, hi]

private lemma present_setC_self (C : Rect (Fin n) (Fin n)) (x : Fin n × Fin n → Bool) :
    C.Present (setC n C C.edges x) := fun i hi => by simp [setC, hi]

private lemma setC_self_of_true (C : Rect (Fin n) (Fin n)) {x : Fin n × Fin n → Bool}
    {i : Fin n × Fin n} (hx : x i = true) : setC n C C.edges x i = true := by
  by_cases hi : i ∈ C.edges <;> simp [setC, hi, hx]

private lemma of_setC_of_present {C : Rect (Fin n) (Fin n)} {y : Fin n × Fin n → Bool}
    (h : C.Present y) (U : Finset (Fin n × Fin n)) {i : Fin n × Fin n}
    (hi : setC n C U y i = true) : y i = true := by
  by_cases hi' : i ∈ C.edges
  · exact h i hi'
  · simpa [setC, hi'] using hi

private lemma bernMass_setC (C : Rect (Fin n) (Fin n)) (U : Finset (Fin n × Fin n))
    (y : Fin n × Fin n → Bool) :
    bernMass q.p (setC n C U y)
      = (∏ i ∈ C.edges, if i ∈ U then q.p else 1 - q.p)
        * ∏ i ∈ C.edgesᶜ, if y i then q.p else 1 - q.p := by
  rw [bernMass, ← Finset.prod_mul_prod_compl C.edges]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    by_cases hU : i ∈ U <;> simp [setC, hi, hU]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_compl] at hi
    simp [setC, hi]

/-- `G_C` ignores the coordinates of `C`. -/
private lemma plantOK_congr (C : Rect (Fin n) (Fin n)) {x y : Fin n × Fin n → Bool}
    (h : ∀ i ∉ C.edges, x i = y i) : PlantOK n C x ↔ PlantOK n C y := by
  have : setC n C C.edges x = setC n C C.edges y := by
    funext i
    by_cases hi : i ∈ C.edges
    · simp [setC, hi]
    · simp [setC, hi, h i hi]
  unfold PlantOK
  rw [this]

/-- The indicator of the edges of `C` has `C` as its unique rectangle. -/
private lemma uniqueRect_indicator (C : Rect (Fin n) (Fin n)) :
    UniqueRect n C (fun i => decide (i ∈ C.edges)) := by
  intro C'
  constructor
  · intro h
    exact rect_eq_of_subset n fun i hi => by simpa using h i hi
  · rintro rfl i hi
    simpa using hi

/-- `C` is the unique rectangle present iff `C` is present and `G_C` holds. -/
theorem uniqueRect_iff (C : Rect (Fin n) (Fin n)) (y : Fin n × Fin n → Bool) :
    UniqueRect n C y ↔ C.Present y ∧ PlantOK n C y := by
  constructor
  · intro h
    have hP : C.Present y := (h C).mpr rfl
    refine ⟨hP, ?_⟩
    unfold PlantOK
    rwa [setC_self_of_present n hP]
  · rintro ⟨hP, hOK⟩
    unfold PlantOK at hOK
    rwa [setC_self_of_present n hP] at hOK

/-- All-zero outside coordinates lie in `G_C`, so `C` is the unique rectangle with positive prior
probability. -/
theorem probOf_uniqueRect_pos (C : Rect (Fin n) (Fin n)) :
    0 < (prior n q).probOf (UniqueRect n C) :=
  probOf_pos_of_mem _ (uniqueRect_indicator n C) (prior_mass_pos n q _)

/-- **The planted law** `μ_C`: the prior conditioned on `C` being the unique rectangle present,
that is, outside coordinates from the product law conditioned on `G_C`, then `C` filled in. -/
noncomputable def posDist (C : Rect (Fin n) (Fin n)) : FinDist (Fin n × Fin n → Bool) :=
  (prior n q).condOn (UniqueRect n C) (probOf_uniqueRect_pos n q C)

/-- The support of `μ_C`. -/
theorem mass_pos_posDist_iff (C : Rect (Fin n) (Fin n)) (y : Fin n × Fin n → Bool) :
    0 < (posDist n q C).mass y ↔ UniqueRect n C y := by
  rw [posDist, FinDist.mass_pos_condOn_iff]
  exact and_iff_left (prior_mass_pos n q y)

/-- **The labelled positive law** `μ⁺`: a uniformly random rectangle `C` (kept as a hidden
label), then `y ∼ μ_C`. The algorithm only sees `y`. -/
noncomputable def posMix [Nonempty (Rect (Fin n) (Fin n))] :
    FinDist (Rect (Fin n) (Fin n) × (Fin n × Fin n → Bool)) :=
  FinDist.mixture (FinDist.uniform (Rect (Fin n) (Fin n))) (posDist n q)

/-! ## Normalizing constants -/

/-- `Z = ν(no rectangle)`. -/
noncomputable def Z : ℝ := (negCB n q).normConst

/-- `Z_C = ν(G_C)`; since `G_C` ignores the coordinates of `C`, this is the outside product law's
mass of `G_C`. -/
noncomputable def ZC (C : Rect (Fin n) (Fin n)) : ℝ := (prior n q).probOf (PlantOK n C)

/-- `r_C = Z / ((1 − p)⁴ Z_C)`. -/
noncomputable def rC (C : Rect (Fin n) (Fin n)) : ℝ := Z n q / ((1 - q.p) ^ 4 * ZC n q C)

theorem Z_eq : Z n q = (prior n q).probOf (fun x => ∀ C : Rect (Fin n) (Fin n), ¬ C.Present x) := by
  rw [Z, CondBern.normConst_eq_probOf]
  exact probOf_congr _ (avoids_negCB_iff_rect n q)

theorem Z_pos : 0 < Z n q := (negCB n q).normConst_pos

theorem ZC_pos (C : Rect (Fin n) (Fin n)) : 0 < ZC n q C :=
  probOf_pos_of_mem _ ((uniqueRect_iff n C _).mp (uniqueRect_indicator n C)).2
    (prior_mass_pos n q _)

theorem rC_pos (C : Rect (Fin n) (Fin n)) : 0 < rC n q C :=
  div_pos (Z_pos n q) (mul_pos (pow_pos (density_one_sub_pos q) 4) (ZC_pos n q C))

theorem probOf_uniqueRect_eq (C : Rect (Fin n) (Fin n)) :
    (prior n q).probOf (UniqueRect n C) = q.p ^ 4 * ZC n q C := by
  rw [probOf_congr _ (uniqueRect_iff n C), ZC, ← probOf_present n q C]
  exact probOf_prior_and n q C _ _ (fun _ _ h => present_congr n C h)
    (fun _ _ h => plantOK_congr n C h)

/-- The mass of `μ_C`: the product weight of the coordinates outside `C`, normalized by `Z_C`. -/
theorem posDist_mass (C : Rect (Fin n) (Fin n)) (y : Fin n × Fin n → Bool) :
    (posDist n q C).mass y
      = if UniqueRect n C y then
          (∏ i ∈ C.edgesᶜ, if y i then q.p else 1 - q.p) / ZC n q C
        else 0 := by
  rw [posDist, FinDist.condOn_mass]
  by_cases h : UniqueRect n C y
  · have hP : C.Present y := (h C).mpr rfl
    have hp4 : q.p ^ 4 ≠ 0 := (pow_pos q.pos 4).ne'
    rw [ite_eq_left h, ite_eq_left h, probOf_uniqueRect_eq, prior_mass,
      ← setC_self_of_present n hP, bernMass_setC, setC_self_of_present n hP,
      Finset.prod_congr rfl (g := fun _ => q.p) fun i hi => by simp [hi],
      Finset.prod_const, Rect.card_edges, mul_div_mul_left _ _ hp4]
  · rw [ite_eq_right h, ite_eq_right h]

/-- **Lemma (Planting).** `μ(G_C) ≥ 1 − 4(n − 1)²p³ − 4(n − 1)p²`. -/
theorem one_sub_le_probOf_plantOK (C : Rect (Fin n) (Fin n)) :
    1 - 4 * ((n : ℝ) - 1) ^ 2 * q.p ^ 3 - 4 * ((n : ℝ) - 1) * q.p ^ 2
      ≤ (negDist n q).probOf (PlantOK n C) := by
  -- The rectangles sharing exactly one, respectively two, edges with `C`.
  obtain ⟨N₁, hN₁⟩ : ∃ N, N = univ.filter fun C' : Rect (Fin n) (Fin n) =>
      #(C'.edges ∩ C.edges) = 1 := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N, N = univ.filter fun C' : Rect (Fin n) (Fin n) =>
      #(C'.edges ∩ C.edges) = 2 := ⟨_, rfl⟩
  -- (a) on the support of `μ`, if `G_C` fails then some `C' ∈ N₁ ∪ N₂` has all of its edges
  -- outside `C` present.
  have ha : ∀ x, 0 < (negDist n q).mass x → ¬ PlantOK n C x →
      ∃ C' ∈ N₁ ∪ N₂, ∀ i ∈ C'.edges \ C.edges, x i = true := by
    intro x hx hok
    rw [mass_pos_negDist_iff] at hx
    unfold PlantOK UniqueRect at hok
    obtain ⟨C', hne, hP⟩ : ∃ C', C' ≠ C ∧ C'.Present (setC n C C.edges x) := by
      by_contra! hcon
      refine hok fun C' => ⟨fun hp => ?_, fun h => h ▸ present_setC_self n C x⟩
      by_contra hne
      exact hcon C' hne hp
    have hn : (C'.edges ∩ C.edges).Nonempty := by
      by_contra hemp
      refine hx C' fun i hi => ?_
      have hiC : i ∉ C.edges := fun h => hemp ⟨i, mem_inter.mpr ⟨hi, h⟩⟩
      simpa [setC, hiC] using hP i hi
    have h3 : #(C'.edges ∩ C.edges) < 3 := by
      by_contra h
      exact hne (Rect.eq_of_three_le_card_inter (by omega))
    have h0 := hn.card_pos
    refine ⟨C', ?_, fun i hi => ?_⟩
    · rw [hN₁, hN₂, mem_union, mem_filter, mem_filter]
      simp only [mem_univ, true_and]
      omega
    · rw [mem_sdiff] at hi
      simpa [setC, hi.2] using hP i hi.1
  -- (b) the event is increasing, so domination applies.
  have hup : IsUpperSet {x : Fin n × Fin n → Bool |
      ∃ C' ∈ N₁ ∪ N₂, ∀ i ∈ C'.edges \ C.edges, x i = true} := by
    intro a b hab hamem
    obtain ⟨C', hC', hE⟩ := hamem
    refine ⟨C', hC', fun i hi => ?_⟩
    have := hab i
    rw [hE i hi] at this
    exact top_le_iff.mp this
  -- (c) the union bound.
  have hE : ∀ C' : Rect (Fin n) (Fin n), (prior n q).probOf
      (fun x => ∀ i ∈ C'.edges \ C.edges, x i = true) = q.p ^ (4 - #(C'.edges ∩ C.edges)) := by
    intro C'
    rw [probOf_prior_allTrue n q _ _ fun _ => Iff.rfl]
    have := card_sdiff_add_card_inter C'.edges C.edges
    rw [Rect.card_edges] at this
    congr 1
    omega
  have hn2 : 2 ≤ n := by
    have h := card_le_univ C.rows
    rwa [C.1.2, Fintype.card_fin] at h
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn2]
    norm_num
  have hdisj : Disjoint N₁ N₂ := by
    rw [hN₁, hN₂]
    exact disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hνU : (prior n q).probOf
      (fun x => ∃ C' ∈ N₁ ∪ N₂, ∀ i ∈ C'.edges \ C.edges, x i = true)
      ≤ 4 * ((n : ℝ) - 1) ^ 2 * q.p ^ 3 + 4 * ((n : ℝ) - 1) * q.p ^ 2 := by
    calc _ ≤ ∑ C' ∈ N₁ ∪ N₂, (prior n q).probOf
            (fun x => ∀ i ∈ C'.edges \ C.edges, x i = true) :=
          probOf_le_sum (prior n q) (N₁ ∪ N₂)
            (fun C' x => ∀ i ∈ C'.edges \ C.edges, x i = true)
            (s := fun x => ∃ C' ∈ N₁ ∪ N₂, ∀ i ∈ C'.edges \ C.edges, x i = true)
            fun _ hx => hx
      _ = ∑ _C' ∈ N₁, q.p ^ 3 + ∑ _C' ∈ N₂, q.p ^ 2 := by
          rw [sum_union hdisj]
          congr 1
          · refine sum_congr rfl fun C' hC' => ?_
            rw [hN₁, mem_filter] at hC'
            rw [hE, hC'.2]
          · refine sum_congr rfl fun C' hC' => ?_
            rw [hN₂, mem_filter] at hC'
            rw [hE, hC'.2]
      _ = 4 * ((n : ℝ) - 2) ^ 2 * q.p ^ 3 + 4 * ((n : ℝ) - 2) * q.p ^ 2 := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hN₁, hN₂, card_share_one_fin,
            card_share_two_fin]
          push_cast
          rw [hcast]
      _ ≤ 4 * ((n : ℝ) - 1) ^ 2 * q.p ^ 3 + 4 * ((n : ℝ) - 1) * q.p ^ 2 := by
          have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          have hsq : ((n : ℝ) - 2) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
          have hp3 : 0 ≤ q.p ^ 3 := (pow_pos q.pos 3).le
          have hp2 : 0 ≤ q.p ^ 2 := (pow_pos q.pos 2).le
          nlinarith [mul_le_mul_of_nonneg_right hsq hp3,
            mul_le_mul_of_nonneg_right (show (n : ℝ) - 2 ≤ (n : ℝ) - 1 by linarith) hp2]
  have hμU : (negDist n q).probOf
      (fun x => ∃ C' ∈ N₁ ∪ N₂, ∀ i ∈ C'.edges \ C.edges, x i = true)
      ≤ (prior n q).probOf
      (fun x => ∃ C' ∈ N₁ ∪ N₂, ∀ i ∈ C'.edges \ C.edges, x i = true) :=
    (negCB n q).probOf_le_prior _ hup
  have hnot := probOf_le_of_imp (negDist n q) ha
  rw [probOf_not] at hnot
  linarith

/-- `μ(G_C) = (1 − p⁴) Z_C / Z`. -/
theorem probOf_plantOK_eq (C : Rect (Fin n) (Fin n)) :
    (negDist n q).probOf (PlantOK n C) = (1 - q.p ^ 4) * ZC n q C / Z n q := by
  have h1 : (negDist n q).probOf (PlantOK n C)
      = (prior n q).probOf (fun x => Avoids (negCB n q).forbidden x ∧ PlantOK n C x)
        / Z n q := by
    rw [negDist, CondBern.dist_eq_condOn, FinDist.probOf_condOn]
    rfl
  -- On `G_C`, an input is rectangle-free iff `C` is absent.
  have h2 : (prior n q).probOf (fun x => Avoids (negCB n q).forbidden x ∧ PlantOK n C x)
      = (prior n q).probOf (fun x => ¬ C.Present x ∧ PlantOK n C x) := by
    refine probOf_congr _ fun x => ?_
    rw [avoids_negCB_iff_rect]
    constructor
    · exact fun h => ⟨h.1 C, h.2⟩
    · rintro ⟨hC, hok⟩
      refine ⟨fun C' hC' => hC ?_, hok⟩
      have := (hok C').mp (present_mono n (fun i hi => setC_self_of_true n C hi) hC')
      exact this ▸ hC'
  rw [h1, h2, probOf_prior_and n q C _ _ (fun _ _ h => not_congr (present_congr n C h))
    (fun _ _ h => plantOK_congr n C h), probOf_not, probOf_present, ZC]

/-- **The mass ratio** `r_C = (1 − p⁴) / ((1 − p)⁴ μ(G_C))`. -/
theorem rC_eq (C : Rect (Fin n) (Fin n)) :
    rC n q C = (1 - q.p ^ 4) / ((1 - q.p) ^ 4 * (negDist n q).probOf (PlantOK n C)) := by
  have h1 := (density_one_sub_pow_four_pos q).ne'
  have h2 := (Z_pos n q).ne'
  have h3 := (ZC_pos n q C).ne'
  have h4 := (density_one_sub_pos q).ne'
  rw [probOf_plantOK_eq, rC]
  field_simp

/-- In the parameter range of the lower bound, `r_C ≤ 17`. -/
theorem rC_le (C : Rect (Fin n) (Fin n)) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) : rC n q C ≤ 17 := by
  have hμ := one_sub_le_probOf_plantOK n q C
  have hp := q.pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn : (1 : ℝ) ≤ n := by
    have := mul_le_mul_of_nonneg_left q.le_half hn0
    linarith
  -- The first error term: `4(n − 1)²p³ ≤ 4n²p³ ≤ 0.004`.
  have e1 : 4 * ((n : ℝ) - 1) ^ 2 * q.p ^ 3 ≤ 4 * (n : ℝ) ^ 2 * q.p ^ 3 := by
    have hsq : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hsq (pow_pos hp 3).le
    linarith
  -- The second: `4(n − 1)p² ≤ 4np² ≤ 4n²p³ ≤ 0.004`, as `np ≥ 1`.
  have e2 : (n : ℝ) * q.p ^ 2 ≤ (n : ℝ) ^ 2 * q.p ^ 3 := by
    have h0 : 0 ≤ (n : ℝ) * q.p ^ 2 := by positivity
    calc (n : ℝ) * q.p ^ 2 = (n * q.p ^ 2) * 1 := by ring
      _ ≤ (n * q.p ^ 2) * (n * q.p) := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  have e3 : 4 * ((n : ℝ) - 1) * q.p ^ 2 ≤ 4 * (n : ℝ) * q.p ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show (n : ℝ) - 1 ≤ n by linarith) (pow_pos hp 2).le
    linarith
  have hμ' : 992 / 1000 ≤ (negDist n q).probOf (PlantOK n C) := by linarith
  have hp1 : (1 / 2 : ℝ) ≤ 1 - q.p := by linarith [q.le_half]
  have hp4 : (1 / 2 : ℝ) ^ 4 ≤ (1 - q.p) ^ 4 := pow_le_pow_left₀ (by norm_num) hp1 4
  have hpos : 0 < (1 - q.p) ^ 4 * (negDist n q).probOf (PlantOK n C) :=
    mul_pos (pow_pos (density_one_sub_pos q) 4) (by linarith)
  have hprod : (1 / 2 : ℝ) ^ 4 * (992 / 1000)
      ≤ (1 - q.p) ^ 4 * (negDist n q).probOf (PlantOK n C) :=
    mul_le_mul hp4 hμ' (by norm_num) (pow_pos (density_one_sub_pos q) 4).le
  have hp4' : 0 ≤ q.p ^ 4 := (pow_pos q.pos 4).le
  rw [rC_eq, div_le_iff₀ hpos]
  linarith

/-- The five inputs `(z, ∅)` and `(z, {i})` of a planted input are negative. -/
theorem mass_pos_negDist_setC (C : Rect (Fin n) (Fin n)) {y : Fin n × Fin n → Bool}
    (hy : UniqueRect n C y) {U : Finset (Fin n × Fin n)} (hU : U ⊂ C.edges) :
    0 < (negDist n q).mass (setC n C U y) := by
  rw [mass_pos_negDist_iff]
  intro C' hC'
  have hPy : C.Present y := (hy C).mpr rfl
  have hC'C : C' = C :=
    (hy C').mp (present_mono n (fun i hi => of_setC_of_present n hPy U hi) hC')
  rw [hC'C] at hC'
  obtain ⟨i, hi, hiU⟩ := exists_of_ssubset hU
  have := hC' i hi
  simp [setC, hi, hiU] at this

/-- **Mass identity**: `μ_C(z, C) = r_C · μ(z, ∅)` on the support of `μ_C`. -/
theorem posDist_mass_eq (C : Rect (Fin n) (Fin n)) {y : Fin n × Fin n → Bool}
    (hy : UniqueRect n C y) :
    (posDist n q C).mass y = rC n q C * (negDist n q).mass (setC n C ∅ y) := by
  have hpos := mass_pos_negDist_setC n q C hy (rect_edges_nonempty n C).empty_ssubset
  have hav : Avoids (negCB n q).forbidden (setC n C ∅ y) :=
    ((negCB n q).mass_pos_iff _).mp hpos
  have hm : (negDist n q).mass (setC n C ∅ y) = bernMass q.p (setC n C ∅ y) / Z n q :=
    condBern_mass_of_avoids (negCB n q) hav
  have hprod : (∏ i ∈ C.edges, if i ∈ (∅ : Finset (Fin n × Fin n)) then q.p else 1 - q.p)
      = (1 - q.p) ^ 4 := by
    simp [Rect.card_edges]
  have h2 := (Z_pos n q).ne'
  have h3 := (ZC_pos n q C).ne'
  have h4 := (density_one_sub_pos q).ne'
  rw [posDist_mass, ite_eq_left hy, hm, bernMass_setC, hprod, rC]
  field_simp

end QuantumQueryProblems.FourCycle
