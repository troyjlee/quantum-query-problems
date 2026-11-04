import QuantumQueryProblems.Triangle.Lower.Graph
import QuantumQueryComplexity.Quantum.Records.Domination

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The negative and planted input distributions

The distributions of Cornelissen–Gilani–Zhou [CGZ, Section 5.1], for a host graph `G` and an edge
density `0 < p ≤ 1/2` (`Density`).

* `prior G q` is `ν = Bernoulli(p)^{⊗I}` on subgraphs of `G`.
* `negDist G q` is `μ₋ = ν( · | Ω₋)`, where `Ω₋` is the set of triangle-free subgraphs.  It is
  the conditioned Bernoulli distribution `negCB G q` of CGZ Section 4.3, whose forbidden sets are
  the edge sets of the candidates.  The milestone-5 library results apply to it.
* `posDist G q T` is the planted distribution `μ_T`: sample the edges outside `T` from
  `ν_T̄( · | G_T)` and add the three edges of `T`.  `G_T` (`PlantOK G T`) is the event that
  filling in `T` gives a subgraph whose only candidate is `T`.  We define `μ_T` as `ν`
  conditioned on "`T` is the unique candidate present" (`UniqueTri G T`), and `posDist_mass`
  recovers the paper's formula `μ_T(z, 1_T) = ν_T̄(z) / Z_T`.
* `posMix G q` is the labelled positive distribution: `T` uniform among the candidates, then
  `y ∼ μ_T`, with `T` kept as a hidden label.

The normalizing constants are `Z = ν(Ω₋)`, `Z_T = ν_T̄(G_T)` (computed as `ν(G_T)`, since `G_T`
ignores the coordinates of `T`), and `r_T = Z / ((1 − p)³ Z_T)`.

## Main results

* `Z_pos`, `ZT_pos`, `probOf_uniqueTri_pos` — the conditioning denominators are positive.
* `posDist_mass` — `μ_T` agrees with the paper's definition.
* `one_sub_le_probOf_plantOK` — **planting locality (5.5)**: `μ₋(G_T) ≥ 1 − 3Δp²`.
* `probOf_plantOK_eq`, `rT_eq`, `rT_le` — **(5.6)**: `μ₋(G_T) = (1 − p³) Z_T / Z`, and
  `r_T ≤ 9` when `100 Δ p² ≤ 1`.
* `posDist_mass_eq` — **(5.8)**: `μ_T(y) = r_T μ₋(y^∅)`.
* `mass_pos_negDist_setT` — every proper `U ⊊ T` gives a negative input `y^U`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity
open scoped Matrix

/-- **The edge density** of the input distributions, `0 < p ≤ 1/2`. -/
structure Density where
  /-- The probability of each edge. -/
  p : ℝ
  pos : 0 < p
  le_half : p ≤ 1 / 2

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density)

/-! ## Helpers: events, products and the coordinates of a candidate -/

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
`S` and an event depending only on the coordinates outside `S` are independent.  The proof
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

private lemma density_one_sub_cube_pos : 0 < 1 - q.p ^ 3 :=
  sub_pos.mpr (pow_lt_one₀ q.pos.le (by linarith [q.le_half]) (by norm_num))

private lemma bernMass_density_pos {ι : Type} [Fintype ι] (x : ι → Bool) :
    0 < bernMass q.p x :=
  Finset.prod_pos fun i _ => by
    split_ifs
    exacts [q.pos, density_one_sub_pos q]

private lemma setT_self_of_present {T : Tri G} {y : Coord G → Bool} (h : Present G T y) :
    setT G T (triEdges G T) y = y := by
  funext i
  by_cases hi : i ∈ triEdges G T
  · simp [setT, hi, h i hi]
  · simp [setT, hi]

private lemma present_setT_self (T : Tri G) (x : Coord G → Bool) :
    Present G T (setT G T (triEdges G T) x) := fun i hi => by simp [setT, hi]

private lemma setT_self_of_true (T : Tri G) {x : Coord G → Bool} {i : Coord G}
    (hx : x i = true) : setT G T (triEdges G T) x i = true := by
  by_cases hi : i ∈ triEdges G T <;> simp [setT, hi, hx]

private lemma of_setT_of_present {T : Tri G} {y : Coord G → Bool} (h : Present G T y)
    (U : Finset (Coord G)) {i : Coord G} (hi : setT G T U y i = true) : y i = true := by
  by_cases hi' : i ∈ triEdges G T
  · exact h i hi'
  · simpa [setT, hi'] using hi

private lemma present_mono {T : Tri G} {x y : Coord G → Bool}
    (h : ∀ i, x i = true → y i = true) (hx : Present G T x) : Present G T y :=
  fun i hi => h i (hx i hi)

private lemma present_congr (T : Tri G) {x y : Coord G → Bool}
    (h : ∀ i ∈ triEdges G T, x i = y i) : Present G T x ↔ Present G T y := by
  unfold Present
  exact forall₂_congr fun i hi => by rw [h i hi]

private lemma tri_eq_of_subset {T T' : Tri G} (h : triEdges G T' ⊆ triEdges G T) : T' = T := by
  by_contra hne
  have := card_triEdges_inter_le_one G hne
  rw [Finset.inter_eq_left.mpr h, card_triEdges] at this
  omega

/-- A candidate sharing an edge with a different candidate `T` has exactly two edges outside
`T`. -/
private lemma card_sdiff_triEdges {T T' : Tri G} (hne : T' ≠ T)
    (hn : (triEdges G T' ∩ triEdges G T).Nonempty) :
    (triEdges G T' \ triEdges G T).card = 2 := by
  have h1 := card_triEdges_inter_le_one G hne
  have h2 := hn.card_pos
  have h3 := Finset.card_sdiff_add_card_inter (triEdges G T') (triEdges G T)
  rw [card_triEdges] at h3
  omega

/-! ## The negative distribution -/

/-- The candidates' edge sets are nonempty. -/
theorem triEdges_nonempty (T : Tri G) : (triEdges G T).Nonempty :=
  Finset.card_pos.mp (by rw [card_triEdges]; norm_num)

/-- **Bernoulli(p) subgraphs conditioned to be triangle-free**, as a conditioned Bernoulli
distribution whose forbidden sets are the candidates' edge sets (CGZ Section 4.3). -/
noncomputable def negCB : CondBern (Coord G) where
  forbidden := Finset.univ.image (triEdges G)
  forbidden_nonempty := by
    intro C hC
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hC
    exact triEdges_nonempty G T
  p := q.p
  p_pos := q.pos
  p_le_half := q.le_half

/-- **The product distribution** `ν = Bernoulli(p)^{⊗I}`. -/
noncomputable def prior : FinDist (Coord G → Bool) := (negCB G q).prior

/-- **The negative distribution** `μ₋ = ν( · | Ω₋)` on triangle-free subgraphs. -/
noncomputable def negDist : FinDist (Coord G → Bool) := (negCB G q).dist

private lemma prior_mass (x : Coord G → Bool) : (prior G q).mass x = bernMass q.p x := rfl

private lemma prior_mass_pos (x : Coord G → Bool) : 0 < (prior G q).mass x :=
  bernMass_density_pos q x

private lemma probOf_prior_and (T : Tri G) (a b : (Coord G → Bool) → Prop)
    [DecidablePred a] [DecidablePred b]
    (ha : ∀ x y, (∀ i ∈ triEdges G T, x i = y i) → (a x ↔ a y))
    (hb : ∀ x y, (∀ i ∉ triEdges G T, x i = y i) → (b x ↔ b y)) :
    (prior G q).probOf (fun x => a x ∧ b x) = (prior G q).probOf a * (prior G q).probOf b :=
  sum_bernMass_and q.p (triEdges G T) a b ha hb

private lemma probOf_prior_allTrue (S : Finset (Coord G)) (s : (Coord G → Bool) → Prop)
    [DecidablePred s] (hs : ∀ x, s x ↔ ∀ i ∈ S, x i = true) :
    (prior G q).probOf s = q.p ^ S.card :=
  sum_bernMass_allTrue q.p S s hs

private lemma probOf_present (T : Tri G) : (prior G q).probOf (Present G T) = q.p ^ 3 := by
  rw [probOf_prior_allTrue G q (triEdges G T) (Present G T) fun _ => Iff.rfl, card_triEdges]

private lemma bernMass_setT (T : Tri G) (U : Finset (Coord G)) (y : Coord G → Bool) :
    bernMass q.p (setT G T U y)
      = (∏ i ∈ triEdges G T, if i ∈ U then q.p else 1 - q.p)
        * ∏ i ∈ (triEdges G T)ᶜ, if y i then q.p else 1 - q.p := by
  rw [bernMass, ← Finset.prod_mul_prod_compl (triEdges G T)]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    by_cases hU : i ∈ U <;> simp [setT, hi, hU]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_compl] at hi
    simp [setT, hi]

/-- The allowed strings of `negCB` are exactly the triangle-free subgraphs. -/
theorem avoids_negCB_iff (x : Coord G → Bool) :
    Avoids (negCB G q).forbidden x ↔ ∀ T, ¬ Present G T x := by
  change Avoids (Finset.univ.image (triEdges G)) x ↔ _
  constructor
  · intro h T hT
    obtain ⟨k, hk, hxk⟩ := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ T))
    rw [hT k hk] at hxk
    exact Bool.noConfusion hxk
  · intro h C hC
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hC
    by_contra! hcon
    exact h T fun i hi => by simpa using hcon i hi

/-- The support of `μ₋` is `Ω₋`. -/
theorem mass_pos_negDist_iff (x : Coord G → Bool) :
    0 < (negDist G q).mass x ↔ ∀ T, ¬ Present G T x :=
  ((negCB G q).mass_pos_iff x).trans (avoids_negCB_iff G q x)

/-! ## The planted distributions -/

/-- `T` is **the unique candidate present** in `y`. -/
def UniqueTri (T : Tri G) (y : Coord G → Bool) : Prop := ∀ T', Present G T' y ↔ T' = T

instance (T : Tri G) : DecidablePred (UniqueTri G T) := fun _ => by
  unfold UniqueTri; infer_instance

/-- **The event `G_T`**: filling in the edges of `T` gives a subgraph whose unique candidate is
`T`.  It depends only on the coordinates outside `T`. -/
def PlantOK (T : Tri G) (x : Coord G → Bool) : Prop := UniqueTri G T (setT G T (triEdges G T) x)

instance (T : Tri G) : DecidablePred (PlantOK G T) := fun _ => by
  unfold PlantOK; infer_instance

/-- `G_T` ignores the coordinates of `T`. -/
private lemma plantOK_congr (T : Tri G) {x y : Coord G → Bool}
    (h : ∀ i ∉ triEdges G T, x i = y i) : PlantOK G T x ↔ PlantOK G T y := by
  have : setT G T (triEdges G T) x = setT G T (triEdges G T) y := by
    funext i
    by_cases hi : i ∈ triEdges G T
    · simp [setT, hi]
    · simp [setT, hi, h i hi]
  unfold PlantOK
  rw [this]

/-- The indicator of the edges of `T` has `T` as its unique candidate. -/
private lemma uniqueTri_indicator (T : Tri G) :
    UniqueTri G T (fun i => decide (i ∈ triEdges G T)) := by
  intro T'
  constructor
  · intro h
    exact tri_eq_of_subset G fun i hi => by simpa using h i hi
  · rintro rfl i hi
    simpa using hi

/-- `T` is the unique candidate present iff `T` is present and `G_T` holds. -/
theorem uniqueTri_iff (T : Tri G) (y : Coord G → Bool) :
    UniqueTri G T y ↔ Present G T y ∧ PlantOK G T y := by
  constructor
  · intro h
    have hP : Present G T y := (h T).mpr rfl
    refine ⟨hP, ?_⟩
    unfold PlantOK
    rwa [setT_self_of_present G hP]
  · rintro ⟨hP, hOK⟩
    unfold PlantOK at hOK
    rwa [setT_self_of_present G hP] at hOK

theorem probOf_uniqueTri_pos (T : Tri G) : 0 < (prior G q).probOf (UniqueTri G T) :=
  probOf_pos_of_mem _ (uniqueTri_indicator G T) (prior_mass_pos G q _)

/-- **The planted distribution** `μ_T`, as `ν` conditioned on `T` being the unique candidate
present. -/
noncomputable def posDist (T : Tri G) : FinDist (Coord G → Bool) :=
  (prior G q).condOn (UniqueTri G T) (probOf_uniqueTri_pos G q T)

/-- The support of `μ_T`. -/
theorem mass_pos_posDist_iff (T : Tri G) (y : Coord G → Bool) :
    0 < (posDist G q T).mass y ↔ UniqueTri G T y := by
  rw [posDist, FinDist.mass_pos_condOn_iff]
  exact and_iff_left (prior_mass_pos G q y)

/-- **The labelled positive distribution** `μ⁺`: a uniformly random candidate `T` (kept as a
hidden label), then `y ∼ μ_T`. -/
noncomputable def posMix [Nonempty (Tri G)] : FinDist (Tri G × (Coord G → Bool)) :=
  FinDist.mixture (FinDist.uniform (Tri G)) (posDist G q)

/-! ## Normalizing constants -/

/-- `Z = ν(Ω₋)`. -/
noncomputable def Z : ℝ := (negCB G q).normConst

/-- `Z_T = ν_T̄(G_T)`, computed as `ν(G_T)` since `G_T` ignores the coordinates of `T`. -/
noncomputable def ZT (T : Tri G) : ℝ := (prior G q).probOf (PlantOK G T)

/-- `r_T = Z / ((1 − p)³ Z_T)`. -/
noncomputable def rT (T : Tri G) : ℝ := Z G q / ((1 - q.p) ^ 3 * ZT G q T)

theorem Z_eq : Z G q = (prior G q).probOf (fun x => ∀ T, ¬ Present G T x) := by
  rw [Z, CondBern.normConst_eq_probOf]
  exact probOf_congr _ (avoids_negCB_iff G q)

theorem Z_pos : 0 < Z G q := (negCB G q).normConst_pos

theorem ZT_pos (T : Tri G) : 0 < ZT G q T :=
  probOf_pos_of_mem _ ((uniqueTri_iff G T _).mp (uniqueTri_indicator G T)).2
    (prior_mass_pos G q _)

theorem rT_pos (T : Tri G) : 0 < rT G q T :=
  div_pos (Z_pos G q) (mul_pos (pow_pos (density_one_sub_pos q) 3) (ZT_pos G q T))

/-- `ν(T is the unique candidate) = p³ Z_T`. -/
theorem probOf_uniqueTri_eq (T : Tri G) :
    (prior G q).probOf (UniqueTri G T) = q.p ^ 3 * ZT G q T := by
  rw [probOf_congr _ (uniqueTri_iff G T), ZT, ← probOf_present G q T]
  exact probOf_prior_and G q T _ _ (fun _ _ h => present_congr G T h)
    (fun _ _ h => plantOK_congr G T h)

/-- **`μ_T` is the paper's planted distribution**: on `y = (z, 1_T)` with `z ∈ G_T` it has mass
`ν_T̄(z) / Z_T`, and it vanishes elsewhere. -/
theorem posDist_mass (T : Tri G) (y : Coord G → Bool) :
    (posDist G q T).mass y
      = if UniqueTri G T y then
          (∏ i ∈ (triEdges G T)ᶜ, if y i then q.p else 1 - q.p) / ZT G q T
        else 0 := by
  rw [posDist, FinDist.condOn_mass]
  by_cases h : UniqueTri G T y
  · have hP : Present G T y := (h T).mpr rfl
    have hp3 : q.p ^ 3 ≠ 0 := (pow_pos q.pos 3).ne'
    rw [ite_eq_left h, ite_eq_left h, probOf_uniqueTri_eq, prior_mass,
      ← setT_self_of_present G hP, bernMass_setT, setT_self_of_present G hP,
      Finset.prod_congr rfl (g := fun _ => q.p) fun i hi => by simp [hi],
      Finset.prod_const, card_triEdges, mul_div_mul_left _ _ hp3]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ## Planting locality and the normalization ratio -/

/-- **Planting locality (5.5)**: `μ₋(G_T) ≥ 1 − 3Δp²`, where `Δ` is the maximum degree of the
host graph. -/
theorem one_sub_le_probOf_plantOK (T : Tri G) :
    1 - 3 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ (negDist G q).probOf (PlantOK G T) := by
  -- The candidates `T' ≠ T` sharing an edge with `T`.
  obtain ⟨N, hN⟩ : ∃ N : Finset (Tri G),
      ∀ T', T' ∈ N ↔ T' ≠ T ∧ (triEdges G T' ∩ triEdges G T).Nonempty :=
    ⟨Finset.univ.filter fun T' => T' ≠ T ∧ (triEdges G T' ∩ triEdges G T).Nonempty,
      fun T' => by simp⟩
  -- (a) on `Ω₋`, if `G_T` fails then some `T' ∈ N` has both of its edges outside `T` present.
  have ha : ∀ x, 0 < (negDist G q).mass x → ¬ PlantOK G T x →
      ∃ T' ∈ N, ∀ i ∈ triEdges G T' \ triEdges G T, x i = true := by
    intro x hx hok
    rw [mass_pos_negDist_iff] at hx
    unfold PlantOK UniqueTri at hok
    obtain ⟨T', hne, hP⟩ : ∃ T', T' ≠ T ∧ Present G T' (setT G T (triEdges G T) x) := by
      by_contra! hcon
      refine hok fun T' => ⟨fun hp => ?_, fun h => h ▸ present_setT_self G T x⟩
      by_contra hne
      exact hcon T' hne hp
    have hn : (triEdges G T' ∩ triEdges G T).Nonempty := by
      by_contra hemp
      refine hx T' fun i hi => ?_
      have hiT : i ∉ triEdges G T := fun h => hemp ⟨i, Finset.mem_inter.mpr ⟨hi, h⟩⟩
      simpa [setT, hiT] using hP i hi
    refine ⟨T', (hN T').mpr ⟨hne, hn⟩, fun i hi => ?_⟩
    rw [Finset.mem_sdiff] at hi
    simpa [setT, hi.2] using hP i hi.1
  -- (b) the event is increasing, so domination applies.
  have hup : IsUpperSet {x : Coord G → Bool |
      ∃ T' ∈ N, ∀ i ∈ triEdges G T' \ triEdges G T, x i = true} := by
    intro a b hab hamem
    obtain ⟨T', hT', hE⟩ := hamem
    refine ⟨T', hT', fun i hi => ?_⟩
    have := hab i
    rw [hE i hi] at this
    exact top_le_iff.mp this
  -- (c) the union bound.
  have hcard : (N.card : ℝ) ≤ 3 * G.maxDegree := by
    have h1 : N ⊆ (triEdges G T).biUnion
        fun i => Finset.univ.filter fun T' : Tri G => i ∈ triEdges G T' := by
      intro T' hT'
      obtain ⟨-, i, hi⟩ := (hN T').mp hT'
      rw [Finset.mem_inter] at hi
      exact Finset.mem_biUnion.mpr ⟨i, hi.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
    have h3 : ∑ i ∈ triEdges G T, (Finset.univ.filter fun T' : Tri G => i ∈ triEdges G T').card
        ≤ ∑ _i ∈ triEdges G T, G.maxDegree :=
      Finset.sum_le_sum fun i _ => card_tri_mem_le_maxDegree G i
    rw [Finset.sum_const, card_triEdges, smul_eq_mul] at h3
    exact_mod_cast h2.trans h3
  have hE : ∀ T' ∈ N, (prior G q).probOf
      (fun x => ∀ i ∈ triEdges G T' \ triEdges G T, x i = true) = q.p ^ 2 := by
    intro T' hT'
    obtain ⟨hne, hn⟩ := (hN T').mp hT'
    rw [probOf_prior_allTrue G q _ _ fun _ => Iff.rfl, card_sdiff_triEdges G hne hn]
  have hνU : (prior G q).probOf
      (fun x => ∃ T' ∈ N, ∀ i ∈ triEdges G T' \ triEdges G T, x i = true)
      ≤ 3 * G.maxDegree * q.p ^ 2 := by
    calc _ ≤ ∑ T' ∈ N, (prior G q).probOf
            (fun x => ∀ i ∈ triEdges G T' \ triEdges G T, x i = true) :=
          probOf_le_sum (prior G q) N
            (fun T' x => ∀ i ∈ triEdges G T' \ triEdges G T, x i = true)
            (s := fun x => ∃ T' ∈ N, ∀ i ∈ triEdges G T' \ triEdges G T, x i = true)
            fun _ hx => hx
      _ = N.card * q.p ^ 2 := by rw [Finset.sum_congr rfl hE, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * G.maxDegree * q.p ^ 2 := by gcongr
  have hμU : (negDist G q).probOf
      (fun x => ∃ T' ∈ N, ∀ i ∈ triEdges G T' \ triEdges G T, x i = true)
      ≤ (prior G q).probOf
      (fun x => ∃ T' ∈ N, ∀ i ∈ triEdges G T' \ triEdges G T, x i = true) :=
    (negCB G q).probOf_le_prior _ hup
  have hnot := probOf_le_of_imp (negDist G q) ha
  rw [probOf_not] at hnot
  linarith

/-- **(5.6)**: `μ₋(G_T) = (1 − p³) Z_T / Z`, since on `G_T` exactly the seven proper subsets of
`T` give negative inputs. -/
theorem probOf_plantOK_eq (T : Tri G) :
    (negDist G q).probOf (PlantOK G T) = (1 - q.p ^ 3) * ZT G q T / Z G q := by
  have h1 : (negDist G q).probOf (PlantOK G T)
      = (prior G q).probOf (fun x => Avoids (negCB G q).forbidden x ∧ PlantOK G T x)
        / Z G q := by
    rw [negDist, CondBern.dist_eq_condOn, FinDist.probOf_condOn]
    rfl
  -- On `G_T`, a string is triangle-free iff `T` is absent.
  have h2 : (prior G q).probOf (fun x => Avoids (negCB G q).forbidden x ∧ PlantOK G T x)
      = (prior G q).probOf (fun x => ¬ Present G T x ∧ PlantOK G T x) := by
    refine probOf_congr _ fun x => ?_
    rw [avoids_negCB_iff]
    constructor
    · exact fun h => ⟨h.1 T, h.2⟩
    · rintro ⟨hT, hok⟩
      refine ⟨fun T' hT' => hT ?_, hok⟩
      have := (hok T').mp (present_mono G (fun i hi => setT_self_of_true G T hi) hT')
      exact this ▸ hT'
  rw [h1, h2, probOf_prior_and G q T _ _ (fun _ _ h => not_congr (present_congr G T h))
    (fun _ _ h => plantOK_congr G T h), probOf_not, probOf_present, ZT]

/-- **(5.6)**: `r_T = (1 − p³) / ((1 − p)³ μ₋(G_T))`. -/
theorem rT_eq (T : Tri G) :
    rT G q T = (1 - q.p ^ 3) / ((1 - q.p) ^ 3 * (negDist G q).probOf (PlantOK G T)) := by
  have h1 := (density_one_sub_cube_pos q).ne'
  have h2 := (Z_pos G q).ne'
  have h3 := (ZT_pos G q T).ne'
  have h4 := (density_one_sub_pos q).ne'
  rw [probOf_plantOK_eq, rT]
  field_simp

/-- **`r_T ≤ 9`** under the density condition `100 Δ p² ≤ 1` (that is, `p ≤ 1/(10√Δ)`). -/
theorem rT_le (T : Tri G) (h : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) : rT G q T ≤ 9 := by
  have hμ := one_sub_le_probOf_plantOK G q T
  have hμ' : 97 / 100 ≤ (negDist G q).probOf (PlantOK G T) := by linarith
  have hp : (1 / 2 : ℝ) ≤ 1 - q.p := by linarith [q.le_half]
  have hp3 : (1 / 2 : ℝ) ^ 3 ≤ (1 - q.p) ^ 3 := pow_le_pow_left₀ (by norm_num) hp 3
  have hpos : 0 < (1 - q.p) ^ 3 * (negDist G q).probOf (PlantOK G T) :=
    mul_pos (pow_pos (density_one_sub_pos q) 3) (by linarith)
  have hprod : (1 / 2 : ℝ) ^ 3 * (97 / 100) ≤ (1 - q.p) ^ 3 * (negDist G q).probOf (PlantOK G T) :=
    mul_le_mul hp3 hμ' (by norm_num) (pow_pos (density_one_sub_pos q) 3).le
  have hp3' : 0 ≤ q.p ^ 3 := (pow_pos q.pos 3).le
  rw [rT_eq, div_le_iff₀ hpos]
  linarith

/-- **Every proper subset of `T` gives a negative input**: for `y` in the support of `μ_T` and
`U ⊊ T`, `y^U` is triangle-free. -/
theorem mass_pos_negDist_setT (T : Tri G) {y : Coord G → Bool} (hy : UniqueTri G T y)
    {U : Finset (Coord G)} (hU : U ⊂ triEdges G T) : 0 < (negDist G q).mass (setT G T U y) := by
  rw [mass_pos_negDist_iff]
  intro T' hT'
  have hPy : Present G T y := (hy T).mpr rfl
  have hT'T : T' = T := (hy T').mp (present_mono G (fun i hi => of_setT_of_present G hPy U hi) hT')
  rw [hT'T] at hT'
  obtain ⟨i, hi, hiU⟩ := Finset.exists_of_ssubset hU
  have := hT' i hi
  simp [setT, hi, hiU] at this

/-- **(5.8)**: `μ_T(y) = r_T μ₋(y^∅)` on the support of `μ_T`. -/
theorem posDist_mass_eq (T : Tri G) {y : Coord G → Bool} (hy : UniqueTri G T y) :
    (posDist G q T).mass y = rT G q T * (negDist G q).mass (setT G T ∅ y) := by
  have hpos := mass_pos_negDist_setT G q T hy (triEdges_nonempty G T).empty_ssubset
  have hav : Avoids (negCB G q).forbidden (setT G T ∅ y) := ((negCB G q).mass_pos_iff _).mp hpos
  have hm : (negDist G q).mass (setT G T ∅ y) = bernMass q.p (setT G T ∅ y) / Z G q :=
    condBern_mass_of_avoids (negCB G q) hav
  have hprod : (∏ i ∈ triEdges G T, if i ∈ (∅ : Finset (Coord G)) then q.p else 1 - q.p)
      = (1 - q.p) ^ 3 := by
    simp [card_triEdges]
  have h2 := (Z_pos G q).ne'
  have h3 := (ZT_pos G q T).ne'
  have h4 := (density_one_sub_pos q).ne'
  rw [posDist_mass, ite_eq_left hy, hm, bernMass_setT, hprod, rT]
  field_simp

end QuantumQueryProblems.Triangle.Lower
