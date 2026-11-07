import QuantumQueryProblems.GraphCollision.Lower.Incidence
import QuantumQueryProblems.GraphCollision.Lower.Parameters

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The input distributions of the lower bound

[CGKLPZ26, Section 6.1]. Inputs mark the vertices of the incidence graph `G_q`
(`x : IncVertex F → Bool`): `x (Sum.inl u)` is the bit of the point `u` and `x (Sum.inr h)` the
bit of the line `h`. A point is **uncovered** (`IsFree x u`) if no line through it is marked.

* **The negative distribution** `µ⁻` (`negMass r p`): mark the lines independently with
  probability `r`, then mark each uncovered point independently with probability `p`; a covered
  point stays unmarked. Its support is exactly the set of negative inputs
  (`negMass_pos_iff`): a marked line forces its points to zero.
* **The positive distribution** `µ_{aℓ}` (`posMass r p e`) of an incident pair `e = (a, ℓ)`
  (`IncEdge F`): fix `x_a = x_ℓ = 1`, the other points on `ℓ` and the other lines through `a` to
  zero, and use the same rule on the remaining vertices. Its support is exactly the set of inputs
  whose only marked edge is `aℓ` (`IsUniqueEdge`, `posMass_pos_iff`), so the positive supports of
  distinct pairs are disjoint (`IsUniqueEdge.eq`).
* **Planting** (`plant e x`): mark `ℓ` and unmark the other points on `ℓ`. On a negative input
  with `x_a = 1` it creates exactly the marked edge `aℓ` (`isUniqueEdge_plant`).

Both masses sum to one with no hypothesis on `r` and `p` (`sum_negMass`, `sum_posMass`). They are
nonnegative for `r, p ∈ [0, 1]`, and their supports are as stated for `r, p ∈ (0, 1)`. The lower
bound uses `r = gcR q` and `p = gcP q`; the definitions here take any real `r` and `p`.

## Main definitions

* `linesThrough u` (`N(u)`), `pointsOn h`, `lineNbhd S` (`N(S)`), `IsFree x u`.
* `negMass r p`, `IncEdge F`, `IsUniqueEdge e`, `posMass r p e`, `plant e`.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset QuantumQueryProblems.GraphCollision

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The lines through a point** `u`: its neighbours `N(u)` in `G_q`. -/
def linesThrough (u : F × F) : Finset (F × F) := univ.filter fun h => Incident F u h

/-- **The points on a line** `h`. -/
def pointsOn (h : F × F) : Finset (F × F) := univ.filter fun u => Incident F u h

/-- **`N(S)`**: the lines through some point of `S`. -/
def lineNbhd (S : Finset (F × F)) : Finset (F × F) := S.biUnion linesThrough

/-- **Uncovered** [CGKLPZ26, Section 6.1]: `free_u(x) = 1`, no line through `u` is marked. -/
def IsFree (x : IncVertex F → Bool) (u : F × F) : Prop :=
  ∀ h ∈ linesThrough u, x (Sum.inr h) = false

instance (x : IncVertex F → Bool) (u : F × F) : Decidable (IsFree x u) := by
  unfold IsFree; infer_instance

/-- The Bernoulli weight of a bit: `r` if marked, `1 − r` if not. -/
def bern (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

/-- The weight of a point bit under the sampling rule: Bernoulli-`p` if the point is uncovered,
forced to zero if it is covered. -/
def pointWeight (p : ℝ) (x : IncVertex F → Bool) (u : F × F) : ℝ :=
  if IsFree x u then bern p (x (Sum.inl u)) else if x (Sum.inl u) = true then 0 else 1

variable (F) in
/-- **The negative distribution** `µ⁻` [CGKLPZ26, Section 6.1]: independent Bernoulli-`r` line
bits, then independent Bernoulli-`p` bits on the uncovered points. -/
def negMass (r p : ℝ) (x : IncVertex F → Bool) : ℝ :=
  (∏ h, bern r (x (Sum.inr h))) * ∏ u, pointWeight p x u

variable (F) in
/-- **The incident point–line pairs** `(a, ℓ)`: the edges of `G_q`, the possible planted edges. -/
abbrev IncEdge : Type := {e : (F × F) × (F × F) // Incident F e.1 e.2}

/-- **Exactly one marked edge, `aℓ`**: both ends of `e = (a, ℓ)` are marked, and every marked
incident pair is `(a, ℓ)`. -/
def IsUniqueEdge (e : IncEdge F) (y : IncVertex F → Bool) : Prop :=
  y (Sum.inl e.1.1) = true ∧ y (Sum.inr e.1.2) = true ∧
    ∀ P L, Incident F P L ∧ y (Sum.inl P) = true ∧ y (Sum.inr L) = true →
      P = e.1.1 ∧ L = e.1.2

instance (e : IncEdge F) (y : IncVertex F → Bool) : Decidable (IsUniqueEdge e y) := by
  unfold IsUniqueEdge; infer_instance

/-- The bits that the positive distribution of `e = (a, ℓ)` fixes: `x_a = x_ℓ = 1`, and the other
points on `ℓ` and the other lines through `a` are zero. -/
def PlantedFixed (e : IncEdge F) (y : IncVertex F → Bool) : Prop :=
  y (Sum.inl e.1.1) = true ∧ y (Sum.inr e.1.2) = true ∧
    (∀ u ∈ pointsOn e.1.2, u ≠ e.1.1 → y (Sum.inl u) = false) ∧
    ∀ h ∈ linesThrough e.1.1, h ≠ e.1.2 → y (Sum.inr h) = false

instance (e : IncEdge F) (y : IncVertex F → Bool) : Decidable (PlantedFixed e y) := by
  unfold PlantedFixed; infer_instance

/-- **The positive distribution** `µ_{aℓ}` [CGKLPZ26, Section 6.1]: the bits of `PlantedFixed`
are fixed, the lines not through `a` are Bernoulli-`r`, and the points not on `ℓ` follow the
sampling rule. -/
def posMass (r p : ℝ) (e : IncEdge F) (y : IncVertex F → Bool) : ℝ :=
  (if PlantedFixed e y then 1 else 0) *
    (∏ h ∈ univ \ linesThrough e.1.1, bern r (y (Sum.inr h))) *
      ∏ u ∈ univ \ pointsOn e.1.2, pointWeight p y u

/-- **Planting** `aℓ` [CGKLPZ26, Lemma 6.3]: mark `ℓ` and unmark every other point on `ℓ`. -/
def plant (e : IncEdge F) (x : IncVertex F → Bool) : IncVertex F → Bool
  | Sum.inl u => if u ∈ pointsOn e.1.2 ∧ u ≠ e.1.1 then false else x (Sum.inl u)
  | Sum.inr h => if h = e.1.2 then true else x (Sum.inr h)

/-! ## Counting -/

/-- A line is through `u` iff it is incident to `u`. -/
theorem mem_linesThrough {u h : F × F} : h ∈ linesThrough u ↔ Incident F u h := by
  simp [linesThrough]

/-- A point is on `h` iff it is incident to `h`. -/
theorem mem_pointsOn {u h : F × F} : u ∈ pointsOn h ↔ Incident F u h := by
  simp [pointsOn]

/-- A line is in `N(S)` iff it is incident to some point of `S`. -/
theorem mem_lineNbhd {S : Finset (F × F)} {h : F × F} :
    h ∈ lineNbhd S ↔ ∃ u ∈ S, Incident F u h := by
  simp [lineNbhd, mem_linesThrough]

/-- The lines through `u` are the `(s, u.2 - s u.1)`, `s ∈ F`. -/
private theorem linesThrough_eq_image (u : F × F) :
    linesThrough u = univ.image fun s : F => (s, u.2 - s * u.1) := by
  ext h
  simp only [mem_linesThrough, Incident, mem_image, mem_univ, true_and]
  constructor
  · intro hh
    exact ⟨h.1, Prod.ext rfl (by simp only; linear_combination hh)⟩
  · rintro ⟨s, rfl⟩
    ring

/-- The points on `h` are the `(a, h.1 a + h.2)`, `a ∈ F`. -/
private theorem pointsOn_eq_image (h : F × F) :
    pointsOn h = univ.image fun a : F => (a, h.1 * a + h.2) := by
  ext u
  simp only [mem_pointsOn, Incident, mem_image, mem_univ, true_and]
  constructor
  · intro hu
    exact ⟨u.1, Prod.ext rfl hu.symm⟩
  · rintro ⟨a, rfl⟩
    rfl

variable (F) in
/-- There are `q` lines through each point. -/
theorem card_linesThrough (u : F × F) : (linesThrough u).card = Fintype.card F := by
  rw [linesThrough_eq_image, card_image_of_injective _ (fun s s' hs => (Prod.ext_iff.1 hs).1),
    card_univ]

variable (F) in
/-- There are `q` points on each line. -/
theorem card_pointsOn (h : F × F) : (pointsOn h).card = Fintype.card F := by
  rw [pointsOn_eq_image, card_image_of_injective _ (fun a a' ha => (Prod.ext_iff.1 ha).1),
    card_univ]

variable (F) in
/-- There are `q³` incident pairs. -/
theorem card_incEdge : Fintype.card (IncEdge F) = Fintype.card F ^ 3 := by
  have hu (u : F × F) : ∑ h : F × F, (if Incident F u h then 1 else 0) = Fintype.card F := by
    rw [← card_filter]
    exact card_linesThrough F u
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  simp only [hu, sum_const, card_univ, Fintype.card_prod, smul_eq_mul]
  ring

/-! ## Product sums over two-stage samples -/

/-- **Summing a two-stage product** [CGKLPZ26, Section 6.1]: write the input as
`x = Sum.elim z w` (bits `z` on `ι`, bits `w` on `κ`). For factors `A h (w h)` on `κ` and factors
`B w u (z u)` on `ι` that may depend on all of `w`, the sum over `z` factorizes into
`∏ u, ∑ b, B w u b`. -/
theorem sum_prod_sumElim {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : κ → Bool → ℝ) (B : (κ → Bool) → ι → Bool → ℝ) :
    ∑ x : ι ⊕ κ → Bool, (∏ h, A h (x (Sum.inr h))) *
        ∏ u, B (fun h => x (Sum.inr h)) u (x (Sum.inl u)) =
      ∑ w : κ → Bool, (∏ h, A h (w h)) * ∏ u, ∑ b, B w u b := by
  rw [← (Equiv.sumArrowEquivProdArrow ι κ Bool).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  rw [← mul_sum, Fintype.prod_sum]

/-- **Two-stage sampling has total mass one**: if each factor `A h` sums to one over its bit,
and each factor `B w u` sums to one over its bit for every `w`, then the two-stage product of
`sum_prod_sumElim` sums to one. -/
theorem sum_prod_sumElim_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : κ → Bool → ℝ) (B : (κ → Bool) → ι → Bool → ℝ)
    (hA : ∀ h, ∑ b, A h b = 1) (hB : ∀ w u, ∑ b, B w u b = 1) :
    ∑ x : ι ⊕ κ → Bool, (∏ h, A h (x (Sum.inr h))) *
        ∏ u, B (fun h => x (Sum.inr h)) u (x (Sum.inl u)) = 1 := by
  rw [sum_prod_sumElim]
  simp only [hB, prod_const_one, mul_one]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun h _ => hA h

/-- The Bernoulli weights of the two bit values sum to one. -/
theorem sum_bern (r : ℝ) : ∑ b, bern r b = 1 := by
  simp [bern]

/-- Bernoulli weights are nonnegative for `r ∈ [0, 1]`. -/
private theorem bern_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (b : Bool) : 0 ≤ bern r b := by
  cases b <;> simp only [bern, Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- Bernoulli weights are positive for `r ∈ (0, 1)`. -/
private theorem bern_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (b : Bool) : 0 < bern r b := by
  cases b <;> simp only [bern, Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- The point weight of `u` only reads the bit of `u` and the line bits. -/
private theorem pointWeight_sumElim (p : ℝ) (x : IncVertex F → Bool) (u : F × F) :
    pointWeight p (Sum.elim (fun _ => x (Sum.inl u)) fun h => x (Sum.inr h)) u =
      pointWeight p x u :=
  rfl

/-- For fixed line bits, the point weight sums to one over the bit of the point. -/
private theorem sum_pointWeight_sumElim (p : ℝ) (w : F × F → Bool) (u : F × F) :
    ∑ b, pointWeight p (Sum.elim (fun _ => b) w) u = 1 := by
  by_cases hf : ∀ h ∈ linesThrough u, w h = false
  · have hf' (b : Bool) : IsFree (Sum.elim (fun _ => b) w) u := hf
    simp [pointWeight, hf', bern]
  · have hf' (b : Bool) : ¬ IsFree (Sum.elim (fun _ => b) w) u := hf
    simp [pointWeight, hf']

/-- Point weights are nonnegative for `p ∈ [0, 1]`. -/
private theorem pointWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : IncVertex F → Bool)
    (u : F × F) : 0 ≤ pointWeight p x u := by
  unfold pointWeight
  split_ifs
  · exact bern_nonneg hp0 hp1 _
  · exact le_rfl
  · exact zero_le_one

/-- For `p ∈ (0, 1)`, the point weight vanishes exactly on a marked covered point. -/
private theorem pointWeight_ne_zero_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : IncVertex F → Bool) (u : F × F) :
    pointWeight p x u ≠ 0 ↔ IsFree x u ∨ x (Sum.inl u) = false := by
  unfold pointWeight
  by_cases hf : IsFree x u
  · simp [hf, (bern_pos hp0 hp1 _).ne']
  · cases x (Sum.inl u) <;> simp [hf]

/-- **Collisions in `G_q`**: an input is positive iff some marked point lies on a marked line. -/
theorem hasCollision_incGraph_iff (x : IncVertex F → Bool) :
    HasCollision (incGraph F) x ↔
      ∃ P L, Incident F P L ∧ x (Sum.inl P) = true ∧ x (Sum.inr L) = true := by
  constructor
  · rintro ⟨P | L, Q | M, hadj, hu, hv⟩
    · exact absurd hadj (incGraph_not_adj_inl _ _)
    · exact ⟨P, M, (incGraph_adj_inl_inr _ _).1 hadj, hu, hv⟩
    · exact ⟨Q, L, (incGraph_adj_inr_inl _ _).1 hadj, hv, hu⟩
    · exact absurd hadj (incGraph_not_adj_inr _ _)
  · rintro ⟨P, L, h, hP, hL⟩
    exact ⟨Sum.inl P, Sum.inr L, (incGraph_adj_inl_inr _ _).2 h, hP, hL⟩

/-! ## The negative distribution -/

/-- `µ⁻` has total mass one, for every `r` and `p`. -/
theorem sum_negMass (r p : ℝ) : ∑ x, negMass F r p x = 1 := by
  refine Eq.trans ?_ (sum_prod_sumElim_eq_one (ι := F × F) (κ := F × F) (fun _ => bern r)
    (fun w u b => pointWeight p (Sum.elim (fun _ => b) w) u) (fun _ => sum_bern r)
    (sum_pointWeight_sumElim p))
  refine sum_congr rfl fun x _ => ?_
  simp only [negMass, pointWeight_sumElim]

/-- `µ⁻` is nonnegative for `r, p ∈ [0, 1]`. -/
theorem negMass_nonneg {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : IncVertex F → Bool) : 0 ≤ negMass F r p x := by
  exact mul_nonneg (prod_nonneg fun _ _ => bern_nonneg hr0 hr1 _)
    (prod_nonneg fun u _ => pointWeight_nonneg hp0 hp1 x u)

/-- **The support of `µ⁻` is the set of negative inputs** [CGKLPZ26, Section 6.1], for
`r, p ∈ (0, 1)`. -/
theorem negMass_pos_iff {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (x : IncVertex F → Bool) : 0 < negMass F r p x ↔ ¬ HasCollision (incGraph F) x := by
  have hb : ∏ h, bern r (x (Sum.inr h)) ≠ 0 := (prod_pos fun _ _ => bern_pos hr0 hr1 _).ne'
  rw [(negMass_nonneg hr0.le hr1.le hp0.le hp1.le x).lt_iff_ne', negMass, mul_ne_zero_iff,
    and_iff_right hb, prod_ne_zero_iff, hasCollision_incGraph_iff]
  simp only [mem_univ, true_implies, pointWeight_ne_zero_iff hp0 hp1]
  constructor
  · rintro H ⟨P, L, hPL, hP, hL⟩
    rcases H P with hf | hf
    · rw [hf L (mem_linesThrough.2 hPL)] at hL
      exact Bool.false_ne_true hL
    · rw [hf] at hP
      exact Bool.false_ne_true hP
  · intro H u
    cases hxu : x (Sum.inl u)
    · exact Or.inr rfl
    · left
      intro h hh
      cases hxh : x (Sum.inr h)
      · rfl
      · exact absurd ⟨u, h, mem_linesThrough.1 hh, hxu, hxh⟩ H

/-! ## The positive distributions -/

/-- `PlantedFixed` coordinatewise: each line through `a` and each point on `ℓ` carries its
planted bit (`1` exactly for `ℓ` and `a`). -/
theorem plantedFixed_iff (e : IncEdge F) (y : IncVertex F → Bool) :
    PlantedFixed e y ↔
      (∀ h ∈ linesThrough e.1.1, y (Sum.inr h) = decide (h = e.1.2)) ∧
        ∀ u ∈ pointsOn e.1.2, y (Sum.inl u) = decide (u = e.1.1) := by
  have hℓ : e.1.2 ∈ linesThrough e.1.1 := mem_linesThrough.2 e.2
  have ha : e.1.1 ∈ pointsOn e.1.2 := mem_pointsOn.2 e.2
  constructor
  · rintro ⟨hya, hyℓ, hpts, hlines⟩
    refine ⟨fun h hh => ?_, fun u hu => ?_⟩
    · by_cases hne : h = e.1.2
      · rw [hne, hyℓ]
        exact (decide_eq_true rfl).symm
      · rw [hlines h hh hne, decide_eq_false hne]
    · by_cases hne : u = e.1.1
      · rw [hne, hya]
        exact (decide_eq_true rfl).symm
      · rw [hpts u hu hne, decide_eq_false hne]
  · rintro ⟨H1, H2⟩
    refine ⟨by simpa using H2 _ ha, by simpa using H1 _ hℓ, fun u hu hne => ?_,
      fun h hh hne => ?_⟩
    · rw [H2 u hu, decide_eq_false hne]
    · rw [H1 h hh, decide_eq_false hne]

/-- Splitting a product over `univ` of a case split on membership in `s`. -/
private theorem prod_ite_mem_univ {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (f g : α → ℝ) :
    ∏ a, (if a ∈ s then f a else g a) = (∏ a ∈ s, f a) * ∏ a ∈ univ \ s, g a := by
  rw [prod_ite, filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter]

/-- An indicator of a conjunction, times two factors, as a product of two indicated factors. -/
private theorem ite_and_mul_mul (P Q : Prop) [Decidable P] [Decidable Q] (X Y : ℝ) :
    (if P ∧ Q then (1 : ℝ) else 0) * X * Y =
      ((if P then 1 else 0) * X) * ((if Q then 1 else 0) * Y) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- **The product form of `µ_{aℓ}`** [CGKLPZ26, Section 6.1]: each line through `a` and each
point on `ℓ` is forced to its planted bit (`1` exactly for `ℓ` and `a`); the other lines are
Bernoulli-`r` and the other points follow the sampling rule. -/
theorem posMass_eq_prod (r p : ℝ) (e : IncEdge F) (y : IncVertex F → Bool) :
    posMass r p e y =
      (∏ h, if h ∈ linesThrough e.1.1 then
          (if y (Sum.inr h) = decide (h = e.1.2) then 1 else 0) else bern r (y (Sum.inr h))) *
        ∏ u, if u ∈ pointsOn e.1.2 then
          (if y (Sum.inl u) = decide (u = e.1.1) then 1 else 0) else pointWeight p y u := by
  rw [posMass, prod_ite_mem_univ, prod_ite_mem_univ, prod_boole, prod_boole,
    if_congr (plantedFixed_iff e y) rfl rfl, ite_and_mul_mul]
  congr

/-- `µ_{aℓ}` has total mass one, for every `r` and `p`. -/
theorem sum_posMass (r p : ℝ) (e : IncEdge F) : ∑ y, posMass r p e y = 1 := by
  refine Eq.trans ?_ (sum_prod_sumElim_eq_one (ι := F × F) (κ := F × F)
    (fun h b => if h ∈ linesThrough e.1.1 then (if b = decide (h = e.1.2) then 1 else 0)
      else bern r b)
    (fun w u b => if u ∈ pointsOn e.1.2 then (if b = decide (u = e.1.1) then 1 else 0)
      else pointWeight p (Sum.elim (fun _ => b) w) u) (fun h => ?_) (fun w u => ?_))
  · refine sum_congr rfl fun y _ => ?_
    simp only [posMass_eq_prod, pointWeight_sumElim]
  · by_cases hh : h ∈ linesThrough e.1.1
    · simp [hh]
    · simpa [hh] using sum_bern r
  · by_cases hu : u ∈ pointsOn e.1.2
    · simp [hu]
    · simpa [hu] using sum_pointWeight_sumElim p w u

/-- `µ_{aℓ}` is nonnegative for `r, p ∈ [0, 1]`. -/
theorem posMass_nonneg {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : IncEdge F) (y : IncVertex F → Bool) : 0 ≤ posMass r p e y := by
  refine mul_nonneg (mul_nonneg ?_ (prod_nonneg fun _ _ => bern_nonneg hr0 hr1 _))
    (prod_nonneg fun u _ => pointWeight_nonneg hp0 hp1 y u)
  split_ifs <;> norm_num

/-- **The support of `µ_{aℓ}` is the set of inputs whose only marked edge is `aℓ`**
[CGKLPZ26, Section 6.1], for `r, p ∈ (0, 1)`. -/
theorem posMass_pos_iff {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) (y : IncVertex F → Bool) : 0 < posMass r p e y ↔ IsUniqueEdge e y := by
  have hb : ∏ h ∈ univ \ linesThrough e.1.1, bern r (y (Sum.inr h)) ≠ 0 :=
    (prod_pos fun _ _ => bern_pos hr0 hr1 _).ne'
  have hpf : (if PlantedFixed e y then (1 : ℝ) else 0) ≠ 0 ↔ PlantedFixed e y := by
    split_ifs with h <;> simp [h]
  rw [(posMass_nonneg hr0.le hr1.le hp0.le hp1.le e y).lt_iff_ne', posMass, mul_ne_zero_iff,
    mul_ne_zero_iff, and_iff_left hb, hpf, prod_ne_zero_iff]
  simp only [mem_sdiff, mem_univ, true_and, pointWeight_ne_zero_iff hp0 hp1]
  constructor
  · rintro ⟨⟨hya, hyℓ, hpts, hlines⟩, hfree⟩
    refine ⟨hya, hyℓ, fun P L ⟨hPL, hP, hL⟩ => ?_⟩
    by_cases hPℓ : P ∈ pointsOn e.1.2
    · have hPa : P = e.1.1 := by
        by_contra hne
        rw [hpts P hPℓ hne] at hP
        exact Bool.false_ne_true hP
      refine ⟨hPa, ?_⟩
      by_contra hne
      rw [hlines L (mem_linesThrough.2 (hPa ▸ hPL)) hne] at hL
      exact Bool.false_ne_true hL
    · rcases hfree P hPℓ with hf | hf
      · rw [hf L (mem_linesThrough.2 hPL)] at hL
        exact absurd hL Bool.false_ne_true
      · rw [hf] at hP
        exact absurd hP Bool.false_ne_true
  · rintro ⟨hya, hyℓ, huniq⟩
    refine ⟨⟨hya, hyℓ, fun u hu hne => ?_, fun h hh hne => ?_⟩, fun u hu => ?_⟩
    · cases hyu : y (Sum.inl u)
      · rfl
      · exact absurd (huniq u e.1.2 ⟨mem_pointsOn.1 hu, hyu, hyℓ⟩).1 hne
    · cases hyh : y (Sum.inr h)
      · rfl
      · exact absurd (huniq e.1.1 h ⟨mem_linesThrough.1 hh, hya, hyh⟩).2 hne
    · cases hyu : y (Sum.inl u)
      · exact Or.inr rfl
      · left
        intro h hh
        cases hyh : y (Sum.inr h)
        · rfl
        · obtain ⟨rfl, -⟩ := huniq u h ⟨mem_linesThrough.1 hh, hyu, hyh⟩
          exact absurd (mem_pointsOn.2 e.2) hu

/-- An input with a unique marked edge is positive. -/
theorem IsUniqueEdge.hasCollision {e : IncEdge F} {y : IncVertex F → Bool}
    (h : IsUniqueEdge e y) : HasCollision (incGraph F) y := by
  exact ⟨Sum.inl e.1.1, Sum.inr e.1.2, (incGraph_adj_inl_inr _ _).2 e.2, h.1, h.2.1⟩

/-- **The positive supports are disjoint** [CGKLPZ26, Section 6.1]: the unique marked edge
determines the pair. -/
theorem IsUniqueEdge.eq {e e' : IncEdge F} {y : IncVertex F → Bool} (h : IsUniqueEdge e y)
    (h' : IsUniqueEdge e' y) : e = e' := by
  obtain ⟨h1, h2⟩ := h'.2.2 e.1.1 e.1.2 ⟨e.2, h.1, h.2.1⟩
  exact Subtype.ext (Prod.ext h1 h2)

/-- **Planting creates exactly the marked edge `aℓ`**: on a negative input with `x_a = 1`. -/
theorem isUniqueEdge_plant (e : IncEdge F) {x : IncVertex F → Bool}
    (hx : ¬ HasCollision (incGraph F) x) (ha : x (Sum.inl e.1.1) = true) :
    IsUniqueEdge e (plant e x) := by
  rw [hasCollision_incGraph_iff] at hx
  refine ⟨by simp [plant, ha], by simp [plant], fun P L ⟨hPL, hP, hL⟩ => ?_⟩
  by_cases hLℓ : L = e.1.2
  · refine ⟨?_, hLℓ⟩
    by_contra hne
    revert hP
    simp only [plant]
    rw [ite_eq_left ⟨mem_pointsOn.2 (hLℓ ▸ hPL), hne⟩]
    exact Bool.false_ne_true
  · refine absurd ⟨P, L, hPL, ?_, ?_⟩ hx
    · revert hP
      simp only [plant]
      split_ifs <;> simp
    · simpa [plant, hLℓ] using hL

end

end QuantumQueryProblems.GraphCollision.Lower
