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

variable (F) in
/-- There are `q` lines through each point. -/
theorem card_linesThrough (u : F × F) : (linesThrough u).card = Fintype.card F := by
  sorry

variable (F) in
/-- There are `q` points on each line. -/
theorem card_pointsOn (h : F × F) : (pointsOn h).card = Fintype.card F := by
  sorry

variable (F) in
/-- There are `q³` incident pairs. -/
theorem card_incEdge : Fintype.card (IncEdge F) = Fintype.card F ^ 3 := by
  sorry

/-! ## The negative distribution -/

/-- `µ⁻` has total mass one, for every `r` and `p`. -/
theorem sum_negMass (r p : ℝ) : ∑ x, negMass F r p x = 1 := by
  sorry

/-- `µ⁻` is nonnegative for `r, p ∈ [0, 1]`. -/
theorem negMass_nonneg {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : IncVertex F → Bool) : 0 ≤ negMass F r p x := by
  sorry

/-- **The support of `µ⁻` is the set of negative inputs** [CGKLPZ26, Section 6.1], for
`r, p ∈ (0, 1)`. -/
theorem negMass_pos_iff {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (x : IncVertex F → Bool) : 0 < negMass F r p x ↔ ¬ HasCollision (incGraph F) x := by
  sorry

/-! ## The positive distributions -/

/-- `µ_{aℓ}` has total mass one, for every `r` and `p`. -/
theorem sum_posMass (r p : ℝ) (e : IncEdge F) : ∑ y, posMass r p e y = 1 := by
  sorry

/-- `µ_{aℓ}` is nonnegative for `r, p ∈ [0, 1]`. -/
theorem posMass_nonneg {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : IncEdge F) (y : IncVertex F → Bool) : 0 ≤ posMass r p e y := by
  sorry

/-- **The support of `µ_{aℓ}` is the set of inputs whose only marked edge is `aℓ`**
[CGKLPZ26, Section 6.1], for `r, p ∈ (0, 1)`. -/
theorem posMass_pos_iff {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) (y : IncVertex F → Bool) : 0 < posMass r p e y ↔ IsUniqueEdge e y := by
  sorry

/-- An input with a unique marked edge is positive. -/
theorem IsUniqueEdge.hasCollision {e : IncEdge F} {y : IncVertex F → Bool}
    (h : IsUniqueEdge e y) : HasCollision (incGraph F) y := by
  sorry

/-- **The positive supports are disjoint** [CGKLPZ26, Section 6.1]: the unique marked edge
determines the pair. -/
theorem IsUniqueEdge.eq {e e' : IncEdge F} {y : IncVertex F → Bool} (h : IsUniqueEdge e y)
    (h' : IsUniqueEdge e' y) : e = e' := by
  sorry

/-- **Planting creates exactly the marked edge `aℓ`**: on a negative input with `x_a = 1`. -/
theorem isUniqueEdge_plant (e : IncEdge F) {x : IncVertex F → Bool}
    (hx : ¬ HasCollision (incGraph F) x) (ha : x (Sum.inl e.1.1) = true) :
    IsUniqueEdge e (plant e x) := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
