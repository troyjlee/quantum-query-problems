import QuantumQueryProblems.GraphCollision.Lower.Cancellation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cases of Lemma 6.9: the query error, planted pair by planted pair

[CGKLPZ26, Section 6.2, proof of Lemma 6.9]. The query error
`E_v = Π⁺_v (B + C) − (B + C) Π⁻_v` (`queryErr`) stacks one block per planted pair `e = (a, ℓ)`
(`errBlock`, `queryErr_eq_stackRows`). Each block falls into one of six exhaustive cases, by the
position of the queried vertex `v` relative to `e`. The cases state which terms vanish (the zero
contributions, by Lemma 6.3 and the local query formulas of Lemma 6.5) and what remains:

| query `v` | block of `E_v` | lemma |
|---|---|---|
| the point `a` | `C (I − Π⁻_a)` (the `B` part vanishes) | `errBlock_planted_point` |
| a point `u ∈ ℓ \ {a}` | `−B_pt Π⁻_u − g Π⁻_u`, with (6.9) | `errBlock_point_on_line` |
| a point `u ∉ ℓ` | `Π⁺_u C − C Π⁻_u` (the `B` part vanishes) | `errBlock_point_off_line` |
| the line `ℓ` | `B_pt + (g z) Z_ℓᵀ`, by (6.8) | `errBlock_planted_line` |
| a line `h ∈ N(a) \ {ℓ}` | `−C Π⁻_h` (the `B` part vanishes) | `errBlock_line_through` |
| a line `h ∉ N(a)` | `0` | `errBlock_line_off` |

For a point `u ∉ ℓ`, the row `(S, T)` also vanishes unless adding `u` covers a new line through
`a`: a line through `u` and `a` outside `N(S \ {u})` (`errBlock_point_off_line_row_eq_zero`).

Collecting the blocks of each kind over all planted pairs splits `E_v` into named contributions,
each the subject of one case of the counting (`QueryCount`):
- a point query `u`: `E_u = errPtPlanted + errPtRemoval + errPtEmpty + errPtNonempty + errPtOff`
  (`queryErr_point_eq`);
- a line query `h`: `E_h = errLnPlanted + errLnNonempty + errLnEmpty + errLnThrough`
  (`queryErr_line_eq`).
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The blocks of the query error -/

/-- **The query error, block `e`** [CGKLPZ26, Section 6.2]:
`Π⁺_v B^e + Π⁺_v C^e − (B^e + C^e) Π⁻_v`. -/
def errBlock (r p : ℝ) (e : IncEdge F) (v : IncVertex F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  posProjBlock r p e v * (plantB r p e + corrC e) - (plantB r p e + corrC e) * negProj F r p v

/-- `E_v` stacks the blocks `errBlock e v`. -/
theorem queryErr_eq_stackRows (r p : ℝ) (v : IncVertex F) :
    queryErr F r p v = stackRows fun e => errBlock r p e v := by
  sorry

/-- `u` is a point of the planted line `ℓ` other than the planted point `a`. -/
def OnLine (e : IncEdge F) (u : F × F) : Prop := u ∈ pointsOn e.1.2 ∧ u ≠ e.1.1

instance (e : IncEdge F) (u : F × F) : Decidable (OnLine e u) := by
  unfold OnLine; infer_instance

/-! ## The six cases, with the zero contributions -/

/-- **Query to the planted point** [CGKLPZ26, Lemma 6.9]: planting preserves `x_a` and
`Π⁺_a = I`, so the `B` part vanishes and the block is `C (I − Π⁻_a)`. -/
theorem errBlock_planted_point {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) :
    errBlock r p e (Sum.inl e.1.1) = corrC e * (1 - negProj F r p (Sum.inl e.1.1)) := by
  sorry

/-- **Query to another point on the planted line** [CGKLPZ26, Lemma 6.9]: `Π⁺_u = 0`, so the
block is `−(B + C) Π⁻_u = −B_pt Π⁻_u − g Π⁻_u`, and (6.9) splits `g Π⁻_u` into the nonempty and
empty parts of `g z`. -/
theorem errBlock_point_on_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : OnLine e u) :
    errBlock r p e (Sum.inl u) =
      -(plantPt p e * negProj F r p (Sum.inl u)) -
        √p • (rowShift r e u * contractNonempty r p e * (pointLift r p u)ᵀ) -
        √p • (rowShift r e u * contractEmpty r p e * (pointLift r p u)ᵀ) := by
  sorry

/-- **Query to a point off the planted line** [CGKLPZ26, Lemma 6.9]: planting preserves `x_u`, so
the `B` part vanishes and only the correction remains. -/
theorem errBlock_point_off_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    errBlock r p e (Sum.inl u) =
      posProjBlock r p e (Sum.inl u) * corrC e - corrC e * negProj F r p (Sum.inl u) := by
  sorry

/-- **Query to a point off the planted line, no new covered line** [CGKLPZ26, Lemma 6.9]: if every
line through `u` and `a` already lies in `N(S \ {u})`, the local query formulas agree before and
after removing `ℓ`, and the row `(S, T)` of the block vanishes. -/
theorem errBlock_point_off_line_row_eq_zero {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    {u : F × F} (hu : u ∉ pointsOn e.1.2) (j : PosIdx e)
    (hj : linesThrough u ∩ linesThrough e.1.1 ⊆ lineNbhd (j.1.1.erase u)) (i : NegIdx F) :
    errBlock r p e (Sum.inl u) j i = 0 := by
  sorry

/-- **Query to the planted line** [CGKLPZ26, Lemma 6.9]: `Π⁺_ℓ = I` and `B_pt Π⁻_ℓ = 0`, so the
block is `B_pt + g (I − Π⁻_ℓ) = B_pt + (g z) Z_ℓᵀ` by (6.8). -/
theorem errBlock_planted_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) :
    errBlock r p e (Sum.inr e.1.2) =
      plantPt p e + (contractNonempty r p e + contractEmpty r p e) * (lineLift r e.1.2)ᵀ := by
  sorry

/-- **Query to another line through the planted point** [CGKLPZ26, Lemma 6.9]: `Π⁺_h = 0` and
planting preserves `x_h`, so `B Π⁻_h = 0` and the block is `−C Π⁻_h`. -/
theorem errBlock_line_through {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    {h : F × F} (hh : h ∈ linesThrough e.1.1) (hhl : h ≠ e.1.2) :
    errBlock r p e (Sum.inr h) = -(corrC e * negProj F r p (Sum.inr h)) := by
  sorry

/-- **Query to a line not through the planted point** [CGKLPZ26, Lemma 6.9]: planting preserves
`x_h`, and removing the index `ℓ` leaves the local projection of `h` unchanged; both
contributions vanish. -/
theorem errBlock_line_off {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {h : F × F}
    (hh : h ∉ linesThrough e.1.1) :
    errBlock r p e (Sum.inr h) = 0 := by
  sorry

/-! ## The contributions -/

/-- **Endpoint contraction at the planted point**: the pairs with `a = u`, `C (I − Π⁻_u)`. -/
def errPtPlanted (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if e.1.1 = u then corrC e * (1 - negProj F r p (Sum.inl u)) else 0

/-- **Point removal under a query on the planted line**: the pairs with `u ∈ ℓ \ {a}`,
`−B_pt Π⁻_u`. -/
def errPtRemoval (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if OnLine e u then -(plantPt p e * negProj F r p (Sum.inl u)) else 0

/-- **The empty part of (6.8) under a query on the planted line**: the pairs with `u ∈ ℓ \ {a}`,
`−√p (grouping) (ϵ_∅ e_∅) M_uᵀ`. -/
def errPtEmpty (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e =>
    if OnLine e u then -(√p • (rowShift r e u * contractEmpty r p e * (pointLift r p u)ᵀ))
    else 0

/-- **The nonempty part of (6.8) under a query on the planted line**: the pairs with
`u ∈ ℓ \ {a}`, `−√p (grouping) (√p (z_H − r̄^{|H|/2} e_∅)) M_uᵀ`. -/
def errPtNonempty (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e =>
    if OnLine e u then -(√p • (rowShift r e u * contractNonempty r p e * (pointLift r p u)ᵀ))
    else 0

/-- **The correction under a query off the planted line**: the pairs with `u ∉ ℓ`,
`Π⁺_u C − C Π⁻_u`. -/
def errPtOff (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e =>
    if u ∉ pointsOn e.1.2 then
      posProjBlock r p e (Sum.inl u) * corrC e - corrC e * negProj F r p (Sum.inl u)
    else 0

/-- **Endpoint contraction at the planted line**: the pairs with `ℓ = h`, `B_pt`. -/
def errLnPlanted (p : ℝ) (h : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if e.1.2 = h then plantPt p e else 0

/-- **The nonempty part of (6.8) under a query to the planted line**: the pairs with `ℓ = h`. -/
def errLnNonempty (r p : ℝ) (h : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if e.1.2 = h then contractNonempty r p e * (lineLift r h)ᵀ else 0

/-- **The empty part of (6.8) under a query to the planted line**: the pairs with `ℓ = h`. -/
def errLnEmpty (r p : ℝ) (h : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if e.1.2 = h then contractEmpty r p e * (lineLift r h)ᵀ else 0

/-- **Line removal under a query to another line through the planted point**: the pairs with
`h ∈ N(a) \ {ℓ}`, `−C Π⁻_h`. -/
def errLnThrough (r p : ℝ) (h : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e =>
    if h ∈ linesThrough e.1.1 ∧ h ≠ e.1.2 then -(corrC e * negProj F r p (Sum.inr h)) else 0

/-- **The contributions to a point query** [CGKLPZ26, proof of Lemma 6.9]. -/
theorem queryErr_point_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (u : F × F) :
    queryErr F r p (Sum.inl u) =
      errPtPlanted r p u + errPtRemoval r p u + errPtEmpty r p u + errPtNonempty r p u +
        errPtOff r p u := by
  sorry

/-- **The contributions to a line query** [CGKLPZ26, proof of Lemma 6.9]. -/
theorem queryErr_line_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (h : F × F) :
    queryErr F r p (Sum.inr h) =
      errLnPlanted p h + errLnNonempty r p h + errLnEmpty r p h + errLnThrough r p h := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
