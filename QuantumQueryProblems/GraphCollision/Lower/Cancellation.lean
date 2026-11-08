import QuantumQueryProblems.GraphCollision.Lower.IndexCount

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Queries on the planted line (Lemma 6.8)

[CGKLPZ26, Section 6.2]. Fix a planted pair `e = (a, ℓ)` and write `F = N(a) \ N(S)` for the lines
through `a` that a positive row `(S, T)` leaves free, and `H = F \ {ℓ}`
(`plantedRest`).

**The two terms of `B`.** The planting map is the subset term plus the point removal term:
`B = B_sub + B_pt` (`plantB_eq_add`), with `(B_sub f)_{S,T} = √p ∑_{J ⊆ F} z_F(J) f_{S, T ∪ J}`
and `(B_pt f)_{S,T} = √p̄ f_{S ∪ {a}, T}`.

**The query isometries.** A line query `h` acts on the pairs `(S', T')`, `(S', T' ∪ {h})` with
`h ∉ N(S') ∪ T'`; `Z_h` (`lineLift`) maps each such base to the vector `z = (√r̄, −√r)` on its pair,
and `I − Π⁻_h = Z_h Z_hᵀ` on the coordinates where `h` is free (`one_sub_negProj_line`). A point
query `u` acts on blocks with base `(S', T')`, `u ∉ S'`, `T' ∩ N(u) = ∅`; `M_u` (`pointLift`) maps
each base to the vector `m = √p z_F ⊕ √p̄` of (6.7) on its block, and `Π⁻_u = M_u M_uᵀ`
(`negProj_point_eq`). Both are isometries on their bases (`norm_lineLift_le`,
`norm_pointLift_le`).

**(6.8).** Let `g = B_sub + C` be the part of a row of `B + C` without the point index `a`, and
`g z` its contraction with `z` in the `ℓ` coordinate, i.e. `g Z_ℓ`. Then
`g z = √p (z_H − r̄^{|H|/2} e_∅) + ϵ_∅ e_∅` with `ϵ_∅ = √p r̄^{(|F|−1)/2} − √r`
(`plantSub_add_corrC_mul_lineLift`): the nonempty part (`contractNonempty`, norm at most `√p`,
`norm_contractNonempty_le`) and the empty part (`contractEmpty`). The correction `C` contributes
the `−√r` in `ϵ_∅`. For a query to `ℓ`, `g (I − Π⁻_ℓ) = (g z) z*`
(`plantSub_add_corrC_mul_one_sub_negProj_line`).

**The cancellation.** With `c = |N(a) ∩ N(S)|`, the balance identity `p r̄^{q−1} = r` gives
`ϵ_∅ = √p r̄^{(q−c−1)/2} (1 − r̄^{c/2})`: it vanishes when `c = 0` (`emptyCoef_eq_zero`), and
`0 ≤ ϵ_∅ ≤ √p r c` (`emptyCoef_nonneg`, `emptyCoef_le`), where `c ≤ |S|`
(`card_linesThrough_inter_lineNbhd_le`).

**(6.9).** For a query to `u ∈ ℓ \ {a}`, let `F_u = N(u) \ (N(S) ∪ N(a))`. Grouping the output
line indices in `F_u` (`rowShift`, an isometry on its bases, `norm_rowShift_le`) gives
`g Π⁻_u = √p · (grouping) (g z) M_uᵀ` (`plantSub_add_corrC_mul_negProj_point`): the point query
multiplies the norm of each term of (6.8) by `√p`.

Norms are `L²` operator norms.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The two terms of the planting map -/

/-- **The subset term of the planting map** [CGKLPZ26, Section 6.1], block `e = (a, ℓ)`:
`√p ∑_{J ⊆ F} z_F(J) f_{S, T ∪ J}` with `F = N(a) \ N(S)`. -/
def plantSub (r p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i =>
    √p * (if i.1.1 = j.1.1 ∧ j.1.2 ⊆ i.1.2 ∧
        i.1.2 \ j.1.2 ⊆ linesThrough e.1.1 \ lineNbhd j.1.1
      then zF r (linesThrough e.1.1 \ lineNbhd j.1.1) (i.1.2 \ j.1.2) else 0)

/-- **The point removal term of the planting map** [CGKLPZ26, Section 6.1], block `e = (a, ℓ)`:
`√p̄ f_{S ∪ {a}, T}`. -/
def plantPt (p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => √(1 - p) * (if i.1.1 = insert e.1.1 j.1.1 ∧ i.1.2 = j.1.2 then 1 else 0)

/-- `B = B_sub + B_pt`. -/
theorem plantB_eq_add (r p : ℝ) (e : IncEdge F) :
    plantB r p e = plantSub r p e + plantPt p e := by
  sorry

/-! ## The query isometries -/

/-- **The line query isometry** `Z_h` [CGKLPZ26, Lemma 6.5]: the column of a base `(S', T')` with
`h ∉ N(S')` and `h ∉ T'` is `z = (√r̄, −√r)` on the two indices `(S', T')`, `(S', T' ∪ {h})`; the
other columns are zero. -/
def lineLift (r : ℝ) (h : F × F) : Matrix (NegIdx F) (NegIdx F) ℝ :=
  Matrix.of fun i i' =>
    if h ∉ lineNbhd i'.1.1 ∧ h ∉ i'.1.2 ∧ i.1.1 = i'.1.1 ∧ i.1.2.erase h = i'.1.2 then
      lineCoef r i.1.2 h
    else 0

/-- **The point query isometry** `M_u` [CGKLPZ26, (6.7)]: the column of a base `(S', T')` with
`u ∉ S'` and `T' ∩ N(u) = ∅` is the vector `m = √p z_F ⊕ √p̄` on its block, the indices `i` with
`S_i \ {u} = S'` and `T_i \ N(u) = T'`; the other columns are zero. -/
def pointLift (r p : ℝ) (u : F × F) : Matrix (NegIdx F) (NegIdx F) ℝ :=
  Matrix.of fun i i' =>
    if u ∉ i'.1.1 ∧ Disjoint i'.1.2 (linesThrough u) ∧ i.1.1.erase u = i'.1.1 ∧
        i.1.2 \ linesThrough u = i'.1.2 then
      pointCoef r p ∅ u i.1.1 i.1.2
    else 0

/-- **Lemma 6.5 through `Z_h`** [CGKLPZ26]: `I − Π⁻_h = Z_h Z_hᵀ + diag(1[h ∈ N(S)])`. -/
theorem one_sub_negProj_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (h : F × F) :
    1 - negProj F r p (Sum.inr h) =
      lineLift r h * (lineLift r h)ᵀ +
        diagonal fun i : NegIdx F => if h ∈ lineNbhd i.1.1 then 1 else 0 := by
  sorry

/-- **(6.7) through `M_u`** [CGKLPZ26]: `Π⁻_u = M_u M_uᵀ`. -/
theorem negProj_point_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) :
    negProj F r p (Sum.inl u) = pointLift r p u * (pointLift r p u)ᵀ := by
  sorry

/-- `‖Z_h‖ ≤ 1`: its nonzero columns are orthonormal. -/
theorem norm_lineLift_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (h : F × F) :
    ‖lineLift r h‖ ≤ 1 := by
  sorry

/-- `‖M_u‖ ≤ 1`: its nonzero columns are orthonormal. -/
theorem norm_pointLift_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) :
    ‖pointLift r p u‖ ≤ 1 := by
  sorry

/-! ## (6.8) -/

/-- `H = F \ {ℓ}`, with `F = N(a) \ N(S)`: the free lines through `a` other than `ℓ`. -/
def plantedRest (e : IncEdge F) (S : Finset (F × F)) : Finset (F × F) :=
  (linesThrough e.1.1 \ lineNbhd S).erase e.1.2

/-- **The empty subset coefficient** `ϵ_∅ = √p r̄^{(|F|−1)/2} − √r` [CGKLPZ26, (6.8)], with
`F = N(a) \ N(S)`. -/
def emptyCoef (r p : ℝ) (e : IncEdge F) (S : Finset (F × F)) : ℝ :=
  √p * √(1 - r) ^ ((linesThrough e.1.1 \ lineNbhd S).card - 1) - √r

/-- **The nonempty part of `g z`** [CGKLPZ26, (6.8)]: the row `(S, T)` is `√p z_H(J)` at the
index `(S, T ∪ J)`, for every nonempty `J ⊆ H`. -/
def contractNonempty (r p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i =>
    if i.1.1 = j.1.1 ∧ j.1.2 ⊆ i.1.2 ∧ (i.1.2 \ j.1.2).Nonempty ∧
        i.1.2 \ j.1.2 ⊆ plantedRest e j.1.1 then
      √p * zF r (plantedRest e j.1.1) (i.1.2 \ j.1.2)
    else 0

/-- **The empty part of `g z`** [CGKLPZ26, (6.8)]: the row `(S, T)` is `ϵ_∅` at the index
`(S, T)`. -/
def contractEmpty (r p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => if i.1 = j.1 then emptyCoef r p e j.1.1 else 0

/-- **(6.8)** [CGKLPZ26, Lemma 6.8]: `g z = √p (z_H − r̄^{|H|/2} e_∅) + ϵ_∅ e_∅`, where
`g = B_sub + C` and `g z = g Z_ℓ`. The correction `C` contributes `−√r` to `ϵ_∅`. -/
theorem plantSub_add_corrC_mul_lineLift {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : IncEdge F) :
    (plantSub r p e + corrC e) * lineLift r e.1.2 =
      contractNonempty r p e + contractEmpty r p e := by
  sorry

/-- **Lemma 6.8, the query to `ℓ`** [CGKLPZ26]: `g (I − Π⁻_ℓ) = (g z) z*`. -/
theorem plantSub_add_corrC_mul_one_sub_negProj_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (e : IncEdge F) :
    (plantSub r p e + corrC e) * (1 - negProj F r p (Sum.inr e.1.2)) =
      (contractNonempty r p e + contractEmpty r p e) * (lineLift r e.1.2)ᵀ := by
  sorry

/-- The nonempty part of `g z` has norm at most `√p`: its rows read disjoint sets of indices,
and deleting the empty coordinate from the unit vector `z_H` leaves norm at most one. -/
theorem norm_contractNonempty_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (e : IncEdge F) :
    ‖contractNonempty r p e‖ ≤ √p := by
  sorry

/-! ## The cancellation -/

/-- **(6.3), the covered lines**: if `a ∉ S`, at most `|S|` lines through `a` meet `N(S)`. -/
theorem card_linesThrough_inter_lineNbhd_le {a : F × F} {S : Finset (F × F)} (ha : a ∉ S) :
    (linesThrough a ∩ lineNbhd S).card ≤ S.card := by
  sorry

/-- **The cancellation** [CGKLPZ26, Section 6.1]: if no line through `a` is covered by `S`, the
subset term of `B` and the correction `C` cancel at the empty subset: `ϵ_∅ = 0`. -/
theorem emptyCoef_eq_zero {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {S : Finset (F × F)}
    (hS : Disjoint (linesThrough e.1.1) (lineNbhd S)) :
    emptyCoef r p e S = 0 := by
  sorry

/-- `ϵ_∅ ≥ 0` for a positive row, whose point set avoids `ℓ`. -/
theorem emptyCoef_nonneg {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) :
    0 ≤ emptyCoef r p e S := by
  sorry

/-- **The remaining coefficient** [CGKLPZ26, proof of Lemma 6.9]: `ϵ_∅ ≤ √p r c` with
`c = |N(a) ∩ N(S)|`, since `ϵ_∅ = √p r̄^{(q−c−1)/2} (1 − r̄^{c/2})` and `1 − r̄^{c/2} ≤ c r`. -/
theorem emptyCoef_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) :
    emptyCoef r p e S ≤ √p * r * (linesThrough e.1.1 ∩ lineNbhd S).card := by
  sorry

/-! ## (6.9) -/

/-- **Grouping the output line indices through `u`** [CGKLPZ26, (6.9)], block `e = (a, ℓ)`: the
row `(S, T)` reads the base `(S, T \ N(u))` with coefficient `z_{F_u}(T ∩ N(u))`, where
`F_u = N(u) \ (N(S) ∪ N(a))`. -/
def rowShift (r : ℝ) (e : IncEdge F) (u : F × F) : Matrix (PosIdx e) (PosIdx e) ℝ :=
  Matrix.of fun j j' =>
    if j'.1.1 = j.1.1 ∧ j'.1.2 = j.1.2 \ linesThrough u then
      zF r (linesThrough u \ (lineNbhd j.1.1 ∪ linesThrough e.1.1)) (j.1.2 ∩ linesThrough u)
    else 0

/-- `‖rowShift‖ ≤ 1`: its nonzero columns are the unit vectors `z_{F_u}`. -/
theorem norm_rowShift_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : IncEdge F) (u : F × F) :
    ‖rowShift r e u‖ ≤ 1 := by
  sorry

/-- **(6.9)** [CGKLPZ26, Lemma 6.8]: for a query to `u ∈ ℓ \ {a}`,
`g Π⁻_u = √p · (grouping by F_u) (g z) M_uᵀ`. -/
theorem plantSub_add_corrC_mul_negProj_point {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∈ pointsOn e.1.2) (hua : u ≠ e.1.1) :
    (plantSub r p e + corrC e) * negProj F r p (Sum.inl u) =
      √p • (rowShift r e u * (contractNonempty r p e + contractEmpty r p e) *
        (pointLift r p u)ᵀ) := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
