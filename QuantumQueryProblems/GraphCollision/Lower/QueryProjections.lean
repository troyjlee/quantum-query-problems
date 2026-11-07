import QuantumQueryProblems.GraphCollision.Lower.Adversary

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The local query projections (Lemma 6.5)

[CGKLPZ26, Section 6.2]. The query projections `Π⁻_v` (`negProj`) and `Π⁺_v` (`posProjBlock`)
are multiplication by the queried bit `x_v`, written in the bases of Lemma 6.2. Lemma 6.5
computes them entry by entry. Each formula has the shape `[i, j in the same block] · (block
entry)`, where the block of an index is given by an explicit base, so the local blocks are
exhaustive and pairwise orthogonal.

* **A line query** `v = h`. If `h ∈ N(S)`, the line is unmarked wherever `φ_{S,T}` is nonzero,
  and the column of `(S, T)` vanishes. Otherwise `(S, T)` lies in the two-coordinate block
  `(S, T \ {h})`, `(S, T ∪ {h})`, on which `Π⁻_h = I − z zᵀ` with `z = (√r̄, −√r)`
  (`lineCoef`, `negProj_line_apply`).
* **A point query** `v = u`. The index `(S, T)` lies in the block with base point set `S \ {u}`
  and base line set `T \ N(u)`. On this block, `Π⁻_u = m mᵀ` (6.7), where `m = √p z_F ⊕ √p̄`
  and `F = N(u) \ N(S \ {u})`: the coefficient of `(S, T)` is `√p̄` if `u ∈ S` (the point
  coordinate) and `√p z_F(T ∩ N(u))` otherwise (`pointCoef`, `negProj_point_apply`).
* **Positive spaces.** For the planted pair `e = (a, ℓ)`, the projections at `a` and `ℓ` are the
  identity and those at the other points on `ℓ` and the other lines through `a` are zero
  (these bits are fixed). The remaining queries follow the same formulas, with the lines of
  `N(a)` deleted from `F` (`posProjBlock_line_apply`, `posProjBlock_point_apply`).

The six positive cases are exhaustive: a point is `a`, another point on `ℓ`, or off `ℓ`; a line
is `ℓ`, another line through `a`, or not through `a`.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The line query vector** `z = (√r̄, −√r)` [CGKLPZ26, Section 6.2], at an index whose line
set `T` does not contain (`√r̄`) or contains (`−√r`) the queried line `h`. -/
def lineCoef (r : ℝ) (T : Finset (F × F)) (h : F × F) : ℝ :=
  if h ∈ T then -√r else √(1 - r)

/-- **The point query vector** `m = √p z_F ⊕ √p̄` [CGKLPZ26, (6.7)] at the index `(S, T)`, for the
queried point `u`, after deleting the lines of `A`: `√p̄` if `u ∈ S`, and otherwise
`√p z_F(T ∩ N(u))` with `F = N(u) \ (N(S) ∪ A)`. Negative spaces use `A = ∅`; the positive space
of `(a, ℓ)` uses `A = N(a)`. -/
def pointCoef (r p : ℝ) (A : Finset (F × F)) (u : F × F) (S T : Finset (F × F)) : ℝ :=
  if u ∈ S then √(1 - p)
  else √p * zF r (linesThrough u \ (lineNbhd S ∪ A)) (T ∩ linesThrough u)

/-! ## Negative spaces -/

/-- **Lemma 6.5, line queries** [CGKLPZ26]: if `h ∉ N(S)`, `Π⁻_h` acts on the two coordinates
`(S, T \ {h})`, `(S, T ∪ {h})` as `I − z zᵀ`, `z = (√r̄, −√r)`; if `h ∈ N(S)`, the column of
`(S, T)` is zero. -/
theorem negProj_line_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (h : F × F) (i j : NegIdx F) :
    negProj F r p (Sum.inr h) i j =
      if h ∉ lineNbhd j.1.1 ∧ i.1.1 = j.1.1 ∧ i.1.2.erase h = j.1.2.erase h then
        (if i = j then 1 else 0) - lineCoef r i.1.2 h * lineCoef r j.1.2 h
      else 0 := by
  sorry

/-- **Lemma 6.5, point queries** [CGKLPZ26, (6.7)]: `Π⁻_u` is block diagonal, the block of
`(S, T)` having base `(S \ {u}, T \ N(u))`, and it is `m mᵀ` on each block. -/
theorem negProj_point_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) (i j : NegIdx F) :
    negProj F r p (Sum.inl u) i j =
      if i.1.1.erase u = j.1.1.erase u ∧ i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
        pointCoef r p ∅ u i.1.1 i.1.2 * pointCoef r p ∅ u j.1.1 j.1.2
      else 0 := by
  sorry

/-! ## Positive spaces -/

/-- **Lemma 6.5, the planted point** [CGKLPZ26]: `y_a = 1` on the support of `µ_{aℓ}`, so
`Π⁺_a` is the identity. -/
theorem posProjBlock_planted_point {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) : posProjBlock r p e (Sum.inl e.1.1) = 1 := by
  sorry

/-- **Lemma 6.5, the planted line** [CGKLPZ26]: `Π⁺_ℓ` is the identity. -/
theorem posProjBlock_planted_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) : posProjBlock r p e (Sum.inr e.1.2) = 1 := by
  sorry

/-- **Lemma 6.5, the other points on the planted line** [CGKLPZ26]: they are unmarked on the
support of `µ_{aℓ}`, so their projections are zero. -/
theorem posProjBlock_point_on_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∈ pointsOn e.1.2) (hua : u ≠ e.1.1) :
    posProjBlock r p e (Sum.inl u) = 0 := by
  sorry

/-- **Lemma 6.5, the other lines through the planted point** [CGKLPZ26]: their projections are
zero. -/
theorem posProjBlock_line_through {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hh : h ∈ linesThrough e.1.1) (hhl : h ≠ e.1.2) :
    posProjBlock r p e (Sum.inr h) = 0 := by
  sorry

/-- **Lemma 6.5, positive line queries** [CGKLPZ26]: for a line `h` not through `a`, the formula
of `negProj_line_apply`. -/
theorem posProjBlock_line_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hh : h ∉ linesThrough e.1.1) (i j : PosIdx e) :
    posProjBlock r p e (Sum.inr h) i j =
      if h ∉ lineNbhd j.1.1 ∧ i.1.1 = j.1.1 ∧ i.1.2.erase h = j.1.2.erase h then
        (if i = j then 1 else 0) - lineCoef r i.1.2 h * lineCoef r j.1.2 h
      else 0 := by
  sorry

/-- **Lemma 6.5, positive point queries** [CGKLPZ26]: for a point `u` off `ℓ`, the formula of
`negProj_point_apply` with the lines of `N(a)` deleted from `F`. -/
theorem posProjBlock_point_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) (i j : PosIdx e) :
    posProjBlock r p e (Sum.inl u) i j =
      if i.1.1.erase u = j.1.1.erase u ∧ i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
        pointCoef r p (linesThrough e.1.1) u i.1.1 i.1.2 *
          pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2
      else 0 := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
