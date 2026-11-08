import QuantumQueryProblems.GraphCollision.Lower.QueryCases
import QuantumQueryComplexity.Quantum.LowerBound.WeightedCounting

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The counting of Lemma 6.9, case by case

[CGKLPZ26, Section 6.2, Lemma 6.7 and the proof of Lemma 6.9]. Each contribution of `QueryCases`
stacks one local map per planted pair. Distinct planted pairs have orthogonal targets, so the
library's weighted counting (Lemma 6.7) applies (`sum_sq_stackRows_mulVec_le`): if every local
map has norm at most `w` and reads only sources satisfying a predicate `R e`, then a source `i`
receives squared weight `w² · #{e : R e i}`. The two empty parts have a local norm that depends on
the point set `S` of the row, and use the local blocks of fixed `S` instead
(`sum_sq_stackRows_mulVec_le_keyed`).

For a source `(S, T)` write `s = |S|`, `t = |T|`, `q = |F|`. Each case below has a **local norm
bound** and a **support** statement (which sources a local map reads), an **incidence count**
(how many planted pairs can read a given source), and the resulting **weighted bound**:

| contribution | local norm | support | count | squared weight |
|---|---|---|---|---|
| `errPtPlanted` | partial matching, `‖I − Π⁻_u‖ ≤ 1` | — | `≤ 1` target | `1` |
| `errPtRemoval` | `√(p p̄)` | `a ∈ S` | `≤ s` | `p s` |
| `errPtEmpty` | `p r c` per point set | `S_i \ {u} = S` | `q (q − 1)` | `q² p² r² s²` |
| `errPtNonempty` | `p` | `T ∩ N(a) \ {ℓ} ≠ ∅` | `≤ q t` | `q p² t` |
| `errPtOff` | `2 √(2 p r)` | `ℓ ∈ T` | `≤ q t` | `8 q p r t` |
| `errLnPlanted` | partial matching, `√p̄ ≤ 1` | — | `≤ 1` target | `1` |
| `errLnNonempty` | `√p` | `T ∩ N(a) \ {ℓ} ≠ ∅` | `≤ t` | `p t` |
| `errLnEmpty` | `√p r c` per point set | `S_i = S` | `q` | `q p r² s²` |
| `errLnThrough` | `√r` | `ℓ ∈ T` | `≤ t` | `r t` |

Here `c = |N(a) ∩ N(S)| ≤ s` (`card_linesThrough_inter_lineNbhd_le`), and `ϵ_∅ ≤ √p r c`
(`emptyCoef_le`).
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Weighted counting for stacked blocks -/

/-- **The local block of point set `S`**: the rows of `M` whose point set is `S`. -/
def pointRows {e : IncEdge F} (S : Finset (F × F)) (M : Matrix (PosIdx e) (NegIdx F) ℝ) :
    Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => if j.1.1 = S then M j i else 0

/-- **Weighted counting for stacked blocks** [CGKLPZ26, Lemma 6.7]: if each block `M e` reads only
sources `i` with `R e i` and `‖M e‖ ≤ w`, then
`‖(stack M) f‖² ≤ ∑_i w² · #{e : R e i} · |f_i|²`. Distinct blocks have orthogonal targets. -/
theorem sum_sq_stackRows_mulVec_le (M : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ)
    (R : IncEdge F → NegIdx F → Prop) [∀ e i, Decidable (R e i)] {w : ℝ}
    (hread : ∀ e j i, M e j i ≠ 0 → R e i) (hnorm : ∀ e, ‖M e‖ ≤ w) (f : NegIdx F → ℝ) :
    ∑ y, (stackRows M *ᵥ f) y ^ 2 ≤
      ∑ i, w ^ 2 * (univ.filter fun e => R e i).card * f i ^ 2 := by
  sorry

/-- **Weighted counting for local blocks of fixed point set** [CGKLPZ26, Lemma 6.7]: if the rows
of `M e` with point set `S` read only sources `i` with `R e S i`, and that local block has norm at
most `w e S`, then `‖(stack M) f‖² ≤ ∑_i (∑_{(e, S) : R e S i} w(e, S)²) |f_i|²`. -/
theorem sum_sq_stackRows_mulVec_le_keyed (M : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ)
    (R : IncEdge F → Finset (F × F) → NegIdx F → Prop) [∀ e S i, Decidable (R e S i)]
    (w : IncEdge F → Finset (F × F) → ℝ) (hread : ∀ e j i, M e j i ≠ 0 → R e j.1.1 i)
    (hnorm : ∀ e S, ‖pointRows S (M e)‖ ≤ w e S) (f : NegIdx F → ℝ) :
    ∑ y, (stackRows M *ᵥ f) y ^ 2 ≤ ∑ i, (∑ e, ∑ S with R e S i, w e S ^ 2) * f i ^ 2 := by
  sorry

/-- `‖I − Π⁻_v‖ ≤ 1`: `I − Π⁻_v` is an orthogonal projection. -/
theorem norm_one_sub_negProj_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (v : IncVertex F) :
    ‖1 - negProj F r p v‖ ≤ 1 := by
  sorry

/-! ## Point query at the planted point -/

/-- **Planted point, the count** [CGKLPZ26, Lemma 6.9]: among the pairs with `a = u`, the
correction `C` reads each source from at most one target, since the unique line of the source
through `u` determines `ℓ` and the target. -/
theorem card_corrC_planted_point_le (u : F × F) (i : NegIdx F) :
    (univ.filter fun y : Σ e : IncEdge F, PosIdx e =>
      y.1.1.1 = u ∧ corrC y.1 y.2 i ≠ 0).card ≤ 1 := by
  sorry

/-- **Planted point, the local norm** [CGKLPZ26, Lemma 6.9]: `C_u` is a partial matching, so
`‖C_u (I − Π⁻_u)‖ ≤ 1`. -/
theorem norm_errPtPlanted_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) :
    ‖errPtPlanted r p u‖ ≤ 1 := by
  sorry

/-- **Planted point, the weighted bound**: squared weight `1`. -/
theorem errPtPlanted_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtPlanted r p u *ᵥ f) y ^ 2 ≤ ∑ i, f i ^ 2 := by
  sorry

/-! ## Point query on the planted line: point removal -/

/-- **Point removal, the local norm** [CGKLPZ26, Lemma 6.9]: `√p̄` times the part of the point
query vector without the index `u`, of norm `√p`. -/
theorem norm_plantPt_mul_negProj_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : OnLine e u) :
    ‖plantPt p e * negProj F r p (Sum.inl u)‖ ≤ √(p * (1 - p)) := by
  sorry

/-- **Point removal, the support**: every source read contains the planted point `a`. -/
theorem plantPt_mul_negProj_support {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : OnLine e u) (j : PosIdx e) (i : NegIdx F)
    (hji : (plantPt p e * negProj F r p (Sum.inl u)) j i ≠ 0) :
    e.1.1 ∈ i.1.1 := by
  sorry

/-- **Point removal, the count** [CGKLPZ26, Lemma 6.9]: choosing `a ∈ S` leaves at most one
planted line, the line through `a` and `u`. -/
theorem card_removal_le (u : F × F) (S : Finset (F × F)) :
    (univ.filter fun e : IncEdge F => OnLine e u ∧ e.1.1 ∈ S).card ≤ S.card := by
  sorry

/-- **Point removal, the weighted bound**: squared weight `p s`. -/
theorem errPtRemoval_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtRemoval r p u *ᵥ f) y ^ 2 ≤ ∑ i, p * i.1.1.card * f i ^ 2 := by
  sorry

/-! ## Point query on the planted line: the empty part of (6.8) -/

/-- **Empty part under a point query, the local norm** [CGKLPZ26, Lemma 6.9]: on the rows of
point set `S`, `√p · ϵ_∅ ≤ √p · √p r c` with `c = |N(a) ∩ N(S)|`. -/
theorem norm_pointRows_errPtEmpty_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {u : F × F}
    (hu : OnLine e u) (S : Finset (F × F)) :
    ‖pointRows S (√p • (rowShift r e u * contractEmpty r p e * (pointLift r p u)ᵀ))‖ ≤
      p * r * (linesThrough e.1.1 ∩ lineNbhd S).card := by
  sorry

/-- **Empty part under a point query, the support**: the rows of point set `S` read only sources
with `S_i \ {u} = S`. -/
theorem errPtEmpty_support {r p : ℝ} (e : IncEdge F) (u : F × F) (j : PosIdx e) (i : NegIdx F)
    (hji : (rowShift r e u * contractEmpty r p e * (pointLift r p u)ᵀ) j i ≠ 0) :
    i.1.1.erase u = j.1.1 := by
  sorry

/-- **Empty part under a point query, the count** [CGKLPZ26, Lemma 6.9]: `q` lines through `u`
and `q − 1` other points on each. -/
theorem card_onLine_edges (u : F × F) :
    (univ.filter fun e : IncEdge F => OnLine e u).card =
      Fintype.card F * (Fintype.card F - 1) := by
  sorry

/-- **Empty part under a point query, the weighted bound**: squared weight `q² p² r² s²`. -/
theorem errPtEmpty_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtEmpty r p u *ᵥ f) y ^ 2 ≤
      ∑ i, (Fintype.card F : ℝ) ^ 2 * p ^ 2 * r ^ 2 * (i.1.1.card : ℝ) ^ 2 * f i ^ 2 := by
  sorry

/-! ## Point query on the planted line: the nonempty part of (6.8) -/

/-- **Nonempty part under a point query, the local norm** [CGKLPZ26, Lemma 6.9]: `√p · √p`. -/
theorem norm_errPtNonempty_local_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) (u : F × F) :
    ‖√p • (rowShift r e u * contractNonempty r p e * (pointLift r p u)ᵀ)‖ ≤ p := by
  sorry

/-- **Nonempty part under a point query, the support**: every source read contains a line through
`a` other than `ℓ`. -/
theorem errPtNonempty_support {r p : ℝ} (e : IncEdge F) (u : F × F) (j : PosIdx e)
    (i : NegIdx F)
    (hji : (rowShift r e u * contractNonempty r p e * (pointLift r p u)ᵀ) j i ≠ 0) :
    (i.1.2 ∩ (linesThrough e.1.1).erase e.1.2).Nonempty := by
  sorry

/-- **Nonempty part under a point query, the count** [CGKLPZ26, Lemma 6.9]: choose a line of `T`,
then `a` among its `q` points; `a` and `u` determine `ℓ`. -/
theorem card_onLine_through_le (u : F × F) (T : Finset (F × F)) :
    (univ.filter fun e : IncEdge F =>
      OnLine e u ∧ (T ∩ (linesThrough e.1.1).erase e.1.2).Nonempty).card ≤
      Fintype.card F * T.card := by
  sorry

/-- **Nonempty part under a point query, the weighted bound**: squared weight `q p² t`. -/
theorem errPtNonempty_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtNonempty r p u *ᵥ f) y ^ 2 ≤
      ∑ i, (Fintype.card F : ℝ) * p ^ 2 * i.1.2.card * f i ^ 2 := by
  sorry

/-! ## Point query off the planted line -/

/-- **Correction under a point query off `ℓ`, the local norm** [CGKLPZ26, Lemma 6.9]: comparing `C`
with the map `(I ⊗ z_hᵀ) ⊕ 1`, which intertwines the two point projections, leaves two terms, each
of norm at most `√p · ‖⟨∅| − z_hᵀ‖ ≤ √p √(2 r)`. -/
theorem norm_errPtOff_local_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    ‖posProjBlock r p e (Sum.inl u) * corrC e - corrC e * negProj F r p (Sum.inl u)‖ ≤
      2 * √(2 * p * r) := by
  sorry

/-- **Correction under a point query off `ℓ`, the support**: every source read contains `ℓ`. -/
theorem errPtOff_support {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) (j : PosIdx e) (i : NegIdx F)
    (hji : (posProjBlock r p e (Sum.inl u) * corrC e - corrC e * negProj F r p (Sum.inl u)) j i ≠
      0) :
    e.1.2 ∈ i.1.2 := by
  sorry

/-- **Correction under a point query off `ℓ`, the count** [CGKLPZ26, Lemma 6.9]: `t` choices of
`ℓ ∈ T` and `q` choices of `a ∈ ℓ`. -/
theorem card_offLine_le (u : F × F) (T : Finset (F × F)) :
    (univ.filter fun e : IncEdge F => u ∉ pointsOn e.1.2 ∧ e.1.2 ∈ T).card ≤
      Fintype.card F * T.card := by
  sorry

/-- **Correction under a point query off `ℓ`, the weighted bound**: squared weight `8 q p r t`. -/
theorem errPtOff_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtOff r p u *ᵥ f) y ^ 2 ≤
      ∑ i, 8 * (Fintype.card F : ℝ) * p * r * i.1.2.card * f i ^ 2 := by
  sorry

/-! ## Line query at the planted line: point removal -/

/-- **Planted line, the count** [CGKLPZ26, Lemma 6.9]: among the pairs with `ℓ = h`, the point
removal map reads each source from at most one target, since the unique point of the source on
`h` determines `a` and the target. -/
theorem card_plantPt_planted_line_le (p : ℝ) (h : F × F) (i : NegIdx F) :
    (univ.filter fun y : Σ e : IncEdge F, PosIdx e =>
      y.1.1.2 = h ∧ plantPt p y.1 y.2 i ≠ 0).card ≤ 1 := by
  sorry

/-- **Planted line, the local norm** [CGKLPZ26, Lemma 6.9]: a partial matching multiplied by
`√p̄`. -/
theorem norm_errLnPlanted_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : F × F) :
    ‖errLnPlanted p h‖ ≤ 1 := by
  sorry

/-- **Planted line, the weighted bound**: squared weight `1`. -/
theorem errLnPlanted_weighted {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : F × F)
    (f : NegIdx F → ℝ) :
    ∑ y, (errLnPlanted p h *ᵥ f) y ^ 2 ≤ ∑ i, f i ^ 2 := by
  sorry

/-! ## Line query at the planted line: the nonempty part of (6.8) -/

/-- **Nonempty part under the line query, the local norm** [CGKLPZ26, Lemma 6.9]: `√p`. -/
theorem norm_errLnNonempty_local_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) :
    ‖contractNonempty r p e * (lineLift r e.1.2)ᵀ‖ ≤ √p := by
  sorry

/-- **Nonempty part under the line query, the support**: every source read contains a line through
`a` other than `ℓ`. -/
theorem errLnNonempty_support {r p : ℝ} (e : IncEdge F) (j : PosIdx e) (i : NegIdx F)
    (hji : (contractNonempty r p e * (lineLift r e.1.2)ᵀ) j i ≠ 0) :
    (i.1.2 ∩ (linesThrough e.1.1).erase e.1.2).Nonempty := by
  sorry

/-- **Nonempty part under the line query, the count** [CGKLPZ26, Lemma 6.9]: each line of `T`
other than `h` meets `h` in at most one point, which fixes `a`. -/
theorem card_plantedLine_through_le (h : F × F) (T : Finset (F × F)) :
    (univ.filter fun e : IncEdge F =>
      e.1.2 = h ∧ (T ∩ (linesThrough e.1.1).erase h).Nonempty).card ≤ T.card := by
  sorry

/-- **Nonempty part under the line query, the weighted bound**: squared weight `p t`. -/
theorem errLnNonempty_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (h : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errLnNonempty r p h *ᵥ f) y ^ 2 ≤ ∑ i, p * i.1.2.card * f i ^ 2 := by
  sorry

/-! ## Line query at the planted line: the empty part of (6.8) -/

/-- **Empty part under the line query, the local norm** [CGKLPZ26, Lemma 6.9]: on the rows of point
set `S`, `ϵ_∅ ≤ √p r c` with `c = |N(a) ∩ N(S)|`. -/
theorem norm_pointRows_errLnEmpty_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    (S : Finset (F × F)) :
    ‖pointRows S (contractEmpty r p e * (lineLift r e.1.2)ᵀ)‖ ≤
      √p * r * (linesThrough e.1.1 ∩ lineNbhd S).card := by
  sorry

/-- **Empty part under the line query, the support**: the rows of point set `S` read only sources
with point set `S`. -/
theorem errLnEmpty_support {r p : ℝ} (e : IncEdge F) (j : PosIdx e) (i : NegIdx F)
    (hji : (contractEmpty r p e * (lineLift r e.1.2)ᵀ) j i ≠ 0) :
    i.1.1 = j.1.1 := by
  sorry

/-- **Empty part under the line query, the count** [CGKLPZ26, Lemma 6.9]: the planted point is any
of the `q` points of `h`. -/
theorem card_plantedLine_edges (h : F × F) :
    (univ.filter fun e : IncEdge F => e.1.2 = h).card = Fintype.card F := by
  sorry

/-- **Empty part under the line query, the weighted bound**: squared weight `q p r² s²`. -/
theorem errLnEmpty_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (h : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errLnEmpty r p h *ᵥ f) y ^ 2 ≤
      ∑ i, (Fintype.card F : ℝ) * p * r ^ 2 * (i.1.1.card : ℝ) ^ 2 * f i ^ 2 := by
  sorry

/-! ## Line query to another line through the planted point -/

/-- **Line removal, the local norm** [CGKLPZ26, Lemma 6.9]: `‖⟨∅| Π⁻_h‖ = √r` on each line block. -/
theorem norm_corrC_mul_negProj_line_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hh : h ∈ linesThrough e.1.1) (hhl : h ≠ e.1.2) :
    ‖corrC e * negProj F r p (Sum.inr h)‖ ≤ √r := by
  sorry

/-- **Line removal, the support**: every source read still contains `ℓ`. -/
theorem corrC_mul_negProj_line_support {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hhl : h ≠ e.1.2) (j : PosIdx e) (i : NegIdx F)
    (hji : (corrC e * negProj F r p (Sum.inr h)) j i ≠ 0) :
    e.1.2 ∈ i.1.2 := by
  sorry

/-- **Line removal, the count** [CGKLPZ26, Lemma 6.9]: choosing `ℓ ∈ T` fixes `a` as the
intersection of `ℓ` and `h`, if it exists. -/
theorem card_lineThrough_le (h : F × F) (T : Finset (F × F)) :
    (univ.filter fun e : IncEdge F =>
      h ∈ linesThrough e.1.1 ∧ h ≠ e.1.2 ∧ e.1.2 ∈ T).card ≤ T.card := by
  sorry

/-- **Line removal, the weighted bound**: squared weight `r t`. -/
theorem errLnThrough_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (h : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errLnThrough r p h *ᵥ f) y ^ 2 ≤ ∑ i, r * i.1.2.card * f i ^ 2 := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
