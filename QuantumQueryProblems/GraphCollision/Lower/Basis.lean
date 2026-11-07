import QuantumQueryProblems.GraphCollision.Lower.Distributions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Block

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The bases indexed by independent sets (Lemma 6.2)

[CGKLPZ26, Section 6.1]. Centring the bits gives the point and line functions

    ξ_u = (x_u − p free_u(x)) / √(p p̄),     η_h = (x_h − r) / √(r r̄)

(`xi`, `eta`), with `p̄ = 1 − p` and `r̄ = 1 − r`. The basis functions are products over two
finite sets of points `S` and lines `T`, normalized by a power of `r̄`:

* negative, for `T ∩ N(S) = ∅` (`NegIdx`): `φ⁻_{S,T} = r̄^{−|N(S)|/2} ξ_S η_T` (`phiNeg`);
* positive, for an incident pair `e = (a, ℓ)`, `S` avoiding the points on `ℓ` and
  `T ∩ (N(a) ∪ N(S)) = ∅` (`PosIdx e`): `φ^{aℓ}_{S,T} = r̄^{−|N(S) \ N(a)|/2} ξ_S η_T`
  (`phiPos`).

**Lemma 6.2:** they are orthonormal for the inner products `E_{µ⁻}[f g]` and `E_{µ_{aℓ}}[f g]`
(`phiNeg_orthonormal`, `phiPos_orthonormal`), and complete: the index sets and the supports are
both independent sets of the same graph (`card_negIdx`, `card_posIdx`).

**The coordinate changes.** Columns of the adversary matrix are indexed by the negative inputs
(`NegSupp F`, the support of `µ⁻`), rows by the positive inputs, as the disjoint union over
incident pairs of the supports of `µ_{aℓ}` (`Σ e, PosSupp e`). The matrices taking basis
coordinates to input coordinates have entries `√µ(x) φ(x)`: `Uneg` and the block-diagonal `Upos`.
Both are orthogonal (`Uneg_transpose_mul`, `Uneg_mul_transpose`, `Upos_transpose_mul`,
`Upos_mul_transpose`). This is how weighted function norms become Euclidean norms of
coordinates (`sum_negMass_mul_sq`).

The hypotheses are `r, p ∈ (0, 1)`; the balance identity is not needed here.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The centred point function** `ξ_u = (x_u − p free_u(x)) / √(p p̄)` [CGKLPZ26, Section 6.1]. -/
def xi (p : ℝ) (x : IncVertex F → Bool) (u : F × F) : ℝ :=
  ((if x (Sum.inl u) = true then 1 else 0) - p * (if IsFree x u then 1 else 0)) /
    √(p * (1 - p))

/-- **The centred line function** `η_h = (x_h − r) / √(r r̄)` [CGKLPZ26, Section 6.1]. -/
def eta (r : ℝ) (x : IncVertex F → Bool) (h : F × F) : ℝ :=
  ((if x (Sum.inr h) = true then 1 else 0) - r) / √(r * (1 - r))

variable (F) in
/-- **The negative basis indices**: pairs `(S, T)` of point and line sets with `T ∩ N(S) = ∅`. -/
abbrev NegIdx : Type := {st : Finset (F × F) × Finset (F × F) // Disjoint st.2 (lineNbhd st.1)}

/-- **The negative basis** `φ⁻_{S,T} = r̄^{−|N(S)|/2} ξ_S η_T` [CGKLPZ26, Section 6.1]. -/
def phiNeg (r p : ℝ) (i : NegIdx F) (x : IncVertex F → Bool) : ℝ :=
  (∏ u ∈ i.1.1, xi p x u) * (∏ h ∈ i.1.2, eta r x h) / √((1 - r) ^ (lineNbhd i.1.1).card)

/-- **The positive basis indices** of `e = (a, ℓ)`: `S` contains no point on `ℓ`, and
`T ∩ (N(a) ∪ N(S)) = ∅`. -/
abbrev PosIdx (e : IncEdge F) : Type :=
  {st : Finset (F × F) × Finset (F × F) //
    Disjoint st.1 (pointsOn e.1.2) ∧ Disjoint st.2 (linesThrough e.1.1 ∪ lineNbhd st.1)}

/-- **The positive basis** `φ^{aℓ}_{S,T} = r̄^{−|N(S) \ N(a)|/2} ξ_S η_T`
[CGKLPZ26, Section 6.1]. -/
def phiPos (r p : ℝ) (e : IncEdge F) (j : PosIdx e) (y : IncVertex F → Bool) : ℝ :=
  (∏ u ∈ j.1.1, xi p y u) * (∏ h ∈ j.1.2, eta r y h) /
    √((1 - r) ^ (lineNbhd j.1.1 \ linesThrough e.1.1).card)

variable (F) in
/-- **The negative inputs**, the support of `µ⁻`: the columns of the adversary matrix. -/
abbrev NegSupp : Type := {x : IncVertex F → Bool // ¬ HasCollision (incGraph F) x}

/-- **The inputs whose only marked edge is `aℓ`**, the support of `µ_{aℓ}`. -/
abbrev PosSupp (e : IncEdge F) : Type := {y : IncVertex F → Bool // IsUniqueEdge e y}

/-- Decidable equality of the positive inputs, stated once so that instance search finds it
inside matrix instances. -/
instance : DecidableEq (Σ e : IncEdge F, PosSupp e) := inferInstance

/-! ## Lemma 6.2 -/

/-- **Lemma 6.2, negative part** [CGKLPZ26]: the functions `φ⁻_{S,T}` are orthonormal for
`⟨f, g⟩ = E_{µ⁻}[f g]`. -/
theorem phiNeg_orthonormal {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (i j : NegIdx F) :
    ∑ x, negMass F r p x * phiNeg r p i x * phiNeg r p j x = if i = j then 1 else 0 := by
  sorry

/-- **Lemma 6.2, positive part** [CGKLPZ26]: the functions `φ^{aℓ}_{S,T}` are orthonormal for
`⟨f, g⟩ = E_{µ_{aℓ}}[f g]`. -/
theorem phiPos_orthonormal {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) (i j : PosIdx e) :
    ∑ y, posMass r p e y * phiPos r p e i y * phiPos r p e j y = if i = j then 1 else 0 := by
  sorry

variable (F) in
/-- **Completeness, negative part** [CGKLPZ26, Lemma 6.2]: there are as many negative basis
indices as negative inputs (both are the independent sets of `G_q`). -/
theorem card_negIdx : Fintype.card (NegIdx F) = Fintype.card (NegSupp F) := by
  sorry

/-- **Completeness, positive part** [CGKLPZ26, Lemma 6.2]: there are as many positive basis
indices of `aℓ` as inputs whose only marked edge is `aℓ` (both are the independent sets of `G_q`
without the points on `ℓ` and the lines through `a`). -/
theorem card_posIdx (e : IncEdge F) : Fintype.card (PosIdx e) = Fintype.card (PosSupp e) := by
  sorry

/-! ## The coordinate changes -/

variable (F) in
/-- **`U⁻`** [CGKLPZ26, Section 6.1]: `U⁻_{x,(S,T)} = √µ⁻(x) φ⁻_{S,T}(x)`, from negative basis
coordinates to negative inputs. -/
def Uneg (r p : ℝ) : Matrix (NegSupp F) (NegIdx F) ℝ :=
  Matrix.of fun x i => √(negMass F r p x.1) * phiNeg r p i x.1

/-- The block of `U⁺` of an incident pair `e`: `√µ_e(y) φ^e_{S,T}(y)`. -/
def UposBlock (r p : ℝ) (e : IncEdge F) : Matrix (PosSupp e) (PosIdx e) ℝ :=
  Matrix.of fun y j => √(posMass r p e y.1) * phiPos r p e j y.1

variable (F) in
/-- **`U⁺`** [CGKLPZ26, Section 6.1]: block diagonal over the incident pairs, from positive basis
coordinates to positive inputs. -/
def Upos (r p : ℝ) : Matrix (Σ e : IncEdge F, PosSupp e) (Σ e : IncEdge F, PosIdx e) ℝ :=
  Matrix.blockDiagonal' (UposBlock r p)

/-- **`U⁻` is an isometry** [CGKLPZ26, Section 6.1], by Lemma 6.2. -/
theorem Uneg_transpose_mul {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (Uneg F r p)ᵀ * Uneg F r p = 1 := by
  sorry

/-- **`U⁻` is orthogonal**: an isometry between spaces of equal dimension (`card_negIdx`). -/
theorem Uneg_mul_transpose {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Uneg F r p * (Uneg F r p)ᵀ = 1 := by
  sorry

/-- **`U⁺` is an isometry** [CGKLPZ26, Section 6.1], by Lemma 6.2 in each block. -/
theorem Upos_transpose_mul {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (Upos F r p)ᵀ * Upos F r p = 1 := by
  sorry

/-- **`U⁺` is orthogonal**: each block is (`card_posIdx`). -/
theorem Upos_mul_transpose {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Upos F r p * (Upos F r p)ᵀ = 1 := by
  sorry

/-- **Weighted norms are Euclidean norms of coordinates**: the function `f = ∑ c_{S,T} φ⁻_{S,T}`
has `E_{µ⁻}[f²] = ∑ c_{S,T}²`. -/
theorem sum_negMass_mul_sq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (c : NegIdx F → ℝ) :
    ∑ x, negMass F r p x * (∑ i, c i * phiNeg r p i x) ^ 2 = ∑ i, c i ^ 2 := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
