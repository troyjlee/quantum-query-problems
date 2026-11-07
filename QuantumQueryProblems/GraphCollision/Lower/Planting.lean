import QuantumQueryProblems.GraphCollision.Lower.Basis

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The planting map (Lemma 6.3)

[CGKLPZ26, Section 6.1]. For a finite set `L` of lines, `z_L` is the unit vector indexed by the
subsets `J ⊆ L` with `z_L(J) = (−√r)^{|J|} r̄^{(|L|−|J|)/2}` (`zF`). It has unit norm
(`sum_zF_sq`), and it represents the condition that every line of `L` is unmarked, (6.2):

    ∑_{J ⊆ L} z_L(J) η_J = r̄^{−|L|/2} ∏_{h ∈ L} (1 − x_h)     (`sum_zF_mul_eta`).

For a positive row `(a, ℓ, S, T)` let `F = N(a) \ N(S)`. Then `ℓ ∈ F`, and `|F| ≥ q − |S|`
(6.3; `card_sdiff_lineNbhd`). **The planting map** `B` (`plantB r p e`, the block of `e = (a, ℓ)`)
is, on negative-basis coordinates `f`,

    (Bf)_{a,ℓ,S,T} = √p ∑_{J ⊆ F} z_F(J) f_{S, T ∪ J} + √p̄ f_{S ∪ {a}, T}.

**Lemma 6.3:** in function terms, `(B^{aℓ})*` sends a function `g` on positive inputs to the
function `x ↦ (r r̄)^{−1/2} g(plant_{aℓ}(x))` if `x_a = 1`, and to `0` if `x_a = 0`, on negative
inputs (`plantB_transpose_apply`). It needs the balance identity `p r̄^{q−1} = r`. Consequently
`B^{aℓ}` intertwines the query projections of every bit that planting preserves
(`posProjBlock_mul_plantB`), and `B^{aℓ} Π⁻_ℓ = 0` (`plantB_mul_negProj_line`).

The query projections are multiplication by `x_v`, written in the bases:
`Π⁻_v = (U⁻)ᵀ diag(x_v) U⁻` (`negProj`) and, block by block, `Π⁺_v` (`posProjBlock`, `posProj`).
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The subset vector** `z_L(J) = (−√r)^{|J|} r̄^{(|L|−|J|)/2}` [CGKLPZ26, Section 6.1], for
`J ⊆ L`. -/
def zF (r : ℝ) (L J : Finset (F × F)) : ℝ := (-√r) ^ J.card * √(1 - r) ^ (L.card - J.card)

/-- `z_L` is a unit vector, by the binomial theorem. -/
theorem sum_zF_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (L : Finset (F × F)) :
    ∑ J ∈ L.powerset, zF r L J ^ 2 = 1 := by
  sorry

/-- **(6.2)** [CGKLPZ26]: `∑_{J ⊆ L} z_L(J) η_J = r̄^{−|L|/2} ∏_{h ∈ L} (1 − x_h)`. -/
theorem sum_zF_mul_eta {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (L : Finset (F × F))
    (x : IncVertex F → Bool) :
    ∑ J ∈ L.powerset, zF r L J * ∏ h ∈ J, eta r x h =
      (∏ h ∈ L, (if x (Sum.inr h) = true then 0 else 1)) / √((1 - r) ^ L.card) := by
  sorry

/-- **(6.3)** [CGKLPZ26]: if `a ∉ S`, then at least `q − |S|` lines through `a` avoid `N(S)`,
since each point of `S` lies on at most one line through `a`. -/
theorem card_sdiff_lineNbhd {a : F × F} {S : Finset (F × F)} (ha : a ∉ S) :
    Fintype.card F - S.card ≤ (linesThrough a \ lineNbhd S).card := by
  sorry

/-- **The planting map**, block `e = (a, ℓ)` [CGKLPZ26, Section 6.1]: with `F = N(a) \ N(S)`,
`(Bf)_{a,ℓ,S,T} = √p ∑_{J ⊆ F} z_F(J) f_{S, T ∪ J} + √p̄ f_{S ∪ {a}, T}`. The column `(S', T')`
receives the first term iff `S' = S`, `T ⊆ T'` and `T' \ T ⊆ F` (then `J = T' \ T`), and the
second iff `S' = S ∪ {a}` and `T' = T`. -/
def plantB (r p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i =>
    √p * (if i.1.1 = j.1.1 ∧ j.1.2 ⊆ i.1.2 ∧
        i.1.2 \ j.1.2 ⊆ linesThrough e.1.1 \ lineNbhd j.1.1
      then zF r (linesThrough e.1.1 \ lineNbhd j.1.1) (i.1.2 \ j.1.2) else 0) +
    √(1 - p) * (if i.1.1 = insert e.1.1 j.1.1 ∧ i.1.2 = j.1.2 then 1 else 0)

variable (F) in
/-- **The negative query projection** `Π⁻_v` [CGKLPZ26, Section 6.1]: multiplication by `x_v`,
in the negative basis. -/
def negProj (r p : ℝ) (v : IncVertex F) : Matrix (NegIdx F) (NegIdx F) ℝ :=
  (Uneg F r p)ᵀ * diagonal (fun x : NegSupp F => if x.1 v = true then (1 : ℝ) else 0) * Uneg F r p

/-- **The positive query projection**, block `e`: multiplication by `y_v` in the basis of
`µ_e`. -/
def posProjBlock (r p : ℝ) (e : IncEdge F) (v : IncVertex F) :
    Matrix (PosIdx e) (PosIdx e) ℝ :=
  (UposBlock r p e)ᵀ * diagonal (fun y : PosSupp e => if y.1 v = true then (1 : ℝ) else 0) *
    UposBlock r p e

variable (F) in
/-- **The positive query projection** `Π⁺_v` [CGKLPZ26, Section 6.1], on the direct sum of the
positive bases. -/
def posProj (r p : ℝ) (v : IncVertex F) :
    Matrix (Σ e : IncEdge F, PosIdx e) (Σ e : IncEdge F, PosIdx e) ℝ :=
  blockDiagonal' fun e => posProjBlock r p e v

/-- **The bits that planting `e = (a, ℓ)` preserves**: all but `x_ℓ` and the bits of the other
points on `ℓ`. -/
def Preserved (e : IncEdge F) (v : IncVertex F) : Prop :=
  v ≠ Sum.inr e.1.2 ∧ ∀ u ∈ pointsOn e.1.2, u ≠ e.1.1 → v ≠ Sum.inl u

/-- **Lemma 6.3** [CGKLPZ26]: `(B^{aℓ})*` acts on functions by planting. If `c` is the vector of
positive-basis coordinates of `g = ∑_j c_j φ^{aℓ}_j`, then the function with negative-basis
coordinates `(B^{aℓ})ᵀ c` is, on every negative input `x`, `(r r̄)^{−1/2} g(plant_{aℓ}(x))` if
`x_a = 1` and `0` otherwise. -/
theorem plantB_transpose_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) (c : PosIdx e → ℝ)
    (x : NegSupp F) :
    ∑ i, ((plantB r p e)ᵀ *ᵥ c) i * phiNeg r p i x.1 =
      if x.1 (Sum.inl e.1.1) = true then
        (∑ j, c j * phiPos r p e j (plant e x.1)) / √(r * (1 - r))
      else 0 := by
  sorry

/-- **Lemma 6.3, preserved bits** [CGKLPZ26]: `Π⁺_v B^{aℓ} = B^{aℓ} Π⁻_v` for every bit `v` that
planting `aℓ` preserves. -/
theorem posProjBlock_mul_plantB {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    {v : IncVertex F} (hv : Preserved e v) :
    posProjBlock r p e v * plantB r p e = plantB r p e * negProj F r p v := by
  sorry

/-- **Lemma 6.3, the planted line** [CGKLPZ26]: `B^{aℓ} Π⁻_ℓ = 0`, since `x_a x_ℓ = 0` on negative
inputs. -/
theorem plantB_mul_negProj_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) :
    plantB r p e * negProj F r p (Sum.inr e.1.2) = 0 := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
