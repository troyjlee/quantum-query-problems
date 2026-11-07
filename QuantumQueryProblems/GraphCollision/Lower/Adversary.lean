import QuantumQueryProblems.GraphCollision.Lower.Planting
import Mathlib.Analysis.CStarAlgebra.Matrix

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The adversary matrix and its numerator (Lemma 6.4)

[CGKLPZ26, Section 6.1]. Besides the planting map `B`, the adversary matrix has two corrections:

* **the additive correction** `C` (`corrC e`): `(Cf)_{a,ℓ,S,T} = f_{S, T ∪ {ℓ}}`;
* **the multiplicative correction** `D` (`weightD k`): diagonal, `d_{S,T} = k/(k + |S| + |T|)`.

Stacking the blocks of the incident pairs (`stackRows`), (6.4) defines

    Γ̃ = (B + C) D     (`tildeGamma`),     Γ = U⁺ Γ̃ (U⁻)ᵀ     (`adversaryGamma`).

`Γ̃` is written in the bases and `Γ` in input coordinates: its rows are the positive inputs
`Σ e, PosSupp e` (read by `posRead`, positive for graph collision on `G_q`) and its columns the
negative inputs (`negRead`), as in Lemma 2.10. Distinct rows are distinct inputs
(`posRead_injective`), so the rows are the union of the positive supports.

Both corrections preserve the image under `B` of the coordinate `e∅` indexed by `S = T = ∅`:
`C` annihilates `e∅` (`C e∅ = 0`), while `D` fixes it (`D e∅ = e∅`), so `Γ̃ e∅ = B e∅`.
Also `‖D‖ ≤ 1`. Since `U⁺` and `U⁻` are orthogonal, `‖Γ‖ = ‖Γ̃‖`.

**Lemma 6.4:** `‖Γ‖ = ‖Γ̃‖ ≥ √(q³ r r̄)`. The vector `B e∅` has the coefficient
`√p r̄^{q/2} = √(r r̄)` at each of the `q³` positive coordinates `(a, ℓ, ∅, ∅)`, and no other
nonzero coefficient.

Norms are `L²` operator norms.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The additive correction**, block `e = (a, ℓ)` [CGKLPZ26, Section 6.1]:
`(Cf)_{a,ℓ,S,T} = f_{S, T ∪ {ℓ}}`. -/
def corrC (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => if i.1.1 = j.1.1 ∧ i.1.2 = insert e.1.2 j.1.2 then 1 else 0

variable (F) in
/-- **The multiplicative correction** [CGKLPZ26, Section 6.1]: the diagonal weights
`d_{S,T} = k/(k + |S| + |T|)`. -/
def weightD (k : ℕ) : Matrix (NegIdx F) (NegIdx F) ℝ :=
  diagonal fun i => (k : ℝ) / (k + i.1.1.card + i.1.2.card)

/-- The blocks of the incident pairs, stacked into one matrix with rows `Σ e, PosIdx e`. -/
def stackRows (M : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ) :
    Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => M j.1 j.2 i

variable (F) in
/-- **`Γ̃ = (B + C) D`** [CGKLPZ26, (6.4)], in the point and line bases. -/
def tildeGamma (r p : ℝ) (k : ℕ) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  (stackRows (plantB r p) + stackRows corrC) * weightD F k

variable (F) in
/-- **The adversary matrix `Γ = U⁺ Γ̃ (U⁻)ᵀ`** [CGKLPZ26, (6.4)], in input coordinates: rows are
positive inputs, columns negative inputs. -/
def adversaryGamma (r p : ℝ) (k : ℕ) : Matrix (Σ e : IncEdge F, PosSupp e) (NegSupp F) ℝ :=
  Upos F r p * tildeGamma F r p k * (Uneg F r p)ᵀ

/-- The input of a row of `Γ`. -/
def posRead (y : Σ e : IncEdge F, PosSupp e) : IncVertex F → Bool := y.2.1

/-- The input of a column of `Γ`. -/
def negRead (x : NegSupp F) : IncVertex F → Bool := x.1

variable (F) in
/-- **The coordinate `e∅`**, indexed by `S = T = ∅`. -/
def emptyIdx : NegIdx F := ⟨(∅, ∅), by simp⟩

/-! ## Rows and columns -/

/-- Every row of `Γ` is a positive input of graph collision on `G_q`. -/
theorem graphCollision_posRead (y : Σ e : IncEdge F, PosSupp e) :
    graphCollision (incGraph F) (posRead y) = true := by
  sorry

/-- Every column of `Γ` is a negative input of graph collision on `G_q`. -/
theorem graphCollision_negRead (x : NegSupp F) :
    graphCollision (incGraph F) (negRead x) = false := by
  sorry

/-- **The rows are the union of the positive supports**: distinct rows are distinct inputs. -/
theorem posRead_injective : Function.Injective (posRead (F := F)) := by
  sorry

/-! ## The corrections and the coordinate `e∅` -/

/-- **`C e∅ = 0`** [CGKLPZ26, Section 6.1]. -/
theorem corrC_mulVec_single_empty (e : IncEdge F) :
    corrC e *ᵥ Pi.single (emptyIdx F) 1 = 0 := by
  sorry

/-- **`D e∅ = e∅`** [CGKLPZ26, Section 6.1], for `k ≥ 1`. -/
theorem weightD_mulVec_single_empty {k : ℕ} (hk : 0 < k) :
    weightD F k *ᵥ Pi.single (emptyIdx F) 1 = Pi.single (emptyIdx F) 1 := by
  sorry

/-- **`Γ̃ e∅ = B e∅`** [CGKLPZ26, Section 6.1], for `k ≥ 1`. -/
theorem tildeGamma_mulVec_single_empty (r p : ℝ) {k : ℕ} (hk : 0 < k) :
    tildeGamma F r p k *ᵥ Pi.single (emptyIdx F) 1 =
      stackRows (plantB r p) *ᵥ Pi.single (emptyIdx F) 1 := by
  sorry

/-- **`‖D‖ ≤ 1`** [CGKLPZ26, Section 6.1]. -/
theorem norm_weightD_le_one (k : ℕ) : ‖weightD F k‖ ≤ 1 := by
  sorry

/-! ## Lemma 6.4 -/

/-- **`‖Γ‖ = ‖Γ̃‖`** [CGKLPZ26, Section 6.1]: `U⁺` and `U⁻` are orthogonal. -/
theorem norm_adversaryGamma {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) : ‖adversaryGamma F r p k‖ = ‖tildeGamma F r p k‖ := by
  sorry

/-- **Lemma 6.4, the numerator bound** [CGKLPZ26]: `‖Γ̃‖ ≥ √(q³ r r̄)`, under the balance
identity `p r̄^{q−1} = r` and `k ≥ 1`. -/
theorem sqrt_le_norm_tildeGamma {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) {k : ℕ} (hk : 0 < k) :
    √((Fintype.card F : ℝ) ^ 3 * r * (1 - r)) ≤ ‖tildeGamma F r p k‖ := by
  sorry

/-- **Lemma 6.4** [CGKLPZ26], for the adversary matrix: `‖Γ‖ ≥ √(q³ r r̄)`. -/
theorem sqrt_le_norm_adversaryGamma {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) {k : ℕ} (hk : 0 < k) :
    √((Fintype.card F : ℝ) ^ 3 * r * (1 - r)) ≤ ‖adversaryGamma F r p k‖ := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
