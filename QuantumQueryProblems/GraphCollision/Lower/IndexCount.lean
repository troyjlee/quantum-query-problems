import QuantumQueryProblems.GraphCollision.Lower.QueryProjections
import Mathlib.LinearAlgebra.Matrix.Hadamard

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The denominator, reduced to counting (Lemma 6.6, (6.5)–(6.6))

[CGKLPZ26, Section 6.2]. For a vertex `v`, the denominator of the adversary bound is
`‖Γ ∘ Δ_v‖`, where `Δ_v(y, x) = 1[y_v ≠ x_v]` (`queryMask`).

**(6.5).** Multiplying column `x` by `1 − 2x_v` turns `(y_v − x_v) Γ_{y,x}` into `(Γ ∘ Δ_v)_{y,x}`
and preserves the norm; changing to the bases then gives
`‖Γ ∘ Δ_v‖ = ‖Π⁺_v Γ̃ − Γ̃ Π⁻_v‖` (`norm_hadamard_queryMask`).

**Two contributions.** With `E_v = Π⁺_v (B + C) − (B + C) Π⁻_v` (`queryErr`),
`Π⁺_v Γ̃ − Γ̃ Π⁻_v = E_v D + (B + C)(Π⁻_v D − D Π⁻_v)` (`posProj_mul_tildeGamma_sub`).

**The weight identity.** Let `N` be diagonal with entries `|S| + |T|` (`indexCount`). Since
`D⁻¹ = I + N/k`, every matrix `P` satisfies `P D − D P = −(1/k) D (P N − N P) D`
(`commutator_weightD`).

**(6.6).** Since `(B + C) D = Γ̃` and `‖Γ̃‖ = ‖Γ‖`, `‖D‖ ≤ 1`:
`‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ ‖Π⁻_v N − N Π⁻_v‖ / k` (`norm_hadamard_queryMask_le`). The paper divides
by `‖Γ‖ > 0`; no bound on `‖B + C‖` is needed.

**Lemma 6.6.** `‖Π⁻_v N − N Π⁻_v‖ ≤ 2 √p (1 + q r)` when `r ≤ p` (`norm_negProj_commutator_le`).
On a point block, shifting `N` by `|S| + |T| + 1` leaves the commutator unchanged and gives the
vector `(N − c) m` of squared norm `p E[(j − 1)²]`, `j ∼ Bin(|F|, r)`, where
`E[(j − 1)²] = 1 − |F| r + |F|(|F| − 1) r² ≤ (1 + q r)²` (`sum_zF_sq_mul_card_sub_one_sq`); the
commutator of `m mᵀ` with a diagonal matrix has norm at most twice that vector's norm. On a line
block the commutator has norm `√(r r̄) ≤ √p`. The balance identity gives `r ≤ p`
(`le_of_balance`).

Together (`norm_hadamard_queryMask_le_count`):
`‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ · 2 √p (1 + q r) / k`. The remaining term `‖E_v D‖` is bounded by
counting in the next milestone (Lemmas 6.7–6.9).

Norms are `L²` operator norms.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The number of indices -/

variable (F) in
/-- **The number of indices** `N(S, T) = |S| + |T|` [CGKLPZ26, Section 6.2], as a diagonal
matrix. -/
def indexCount : Matrix (NegIdx F) (NegIdx F) ℝ :=
  diagonal fun i => (i.1.1.card + i.1.2.card : ℝ)

/-- **The binomial second moment** [CGKLPZ26, proof of Lemma 6.6]: the squared coefficients of
`z_L` are the probabilities of selecting `J ⊆ L`, each line independently with probability `r`,
and `E[(|J| − 1)²] = 1 − |L| r + |L|(|L| − 1) r²`. -/
theorem sum_zF_sq_mul_card_sub_one_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (L : Finset (F × F)) :
    ∑ J ∈ L.powerset, zF r L J ^ 2 * ((J.card : ℝ) - 1) ^ 2 =
      1 - L.card * r + L.card * (L.card - 1) * r ^ 2 := by
  sorry

/-- The balance identity `p r̄^n = r` gives `r ≤ p`. -/
theorem le_of_balance {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) {n : ℕ}
    (hbal : p * (1 - r) ^ n = r) : r ≤ p := by
  sorry

/-- **Lemma 6.6, with an explicit constant** [CGKLPZ26]: a query changes the number of indices by
`‖Π⁻_v N − N Π⁻_v‖ ≤ 2 √p (1 + q r)`, when `r ≤ p`. -/
theorem norm_negProj_commutator_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hrp : r ≤ p) (v : IncVertex F) :
    ‖negProj F r p v * indexCount F - indexCount F * negProj F r p v‖ ≤
      2 * √p * (1 + Fintype.card F * r) := by
  sorry

/-! ## The weight identity -/

/-- **The weight identity** [CGKLPZ26, Section 6.2]: since `D⁻¹ = I + N/k`,
`P D − D P = −(1/k) D (P N − N P) D` for every matrix `P`. -/
theorem commutator_weightD {k : ℕ} (hk : 0 < k) (P : Matrix (NegIdx F) (NegIdx F) ℝ) :
    P * weightD F k - weightD F k * P =
      -(1 / (k : ℝ)) • (weightD F k * (P * indexCount F - indexCount F * P) * weightD F k) := by
  sorry

/-! ## (6.5) and (6.6) -/

variable (F) in
/-- **The query mask** `Δ_v(y, x) = 1[y_v ≠ x_v]` [CGKLPZ26, Lemma 2.10] on the rows and columns of
`Γ`. It is the library's `rectDOn posRead negRead v`, written out here until the library
dependency is updated. -/
def queryMask (v : IncVertex F) : Matrix (Σ e : IncEdge F, PosSupp e) (NegSupp F) ℝ :=
  Matrix.of fun y x => if posRead y v = negRead x v then 0 else 1

variable (F) in
/-- **The query error** `E_v = Π⁺_v (B + C) − (B + C) Π⁻_v` [CGKLPZ26, Section 6.2]. -/
def queryErr (r p : ℝ) (v : IncVertex F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  posProj F r p v * (stackRows (plantB r p) + stackRows corrC) -
    (stackRows (plantB r p) + stackRows corrC) * negProj F r p v

/-- **(6.5)** [CGKLPZ26]: `‖Γ ∘ Δ_v‖ = ‖Π⁺_v Γ̃ − Γ̃ Π⁻_v‖`. -/
theorem norm_hadamard_queryMask {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (k : ℕ) (v : IncVertex F) :
    ‖adversaryGamma F r p k ⊙ queryMask F v‖ =
      ‖posProj F r p v * tildeGamma F r p k - tildeGamma F r p k * negProj F r p v‖ := by
  sorry

/-- **The two contributions** [CGKLPZ26, Section 6.2]:
`Π⁺_v Γ̃ − Γ̃ Π⁻_v = E_v D + (B + C)(Π⁻_v D − D Π⁻_v)`. -/
theorem posProj_mul_tildeGamma_sub (r p : ℝ) (k : ℕ) (v : IncVertex F) :
    posProj F r p v * tildeGamma F r p k - tildeGamma F r p k * negProj F r p v =
      queryErr F r p v * weightD F k +
        (stackRows (plantB r p) + stackRows corrC) *
          (negProj F r p v * weightD F k - weightD F k * negProj F r p v) := by
  sorry

/-- **(6.6)** [CGKLPZ26], multiplied by `‖Γ‖`:
`‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ ‖Π⁻_v N − N Π⁻_v‖ / k`. -/
theorem norm_hadamard_queryMask_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) {k : ℕ} (hk : 0 < k) (v : IncVertex F) :
    ‖adversaryGamma F r p k ⊙ queryMask F v‖ ≤
      ‖queryErr F r p v * weightD F k‖ +
        ‖adversaryGamma F r p k‖ *
          ‖negProj F r p v * indexCount F - indexCount F * negProj F r p v‖ / k := by
  sorry

/-- **The denominator, reduced to counting** [CGKLPZ26, (6.6) and Lemma 6.6]:
`‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ · 2 √p (1 + q r) / k`, when `r ≤ p`. -/
theorem norm_hadamard_queryMask_le_count {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hrp : r ≤ p) {k : ℕ} (hk : 0 < k) (v : IncVertex F) :
    ‖adversaryGamma F r p k ⊙ queryMask F v‖ ≤
      ‖queryErr F r p v * weightD F k‖ +
        ‖adversaryGamma F r p k‖ * (2 * √p * (1 + Fintype.card F * r)) / k := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
