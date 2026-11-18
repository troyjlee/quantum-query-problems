import QuantumQueryProblems.MinimumCut.Lower.HardGraph
import QuantumQueryProblems.MinimumCut.Lower.Counting

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cuts of the hard graphs

[AL, proof of Theorem 29 and Lemma 30]. Three shores of `G_M` are distinguished:
`L ∪ X ∪ Y` (`shoreLXY`), `K` (`shoreK`) and `L ∪ X ∪ Y ∪ K` (`shoreLXYK`). Their cuts weigh
`2|M|`, `bτ/2` and `2|M| + bτ/2` (`cutWeight_shoreLXY`, `cutWeight_shoreK`,
`cutWeight_shoreLXYK`, for even `b`). The edges of the cut of `L ∪ X ∪ Y` are the weight-`1` edges
`xᵢ aⱼ` and `yⱼ bᵢ` with `M(i, j) = 1`; so `M` is recovered from them by reading the pairs
`xᵢ aⱼ` (`edgeDecode_cutEdges_shoreLXY`).

**Lemma 30** (`lemma_30`): every other shore weighs at least `(b − 1)τ`. Here "other" is up to
complement, which the paper leaves implicit: `S` and `Sᶜ` are excluded together. A shore that
splits a block separates two vertices of a weight-`τ` clique of size `b`; a union of whole blocks
that is not one of the six shores above (or their complements) separates `L` from `X` or `Y`, or
`R` from `A` or `B`, through `b²` weight-`τ` edges.

**The minimum cuts under the promises of Theorem 29** (`4 ∣ b`, `1 ≤ τ < b`, `k = bτ/4`):

* if `|M| = k + 1`, the minimum-cut shores are exactly `K` and its complement, and
  `λ(G_M) = bτ/2` (`isMinShore_iff_of_hw_succ`, `minCut_of_hw_succ`);
* if `|M| = k − 1`, they are exactly `L ∪ X ∪ Y` and its complement, and `λ(G_M) = bτ/2 − 2`
  (`isMinShore_iff_of_hw_pred`, `minCut_of_hw_pred`);
* if `4α|M| < bτ` with `α ≥ 1` (for instance `|M| = ⌊bτ/(4α)⌋ − 1`), the `α`-approximate
  minimum-cut shores are exactly `L ∪ X ∪ Y` and its complement
  (`isApproxMinShore_iff_of_hw`).

## Main definitions

* `shoreLXY b`, `shoreK b`, `shoreLXYK b`.
* `edgeDecode b E`: the pairs `(i, j)` with `xᵢ aⱼ ∈ E`.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

open Finset

variable {b τ : ℕ}

/-- The shore `L ∪ X ∪ Y`. -/
def shoreLXY (b : ℕ) : Finset (Fin (7 * b)) :=
  univ.filter fun v => blk v = .L ∨ blk v = .X ∨ blk v = .Y

/-- The shore `K`. -/
def shoreK (b : ℕ) : Finset (Fin (7 * b)) := univ.filter fun v => blk v = .K

/-- The shore `L ∪ X ∪ Y ∪ K`. -/
def shoreLXYK (b : ℕ) : Finset (Fin (7 * b)) := shoreLXY b ∪ shoreK b

/-- **Decoding the cut edges**: the pairs `(i, j)` whose edge `xᵢ aⱼ` is listed. -/
def edgeDecode (b : ℕ) (E : Finset (Sym2 (Fin (7 * b)))) : Finset (Fin b × Fin b) :=
  univ.filter fun p => s(vtx b .X p.1, vtx b .A p.2) ∈ E

/-- **The cut of `L ∪ X ∪ Y`** weighs `2|M|` [AL, proof of Theorem 29]. -/
theorem cutWeight_shoreLXY (M : Fin b × Fin b → Bool) :
    cutWeight (hardGraph b τ M) (shoreLXY b) = 2 * hw M := by
  sorry

/-- **The cut of `K`** weighs `bτ/2`, for even `b` [AL, proof of Theorem 29]. -/
theorem cutWeight_shoreK (hb : 2 ∣ b) (M : Fin b × Fin b → Bool) :
    cutWeight (hardGraph b τ M) (shoreK b) = b * τ / 2 := by
  sorry

/-- **The cut of `L ∪ X ∪ Y ∪ K`** weighs `2|M| + bτ/2`, for even `b` [AL, proof of Theorem 29]. -/
theorem cutWeight_shoreLXYK (hb : 2 ∣ b) (M : Fin b × Fin b → Bool) :
    cutWeight (hardGraph b τ M) (shoreLXYK b) = 2 * hw M + b * τ / 2 := by
  sorry

/-- **The cut edges of `L ∪ X ∪ Y` encode `M`**: the listed pairs `xᵢ aⱼ` are exactly the ones of
`M` [AL, proof of Theorem 29]. -/
theorem edgeDecode_cutEdges_shoreLXY (M : Fin b × Fin b → Bool) :
    edgeDecode b (cutEdges (hardGraph b τ M) (shoreLXY b)) = ones M := by
  sorry

/-- **Lemma 30** [AL]: every shore other than `L ∪ X ∪ Y`, `K` and `L ∪ X ∪ Y ∪ K`, and other than
their complements, has cut weight at least `(b − 1)τ`. -/
theorem lemma_30 (M : Fin b × Fin b → Bool) {S : Finset (Fin (7 * b))} (hS : IsShore S)
    (h₁ : S ≠ shoreLXY b ∧ Sᶜ ≠ shoreLXY b) (h₂ : S ≠ shoreK b ∧ Sᶜ ≠ shoreK b)
    (h₃ : S ≠ shoreLXYK b ∧ Sᶜ ≠ shoreLXYK b) :
    ((b : ℚ) - 1) * τ ≤ cutWeight (hardGraph b τ M) S := by
  sorry

/-- **The minimum cut for `|M| = bτ/4 + 1`** [AL, proof of Theorem 29]: the minimum-cut shores are
exactly `K` and its complement. -/
theorem isMinShore_iff_of_hw_succ (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b)
    {M : Fin b × Fin b → Bool} (hM : hw M = b * τ / 4 + 1) (S : Finset (Fin (7 * b))) :
    IsMinShore (hardGraph b τ M) S ↔ S = shoreK b ∨ S = (shoreK b)ᶜ := by
  sorry

/-- **The minimum cut value for `|M| = bτ/4 + 1`** is `bτ/2`. -/
theorem minCut_of_hw_succ (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b)
    {M : Fin b × Fin b → Bool} (hM : hw M = b * τ / 4 + 1) :
    minCut (hardGraph b τ M) = b * τ / 2 := by
  sorry

/-- **The minimum cut for `|M| = bτ/4 − 1`** [AL, proof of Theorem 29]: the minimum-cut shores are
exactly `L ∪ X ∪ Y` and its complement. -/
theorem isMinShore_iff_of_hw_pred (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b)
    {M : Fin b × Fin b → Bool} (hM : hw M = b * τ / 4 - 1) (S : Finset (Fin (7 * b))) :
    IsMinShore (hardGraph b τ M) S ↔ S = shoreLXY b ∨ S = (shoreLXY b)ᶜ := by
  sorry

/-- **The minimum cut value for `|M| = bτ/4 − 1`** is `bτ/2 − 2`. -/
theorem minCut_of_hw_pred (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b)
    {M : Fin b × Fin b → Bool} (hM : hw M = b * τ / 4 - 1) :
    minCut (hardGraph b τ M) = b * τ / 2 - 2 := by
  sorry

/-- **The approximate minimum cuts for `4α|M| < bτ`** [AL, proof of Theorem 29]: for `α ≥ 1` and
even `b ≥ 2`, the `α`-approximate minimum-cut shores are exactly `L ∪ X ∪ Y` and its
complement. -/
theorem isApproxMinShore_iff_of_hw (hb : 2 ∣ b) (hb2 : 2 ≤ b) {α : ℝ} (hα : 1 ≤ α)
    {M : Fin b × Fin b → Bool} (hM : 4 * α * hw M < b * τ) (S : Finset (Fin (7 * b))) :
    IsApproxMinShore (hardGraph b τ M) α S ↔ S = shoreLXY b ∨ S = (shoreLXY b)ᶜ := by
  sorry

end QuantumQueryProblems.MinimumCut.Lower
