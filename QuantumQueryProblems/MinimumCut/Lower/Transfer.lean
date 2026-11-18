import QuantumQueryProblems.MinimumCut.Lower.Counting
import QuantumQueryComplexity.Quantum.Relation
import QuantumQueryComplexity.Quantum.Postcomp

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Adversary bounds through readings that query one bit at a time

[AL, proof of Theorem 29]: "we can simulate a query to the (ordered) adjacency array of `G_M` by
making a single query to `M`". Instead of compiling that classical lookup into a quantum
simulation, the adversary bound is transferred directly.

An encoding `enc : (U → Bool) → ι → σ` of Boolean strings is **local** (`IsLocal`) if every
query `i` of the encoded input reads at most one bit: `enc z i = g (z u)` for some bit `u` and
map `g`. A query reading no bit is the case of a constant `g`. For Boolean bits, `g` is either
injective or constant, so the disagreement mask of the encoded query `i` is either zero or the
mask of the bit `u` (`rectDOn_of_isLocal`, `advDOn_of_isLocal`). Every adversary matrix for the
strings is then an adversary matrix for their encodings, with the same masked-norm bound:

* `le_of_computes_rect_local`: the rectangular Boolean bound of the library
  (`norm_div_le_advPMOn_rect`, sharp Boolean constant `1/36` at error `1/3`), on a promise;
* `le_of_computes_local`: the general-output bound (constant `7/1376` at error `1/3`).

Finally, an algorithm solving a relation is turned into one computing a function by classical
postprocessing, when every valid output determines the function's value
(`computesWithErrorOn_postcomp_of_solves`).

## Main definitions

* `IsLocal enc`: every encoded query reads at most one bit.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

open Finset QuantumQueryComplexity
open scoped Matrix Matrix.Norms.L2Operator

variable {U ι σ : Type} [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ]

/-- **A local encoding** of Boolean strings: every encoded query reads at most one bit. -/
def IsLocal (enc : (U → Bool) → ι → σ) : Prop :=
  ∀ i, ∃ u : U, ∃ g : Bool → σ, ∀ z, enc z i = g (z u)

variable {Y X : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
  {enc : (U → Bool) → ι → σ}

/-- **Masks of a local encoding, rectangular form**: the mask of an encoded query is zero or the
mask of one bit. -/
theorem rectDOn_of_isLocal (henc : IsLocal enc) (inY : Y → U → Bool) (inX : X → U → Bool)
    (i : ι) :
    rectDOn (fun y => enc (inY y)) (fun x => enc (inX x)) i = 0 ∨
      ∃ u, rectDOn (fun y => enc (inY y)) (fun x => enc (inX x)) i = rectDOn inY inX u := by
  sorry

/-- **Masks of a local encoding, symmetric form**. -/
theorem advDOn_of_isLocal (henc : IsLocal enc) (read : X → U → Bool) (i : ι) :
    advDOn (fun x => enc (read x)) i = 0 ∨
      ∃ u, advDOn (fun x => enc (read x)) i = advDOn read u := by
  sorry

/-- **The rectangular adversary bound through a local encoding**: if every masked norm of `Γ`
on the strings is at most `c > 0`, then every algorithm, on every finite workspace, that tells
the encodings of the row strings (`true`) from those of the column strings (`false`) with error
at most `1/3` in `q` queries has `(1/36)(‖Γ‖/c) ≤ q`. -/
theorem le_of_computes_rect_local (henc : IsLocal enc) (inY : Y → U → Bool) (inX : X → U → Bool)
    (Γ : Matrix Y X ℝ) {c : ℝ} (hc : 0 < c) (hΓ : ∀ u, ‖Γ ⊙ rectDOn inY inX u‖ ≤ c)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ Bool W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (Sum.elim (fun y => enc (inY y)) (fun x => enc (inX x)))
      (Sum.elim (fun _ => true) (fun _ => false)) (1 / 3)) :
    (1 / 36 : ℝ) * (‖Γ‖ / c) ≤ q := by
  sorry

/-- **The general-output adversary bound through a local encoding**: for an adversary matrix `Γ`
of `f` whose masked norms on the strings are at most `c > 0`, every algorithm, on every finite
workspace, that computes `f` from the encodings with error at most `1/3` in `q` queries has
`(7/1376)(‖Γ‖/c) ≤ q`. -/
theorem le_of_computes_local {O : Type} [Fintype O] [DecidableEq O] (henc : IsLocal enc)
    (read : X → U → Bool) (f : X → O) (Γ : Matrix X X ℝ) (hΓf : IsAdvMatrixOn f Γ) {c : ℝ}
    (hc : 0 < c) (hΓ : ∀ u, ‖Γ ⊙ advDOn read u‖ ≤ c)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ O W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun x => enc (read x)) f (1 / 3)) :
    (7 / 1376 : ℝ) * (‖Γ‖ / c) ≤ q := by
  sorry

/-- **From a relation to a function**: if every output valid for `x` is decoded to `f x`, then
an algorithm solving the relation computes `f` after decoding, with the same queries and
error. -/
theorem computesWithErrorOn_postcomp_of_solves {O O' : Type} [DecidableEq O'] {W : Type} [Fintype W]
    [DecidableEq W] {A : QAlg ι σ O W} {q : ℕ} {read : X → ι → σ} {Good : X → O → Prop}
    [∀ x, DecidablePred (Good x)] {ε : ℝ} (hA : SolvesWithErrorOn A q read Good ε) (dec : O → O')
    {f : X → O'} (hdec : ∀ x o, Good x o → dec o = f x) :
    ComputesWithErrorOn (A.postcomp dec) q read f ε := by
  sorry

end QuantumQueryProblems.MinimumCut.Lower
