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

/-- A map out of `Bool` that is not constant is injective. -/
private lemma bool_map_eq_iff {τ : Type} (g : Bool → τ) (hg : g true ≠ g false) (a b : Bool) :
    g a = g b ↔ a = b := by
  cases a <;> cases b <;> simp [hg, Ne.symm hg]

/-- A map out of `Bool` with equal values is constant. -/
private lemma bool_map_eq_of_eq {τ : Type} (g : Bool → τ) (hg : g true = g false) (a b : Bool) :
    g a = g b := by
  cases a <;> cases b <;> simp [hg]

/-- Inputs that an algorithm with error `1/3` cannot tell apart have the same value. -/
private lemma det_of_computes_third {Z O W : Type} [Fintype O] [DecidableEq O] [Fintype W]
    [DecidableEq W] {A : QAlg ι σ O W} {q : ℕ} {read : Z → ι → σ} {f : Z → O}
    (h : ComputesWithErrorOn A q read f (1 / 3)) : ∀ x y, read x = read y → f x = f y := by
  intro x y hxy
  by_contra hne
  have h1 := h x
  have h2 := h y
  rw [← hxy] at h2
  have hsum : A.prob (read x) q (f x) + A.prob (read x) q (f y) ≤ 1 :=
    qProb_add_qProb_le_one (A.state_isQState (read x) q) A.readout hne
  linarith

/-- **Masks of a local encoding, rectangular form**: the mask of an encoded query is zero or the
mask of one bit. -/
theorem rectDOn_of_isLocal (henc : IsLocal enc) (inY : Y → U → Bool) (inX : X → U → Bool)
    (i : ι) :
    rectDOn (fun y => enc (inY y)) (fun x => enc (inX x)) i = 0 ∨
      ∃ u, rectDOn (fun y => enc (inY y)) (fun x => enc (inX x)) i = rectDOn inY inX u := by
  obtain ⟨u, g, hg⟩ := henc i
  by_cases hgc : g true = g false
  · left
    ext y x
    simp [rectDOn, hg, bool_map_eq_of_eq g hgc (inY y u) (inX x u)]
  · right
    refine ⟨u, ?_⟩
    ext y x
    simp only [rectDOn, Matrix.of_apply, hg, bool_map_eq_iff g hgc]

/-- **Masks of a local encoding, symmetric form**. -/
theorem advDOn_of_isLocal (henc : IsLocal enc) (read : X → U → Bool) (i : ι) :
    advDOn (fun x => enc (read x)) i = 0 ∨
      ∃ u, advDOn (fun x => enc (read x)) i = advDOn read u := by
  obtain ⟨u, g, hg⟩ := henc i
  by_cases hgc : g true = g false
  · left
    ext y x
    simp [advDOn, hg, bool_map_eq_of_eq g hgc (read y u) (read x u)]
  · right
    refine ⟨u, ?_⟩
    ext y x
    simp only [advDOn, Matrix.of_apply, hg, bool_map_eq_iff g hgc]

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
  have hdet := det_of_computes_third hA
  have hne : ∀ y x, enc (inY y) ≠ enc (inX x) := fun y x hyx => by
    simpa using hdet (Sum.inl y) (Sum.inr x) hyx
  have hmask : ∀ i, ‖Γ ⊙ rectDOn (fun y => enc (inY y)) (fun x => enc (inX x)) i‖ ≤ c := by
    intro i
    rcases rectDOn_of_isLocal henc inY inX i with h | ⟨u, h⟩
    · rw [h, Matrix.hadamard_zero, norm_zero]
      exact hc.le
    · rw [h]
      exact hΓ u
  have hadv := norm_div_le_advPMOn_rect _ _ hne Γ hc hmask
  have hs : Real.sqrt ((1 : ℝ) / 3 * (1 - 1 / 3)) ≤ 17 / 36 := by
    calc Real.sqrt ((1 : ℝ) / 3 * (1 - 1 / 3))
        ≤ Real.sqrt ((17 / 36 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 17 / 36 := Real.sqrt_sq (by norm_num)
  have hb := advPMOn_le_of_computes_bool (by norm_num) (by norm_num) (by linarith [hs]) hA
  have h0 : 0 ≤ ‖Γ‖ / c := div_nonneg (norm_nonneg _) hc.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (h0.trans hadv)]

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
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hΓ0 : Γ = 0 := by
      ext x
      exact isEmptyElim x
    rw [hΓ0, norm_zero, zero_div, mul_zero]
    exact Nat.cast_nonneg q
  · have : Nonempty O := ⟨f x₀⟩
    have hdet := det_of_computes_third hA
    have hmask : ∀ i, ‖Γ ⊙ advDOn (fun x => enc (read x)) i‖ ≤ c := by
      intro i
      rcases advDOn_of_isLocal henc read i with h | ⟨u, h⟩
      · rw [h, Matrix.hadamard_zero, norm_zero]
        exact hc.le
      · rw [h]
        exact hΓ u
    have hadv := norm_div_le_advPMOn hdet hΓf hmask hc
    have hq := mul_advPMOn_le_qQueryOn_third_finiteOutput hdet
    have hle : qQueryOn (fun x => enc (read x)) f (1 / 3) ≤ q :=
      Nat.sInf_le ⟨W, inferInstance, inferInstance, A, hA⟩
    have hle' : (qQueryOn (fun x => enc (read x)) f (1 / 3) : ℝ) ≤ q := by exact_mod_cast hle
    nlinarith

/-- **From a relation to a function**: if every output valid for `x` is decoded to `f x`, then
an algorithm solving the relation computes `f` after decoding, with the same queries and
error. -/
theorem computesWithErrorOn_postcomp_of_solves {O O' : Type} [DecidableEq O'] {W : Type} [Fintype W]
    [DecidableEq W] {A : QAlg ι σ O W} {q : ℕ} {read : X → ι → σ} {Good : X → O → Prop}
    [∀ x, DecidablePred (Good x)] {ε : ℝ} (hA : SolvesWithErrorOn A q read Good ε) (dec : O → O')
    {f : X → O'} (hdec : ∀ x o, Good x o → dec o = f x) :
    ComputesWithErrorOn (A.postcomp dec) q read f ε := by
  intro x
  refine (hA x).trans ?_
  rw [successProbOn, goodProb_eq_sum_ite, QAlg.prob, QAlg.postcomp_state, QAlg.postcomp_readout,
    qProb]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hg : Good x (A.readout h)
  · simp [hg, hdec x _ hg]
  · simp only [hg, ↓reduceIte]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

end QuantumQueryProblems.MinimumCut.Lower
