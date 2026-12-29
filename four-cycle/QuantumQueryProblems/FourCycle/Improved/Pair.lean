import QuantumQueryProblems.FourCycle.Lower.LocalComparison

/-!
# The pair vectors of a rectangle

Milestone 1 of the improved four-cycle lower bound. The five-point local comparison map of
`Lower/LocalComparison.lean` uses the workspace vectors at the empty set and the four singleton
occupations of a rectangle `C`. The quadratic interpolation of the improved argument also needs
the vectors at the two-edge occupations.

For a rectangle `C` and a two-element subset `P ⊆ C.edges` (an unordered pair of distinct edges
of `C`), this file defines the positive joint vector `fPair n q C P f` with workspace vector
`f(z, P)` at `y = (z, C)`, exactly as `fOne` replaces the singleton by `P`. Since `P` has
cardinality two and the rectangle has four edges, `P` is a *strict* subset of `C.edges`, so
`mass_pos_negDist_setC` applies: every pair input `(z, P)` is a negative input. The vector
depends on `P` only through the finset, which gives the symmetry under swapping the two edges.

## Main results

* `ssubset_of_card_eq_two` — a two-edge subset of `C.edges` is a strict subset.
* `mass_pos_negDist_setC_of_card` — positivity of the pair inputs, via
  `mass_pos_negDist_setC`.
* `fPair`, `fPair_congr`, `fPair_symm` — the two-edge positive joint vector and its symmetry.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity

variable (n : ℕ) {A : Type} [Fintype A] [DecidableEq A]

/-! ### Strict subsets of the rectangle edges

A rectangle has four edges (`Rect.card_edges`), so an occupation set of cardinality at most
three inside the rectangle is a strict subset. -/

/-- A subset of the rectangle's edges with at most three elements is strict: the rectangle has
four edges. -/
theorem ssubset_of_card_lt_four {C : Rect (Fin n) (Fin n)} {U : Finset (Fin n × Fin n)}
    (hsub : U ⊆ C.edges) (hcard : U.card < 4) : U ⊂ C.edges := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => ?_⟩
  rw [h, Rect.card_edges] at hcard
  omega

/-- **Milestone 1, strict subset lemma.** A pair of distinct edges of the rectangle `C`, given
as a two-element subset `P` of `C.edges`, is a strict subset of the four edges: two is strictly
less than four. -/
theorem ssubset_of_card_eq_two {C : Rect (Fin n) (Fin n)} {P : Finset (Fin n × Fin n)}
    (hsub : P ⊆ C.edges) (hcard : P.card = 2) : P ⊂ C.edges :=
  ssubset_of_card_lt_four n hsub (by rw [hcard]; norm_num)

/-- The same statement for membership in `C.edges.powersetCard 2`, the finset of unordered pairs
of distinct edges of `C`. -/
theorem mem_powersetCard_two_iff {C : Rect (Fin n) (Fin n)} {P : Finset (Fin n × Fin n)} :
    P ∈ C.edges.powersetCard 2 ↔ P ⊆ C.edges ∧ P.card = 2 :=
  Finset.mem_powersetCard

variable (q : Density)

/-- **Positivity for pairs.** For a planted input `y` whose unique rectangle is `C`, the input
`(z, P)` with the pair `P` of distinct edges of `C` occupied is a negative input, by
`mass_pos_negDist_setC` and the strict subset lemma. -/
theorem mass_pos_negDist_setC_of_card_lt_four {C : Rect (Fin n) (Fin n)}
    {y : Fin n × Fin n → Bool} (hy : UniqueRect n C y) {U : Finset (Fin n × Fin n)}
    (hsub : U ⊆ C.edges) (hcard : U.card < 4) :
    0 < (negDist n q).mass (setC n C U y) :=
  mass_pos_negDist_setC n q C hy (ssubset_of_card_lt_four n hsub hcard)

/-- **Positivity for pairs**, in the `powersetCard 2` form. -/
theorem mass_pos_negDist_setC_pair {C : Rect (Fin n) (Fin n)}
    {y : Fin n × Fin n → Bool} (hy : UniqueRect n C y) {P : Finset (Fin n × Fin n)}
    (hP : P ∈ C.edges.powersetCard 2) :
    0 < (negDist n q).mass (setC n C P y) := by
  obtain ⟨hsub, hcard⟩ := (mem_powersetCard_two_iff n).mp hP
  exact mass_pos_negDist_setC_of_card_lt_four n q hy hsub (by rw [hcard]; norm_num)

/-! ### The pair vector -/

/-- **The positive joint vector `f_{ij}`** for the rectangle `C` and the occupation set `P ⊆ C`:
at `y = (z, C)` its workspace vector is `f(z, P)`, the workspace vector of `f` at the negative
input with exterior `z` and the edges of `P` occupied. This is `fOne` with the singleton
replaced by `P`. -/
noncomputable def fPair (C : Rect (Fin n) (Fin n)) (P : Finset (Fin n × Fin n))
    (f : JVec (negDist n q).Supp A) : JVec (posDist n q C).Supp A :=
  (posDist n q C).ofWvec fun y => (negDist n q).wvecAt f (setC n C P y.1)

/-- The workspace vector of `fPair` at `y` is `f(z, P)`. -/
theorem wvec_fPair (C : Rect (Fin n) (Fin n)) (P : Finset (Fin n × Fin n))
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (fPair n q C P f) y
      = (negDist n q).wvecAt f (setC n C P y.1) := by
  rw [fPair, FinDist.wvec_ofWvec]

/-- `fPair` depends on the occupation set only through the finset. -/
theorem fPair_congr (C : Rect (Fin n) (Fin n)) {P P' : Finset (Fin n × Fin n)}
    (h : P = P') (f : JVec (negDist n q).Supp A) :
    fPair n q C P f = fPair n q C P' f := by
  subst h
  rfl

/-- **Symmetry of the pair vector.** The unordered pair `{i, j}` does not depend on the order of
the two edges, so the pair vector for `(i, j)` equals the pair vector for `(j, i)`. -/
theorem fPair_symm (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    fPair n q C {i, j} f = fPair n q C {j, i} f := by
  refine fPair_congr n q C (Finset.insert_comm i j ∅) f

/-! ### Two-bit fibres of a conditioned Bernoulli law

The mixed-difference estimate of Milestone 2 is computed on the four-point fibres obtained by
freeing two coordinates of a negative input. The private lemmas of this section hold for every
conditioned Bernoulli law `μ`: the two-point formula of the library extended to arbitrary
strings of positive mass, the mass ratios on a full fibre, and the update identities of a
fibre whose base is zero at both coordinates. -/

section Fibres

variable {ι : Type} [Fintype ι] [DecidableEq ι] (μ : CondBern ι)

/-- A free coordinate of a string keeps the string itself allowed, since the all-ones
completion is the larger configuration. -/
private theorem avoids_of_free {k : ι} {w : ι → Bool} (h : μ.Free k w) :
    Avoids μ.forbidden w :=
  Avoids.mono h fun k' hk' => by
    by_cases hkk' : k' = k
    · subst hkk'; simp
    · simp [Function.update_of_ne hkk', hk']

/-- **The two-point formula at a string of positive mass.** At a free coordinate `k` of an
allowed string `w`, the workspace vector of `Dₖ f` at `w` is the bit coefficient times the
difference of the workspace vectors of `f` at the two completions of `w` at `k`. This is the
library's `CondBern.wvec_condDiff_mul`, read off the support. -/
private theorem wvecAt_condDiff_mul_of_free (k : ι) (f : JVec μ.dist.Supp A) (w : ι → Bool)
    (hw : 0 < μ.dist.mass w) (hfree : μ.Free k w) :
    μ.dist.wvecAt (μ.dist.condDiff k * f) w =
      ((if w k then 1 - μ.p else μ.p : ℝ) : ℂ) •
        (μ.dist.wvecAt f w - μ.dist.wvecAt f (Function.update w k (!w k))) := by
  have hcoe : ∀ g : JVec μ.dist.Supp A, μ.dist.wvecAt g w = μ.dist.wvec g ⟨w, hw⟩ :=
    fun g => μ.dist.wvecAt_coe g ⟨w, hw⟩
  rw [hcoe (μ.dist.condDiff k * f), μ.wvec_condDiff_mul k f ⟨w, hw⟩, ite_eq_left hfree, hcoe f]

/-- **The mass ratio of a full fibre.** If `k` is free at the allowed string `w` with `w k`
zero, then the mass of the one-completion satisfies `(1 − p) μ(update w k true) = p μ(w)`: the
two fibre masses are proportional to the bit weights `(1 − p)` and `p`. -/
private theorem mass_update_true_eq {k : ι} {w : ι → Bool} (hfree : μ.Free k w)
    (hwk : w k = false) :
    (1 - μ.p) * μ.dist.mass (Function.update w k true) = μ.p * μ.dist.mass w := by
  have hav : Avoids μ.forbidden w := avoids_of_free μ hfree
  have hw : 0 < μ.dist.mass w := (μ.mass_pos_iff w).mpr hav
  have hu : 0 < μ.dist.mass (Function.update w k true) := (μ.mass_pos_iff _).mpr hfree
  set x : μ.dist.Supp := ⟨w, hw⟩ with hxw
  set y : μ.dist.Supp := ⟨Function.update w k true, hu⟩ with hxy
  have hagree : AgreeOff k (x : ι → Bool) (y : ι → Bool) :=
    fun k' hk' => (Function.update_of_ne hk' true w).symm
  have hcy : μ.dist.condWeight k x y = μ.p := by
    rw [CondBern.condWeight_eq μ k x y, ite_eq_left hagree, ite_eq_left hfree,
      show (y : ι → Bool) k = true from Function.update_self k true w]
    rfl
  have hcx : μ.dist.condWeight k x x = 1 - μ.p := by
    rw [CondBern.condWeight_eq μ k x x, ite_eq_left (AgreeOff.refl k _), ite_eq_left hfree,
      show (x : ι → Bool) k = false from hwk]
    rfl
  have hcy' : μ.dist.condWeight k x y
      = μ.dist.mass (Function.update w k true) / μ.dist.fiberMass k x := by
    rw [FinDist.condWeight, ite_eq_left hagree]
  have hcx' : μ.dist.condWeight k x x
      = μ.dist.mass w / μ.dist.fiberMass k x := by
    rw [FinDist.condWeight, ite_eq_left (AgreeOff.refl k _)]
  have hfm : μ.dist.fiberMass k x ≠ 0 := (μ.dist.fiberMass_pos k x).ne'
  have h1 : μ.dist.mass (Function.update w k true) / μ.dist.fiberMass k x = μ.p := by
    rw [← hcy, hcy']
  have h2 : μ.dist.mass w / μ.dist.fiberMass k x = 1 - μ.p := by
    rw [← hcx, hcx']
  rw [div_eq_iff hfm] at h1
  rw [div_eq_iff hfm] at h2
  rw [h1, h2]
  ring

/-! #### Update identities on a fibre with zero base

The four points of the fibre of a base string `z` with `z i = z j = false`, `i ≠ j`, are
`z`, `update z i true`, `update z j true` and `update (update z i true) j true`. -/

/-- Updating twice at the same coordinate, from `true` back to `false`, returns the base string
with a zero at that coordinate. -/
private theorem upd_upd_self_false (z : ι → Bool) {k : ι} (hzk : z k = false) :
    Function.update (Function.update z k true) k false = z := by
  funext l
  by_cases hlk : l = k
  · subst hlk; simp [hzk]
  · simp [hlk]

/-- The `j`-false completion of the double-true point is the `i`-true point. -/
private theorem upd_w11_j_false (z : ι → Bool) {i j : ι} (hij : i ≠ j) (hzj : z j = false) :
    Function.update (Function.update (Function.update z i true) j true) j false
      = Function.update z i true := by
  funext l
  by_cases hlj : l = j
  · subst hlj; simp [hzj, hij.symm]
  · simp [Function.update_apply, hlj]

/-- The `i`-false completion of the double-true point is the `j`-true point. -/
private theorem upd_w11_i_false (z : ι → Bool) {i j : ι} (hij : i ≠ j) (hzi : z i = false) :
    Function.update (Function.update (Function.update z i true) j true) i false
      = Function.update z j true := by
  funext l
  by_cases hli : l = i
  · subst hli; simp [hzi, hij]
  · by_cases hlj : l = j
    · subst hlj
      simp only [Function.update_apply, ite_eq_right hli]
    · simp [hli, hlj]

/-! #### The two-point formula at a fibre point -/

/-- At a fibre point `w` with `w k = false`, free at `k`, the first difference is the bit
coefficient `p` times the difference of the two completions. -/
private theorem wvecAt_condDiff_bit_false (f : JVec μ.dist.Supp A) (k : ι) (w v : ι → Bool)
    (hmass : 0 < μ.dist.mass w) (hfree : μ.Free k w) (hbit : w k = false)
    (hupd : Function.update w k (!w k) = v) :
    μ.dist.wvecAt (μ.dist.condDiff k * f) w
      = ((μ.p : ℝ) : ℂ) • (μ.dist.wvecAt f w - μ.dist.wvecAt f v) := by
  rw [wvecAt_condDiff_mul_of_free μ k f w hmass hfree, hupd, hbit]
  rfl

/-- At a fibre point `w` with `w k = true`, free at `k`, the first difference is the bit
coefficient `1 − p` times the difference of the two completions. -/
private theorem wvecAt_condDiff_bit_true (f : JVec μ.dist.Supp A) (k : ι) (w v : ι → Bool)
    (hmass : 0 < μ.dist.mass w) (hfree : μ.Free k w) (hbit : w k = true)
    (hupd : Function.update w k (!w k) = v) :
    μ.dist.wvecAt (μ.dist.condDiff k * f) w
      = ((1 - μ.p : ℝ) : ℂ) • (μ.dist.wvecAt f w - μ.dist.wvecAt f v) := by
  rw [wvecAt_condDiff_mul_of_free μ k f w hmass hfree, hupd, hbit]
  rfl

/-! #### The double difference on a full fibre

On the four-point fibre of a base string `z` that is zero at the distinct coordinates `i`, `j`
and all four of whose completions are allowed, the first difference `Dᵢ f` is given by the
two-point formula at each point, and composing with `Dⱼ` gives the mixed difference
`Δ = f₁₁ − f₁₀ − f₀₁ + f₀₀` scaled by `p²`, `−p(1−p)`, `−p(1−p)`, `(1−p)²`. -/

/-- **The first difference on a full fibre.** -/
private theorem wvecAt_condDiff_i_fiber (f : JVec μ.dist.Supp A) {i j : ι} (hij : i ≠ j)
    {z : ι → Bool} (hzi : z i = false)
    (hz : Avoids μ.forbidden z) (h10 : Avoids μ.forbidden (Function.update z i true))
    (h01 : Avoids μ.forbidden (Function.update z j true))
    (h11 : Avoids μ.forbidden (Function.update (Function.update z i true) j true)) :
    μ.dist.wvecAt (μ.dist.condDiff i * f) z
        = ((μ.p : ℝ) : ℂ) • (μ.dist.wvecAt f z
            - μ.dist.wvecAt f (Function.update z i true)) ∧
    μ.dist.wvecAt (μ.dist.condDiff i * f) (Function.update z i true)
        = ((1 - μ.p : ℝ) : ℂ) • (μ.dist.wvecAt f (Function.update z i true)
            - μ.dist.wvecAt f z) ∧
    μ.dist.wvecAt (μ.dist.condDiff i * f) (Function.update z j true)
        = ((μ.p : ℝ) : ℂ) • (μ.dist.wvecAt f (Function.update z j true)
            - μ.dist.wvecAt f (Function.update (Function.update z i true) j true)) ∧
    μ.dist.wvecAt (μ.dist.condDiff i * f) (Function.update (Function.update z i true) j true)
        = ((1 - μ.p : ℝ) : ℂ) • (μ.dist.wvecAt f (Function.update (Function.update z i true)
              j true) - μ.dist.wvecAt f (Function.update z j true)) := by
  have hmz : 0 < μ.dist.mass z := (μ.mass_pos_iff z).mpr hz
  have hm10 : 0 < μ.dist.mass (Function.update z i true) := (μ.mass_pos_iff _).mpr h10
  have hm01 : 0 < μ.dist.mass (Function.update z j true) := (μ.mass_pos_iff _).mpr h01
  have hm11 : 0 < μ.dist.mass (Function.update (Function.update z i true) j true) :=
    (μ.mass_pos_iff _).mpr h11
  -- the bits of the four fibre points at `i`
  have hw10i : (Function.update z i true) i = true := Function.update_self i true z
  have hw01i : (Function.update z j true) i = false := by
    rw [Function.update_of_ne hij]; exact hzi
  -- freedom of `i` at the four points
  have hfiz : μ.Free i z := h10
  have hfi10 : μ.Free i (Function.update z i true) := by
    change Avoids μ.forbidden (Function.update (Function.update z i true) i true)
    rw [Function.update_idem]; exact h10
  have hfi01 : μ.Free i (Function.update z j true) := by
    change Avoids μ.forbidden (Function.update (Function.update z j true) i true)
    rw [Function.update_comm hij.symm]; exact h11
  have hfi11 : μ.Free i (Function.update (Function.update z i true) j true) := by
    change Avoids μ.forbidden
      (Function.update (Function.update (Function.update z i true) j true) i true)
    rw [Function.update_comm hij.symm, Function.update_idem]; exact h11
  have hbit11 : (Function.update (Function.update z i true) j true) i = true := by
    rw [Function.update_of_ne hij, Function.update_self]
  have hupd11 : Function.update (Function.update (Function.update z i true) j true) i
      (!(Function.update (Function.update z i true) j true) i)
      = Function.update z j true := by
    rw [Function.update_of_ne hij, Function.update_self]
    exact upd_w11_i_false z hij hzi
  exact ⟨wvecAt_condDiff_bit_false μ f i z (Function.update z i true) hmz hfiz hzi
      (by simp [hzi]),
    wvecAt_condDiff_bit_true μ f i (Function.update z i true) z hm10 hfi10 hw10i
      (by rw [hw10i]; exact upd_upd_self_false z hzi),
    wvecAt_condDiff_bit_false μ f i (Function.update z j true)
      (Function.update (Function.update z i true) j true) hm01 hfi01 hw01i
      (by rw [hw01i]; exact Function.update_comm hij.symm true true z),
    wvecAt_condDiff_bit_true μ f i (Function.update (Function.update z i true) j true)
      (Function.update z j true) hm11 hfi11 hbit11 hupd11⟩

/-! #### The `j`-differences of the first difference

The conditional variance of `Dⱼ (Dᵢ f)` sums `qNormSq` of the differences of `Dᵢ f` across the
`j`-fibres. On a full fibre, both `j`-false differences are the mixed difference
`Δ = f₁₁ − f₁₀ − f₀₁ + f₀₀` scaled by `−p` (at the base point) and `1 − p` (at the `i`-true
point). -/

/-- **The two `j`-differences of `Dᵢ f` on a full fibre.** -/
private theorem wvecAt_condDiff_i_sub_fiber (f : JVec μ.dist.Supp A) {i j : ι} (hij : i ≠ j)
    {z : ι → Bool} (hzi : z i = false)
    (hz : Avoids μ.forbidden z) (h10 : Avoids μ.forbidden (Function.update z i true))
    (h01 : Avoids μ.forbidden (Function.update z j true))
    (h11 : Avoids μ.forbidden (Function.update (Function.update z i true) j true)) :
    μ.dist.wvecAt (μ.dist.condDiff i * f) (Function.update z j true)
        - μ.dist.wvecAt (μ.dist.condDiff i * f) z
      = -((μ.p : ℝ) : ℂ) • (μ.dist.wvecAt f (Function.update (Function.update z i true) j true)
          - μ.dist.wvecAt f (Function.update z i true)
          - μ.dist.wvecAt f (Function.update z j true) + μ.dist.wvecAt f z) ∧
    μ.dist.wvecAt (μ.dist.condDiff i * f)
        (Function.update (Function.update z i true) j true)
        - μ.dist.wvecAt (μ.dist.condDiff i * f) (Function.update z i true)
      = ((1 - μ.p : ℝ) : ℂ) • (μ.dist.wvecAt f (Function.update (Function.update z i true)
            j true) - μ.dist.wvecAt f (Function.update z i true)
          - μ.dist.wvecAt f (Function.update z j true) + μ.dist.wvecAt f z) := by
  obtain ⟨hg1, hg2, hg3, hg4⟩ := wvecAt_condDiff_i_fiber μ f hij hzi hz h10 h01 h11
  constructor
  · rw [hg3, hg1]
    module
  · rw [hg4, hg2]
    module

/-! #### The fibre identity for the double difference

On a full fibre with base `z`, the two `j`-false summands of the conditional variance of
`Dⱼ (Dᵢ f)` — at the fibre points `z` and `update z i true` — add up to `p² μ(z) ‖Δ‖²`, where
`Δ = f₁₁ − f₁₀ − f₀₁ + f₀₀` is the mixed difference of `f` on the fibre. -/

/-- **The two-point fibre identity for the double difference.** -/
private theorem fibre_condDiff_condDiff_eq (f : JVec μ.dist.Supp A) {i j : ι} (hij : i ≠ j)
    {z : ι → Bool} (hzi : z i = false)
    (hz : Avoids μ.forbidden z) (h10 : Avoids μ.forbidden (Function.update z i true))
    (h01 : Avoids μ.forbidden (Function.update z j true))
    (h11 : Avoids μ.forbidden (Function.update (Function.update z i true) j true)) :
    μ.p * μ.dist.mass z * qNormSq (μ.dist.wvecAt (μ.dist.condDiff i * f)
          (Function.update z j true) - μ.dist.wvecAt (μ.dist.condDiff i * f) z)
      + μ.p * μ.dist.mass (Function.update z i true)
          * qNormSq (μ.dist.wvecAt (μ.dist.condDiff i * f)
              (Function.update (Function.update z i true) j true)
            - μ.dist.wvecAt (μ.dist.condDiff i * f) (Function.update z i true))
      = μ.p * (μ.p * μ.dist.mass z) * qNormSq (μ.dist.wvecAt f
            (Function.update (Function.update z i true) j true)
            - μ.dist.wvecAt f (Function.update z i true)
            - μ.dist.wvecAt f (Function.update z j true) + μ.dist.wvecAt f z) := by
  obtain ⟨hd1, hd2⟩ := wvecAt_condDiff_i_sub_fiber μ f hij hzi hz h10 h01 h11
  have hm : (1 - μ.p) * μ.dist.mass (Function.update z i true) = μ.p * μ.dist.mass z :=
    mass_update_true_eq μ h10 hzi
  rw [hd1, hd2, qNormSq_smul, qNormSq_smul, Complex.normSq_neg, Complex.normSq_ofReal,
    Complex.normSq_ofReal]
  linear_combination (μ.p * (1 - μ.p) * qNormSq (μ.dist.wvecAt f
      (Function.update (Function.update z i true) j true) - μ.dist.wvecAt f
        (Function.update z i true) - μ.dist.wvecAt f (Function.update z j true)
      + μ.dist.wvecAt f z)) * hm

end Fibres

/-! ### The `setC` rewrite rules

The private facts of `Lower/LocalComparison.lean`, reproved here, together with the two-edge
update identity: the four negative inputs of the pair comparison live on the full two-bit fibre
of the empty input `(z, ∅)`. -/

section SetC

private lemma setC_of_mem {C : Rect (Fin n) (Fin n)} {i : Fin n × Fin n} (hi : i ∈ C.edges)
    (U : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) :
    setC n C U x i = decide (i ∈ U) := by
  simp [setC, hi]

private lemma setC_of_not_mem {C : Rect (Fin n) (Fin n)} {i : Fin n × Fin n}
    (hi : i ∉ C.edges) (U : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) :
    setC n C U x i = x i := by
  simp [setC, hi]

private lemma present_of_uniqueRect {C : Rect (Fin n) (Fin n)} {y : Fin n × Fin n → Bool}
    (hy : UniqueRect n C y) : C.Present y :=
  (hy C).mpr rfl

private lemma setC_edges_setC (C : Rect (Fin n) (Fin n)) (U : Finset (Fin n × Fin n))
    (y : Fin n × Fin n → Bool) : setC n C C.edges (setC n C U y) = setC n C C.edges y := by
  funext i
  by_cases hi : i ∈ C.edges <;> simp [setC, hi]

private lemma setC_edges_of_present {C : Rect (Fin n) (Fin n)} {y : Fin n × Fin n → Bool}
    (hy : C.Present y) : setC n C C.edges y = y := by
  funext i
  by_cases hi : i ∈ C.edges
  · simp [setC, hi, hy i hi]
  · simp [setC, hi]

private lemma eq_of_setC_eq {C : Rect (Fin n) (Fin n)} {U : Finset (Fin n × Fin n)}
    {y y' : Fin n × Fin n → Bool} (hy : UniqueRect n C y) (hy' : UniqueRect n C y')
    (h : setC n C U y = setC n C U y') : y = y' := by
  rw [← setC_edges_of_present n (present_of_uniqueRect n hy), ← setC_edges_setC n C U y,
    h, setC_edges_setC n C U y', setC_edges_of_present n (present_of_uniqueRect n hy')]

private lemma update_setC_empty {C : Rect (Fin n) (Fin n)} {i : Fin n × Fin n}
    (hi : i ∈ C.edges) (y : Fin n × Fin n → Bool) :
    Function.update (setC n C ∅ y) i true = setC n C {i} y := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [setC, hi]
  · rw [Function.update_of_ne hj]
    by_cases hjC : j ∈ C.edges <;> simp [setC, hjC, hj]

/-- The two-edge input `(z, {i, j})` is the double-true point of the fibre of `(z, ∅)`. -/
private lemma setC_pair_update {C : Rect (Fin n) (Fin n)} {i j : Fin n × Fin n}
    (hi : i ∈ C.edges) (hj : j ∈ C.edges) (hij : i ≠ j) (y : Fin n × Fin n → Bool) :
    Function.update (Function.update (setC n C ∅ y) i true) j true = setC n C {i, j} y := by
  funext l
  by_cases hli : l = i
  · subst hli
    simp [setC, hi, hij]
  · by_cases hlj : l = j
    · subst hlj
      simp [setC, hj]
    · by_cases hlC : l ∈ C.edges
      · simp [setC, hlC, hli, hlj]
      · simp [setC, hlC, hli, hlj]

private lemma singleton_ssubset_edges (C : Rect (Fin n) (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ C.edges) : {i} ⊂ C.edges := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, fun h => ?_⟩
  have := Rect.card_edges C
  rw [← h, Finset.card_singleton] at this
  norm_num at this

private lemma empty_ssubset_edges (C : Rect (Fin n) (Fin n)) :
    (∅ : Finset (Fin n × Fin n)) ⊂ C.edges :=
  Finset.empty_ssubset.mpr (Finset.card_pos.mp (by rw [Rect.card_edges]; norm_num))

private lemma uniq {C : Rect (Fin n) (Fin n)} (y : (posDist n q C).Supp) :
    UniqueRect n C y.1 :=
  (mass_pos_posDist_iff n q C y.1).mp y.2

/-- The negative input `(z, ∅)`, as a support point of `μ`. -/
private noncomputable def emptyPt (C : Rect (Fin n) (Fin n)) (y : (posDist n q C).Supp) :
    (negDist n q).Supp :=
  ⟨setC n C ∅ y.1, mass_pos_negDist_setC n q C (uniq n q y) (empty_ssubset_edges n C)⟩

private lemma emptyPt_coe (C : Rect (Fin n) (Fin n)) (y : (posDist n q C).Supp) :
    (emptyPt n q C y).1 = setC n C ∅ y.1 := rfl

/-- The negative input `(z, {i})`, as a support point of `μ`. -/
private noncomputable def onePt (C : Rect (Fin n) (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ C.edges) (y : (posDist n q C).Supp) : (negDist n q).Supp :=
  ⟨setC n C {i} y.1, mass_pos_negDist_setC n q C (uniq n q y) (singleton_ssubset_edges n C hi)⟩

private lemma onePt_coe (C : Rect (Fin n) (Fin n)) {i : Fin n × Fin n} (hi : i ∈ C.edges)
    (y : (posDist n q C).Supp) : (onePt n q C hi y).1 = setC n C {i} y.1 := rfl

private lemma emptyPt_injective (C : Rect (Fin n) (Fin n)) :
    Function.Injective (emptyPt n q C) := by
  intro y y' h
  exact Subtype.ext (eq_of_setC_eq n (uniq n q y) (uniq n q y')
    (by rw [← emptyPt_coe, ← emptyPt_coe, h]))

private lemma onePt_injective (C : Rect (Fin n) (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ C.edges) : Function.Injective (onePt n q C hi) := by
  intro y y' h
  exact Subtype.ext (eq_of_setC_eq n (uniq n q y) (uniq n q y')
    (by rw [← onePt_coe n q C hi, ← onePt_coe n q C hi, h]))

private lemma emptyPt_ne_onePt (C : Rect (Fin n) (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ C.edges) (y y' : (posDist n q C).Supp) :
    emptyPt n q C y ≠ onePt n q C hi y' := by
  intro h
  have hval : setC n C ∅ y.1 = setC n C {i} y'.1 := congrArg Subtype.val h
  have h1 := congrFun hval i
  simp [setC, hi] at h1

end SetC

/-! ### Sums along two disjoint injections -/

/-- A sum of nonnegative terms along two injective maps with disjoint images is at most the
full sum: the pair comparison bounds a sum over the positive support by a sum over the negative
support along the two maps `y ↦ (z, ∅)` and `y ↦ (z, {i})`. -/
private theorem sum_comp_two_le_sum {α β : Type*} [Fintype α] [Fintype β] {φ ψ : α → β}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hdisj : ∀ a a', φ a ≠ ψ a') (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, (g (φ a) + g (ψ a)) ≤ ∑ b, g b := by
  have hinj : Function.Injective (Sum.elim φ ψ) := by
    rintro (a | a') (b | b') h
    · exact congrArg Sum.inl (hφ h)
    · exact absurd h (hdisj _ _)
    · exact absurd h.symm (hdisj _ _)
    · exact congrArg Sum.inr (hψ h)
  calc ∑ a, (g (φ a) + g (ψ a))
      = ∑ a, g (φ a) + ∑ a, g (ψ a) := Finset.sum_add_distrib
    _ = ∑ c : α ⊕ α, g (Sum.elim φ ψ c) :=
        (Fintype.sum_sum_type (fun c => g (Sum.elim φ ψ c))).symm
    _ ≤ ∑ b, g b := sum_comp_le_sum_of_injective hinj g hg

/-! ### The pair comparison estimate -/

/-- **Milestone 2, the weighted mixed-difference estimate.** For two distinct edges `i` and `j`
of the rectangle `C`, the pair vector `f_{ij} = fPair − fᵢ − fⱼ + f₀` satisfies
`E_{μ_C} ‖f_{ij}‖² ≤ (r_C / p²) ‖Dⱼ (Dᵢ f)‖²`: the mass identity turns the left side into
`r_C μ(z, ∅) ‖Δ‖²`, and on each full two-bit fibre the conditional variance of the double
difference contributes `p² μ(z, ∅) ‖Δ‖²`. -/
theorem jNormSq_fPair_sub_le (C : Rect (Fin n) (Fin n)) {i j : Fin n × Fin n}
    (hi : i ∈ C.edges) (hj : j ∈ C.edges) (hij : i ≠ j)
    (f : JVec (negDist n q).Supp A) :
    jNormSq (fPair n q C {i, j} f - fOne n q C i f - fOne n q C j f + fZero n q C f)
      ≤ rC n q C / q.p ^ 2
          * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)) := by
  have hp := q.pos
  have hpair : ({i, j} : Finset (Fin n × Fin n)) ⊂ C.edges :=
    ssubset_of_card_lt_four n
      (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
      (by
        have h1 := Finset.card_insert_le i ({j} : Finset (Fin n × Fin n))
        rw [Finset.card_singleton] at h1
        omega)
  set g : (negDist n q).Supp → ℝ := fun x =>
    if x.1 j = false ∧ (negCB n q).Free j x.1 then
      q.p * (negDist n q).mass x * qNormSq ((negDist n q).wvecAt
        ((negDist n q).condDiff i * f) (Function.update x.1 j true)
        - (negDist n q).wvec ((negDist n q).condDiff i * f) x)
    else 0 with hG
  have hD : jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)) = ∑ x, g x :=
    CondBern.jNormSq_condDiff_mul_eq (negCB n q) j ((negDist n q).condDiff i * f)
  have key : ∀ y : (posDist n q C).Supp, (posDist n q C).mass y
      * qNormSq ((posDist n q C).wvec (fPair n q C {i, j} f - fOne n q C i f
        - fOne n q C j f + fZero n q C f) y)
      = rC n q C / q.p ^ 2 * (g (emptyPt n q C y) + g (onePt n q C hi y)) := by
    intro y
    have hy := uniq n q y
    have hz : Avoids (negCB n q).forbidden (setC n C ∅ y.1) :=
      ((negCB n q).mass_pos_iff _).mp (mass_pos_negDist_setC n q C hy (empty_ssubset_edges n C))
    have hz10 : Avoids (negCB n q).forbidden (Function.update (setC n C ∅ y.1) i true) := by
      rw [update_setC_empty n hi]
      exact ((negCB n q).mass_pos_iff _).mp
        (mass_pos_negDist_setC n q C hy (singleton_ssubset_edges n C hi))
    have hz01 : Avoids (negCB n q).forbidden (Function.update (setC n C ∅ y.1) j true) := by
      rw [update_setC_empty n hj]
      exact ((negCB n q).mass_pos_iff _).mp
        (mass_pos_negDist_setC n q C hy (singleton_ssubset_edges n C hj))
    have hz11 : Avoids (negCB n q).forbidden
        (Function.update (Function.update (setC n C ∅ y.1) i true) j true) := by
      rw [setC_pair_update n hi hj hij]
      exact ((negCB n q).mass_pos_iff _).mp (mass_pos_negDist_setC n q C hy hpair)
    have hzi : (setC n C ∅ y.1) i = false := by
      rw [setC_of_mem n hi]; rfl
    have e1 : (posDist n q C).mass y * qNormSq ((posDist n q C).wvec (fPair n q C {i, j} f
        - fOne n q C i f - fOne n q C j f + fZero n q C f) y)
        = rC n q C * (negDist n q).mass (setC n C ∅ y.1) * qNormSq ((negDist n q).wvecAt f
            (Function.update (Function.update (setC n C ∅ y.1) i true) j true)
            - (negDist n q).wvecAt f (Function.update (setC n C ∅ y.1) i true)
            - (negDist n q).wvecAt f (Function.update (setC n C ∅ y.1) j true)
            + (negDist n q).wvecAt f (setC n C ∅ y.1)) := by
      rw [FinDist.wvec_add, FinDist.wvec_sub, FinDist.wvec_sub, fPair, fOne, fOne, fZero,
        FinDist.wvec_ofWvec, FinDist.wvec_ofWvec, FinDist.wvec_ofWvec, FinDist.wvec_ofWvec,
        posDist_mass_eq n q C hy, ← setC_pair_update n hi hj hij,
        ← update_setC_empty n hi, ← update_setC_empty n hj]
    have e2 : g (emptyPt n q C y) + g (onePt n q C hi y)
        = q.p * (q.p * (negDist n q).mass (setC n C ∅ y.1)) * qNormSq ((negDist n q).wvecAt f
            (Function.update (Function.update (setC n C ∅ y.1) i true) j true)
            - (negDist n q).wvecAt f (Function.update (setC n C ∅ y.1) i true)
            - (negDist n q).wvecAt f (Function.update (setC n C ∅ y.1) j true)
            + (negDist n q).wvecAt f (setC n C ∅ y.1)) := by
      rw [hG]
      dsimp only
      rw [ite_eq_left ⟨by rw [emptyPt_coe, setC_of_mem n hj]; rfl,
        by rw [emptyPt_coe]; exact hz01⟩,
        ite_eq_left ⟨by rw [onePt_coe n q C hi, setC_of_mem n hj]; simp [hij.symm],
          by rw [onePt_coe n q C hi, ← update_setC_empty n hi]; exact hz11⟩,
        ← FinDist.wvecAt_coe, ← FinDist.wvecAt_coe, emptyPt_coe, onePt_coe n q C hi,
        ← update_setC_empty n hi]
      exact fibre_condDiff_condDiff_eq (negCB n q) f hij hzi hz hz10 hz01 hz11
    rw [e1, e2, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hp.ne')]
    ring
  rw [hD, FinDist.jNormSq_eq_sum_wvec, Finset.sum_congr rfl fun y _ => key y, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_comp_two_le_sum (emptyPt_injective n q C)
    (onePt_injective n q C hi) (emptyPt_ne_onePt n q C hi) g fun x => ?_)
    (div_nonneg (rC_pos n q C).le (pow_nonneg hp.le 2))
  rw [hG]
  dsimp only
  split_ifs
  · exact mul_nonneg (mul_nonneg hp.le ((negDist n q).mass_nonneg _)) (qNormSq_nonneg _)
  · exact le_rfl

end QuantumQueryProblems.FourCycle.Improved
