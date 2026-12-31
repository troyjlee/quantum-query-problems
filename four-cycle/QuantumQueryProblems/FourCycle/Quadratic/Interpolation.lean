import QuantumQueryProblems.FourCycle.Lower.LocalComparison

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Quadratic interpolation ([Ta, (2), (3), Lemma 5, Proposition 6])

The eleven-point local map of [Ta, §2 and §4.2], the quadratic counterpart of the five-point map
`fiveMap` of `Lower.LocalComparison` ([Lee26, Lemma 15]); [Ta] is The-Anh Ta,
*Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle Detection* (29 December 2026). For a
rectangle `C` and `y = (z, C)` in the support of `μ_C`, write `f_J` for the workspace vector of
`f` at the negative input `(z, J)` (the exterior of `y`, exactly the slots of `J ⊊ C` occupied
inside `C`; `setC n C J y`), and `f₀`, `fᵢ`, `fᵢⱼ` for `J = ∅`, `{i}`, `{i, j}`. With the first and
mixed differences `∂ᵢ f = fᵢ − f₀` and `∂ᵢⱼ f = fᵢⱼ − fᵢ − fⱼ + f₀`, [Ta, (2)] is

  `T_C f = f₀ + ∑_{i∈C} ∂ᵢ f + ∑_{{i,j}⊂C} ∂ᵢⱼ f = 3 f₀ − 2 ∑_{i∈C} fᵢ + ∑_{{i,j}⊂C} fᵢⱼ`.

The pairs `{i, j} ⊂ C` are the two-element subsets `C.edges.powersetCard 2` (six of them). The
positive joint vectors `f_S` and `∂_S f = f_S − ∑_{i∈S} fᵢ + f₀` are `fSet` and `mixDiff`
(`fSet ∅ = fZero`, `fSet {i} = fOne i`, `mixDiff_pair`); the map itself, `elevenMap`, has the
weighted coordinates of `fiveMap` (entries `√μ_C(y)/√μ(x)` times `3`, `−2`, `1`).

Norms are those of the library's weighted coordinates (`jNormSq`): under `μ_C` on positive
joint vectors and under `μ` on negative ones; `Dᵢ` is the conditional difference of `μ`
(`FinDist.condDiff`) and `r_C = rC n q C` the mass ratio `μ_C(z, C) = r_C μ(z, ∅)`
(`posDist_mass_eq`; `r_C ≤ 17` in the parameter range of the lower bound, `rC_le`).

## Main results

* `elevenMap_mul_eq` — the difference expansion `T_C f = f₀ + ∑ᵢ (fᵢ − f₀) + ∑_S ∂_S f`.
* `elevenMap_mulVec_ket` — constant preservation `T_C|μ⟩ = |μ_C⟩` (the coefficients sum to
  `3 − 8 + 6 = 1`).
* `jNormSq_mixDiff_le`, `jNormSq_mixDiff_le'` — **[Ta, Lemma 5], last bound**: for `i ≠ j` in
  `C`, `‖∂ᵢⱼ f‖² ≤ (r_C/p²) ‖DⱼDᵢ f‖²`, and the same with `DᵢDⱼ`. The first two bounds of Lemma 5
  are `jNormSq_fZero_le` and `jNormSq_fOne_sub_fZero_le` of `Lower.LocalComparison`.
* `jNormSq_elevenMap_mul_le_diff` — Cauchy–Schwarz over the eleven terms:
  `‖T_C f‖² ≤ 11 (‖f₀‖² + ∑ᵢ ‖fᵢ − f₀‖² + ∑_S ‖∂_S f‖²)`.
* `jNormSq_elevenMap_mul_le` — **[Ta, (8)]**:
  `‖T_C f‖² ≤ 11 r_C (‖f‖² + p⁻¹ ∑_{i∈C} ‖Dᵢ f‖² + p⁻² ∑_S ‖D_{o(S)₂} D_{o(S)₁} f‖²)`, where
  `o` chooses an order `S = {o(S)₁, o(S)₂}` of each pair, separately for each pair.
* `phaseComm_elevenMap_of_not_mem` — `Q⁺ₑT_C = T_CQₑ` for `e ∉ C`.
* `phaseComm_elevenMap_mul_of_mem` — **[Ta, (3)]**: for `e ∈ C`,
  `(Q⁺ₑT_C − T_CQₑ) f = −2 ∑_{S ⊆ C∖{e}, |S| = 2} ∂_S f`.
* `jNormSq_phaseComm_elevenMap_mul_le` — **[Ta, (9)]**: for `e ∈ C` and any order `o` of the
  three pairs of `C ∖ {e}`,
  `‖(Q⁺ₑT_C − T_CQₑ) f‖² ≤ 12 r_C p⁻² ∑_{S ⊆ C∖{e}, |S| = 2} ‖D_{o(S)₂} D_{o(S)₁} f‖²`.

The constants `11` and `12` are those of Cauchy–Schwarz over the `11` terms of (2) and the `3`
pairs of (3) (with `|−2|² = 4`). The absolute row sum `17` of [Ta, Proposition 6] is not
formalized: it serves only [Ta, Lemma 2], which the plan does not use (Decision D5).

## Proofs

Lemma 5 follows [Ta]'s fiber computation, through the library's conditional-variance formula
(`CondBern.jNormSq_condDiff_mul_eq`) for `Dⱼ` applied to `g = Dᵢ f`: of the free pairs
`{x, x + eⱼ}`, those at `x = (z, ∅)` and `x = (z, {i})` contribute `p³ μ(z, ∅) ‖∂ᵢⱼ f‖²` and
`p (1 − p)² μ(z, {i}) ‖∂ᵢⱼ f‖² = p² (1 − p) μ(z, ∅) ‖∂ᵢⱼ f‖²` (the two-point formulas
`CondBern.wvec_condDiff_mul` for `Dᵢ` at the four inputs `(z, J)`, `J ⊆ {i, j}`, and the mass
ratio `μ(z, {i}) (1 − p) = p μ(z, ∅)`), in total `p² μ(z, ∅) ‖∂ᵢⱼ f‖²`, while
`μ_C(z, C) = r_C μ(z, ∅)`. Distinct `y` give distinct such inputs. Identity (3) is a computation
of workspace vectors: the query multiplies the terms of the `J ∋ e` by `−1`, and each slot of
`C ∖ {e}` lies in two of its three pairs (`sum_powersetCard_two_sum`).

The private helpers on `setC` generalize those of `Lower.LocalComparison` (private there) from
`∅` and `{i}` to any proper subset `U` of the edges of `C`.
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity Finset
open scoped Matrix

variable (n : ℕ) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-! ## The positive joint vectors `f_S` and the mixed differences -/

/-- The positive joint vector `f_S` for a set `S` of slots, with workspace vector `f(z, S)` at
`y = (z, C)`: the value of `f` at the input with the exterior of `y` and exactly the slots of
`S` occupied inside `C` (`setC n C S y`). For `S = ∅` and `S = {i}` it is `fZero` and `fOne i`
(`fSet_empty`, `fSet_singleton`); for a pair `S = {i, j}` it is [Ta]'s `fᵢⱼ`. -/
noncomputable def fSet (C : Rect (Fin n) (Fin n)) (S : Finset (Fin n × Fin n))
    (f : JVec (negDist n q).Supp A) : JVec (posDist n q C).Supp A :=
  (posDist n q C).ofWvec fun y => (negDist n q).wvecAt f (setC n C S y.1)

theorem fSet_empty (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    fSet n q C ∅ f = fZero n q C f := rfl

theorem fSet_singleton (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) : fSet n q C {i} f = fOne n q C i f := rfl

/-- **The mixed difference** `∂_S f = f_S − ∑_{i∈S} fᵢ + f₀` of a set `S` of slots. For a pair
`S = {i, j}` it is [Ta]'s `∂ᵢⱼ f = fᵢⱼ − fᵢ − fⱼ + f₀` (`mixDiff_pair`). -/
noncomputable def mixDiff (C : Rect (Fin n) (Fin n)) (S : Finset (Fin n × Fin n))
    (f : JVec (negDist n q).Supp A) : JVec (posDist n q C).Supp A :=
  fSet n q C S f - ∑ i ∈ S, fOne n q C i f + fZero n q C f

/-- `∂ᵢⱼ f = fᵢⱼ − fᵢ − fⱼ + f₀`. -/
theorem mixDiff_pair (C : Rect (Fin n) (Fin n)) {i j : Fin n × Fin n} (hij : i ≠ j)
    (f : JVec (negDist n q).Supp A) :
    mixDiff n q C {i, j} f
      = fSet n q C {i, j} f - fOne n q C i f - fOne n q C j f + fZero n q C f := by
  rw [mixDiff, Finset.sum_pair hij, sub_add_eq_sub_sub]

/-- **The eleven-point map** `T_C : X → Y_C` of [Ta, (2)], as a matrix between the input
registers: the entry at `(y, x)` is `√μ_C(y) / √μ(x)` times `3` if `x = (z, ∅)`, times `−2` if
`x = (z, {i})` for an edge `i` of `C`, times `1` if `x = (z, {i, j})` for two edges `i ≠ j` of
`C`, and `0` otherwise (where `z` is the exterior of `y`). -/
noncomputable def elevenMap (C : Rect (Fin n) (Fin n)) :
    Matrix (posDist n q C).Supp (negDist n q).Supp ℂ :=
  fun y x =>
    ((Real.sqrt ((posDist n q C).mass y) / Real.sqrt ((negDist n q).mass x) : ℝ) : ℂ) *
      (3 * (if x.1 = setC n C ∅ y.1 then 1 else 0)
        - 2 * (∑ i ∈ C.edges, if x.1 = setC n C {i} y.1 then 1 else 0)
        + ∑ S ∈ C.edges.powersetCard 2, if x.1 = setC n C S y.1 then 1 else 0)

/-! ## Private helpers -/

section Helpers

/-- Each element of `s` lies in `#s − 1` of the two-element subsets of `s`. -/
private lemma sum_powersetCard_two_sum {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (g : α → M) :
    ∑ S ∈ s.powersetCard 2, ∑ i ∈ S, g i = (#s - 1) • ∑ i ∈ s, g i := by
  have h1 : ∀ S ∈ s.powersetCard 2, ∑ i ∈ S, g i = ∑ i ∈ s, if i ∈ S then g i else 0 := by
    intro S hS
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  congr 1
  have h := Finset.card_filter_powersetCard_subset {i} s 2
    (Finset.singleton_subset_iff.mpr hi) (by simp)
  simp only [Finset.singleton_subset_iff, Finset.card_singleton] at h
  rw [h]
  simp

/-- The two-element subsets of `s` avoiding `e` are those of `s.erase e`. -/
private lemma filter_not_mem_powersetCard {α : Type*} [DecidableEq α] (s : Finset α) (e : α)
    (k : ℕ) : (s.powersetCard k).filter (fun S => e ∉ S) = (s.erase e).powersetCard k := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hS, hc⟩, he⟩
    exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => he (h ▸ hx), hS hx⟩, hc⟩
  · rintro ⟨hS, hc⟩
    exact ⟨⟨hS.trans (Finset.erase_subset e s), hc⟩, fun h => (Finset.mem_erase.mp (hS h)).1 rfl⟩

/-- A two-element set `{a, b}` inside `s` has distinct elements of `s`. -/
private lemma pair_mem {α : Type*} [DecidableEq α] {s S : Finset α} {a b : α}
    (hS : S ∈ s.powersetCard 2) (hab : S = {a, b}) : a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  rw [Finset.mem_powersetCard] at hS
  obtain ⟨hsub, hcard⟩ := hS
  subst hab
  exact ⟨hsub (by simp), hsub (by simp), Finset.card_pair_eq_two_iff.mp hcard⟩

/-- Adding the edge `i` to `x` multiplies its product mass by `p/(1 − p)`. -/
private lemma bernMass_update_true {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ)
    {x : ι → Bool} {i : ι} (hx : x i = false) :
    bernMass p (Function.update x i true) * (1 - p) = p * bernMass p x := by
  unfold bernMass
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h : ∏ k ∈ Finset.univ.erase i, (if Function.update x i true k = true then p else 1 - p)
      = ∏ k ∈ Finset.univ.erase i, (if x k = true then p else 1 - p) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h, Function.update_self, hx]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

variable {n}

private lemma setC_apply_of_mem {C : Rect (Fin n) (Fin n)} {i : Fin n × Fin n}
    (hi : i ∈ C.edges) (U : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) :
    setC n C U x i = decide (i ∈ U) := by
  simp [setC, hi]

private lemma update_setC_true {C : Rect (Fin n) (Fin n)} {i : Fin n × Fin n}
    (hi : i ∈ C.edges) (U : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) :
    Function.update (setC n C U x) i true = setC n C (insert i U) x := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [setC, hi]
  · rw [Function.update_of_ne hk]
    by_cases hkC : k ∈ C.edges <;> simp [setC, hkC, hk]

private lemma update_setC_false {C : Rect (Fin n) (Fin n)} {i : Fin n × Fin n}
    (hi : i ∈ C.edges) (U : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) :
    Function.update (setC n C U x) i false = setC n C (U.erase i) x := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [setC, hi]
  · rw [Function.update_of_ne hk]
    by_cases hkC : k ∈ C.edges <;> simp [setC, hkC, hk]

/-- A set of fewer than four edges of `C` is a proper subset of its edges. -/
private lemma ssubset_edges {C : Rect (Fin n) (Fin n)} {U : Finset (Fin n × Fin n)}
    (hU : U ⊆ C.edges) (hc : #U < 4) : U ⊂ C.edges := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hU, fun h => ?_⟩
  rw [h, Rect.card_edges] at hc
  exact lt_irrefl _ hc

variable (n)

private lemma uniqueRect_of_supp (C : Rect (Fin n) (Fin n)) (y : (posDist n q C).Supp) :
    UniqueRect n C y.1 :=
  (mass_pos_posDist_iff n q C y.1).mp y.2

private lemma present_of_supp (C : Rect (Fin n) (Fin n)) (y : (posDist n q C).Supp) :
    C.Present y.1 :=
  (uniqueRect_of_supp n q C y C).mpr rfl

/-- The negative input `(z, U)` of `y = (z, C)`, for a proper subset `U` of the edges of `C`,
as a support point of `μ`. -/
private noncomputable def setPt (C : Rect (Fin n) (Fin n)) {U : Finset (Fin n × Fin n)}
    (hU : U ⊂ C.edges) (y : (posDist n q C).Supp) : (negDist n q).Supp :=
  ⟨setC n C U y.1, mass_pos_negDist_setC n q C (uniqueRect_of_supp n q C y) hU⟩

private lemma setPt_coe (C : Rect (Fin n) (Fin n)) {U : Finset (Fin n × Fin n)}
    (hU : U ⊂ C.edges) (y : (posDist n q C).Supp) : (setPt n q C hU y).1 = setC n C U y.1 :=
  rfl

private lemma setPt_injective (C : Rect (Fin n) (Fin n)) {U : Finset (Fin n × Fin n)}
    (hU : U ⊂ C.edges) : Function.Injective (setPt n q C hU) := by
  intro y y' h
  apply Subtype.ext
  funext k
  by_cases hk : k ∈ C.edges
  · rw [present_of_supp n q C y k hk, present_of_supp n q C y' k hk]
  · have := congrArg (fun x : (negDist n q).Supp => x.1 k) h
    simpa [setPt, setC, hk] using this

/-- The edge `i` of `C` is free at `(z, U)` when `(z, U ∪ {i})` is negative. -/
private lemma free_setC {C : Rect (Fin n) (Fin n)} {y : Fin n × Fin n → Bool}
    (hy : UniqueRect n C y) {i : Fin n × Fin n} (hi : i ∈ C.edges) {U : Finset (Fin n × Fin n)}
    (hU : insert i U ⊂ C.edges) : (negCB n q).Free i (setC n C U y) := by
  unfold CondBern.Free
  rw [update_setC_true hi, ← CondBern.mass_pos_iff]
  exact mass_pos_negDist_setC n q C hy hU

/-- `μ(z, U ∪ {i}) (1 − p) = p μ(z, U)` for an edge `i ∉ U` of `C`. -/
private lemma mass_setC_insert (C : Rect (Fin n) (Fin n)) {y : Fin n × Fin n → Bool}
    (hy : UniqueRect n C y) {i : Fin n × Fin n} (hi : i ∈ C.edges) {U : Finset (Fin n × Fin n)}
    (hiU : i ∉ U) (hU : U ⊂ C.edges) (hU' : insert i U ⊂ C.edges) :
    (negDist n q).mass (setC n C (insert i U) y) * (1 - q.p)
      = q.p * (negDist n q).mass (setC n C U y) := by
  have h0 := ((negCB n q).mass_pos_iff _).mp (mass_pos_negDist_setC n q C hy hU)
  have h1 := ((negCB n q).mass_pos_iff _).mp (mass_pos_negDist_setC n q C hy hU')
  have e0 : (negDist n q).mass (setC n C U y) = bernMass q.p (setC n C U y) / Z n q :=
    CondBern.mass_of_avoids (negCB n q) h0
  have e1 : (negDist n q).mass (setC n C (insert i U) y)
      = bernMass q.p (setC n C (insert i U) y) / Z n q :=
    CondBern.mass_of_avoids (negCB n q) h1
  have hb := bernMass_update_true q.p (x := setC n C U y) (i := i)
    (by rw [setC_apply_of_mem hi, decide_eq_false hiU])
  rw [update_setC_true hi] at hb
  rw [e0, e1, div_mul_eq_mul_div, hb, mul_div_assoc]

/-- The two-point formula `CondBern.wvec_condDiff_mul` for `μ`. -/
private lemma wvec_condDiff_mul_eq (i : Fin n × Fin n) (f : JVec (negDist n q).Supp A)
    (x : (negDist n q).Supp) :
    (negDist n q).wvec ((negDist n q).condDiff i * f) x =
      if (negCB n q).Free i x.1 then
        ((if x.1 i then 1 - q.p else q.p : ℝ) : ℂ) •
          ((negDist n q).wvec f x - (negDist n q).wvecAt f (Function.update x.1 i (!x.1 i)))
      else 0 :=
  CondBern.wvec_condDiff_mul (negCB n q) i f x

/-- `(Dᵢ f)(z, U) = p (f(z, U) − f(z, U ∪ {i}))` for an edge `i ∉ U` of `C` with
`U ∪ {i} ⊂ C`. -/
private lemma wvecAt_condDiff_setC_of_not_mem (C : Rect (Fin n) (Fin n))
    (y : (posDist n q C).Supp) {i : Fin n × Fin n} (hi : i ∈ C.edges)
    {U : Finset (Fin n × Fin n)} (hiU : i ∉ U) (hU : U ⊂ C.edges) (hU' : insert i U ⊂ C.edges)
    (f : JVec (negDist n q).Supp A) :
    (negDist n q).wvecAt ((negDist n q).condDiff i * f) (setC n C U y.1)
      = (q.p : ℂ) • ((negDist n q).wvecAt f (setC n C U y.1)
          - (negDist n q).wvecAt f (setC n C (insert i U) y.1)) := by
  have e1 : (negDist n q).wvecAt ((negDist n q).condDiff i * f) (setC n C U y.1)
      = (negDist n q).wvec ((negDist n q).condDiff i * f) (setPt n q C hU y) :=
    FinDist.wvecAt_coe (negDist n q) _ (setPt n q C hU y)
  have e2 : (negDist n q).wvecAt f (setC n C U y.1) = (negDist n q).wvec f (setPt n q C hU y) :=
    FinDist.wvecAt_coe (negDist n q) _ (setPt n q C hU y)
  rw [e1, wvec_condDiff_mul_eq, ← e2, setPt_coe,
    ite_eq_left (free_setC n q (uniqueRect_of_supp n q C y) hi hU'), setC_apply_of_mem hi,
    decide_eq_false hiU]
  simp only [Bool.false_eq_true, ite_false, Bool.not_false]
  rw [update_setC_true hi]

/-- `(Dᵢ f)(z, U) = (1 − p) (f(z, U) − f(z, U ∖ {i}))` for an edge `i ∈ U ⊂ C`. -/
private lemma wvecAt_condDiff_setC_of_mem (C : Rect (Fin n) (Fin n))
    (y : (posDist n q C).Supp) {i : Fin n × Fin n} (hi : i ∈ C.edges)
    {U : Finset (Fin n × Fin n)} (hiU : i ∈ U) (hU : U ⊂ C.edges)
    (f : JVec (negDist n q).Supp A) :
    (negDist n q).wvecAt ((negDist n q).condDiff i * f) (setC n C U y.1)
      = ((1 - q.p : ℝ) : ℂ) • ((negDist n q).wvecAt f (setC n C U y.1)
          - (negDist n q).wvecAt f (setC n C (U.erase i) y.1)) := by
  have e1 : (negDist n q).wvecAt ((negDist n q).condDiff i * f) (setC n C U y.1)
      = (negDist n q).wvec ((negDist n q).condDiff i * f) (setPt n q C hU y) :=
    FinDist.wvecAt_coe (negDist n q) _ (setPt n q C hU y)
  have e2 : (negDist n q).wvecAt f (setC n C U y.1) = (negDist n q).wvec f (setPt n q C hU y) :=
    FinDist.wvecAt_coe (negDist n q) _ (setPt n q C hU y)
  have hfree : (negCB n q).Free i (setC n C U y.1) :=
    free_setC n q (uniqueRect_of_supp n q C y) hi (by rw [Finset.insert_eq_of_mem hiU]; exact hU)
  rw [e1, wvec_condDiff_mul_eq, ← e2, setPt_coe, ite_eq_left hfree, setC_apply_of_mem hi,
    decide_eq_true hiU]
  simp only [ite_true, Bool.not_true]
  rw [update_setC_false hi]

/-- Selecting the support point `z` from the workspace vectors. -/
private lemma sum_ite_smul_wvec (f : JVec (negDist n q).Supp A) (z : Fin n × Fin n → Bool) :
    ∑ x : (negDist n q).Supp, (if x.1 = z then (1 : ℂ) else 0) • (negDist n q).wvec f x
      = (negDist n q).wvecAt f z := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact FinDist.sum_ite_mul_wvec _ f z a

/-- Matrices with entries `√μ_C(y) / √μ(x) · c(y, x)` act on workspace vectors by `c`. -/
private lemma wvec_weighted_mul (C : Rect (Fin n) (Fin n))
    {M : Matrix (posDist n q C).Supp (negDist n q).Supp ℂ}
    (c : (posDist n q C).Supp → (negDist n q).Supp → ℂ)
    (hM : ∀ y x, M y x = ((Real.sqrt ((posDist n q C).mass y)
        / Real.sqrt ((negDist n q).mass x) : ℝ) : ℂ) * c y x)
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (M * f) y = ∑ x, c y x • (negDist n q).wvec f x := by
  have hν : (Real.sqrt ((posDist n q C).mass y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr y.2).ne'
  funext a
  simp only [FinDist.wvec, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hM]
  have hμ : (Real.sqrt ((negDist n q).mass x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
  push_cast
  field_simp

end Helpers

/-! ## The map and its difference expansion -/

/-- **The map `T_C`** ([Ta, (2)]): it combines the workspace vectors at the eleven inputs
`(z, J)`, `|J| ≤ 2`: `(T_C f)(z) = 3 f(z, ∅) − 2 ∑_{i∈C} f(z, {i}) + ∑_{S} f(z, S)`. -/
theorem wvec_elevenMap_mul (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A)
    (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (elevenMap n q C * f) y
      = (3 : ℂ) • (negDist n q).wvecAt f (setC n C ∅ y.1)
        - (2 : ℂ) • ∑ i ∈ C.edges, (negDist n q).wvecAt f (setC n C {i} y.1)
        + ∑ S ∈ C.edges.powersetCard 2, (negDist n q).wvecAt f (setC n C S y.1) := by
  refine (wvec_weighted_mul n q C (fun y x =>
    3 * (if x.1 = setC n C ∅ y.1 then 1 else 0)
      - 2 * (∑ i ∈ C.edges, if x.1 = setC n C {i} y.1 then 1 else 0)
      + ∑ S ∈ C.edges.powersetCard 2, if x.1 = setC n C S y.1 then 1 else 0)
    (fun _ _ => rfl) f y).trans ?_
  simp only [add_smul, sub_smul, mul_smul, Finset.sum_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := C.edges),
    Finset.sum_comm (s := Finset.univ) (t := C.edges.powersetCard 2)]
  simp only [sum_ite_smul_wvec]

/-- **The difference expansion** ([Ta, (2)]): `T_C f = f₀ + ∑_{i∈C} (fᵢ − f₀) + ∑_S ∂_S f`,
the sum over the six pairs `S` of edges of `C`. -/
theorem elevenMap_mul_eq (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    elevenMap n q C * f = fZero n q C f + ∑ i ∈ C.edges, (fOne n q C i f - fZero n q C f)
      + ∑ S ∈ C.edges.powersetCard 2, mixDiff n q C S f := by
  refine FinDist.eq_of_wvec (posDist n q C) fun y => ?_
  rw [wvec_elevenMap_mul, FinDist.wvec_add, FinDist.wvec_add, FinDist.wvec_sum, FinDist.wvec_sum]
  simp only [mixDiff, FinDist.wvec_add, FinDist.wvec_sub, FinDist.wvec_sum, fSet, fOne, fZero,
    FinDist.wvec_ofWvec]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_powersetCard_two_sum, Finset.sum_const, Finset.sum_const, Finset.card_powersetCard,
    Rect.card_edges]
  have h6 : Nat.choose 4 2 = 6 := rfl
  rw [h6]
  module

/-- **Constant preservation** ([Ta, Proposition 6]): `T_C|μ⟩ = |μ_C⟩`; the coefficients sum to
`3 − 2 · 4 + 6 = 1`. -/
theorem elevenMap_mulVec_ket (C : Rect (Fin n) (Fin n)) :
    elevenMap n q C *ᵥ (negDist n q).ket = (posDist n q C).ket := by
  funext y
  have hy := uniqueRect_of_supp n q C y
  have hpos : ∀ {U : Finset (Fin n × Fin n)}, U ⊆ C.edges → #U < 4 →
      0 < (negDist n q).mass (setC n C U y.1) := fun hU hc =>
    mass_pos_negDist_setC n q C hy (ssubset_edges hU hc)
  have hcoef : ∀ x : (negDist n q).Supp,
      elevenMap n q C y x * (negDist n q).ket x
        = ((Real.sqrt ((posDist n q C).mass y) : ℝ) : ℂ) *
          (3 * (if x.1 = setC n C ∅ y.1 then 1 else 0)
            - 2 * (∑ i ∈ C.edges, if x.1 = setC n C {i} y.1 then 1 else 0)
            + ∑ S ∈ C.edges.powersetCard 2, if x.1 = setC n C S y.1 then 1 else 0) := by
    intro x
    have hμ : (Real.sqrt ((negDist n q).mass x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
    simp only [elevenMap, FinDist.ket]
    push_cast
    field_simp
  simp only [Matrix.mulVec, dotProduct, hcoef]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := C.edges),
    Finset.sum_comm (s := Finset.univ) (t := C.edges.powersetCard 2),
    FinDist.sum_ite_eq_one (negDist n q) (hpos (Finset.empty_subset _) (by simp)),
    Finset.sum_congr rfl fun i hi => FinDist.sum_ite_eq_one (negDist n q)
      (hpos (Finset.singleton_subset_iff.mpr hi) (by simp)),
    Finset.sum_congr rfl fun S hS => FinDist.sum_ite_eq_one (negDist n q)
      (hpos (Finset.mem_powersetCard.mp hS).1
        (by rw [(Finset.mem_powersetCard.mp hS).2]; norm_num)),
    Finset.sum_const, Finset.sum_const, Finset.card_powersetCard, Rect.card_edges, FinDist.ket]
  have h6 : Nat.choose 4 2 = 6 := rfl
  rw [h6]
  norm_num

/-! ## [Ta, Lemma 5]: the mixed difference -/

/-- **[Ta, Lemma 5], last bound**: for edges `i ≠ j` of `C`,
`E_{μ_C} ‖∂ᵢⱼ f‖² ≤ (r_C / p²) ‖DⱼDᵢ f‖²`. -/
theorem jNormSq_mixDiff_le (C : Rect (Fin n) (Fin n)) {i j : Fin n × Fin n}
    (hi : i ∈ C.edges) (hj : j ∈ C.edges) (hij : i ≠ j) (f : JVec (negDist n q).Supp A) :
    jNormSq (mixDiff n q C {i, j} f)
      ≤ rC n q C / q.p ^ 2
          * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)) := by
  have hp := q.pos
  have hp1 : 0 < 1 - q.p := by linarith [q.le_half]
  have hji : j ≠ i := Ne.symm hij
  have h0 : (∅ : Finset (Fin n × Fin n)) ⊂ C.edges :=
    ssubset_edges (Finset.empty_subset _) (by simp)
  have hI : ({i} : Finset (Fin n × Fin n)) ⊂ C.edges :=
    ssubset_edges (Finset.singleton_subset_iff.mpr hi) (by simp)
  have hJ : ({j} : Finset (Fin n × Fin n)) ⊂ C.edges :=
    ssubset_edges (Finset.singleton_subset_iff.mpr hj) (by simp)
  have hIJ : ({i, j} : Finset (Fin n × Fin n)) ⊂ C.edges :=
    ssubset_edges (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
      (by rw [Finset.card_pair_eq_two_iff.mpr hij]; norm_num)
  have hJI : ({j, i} : Finset (Fin n × Fin n)) ⊂ C.edges := by
    rw [Finset.pair_comm]
    exact hIJ
  have hiJ : i ∉ ({j} : Finset (Fin n × Fin n)) := by simpa using hij
  have hjI : j ∉ ({i} : Finset (Fin n × Fin n)) := by simpa using hji
  set g := (negDist n q).condDiff i * f with hg
  set G : (negDist n q).Supp → ℝ := fun x =>
    if x.1 j = false ∧ (negCB n q).Free j x.1 then
      q.p * (negDist n q).mass x *
        qNormSq ((negDist n q).wvecAt g (Function.update x.1 j true) - (negDist n q).wvec g x)
    else 0 with hG
  have hD : jNormSq ((negDist n q).condDiff j * g) = ∑ x, G x :=
    CondBern.jNormSq_condDiff_mul_eq (negCB n q) j g
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hG]
    dsimp only
    split_ifs
    · exact mul_nonneg (mul_nonneg hp.le ((negDist n q).mass_nonneg _)) (qNormSq_nonneg _)
    · exact le_rfl
  have hφ : Function.Injective (Sum.elim (setPt n q C h0) (setPt n q C hI)) := by
    refine (setPt_injective n q C h0).sumElim (setPt_injective n q C hI) fun y y' h => ?_
    have := congrArg (fun x : (negDist n q).Supp => x.1 i) h
    simp [setPt, setC, hi] at this
  have key : ∀ y : (posDist n q C).Supp, (posDist n q C).mass y
      * qNormSq ((posDist n q C).wvec (mixDiff n q C {i, j} f) y)
        = rC n q C / q.p ^ 2 * (G (setPt n q C h0 y) + G (setPt n q C hI y)) := by
    intro y
    have hy := uniqueRect_of_supp n q C y
    set F : Finset (Fin n × Fin n) → A → ℂ :=
      fun U => (negDist n q).wvecAt f (setC n C U y.1) with hF
    set d : A → ℂ := F {i, j} - F {i} - F {j} + F ∅ with hd
    have hmix : (posDist n q C).wvec (mixDiff n q C {i, j} f) y = d := by
      rw [mixDiff_pair n q C hij]
      simp only [FinDist.wvec_add, FinDist.wvec_sub, fSet, fOne, fZero, FinDist.wvec_ofWvec]
      rw [hd]
    -- the values of `g = Dᵢ f` at the four inputs
    have g0 : (negDist n q).wvecAt g (setC n C ∅ y.1) = (q.p : ℂ) • (F ∅ - F {i}) :=
      wvecAt_condDiff_setC_of_not_mem n q C y hi (Finset.notMem_empty i) h0 hI f
    have gj : (negDist n q).wvecAt g (setC n C {j} y.1) = (q.p : ℂ) • (F {j} - F {i, j}) :=
      wvecAt_condDiff_setC_of_not_mem n q C y hi hiJ hJ hIJ f
    have gi : (negDist n q).wvecAt g (setC n C {i} y.1)
        = ((1 - q.p : ℝ) : ℂ) • (F {i} - F ∅) := by
      rw [wvecAt_condDiff_setC_of_mem n q C y hi (Finset.mem_singleton_self i) hI f,
        Finset.erase_singleton]
    have gij : (negDist n q).wvecAt g (setC n C {i, j} y.1)
        = ((1 - q.p : ℝ) : ℂ) • (F {i, j} - F {j}) := by
      rw [wvecAt_condDiff_setC_of_mem n q C y hi (Finset.mem_insert_self i {j}) hIJ f,
        Finset.erase_insert hiJ]
    -- the two free pairs of `Dⱼ` through the fiber
    have G0 : G (setPt n q C h0 y)
        = q.p ^ 3 * (negDist n q).mass (setC n C ∅ y.1) * qNormSq d := by
      have hc : (setPt n q C h0 y).1 j = false ∧ (negCB n q).Free j (setPt n q C h0 y).1 :=
        ⟨by rw [setPt_coe, setC_apply_of_mem hj]; simp, free_setC n q hy hj hJ⟩
      rw [hG]
      dsimp only
      rw [ite_eq_left hc, setPt_coe, update_setC_true hj, ← FinDist.wvecAt_coe, setPt_coe]
      rw [show insert j (∅ : Finset (Fin n × Fin n)) = {j} from rfl, g0, gj,
        show (q.p : ℂ) • (F {j} - F {i, j}) - (q.p : ℂ) • (F ∅ - F {i}) = ((-q.p : ℝ) : ℂ) • d by
          rw [hd]; push_cast; module,
        qNormSq_smul, Complex.normSq_ofReal]
      ring
    have G1 : G (setPt n q C hI y)
        = q.p * (1 - q.p) ^ 2 * (negDist n q).mass (setC n C {i} y.1) * qNormSq d := by
      have hc : (setPt n q C hI y).1 j = false ∧ (negCB n q).Free j (setPt n q C hI y).1 :=
        ⟨by rw [setPt_coe, setC_apply_of_mem hj]; simpa using hji, free_setC n q hy hj hJI⟩
      rw [hG]
      dsimp only
      rw [ite_eq_left hc, setPt_coe, update_setC_true hj, ← FinDist.wvecAt_coe, setPt_coe,
        Finset.pair_comm j i, gij, gi,
        show ((1 - q.p : ℝ) : ℂ) • (F {i, j} - F {j}) - ((1 - q.p : ℝ) : ℂ) • (F {i} - F ∅)
          = ((1 - q.p : ℝ) : ℂ) • d by rw [hd]; module,
        qNormSq_smul, Complex.normSq_ofReal]
      ring
    have hm := mass_setC_insert n q C hy hi (Finset.notMem_empty i) h0 hI
    rw [show insert i (∅ : Finset (Fin n × Fin n)) = {i} from rfl] at hm
    -- `p³ μ(z, ∅) + p (1 − p)² μ(z, {i}) = p² μ(z, ∅)`
    have hbr : q.p ^ 3 * (negDist n q).mass (setC n C ∅ y.1) * qNormSq d
        + q.p * (1 - q.p) ^ 2 * (negDist n q).mass (setC n C {i} y.1) * qNormSq d
        = q.p ^ 2 * ((negDist n q).mass (setC n C ∅ y.1) * qNormSq d) := by
      linear_combination (q.p * (1 - q.p) * qNormSq d) * hm
    rw [hmix, posDist_mass_eq n q C hy, G0, G1, hbr, div_mul_eq_mul_div,
      eq_div_iff (by positivity)]
    ring
  rw [hD, FinDist.jNormSq_eq_sum_wvec, Finset.sum_congr rfl fun y _ => key y, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (rC_pos n q C).le (by positivity))
  calc ∑ y, (G (setPt n q C h0 y) + G (setPt n q C hI y))
      = ∑ a, G (Sum.elim (setPt n q C h0) (setPt n q C hI) a) := by
        rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
        rfl
    _ ≤ ∑ x, G x := sum_comp_le_sum_of_injective hφ G hG0

/-- **[Ta, Lemma 5], last bound, reversed order**: for edges `i ≠ j` of `C`,
`E_{μ_C} ‖∂ᵢⱼ f‖² ≤ (r_C / p²) ‖DᵢDⱼ f‖²`. -/
theorem jNormSq_mixDiff_le' (C : Rect (Fin n) (Fin n)) {i j : Fin n × Fin n}
    (hi : i ∈ C.edges) (hj : j ∈ C.edges) (hij : i ≠ j) (f : JVec (negDist n q).Supp A) :
    jNormSq (mixDiff n q C {i, j} f)
      ≤ rC n q C / q.p ^ 2
          * jNormSq ((negDist n q).condDiff i * ((negDist n q).condDiff j * f)) := by
  rw [Finset.pair_comm]
  exact jNormSq_mixDiff_le n q C hj hi (Ne.symm hij) f

/-- [Ta, Lemma 5] for a pair `S` of edges written as `S = {a, b}`. -/
private lemma jNormSq_mixDiff_le_of_eq (C : Rect (Fin n) (Fin n)) {s S : Finset (Fin n × Fin n)}
    (hs : s ⊆ C.edges) (hS : S ∈ s.powersetCard 2) {a b : Fin n × Fin n} (hab : S = {a, b})
    (f : JVec (negDist n q).Supp A) :
    jNormSq (mixDiff n q C S f)
      ≤ rC n q C / q.p ^ 2
          * jNormSq ((negDist n q).condDiff b * ((negDist n q).condDiff a * f)) := by
  obtain ⟨ha, hb, hne⟩ := pair_mem hS hab
  rw [hab]
  exact jNormSq_mixDiff_le n q C (hs ha) (hs hb) hne f

/-! ## [Ta, Proposition 6]: the bound (8) -/

/-- **[Ta, Proposition 6], difference form**: by Cauchy–Schwarz over the eleven terms of the
difference expansion, `‖T_C f‖² ≤ 11 (‖f₀‖² + ∑ᵢ ‖fᵢ − f₀‖² + ∑_S ‖∂_S f‖²)`. -/
theorem jNormSq_elevenMap_mul_le_diff (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) :
    jNormSq (elevenMap n q C * f)
      ≤ 11 * (jNormSq (fZero n q C f)
          + ∑ i ∈ C.edges, jNormSq (fOne n q C i f - fZero n q C f)
          + ∑ S ∈ C.edges.powersetCard 2, jNormSq (mixDiff n q C S f)) := by
  rw [elevenMap_mul_eq, add_assoc]
  have h := jNormSq_add_finsetSum_le (fZero n q C f) (C.edges.disjSum (C.edges.powersetCard 2))
    (Sum.elim (fun i => fOne n q C i f - fZero n q C f) (fun S => mixDiff n q C S f))
  rw [Finset.card_disjSum, Finset.card_powersetCard, Rect.card_edges] at h
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] at h
  refine h.trans (le_of_eq ?_)
  have h6 : Nat.choose 4 2 = 6 := rfl
  rw [h6]
  push_cast
  ring

/-- **[Ta, Proposition 6, (8)]**: for any choice `o` of an order `S = {o(S)₁, o(S)₂}` of each
pair `S` of edges of `C`,
`‖T_C f‖² ≤ 11 r_C (‖f‖² + p⁻¹ ∑_{i∈C} ‖Dᵢ f‖² + p⁻² ∑_S ‖D_{o(S)₂} D_{o(S)₁} f‖²)`. -/
theorem jNormSq_elevenMap_mul_le (C : Rect (Fin n) (Fin n))
    (o : Finset (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n))
    (ho : ∀ S ∈ C.edges.powersetCard 2, S = {(o S).1, (o S).2})
    (f : JVec (negDist n q).Supp A) :
    jNormSq (elevenMap n q C * f)
      ≤ 11 * rC n q C * (jNormSq f
          + 1 / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f)
          + 1 / q.p ^ 2 * ∑ S ∈ C.edges.powersetCard 2,
              jNormSq ((negDist n q).condDiff (o S).2 * ((negDist n q).condDiff (o S).1 * f))) := by
  refine (jNormSq_elevenMap_mul_le_diff n q C f).trans ?_
  have h0 := jNormSq_fZero_le n q C f
  have h1 : ∑ i ∈ C.edges, jNormSq (fOne n q C i f - fZero n q C f)
      ≤ rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => jNormSq_fOne_sub_fZero_le n q C hi f
  have h2 : ∑ S ∈ C.edges.powersetCard 2, jNormSq (mixDiff n q C S f)
      ≤ rC n q C / q.p ^ 2 * ∑ S ∈ C.edges.powersetCard 2,
          jNormSq ((negDist n q).condDiff (o S).2 * ((negDist n q).condDiff (o S).1 * f)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS =>
      jNormSq_mixDiff_le_of_eq n q C subset_rfl hS (ho S hS) f
  calc 11 * (jNormSq (fZero n q C f)
          + ∑ i ∈ C.edges, jNormSq (fOne n q C i f - fZero n q C f)
          + ∑ S ∈ C.edges.powersetCard 2, jNormSq (mixDiff n q C S f))
      ≤ 11 * (rC n q C * jNormSq f
          + rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f)
          + rC n q C / q.p ^ 2 * ∑ S ∈ C.edges.powersetCard 2,
              jNormSq ((negDist n q).condDiff (o S).2
                * ((negDist n q).condDiff (o S).1 * f))) := by
        gcongr
    _ = _ := by ring

/-! ## [Ta, Proposition 6]: the query discrepancy (3) and (9) -/

/-- **[Ta, Proposition 6], `e ∉ C`**: the eleven inputs agree at `e`, so `Q⁺ₑT_C = T_CQₑ`. -/
theorem phaseComm_elevenMap_of_not_mem (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∉ C.edges) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
      (elevenMap n q C) e = 0 := by
  ext y x
  simp only [phaseComm, readPhase, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.zero_apply]
  by_cases h : y.1 e = x.1 e
  · simp only [h]
    ring
  · have hU : ∀ U : Finset (Fin n × Fin n), x.1 ≠ setC n C U y.1 := fun U hx =>
      h (by rw [hx]; simp [setC, he])
    have h0 : elevenMap n q C y x = 0 := by
      simp only [elevenMap]
      rw [ite_eq_right (hU ∅), Finset.sum_eq_zero fun i _ => ite_eq_right (hU {i}),
        Finset.sum_eq_zero fun S _ => ite_eq_right (hU S)]
      simp
    rw [h0]
    ring

/-- **[Ta, (3)]**: for an edge `e` of `C`,
`(Q⁺ₑT_C − T_CQₑ) f = −2 ∑_{S ⊆ C∖{e}, |S| = 2} ∂_S f`. -/
theorem phaseComm_elevenMap_mul_of_mem (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∈ C.edges) (f : JVec (negDist n q).Supp A) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C) e * f
      = (-2 : ℂ) • ∑ S ∈ (C.edges.erase e).powersetCard 2, mixDiff n q C S f := by
  have hcard : #(C.edges.erase e) = 3 := by
    rw [Finset.card_erase_of_mem he, Rect.card_edges]
  refine FinDist.eq_of_wvec (posDist n q C) fun y => ?_
  have hye : y.1 e = true := present_of_supp n q C y e he
  set F : Finset (Fin n × Fin n) → A → ℂ :=
    fun U => (negDist n q).wvecAt f (setC n C U y.1) with hF
  rw [phaseComm, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, FinDist.wvec_sub,
    FinDist.wvec_readPhase_mul, wvec_elevenMap_mul, wvec_elevenMap_mul, FinDist.wvec_smul,
    FinDist.wvec_sum]
  simp only [FinDist.wvecAt_readPhase_mul, mixDiff, FinDist.wvec_add, FinDist.wvec_sub,
    FinDist.wvec_sum, fSet, fOne, fZero, FinDist.wvec_ofWvec, hye, setC_apply_of_mem he]
  -- the singletons: split off `e`
  have hs1 : ∑ i ∈ C.edges, F {i} = F {e} + ∑ i ∈ C.edges.erase e, F {i} :=
    (Finset.add_sum_erase _ _ he).symm
  have hs2 : ∑ i ∈ C.edges, (if decide (e ∈ ({i} : Finset (Fin n × Fin n))) = true
        then (-1 : ℂ) else 1) • F {i}
      = -F {e} + ∑ i ∈ C.edges.erase e, F {i} := by
    rw [← Finset.add_sum_erase _ _ he]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (by
        rw [decide_eq_true_eq, Finset.mem_singleton]
        exact fun h => Finset.ne_of_mem_erase hi h.symm), one_smul]
  -- the pairs: those through `e` cancel, the others double
  have hp1 : ∑ S ∈ C.edges.powersetCard 2, F S
      = ∑ S ∈ (C.edges.powersetCard 2).filter (fun S => e ∈ S), F S
        + ∑ S ∈ (C.edges.erase e).powersetCard 2, F S := by
    rw [← filter_not_mem_powersetCard, Finset.sum_filter_add_sum_filter_not]
  have hp2 : ∑ S ∈ C.edges.powersetCard 2,
        (if decide (e ∈ S) = true then (-1 : ℂ) else 1) • F S
      = -∑ S ∈ (C.edges.powersetCard 2).filter (fun S => e ∈ S), F S
        + ∑ S ∈ (C.edges.erase e).powersetCard 2, F S := by
    rw [← filter_not_mem_powersetCard, ← Finset.sum_filter_add_sum_filter_not _ (fun S => e ∈ S),
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [ite_eq_left (by simpa using (Finset.mem_filter.mp hS).2), neg_one_smul]
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [ite_eq_right (by simpa using (Finset.mem_filter.mp hS).2), one_smul]
  have hp3 : ∑ S ∈ (C.edges.erase e).powersetCard 2, ∑ i ∈ S, F {i}
      = 2 • ∑ i ∈ C.edges.erase e, F {i} := by
    rw [sum_powersetCard_two_sum, hcard]
  have hp4 : ∑ S ∈ (C.edges.erase e).powersetCard 2, F ∅ = 3 • F ∅ := by
    rw [Finset.sum_const, Finset.card_powersetCard, hcard]
    rfl
  simp only [Finset.notMem_empty, decide_false, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [hs1, hs2, hp1, hp2, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp3, hp4]
  module

/-- **[Ta, Proposition 6, (9)]**: for an edge `e` of `C` and any choice `o` of an order
`S = {o(S)₁, o(S)₂}` of each pair `S` of `C ∖ {e}`,
`‖(Q⁺ₑT_C − T_CQₑ) f‖² ≤ 12 r_C p⁻² ∑_{S ⊆ C∖{e}, |S| = 2} ‖D_{o(S)₂} D_{o(S)₁} f‖²`. -/
theorem jNormSq_phaseComm_elevenMap_mul_le (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∈ C.edges) (o : Finset (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n))
    (ho : ∀ S ∈ (C.edges.erase e).powersetCard 2, S = {(o S).1, (o S).2})
    (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C) e * f)
      ≤ 12 * rC n q C / q.p ^ 2 * ∑ S ∈ (C.edges.erase e).powersetCard 2,
          jNormSq ((negDist n q).condDiff (o S).2 * ((negDist n q).condDiff (o S).1 * f)) := by
  have hcard : #((C.edges.erase e).powersetCard 2) = 3 := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem he, Rect.card_edges]
    rfl
  rw [phaseComm_elevenMap_mul_of_mem n q C he f, jNormSq_smul]
  have h1 := jNormSq_finsetSum_le ((C.edges.erase e).powersetCard 2)
    fun S => mixDiff n q C S f
  rw [hcard] at h1
  have h2 : ∑ S ∈ (C.edges.erase e).powersetCard 2, jNormSq (mixDiff n q C S f)
      ≤ rC n q C / q.p ^ 2 * ∑ S ∈ (C.edges.erase e).powersetCard 2,
          jNormSq ((negDist n q).condDiff (o S).2 * ((negDist n q).condDiff (o S).1 * f)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS =>
      jNormSq_mixDiff_le_of_eq n q C (Finset.erase_subset e _) hS (ho S hS) f
  have h4 : Complex.normSq (-2) = 4 := by norm_num [Complex.normSq_apply]
  rw [h4]
  calc 4 * jNormSq (∑ S ∈ (C.edges.erase e).powersetCard 2, mixDiff n q C S f)
      ≤ 4 * (3 * (rC n q C / q.p ^ 2 * ∑ S ∈ (C.edges.erase e).powersetCard 2,
          jNormSq ((negDist n q).condDiff (o S).2
            * ((negDist n q).condDiff (o S).1 * f)))) := by
        push_cast at h1
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

end QuantumQueryProblems.FourCycle.Quadratic
