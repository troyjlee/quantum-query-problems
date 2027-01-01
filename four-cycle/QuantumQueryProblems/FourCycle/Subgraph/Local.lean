import QuantumQueryProblems.FourCycle.Subgraph.Laws

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the local map

Milestone S1 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`: the local map `P_C` of the notes
(`subgraph-interpolation.tex`, §2–3) for a copy `C` of the pattern `H` in a host, at a degree `d`.
It generalizes the five-point map `fiveMap` of `Lower.LocalComparison` (`d = 1`) and the
eleven-point map `elevenMap` of `Quadratic.Interpolation` (`d = 2`) from rectangles to the copies
of any pattern; the laws are those of `Subgraph.Laws`, `μ = negDist` and `ν_C = posDist`.

Fix a copy `C` (a set of `m = |E(H)|` slots) and a negative joint vector `f`. For `y = (z, C)` in
the support of `ν_C` and `J ⊆ C`, write `f_J` for the workspace vector of `f` at the input
`(z, J)` (`fSet`; `setC C J y` keeps the exterior `z` of `y` and sets exactly the slots of `J`
inside `C`), and for `S ⊆ C`

  `∂_S f = ∑_{J ⊆ S} (−1)^{|S ∖ J|} f_J`  (`mixDiff`),

so `∂_∅ f = f_∅`, `∂_{i} f = f_i − f_∅` and `∂_{i,j} f = f_{ij} − f_i − f_j + f_∅`. The local map is

  `P_C f = ∑_{S ⊆ C, |S| ≤ d} ∂_S f`  (`localMap`, `localMap_mul_eq`),

a matrix between the input registers whose entry at `(y, x)` is `√ν_C(y)/√μ(x)` times the
coefficient of the input `x` among the `(z, J)`. Norms are the library's weighted norms
(`jNormSq`), under `ν_C` on positive and under `μ` on negative joint vectors; `D_i` is the
conditional difference of `μ` (`FinDist.condDiff`), `D_L = D_{L₁} ⋯ D_{L_k}` for a list `L` of
slots (`condDiffs`; `D_{L_k}` acts first), and `r_C = rC` the mass ratio of `Subgraph.Laws`.

## Main results

* `localMap_mul_eq` — the difference expansion `P_C f = ∑_{|S| ≤ d} ∂_S f`.
* `wvec_localMap_mul_eq_coef` — in the basis of the `f_J`: `P_C f = ∑_{|J| ≤ d} c(|J|) f_J` with
  `c(j) = ∑_{k ≤ d − j} (−1)^k C(m − j, k)` (`localCoef m d j`). For `m = 4` these are `−3, 1` at
  `d = 1`, the coefficients of `fiveMap`, and `3, −2, 1` at `d = 2`, those of `elevenMap`
  (`localCoef_four_one`, `localCoef_four_two`).
* `localMap_mulVec_ket` — constant preservation `P_C |μ⟩ = |ν_C⟩` for `d < m` (`P_C 1 = 1`).
* `phaseComm_localMap_of_not_mem` — `Q⁺_e P_C = P_C Q_e` for a slot `e ∉ C`.
* `phaseComm_localMap_mul_of_mem` — **(16) of the notes**: for a slot `e ∈ C`,
  `(Q⁺_e P_C − P_C Q_e) f = −2 ∑_{S ⊆ C ∖ {e}, |S| = d} ∂_S f`.
* `wvecAt_condDiffs_setC` — the fibre formula: for a list `L` of distinct slots, a set `B` of
  slots disjoint from `L` with `B ∪ L ⊊ C`, and `J ⊆ L`, `(D_L f)(z, B ∪ J)` is
  `∏_{i ∈ L} (1 − p if i ∈ J, −p if not) · ∑_{K ⊆ L} (−1)^{|L ∖ K|} f(z, B ∪ K)`.
* `jNormSq_mixDiff_le` — **(5) of the notes**: for `S ⊊ C` and every ordering `L` of `S`
  (a duplicate-free list with `L.toFinset = S`), `‖∂_S f‖²_{ν_C} ≤ (r_C / p^{|S|}) ‖D_L f‖²_μ`.
* `jNormSq_localMap_mul_le`, `jNormSq_phaseComm_localMap_mul_le` — Cauchy–Schwarz over the
  terms of the expansion and of (16): `‖P_C f‖² ≤ N ∑_{|S| ≤ d} (r_C/p^{|S|}) ‖D_{o(S)} f‖²`
  for `d < m`, with `N` the number of sets `S`, and
  `‖(Q⁺_e P_C − P_C Q_e) f‖² ≤ 4 C(m − 1, d) (r_C/p^d) ∑_{S ⊆ C∖{e}, |S| = d} ‖D_{o(S)} f‖²`,
  for any choice `o` of an ordering of each set.

## The extra family

Everything but the coefficients `localCoef` is stated in the namespace `Extra`, for the laws with
an extra forbidden family `Fc` of `Subgraph.Laws` (milestone E1a of
`four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`); the names above are the case `Fc = ∅`, made by
`empty_family`. The support of `ν_C` is then the inputs whose only copy is `C` and that avoid
`Fc`, and the fibre calculation is unchanged: every input `(z, U)`, `U ⊊ C`, of such a `(z, C)`
also avoids `Fc`, since it sets fewer slots (`Extra.mass_pos_negDist_setC`).

## Proofs

The expansion and (16) are computations of workspace vectors, as in `Quadratic.Interpolation`:
the query multiplies the terms of the `J ∋ e` by `−1`, so the commutator keeps twice the terms of
the `J ∌ e`; splitting the sets `S ∋ e` as `S' ∪ {e}` (`Finset.sum_powerset_insert`) cancels
every `∂_{S'}` with `|S'| < d` against the `∂_{S'}` of the sets without `e`. Constant
preservation is `∑_{J ⊆ S} (−1)^{|S ∖ J|} = [S = ∅]` (`Finset.prod_add`).

The fibre formula is an induction on the list `L` with the library's two-point formula
`CondBern.wvec_condDiff_mul`: at `(z, U)` with `U ∪ {i} ⊊ C` the slot `i` is free, and
`(D_i g)(z, U) = (1 − p)(g(z, U) − g(z, U ∖ {i}))` if `i ∈ U`, `−p (g(z, U ∪ {i}) − g(z, U))` if
not. For (5), the fibre formula at `B = ∅` gives `(D_L f)(z, J) = c_J · ∂_S f(y)` for every
`J ⊆ S`, so the inputs `(z, J)` carry the `μ`-mass
`∑_{J ⊆ S} μ(z, J) c_J² = (1 − p)^{m − |S|} (p(1 − p)² + (1 − p)p²)^{|S|} E = p^{|S|} μ(z, ∅)`
(with `μ(z, J) = p^{|J|}(1 − p)^{m − |J|} E` for the exterior factor `E`), while
`ν_C(z, C) = r_C μ(z, ∅)` (`posDist_mass_eq`); distinct pairs `(y, J)` give distinct inputs
`(z, J)`. This computes the iterated differences directly on the fibre instead of iterating the
conditional-variance formula, and proves (5) with the constant `r_C` for every ordering at once.
-/

open QuantumQueryComplexity Finset
open scoped Matrix

namespace QuantumQueryProblems.FourCycle.Subgraph

open Host

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-! ## The coefficients -/

/-- The coefficient of `f_J`, `|J| = j`, in `P_C f` for a copy with `m` slots at degree `d`:
`∑_{k ≤ d − j} (−1)^k C(m − j, k)`, the signed count of the sets `S ⊇ J` with `|S| ≤ d`. This
reading needs `j ≤ d`: for `j > d` no such `S` exists, but the natural subtraction `d − j = 0`
leaves the term `k = 0` (for instance `localCoef 4 1 2 = 1`). The expansion
`wvec_localMap_mul_eq_coef` uses it only for `|J| ≤ d`. -/
def localCoef (m d j : ℕ) : ℤ := ∑ k ∈ range (d - j + 1), (-1) ^ k * ((m - j).choose k : ℤ)

/-- **At `m = 4`, `d = 1`** the coefficients are `−3` and `1`, those of the five-point map
`fiveMap` of `Lower.LocalComparison` (`T_C f = −3 f₀ + ∑ᵢ fᵢ`). -/
theorem localCoef_four_one : localCoef 4 1 0 = -3 ∧ localCoef 4 1 1 = 1 := by decide

/-- **At `m = 4`, `d = 2`** the coefficients are `3`, `−2` and `1`, those of the eleven-point map
`elevenMap` of `Quadratic.Interpolation` ([Ta, (2)]). -/
theorem localCoef_four_two :
    localCoef 4 2 0 = 3 ∧ localCoef 4 2 1 = -2 ∧ localCoef 4 2 2 = 1 := by decide

namespace Extra

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-! ## Definitions -/

/-- The positive joint vector `f_S` for a set `S` of slots: its workspace vector at
`y = (z, C)` is that of `f` at the input `(z, S)` with the exterior of `y` and exactly the slots
of `S` set inside `C` (`setC C S y`). -/
noncomputable def fSet (C : T.Copy H) (S : Finset ι) (f : JVec (negDist T H hE Fc q).Supp A) :
    JVec (posDist T H hE Fc q C).Supp A :=
  (posDist T H hE Fc q C).ofWvec fun y => (negDist T H hE Fc q).wvecAt f (setC C.1 S y.1)

/-- **The mixed difference** `∂_S f = ∑_{J ⊆ S} (−1)^{|S ∖ J|} f_J` of a set `S` of slots. -/
noncomputable def mixDiff (C : T.Copy H) (S : Finset ι) (f : JVec (negDist T H hE Fc q).Supp A) :
    JVec (posDist T H hE Fc q C).Supp A :=
  ∑ J ∈ S.powerset, ((-1 : ℂ) ^ (S \ J).card) • fSet T H hE Fc q C J f

/-- **The local map** `P_C` at degree `d`, as a matrix between the input registers: the entry
at `(y, x)` is `√ν_C(y)/√μ(x)` times `∑_{S ⊆ C, |S| ≤ d} ∑_{J ⊆ S} (−1)^{|S ∖ J|} [x = (z, J)]`,
where `z` is the exterior of `y`. -/
noncomputable def localMap (C : T.Copy H) (d : ℕ) :
    Matrix (posDist T H hE Fc q C).Supp (negDist T H hE Fc q).Supp ℂ :=
  fun y x =>
    ((Real.sqrt ((posDist T H hE Fc q C).mass y)
        / Real.sqrt ((negDist T H hE Fc q).mass x) : ℝ) : ℂ) *
      ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ d), ∑ J ∈ S.powerset,
        (-1 : ℂ) ^ (S \ J).card * (if x.1 = setC C.1 J y.1 then 1 else 0)

/-- The iterated conditional differences `D_L = D_{L₁} D_{L₂} ⋯ D_{L_k}` of `μ` along a list `L`
of slots (`D_{L_k}` acts first). -/
noncomputable def condDiffs (L : List ι) :
    Matrix (negDist T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ :=
  (L.map (negDist T H hE Fc q).condDiff).prod


theorem mixDiff_empty (C : T.Copy H) (f : JVec (negDist T H hE Fc q).Supp A) :
    mixDiff T H hE Fc q C ∅ f = fSet T H hE Fc q C ∅ f := by
  simp [mixDiff]

theorem mixDiff_singleton (C : T.Copy H) (i : ι) (f : JVec (negDist T H hE Fc q).Supp A) :
    mixDiff T H hE Fc q C {i} f = fSet T H hE Fc q C {i} f - fSet T H hE Fc q C ∅ f := by
  have h : ({i} : Finset ι).powerset = {∅, {i}} := by
    ext J
    simp [subset_singleton_iff]
  rw [mixDiff, h, sum_pair (singleton_ne_empty i).symm]
  simp [sub_eq_neg_add]

theorem condDiffs_nil : condDiffs T H hE Fc q [] = 1 := rfl

theorem condDiffs_cons (i : ι) (L : List ι) :
    condDiffs T H hE Fc q (i :: L)
      = (negDist T H hE Fc q).condDiff i * condDiffs T H hE Fc q L := by
  rw [condDiffs, List.map_cons, List.prod_cons]
  rfl

/-! ## Private helpers -/

section Helpers

private lemma update_setC_true {C : Finset ι} {i : ι} (hi : i ∈ C) (U : Finset ι)
    (x : ι → Bool) : Function.update (setC C U x) i true = setC C (insert i U) x := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [setC, hi]
  · rw [Function.update_of_ne hk]
    by_cases hkC : k ∈ C <;> simp [setC, hkC, hk]

private lemma update_setC_false {C : Finset ι} {i : ι} (hi : i ∈ C) (U : Finset ι)
    (x : ι → Bool) : Function.update (setC C U x) i false = setC C (U.erase i) x := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [setC, hi]
  · rw [Function.update_of_ne hk]
    by_cases hkC : k ∈ C <;> simp [setC, hkC, hk]

private lemma uniqueCopy_of_supp {C : T.Copy H} (y : (posDist T H hE Fc q C).Supp) :
    UniqueCopy T H C.1 y.1 ∧ Avoids Fc.sets y.1 :=
  (mass_pos_posDist_iff T H hE Fc q C y.1).1 y.2

private lemma present_of_supp {C : T.Copy H} (y : (posDist T H hE Fc q C).Supp) :
    Present C.1 y.1 :=
  (uniqueCopy_of_supp T H hE Fc q y).1 C.1 C.2 |>.2 rfl

/-- The negative input `(z, U)` of `y = (z, C)`, for a proper subset `U ⊊ C`, as a support
point of `μ`. -/
private noncomputable def setPt {C : T.Copy H} {U : Finset ι} (hU : U ⊂ C.1)
    (y : (posDist T H hE Fc q C).Supp) : (negDist T H hE Fc q).Supp :=
  ⟨setC C.1 U y.1, mass_pos_negDist_setC T H hE Fc q (uniqueCopy_of_supp T H hE Fc q y) hU⟩

private lemma setPt_coe {C : T.Copy H} {U : Finset ι} (hU : U ⊂ C.1)
    (y : (posDist T H hE Fc q C).Supp) : (setPt T H hE Fc q hU y).1 = setC C.1 U y.1 := rfl

/-- The slot `i ∈ C` is free at `(z, U)` when `(z, U ∪ {i})` is negative. -/
private lemma free_setC {C : T.Copy H} {y : ι → Bool}
    (hy : UniqueCopy T H C.1 y ∧ Avoids Fc.sets y) {i : ι}
    (hi : i ∈ C.1) {U : Finset ι} (hU : insert i U ⊂ C.1) :
    (subCB T H hE Fc q).Free i (setC C.1 U y) := by
  unfold CondBern.Free
  rw [update_setC_true hi, ← CondBern.mass_pos_iff]
  exact mass_pos_negDist_setC T H hE Fc q hy hU

/-- The two-point formula `CondBern.wvec_condDiff_mul` for `μ`. -/
private lemma wvec_condDiff_mul_eq (i : ι) (g : JVec (negDist T H hE Fc q).Supp A)
    (x : (negDist T H hE Fc q).Supp) :
    (negDist T H hE Fc q).wvec ((negDist T H hE Fc q).condDiff i * g) x =
      if (subCB T H hE Fc q).Free i x.1 then
        ((if x.1 i then 1 - q.p else q.p : ℝ) : ℂ) •
          ((negDist T H hE Fc q).wvec g x
            - (negDist T H hE Fc q).wvecAt g (Function.update x.1 i (!x.1 i)))
      else 0 :=
  CondBern.wvec_condDiff_mul (subCB T H hE Fc q) i g x

/-- **One step on the fibre**: for a slot `i ∈ C` and `U ∪ {i} ⊊ C`,
`(D_i g)(z, U) = c · (g(z, U ∪ {i}) − g(z, U ∖ {i}))` with `c = 1 − p` if `i ∈ U` and `c = −p`
if not. -/
private lemma wvecAt_condDiff_setC {C : T.Copy H} (y : (posDist T H hE Fc q C).Supp) {i : ι}
    (hi : i ∈ C.1) {U : Finset ι} (hU : insert i U ⊂ C.1) (g : JVec (negDist T H hE Fc q).Supp A) :
    (negDist T H hE Fc q).wvecAt ((negDist T H hE Fc q).condDiff i * g) (setC C.1 U y.1)
      = ((if i ∈ U then 1 - q.p else -q.p : ℝ) : ℂ) •
          ((negDist T H hE Fc q).wvecAt g (setC C.1 (insert i U) y.1)
            - (negDist T H hE Fc q).wvecAt g (setC C.1 (U.erase i) y.1)) := by
  have hy := uniqueCopy_of_supp T H hE Fc q y
  have hU0 : U ⊂ C.1 := (subset_insert i U).trans_ssubset hU
  have e1 := FinDist.wvecAt_coe (negDist T H hE Fc q) ((negDist T H hE Fc q).condDiff i * g)
    (setPt T H hE Fc q hU0 y)
  have e2 := FinDist.wvecAt_coe (negDist T H hE Fc q) g (setPt T H hE Fc q hU0 y)
  rw [setPt_coe] at e1 e2
  rw [e1, wvec_condDiff_mul_eq, setPt_coe, ite_eq_left (free_setC T H hE Fc q hy hi hU), e2.symm,
    setC_of_mem hi]
  by_cases hiU : i ∈ U
  · simp only [hiU, decide_true, ite_true, Bool.not_true]
    rw [update_setC_false hi, insert_eq_of_mem hiU]
  · simp only [hiU, decide_false, Bool.false_eq_true, ite_false, Bool.not_false]
    rw [update_setC_true hi, erase_eq_of_notMem hiU]
    push_cast
    module

/-- Selecting the support point `z` from the workspace vectors. -/
private lemma sum_ite_smul_wvec (f : JVec (negDist T H hE Fc q).Supp A) (z : ι → Bool) :
    ∑ x : (negDist T H hE Fc q).Supp,
        (if x.1 = z then (1 : ℂ) else 0) • (negDist T H hE Fc q).wvec f x
      = (negDist T H hE Fc q).wvecAt f z := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact FinDist.sum_ite_mul_wvec _ f z a

/-- Matrices with entries `√ν_C(y) / √μ(x) · c(y, x)` act on workspace vectors by `c`. -/
private lemma wvec_weighted_mul (C : T.Copy H)
    {M : Matrix (posDist T H hE Fc q C).Supp (negDist T H hE Fc q).Supp ℂ}
    (c : (posDist T H hE Fc q C).Supp → (negDist T H hE Fc q).Supp → ℂ)
    (hM : ∀ y x, M y x = ((Real.sqrt ((posDist T H hE Fc q C).mass y)
        / Real.sqrt ((negDist T H hE Fc q).mass x) : ℝ) : ℂ) * c y x)
    (f : JVec (negDist T H hE Fc q).Supp A) (y : (posDist T H hE Fc q C).Supp) :
    (posDist T H hE Fc q C).wvec (M * f) y = ∑ x, c y x • (negDist T H hE Fc q).wvec f x := by
  have hν : (Real.sqrt ((posDist T H hE Fc q C).mass y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr y.2).ne'
  funext a
  simp only [FinDist.wvec, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hM]
  have hμ : (Real.sqrt ((negDist T H hE Fc q).mass x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
  push_cast
  field_simp

/-- `∑_{J ⊆ S} (−1)^{|S ∖ J|} = [S = ∅]`. -/
private lemma sum_powerset_neg_one_pow_sdiff (S : Finset ι) :
    ∑ J ∈ S.powerset, (-1 : ℂ) ^ (S \ J).card = if S = ∅ then 1 else 0 := by
  have h := Finset.prod_add (fun _ => (1 : ℂ)) (fun _ => (-1 : ℂ)) S
  simp only [prod_const_one, one_mul, prod_const] at h
  rw [← h, add_neg_cancel]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [ite_eq_right hS.ne_empty, zero_pow (card_ne_zero.2 hS)]

/-- A product of `a` on `t` and `b` off `t` inside `s ⊇ t`. -/
private lemma prod_ite_mem_of_subset {R : Type*} [CommMonoid R] {s t : Finset ι} (h : t ⊆ s)
    (a b : R) :
    ∏ i ∈ s, (if i ∈ t then a else b) = (∏ _i ∈ t, a) * ∏ _i ∈ s \ t, b := by
  rw [prod_ite, filter_not, filter_mem_eq_inter, inter_eq_right.2 h]

/-- `∑_{J ⊆ s} ∏_{i ∈ s} (a if i ∈ J, b if not) = (a + b)^{|s|}`. -/
private lemma sum_prod_ite_powerset {R : Type*} [CommSemiring R] (s : Finset ι) (a b : R) :
    ∑ J ∈ s.powerset, ∏ i ∈ s, (if i ∈ J then a else b) = (a + b) ^ s.card := by
  rw [← prod_const (a + b), prod_add (fun _ => a) (fun _ => b)]
  exact sum_congr rfl fun J hJ => prod_ite_mem_of_subset (mem_powerset.1 hJ) a b

/-- Splitting a signed sum over the subsets of `insert i s`, `i ∉ s`. -/
private lemma sum_powerset_insert_signed {M : Type*} [AddCommGroup M] [Module ℂ M]
    {s : Finset ι} {i : ι} (his : i ∉ s) (F : Finset ι → M) :
    ∑ K ∈ (insert i s).powerset, ((-1 : ℂ) ^ (insert i s \ K).card) • F K
      = ∑ K ∈ s.powerset, ((-1 : ℂ) ^ (s \ K).card) • (F (insert i K) - F K) := by
  have h1 : ∀ K ∈ s.powerset, insert i s \ insert i K = s \ K := by
    intro K _
    ext j
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (Or.inl h1) h2
      · exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, fun h => h.elim (fun h' => his (h' ▸ h1)) h2⟩
  have h2 : ∀ K ∈ s.powerset, (insert i s \ K).card = (s \ K).card + 1 := by
    intro K hK
    have hiK : i ∉ K := fun h => his (mem_powerset.1 hK h)
    have : insert i s \ K = insert i (s \ K) := by
      ext j
      simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, h1 ▸ hiK⟩
        · exact ⟨Or.inr h1, h2⟩
    rw [this, card_insert_of_notMem (fun h => his (mem_sdiff.1 h).1)]
  rw [sum_powerset_insert his, add_comm, ← sum_add_distrib]
  refine sum_congr rfl fun K hK => ?_
  rw [h1 K hK, h2 K hK, pow_succ, mul_neg_one, neg_smul, smul_sub, sub_eq_add_neg]

/-- The sets `S ⊆ C`, `|S| ≤ d`, through `J` are the `T ∪ J` for `T ⊆ C ∖ J`,
`|T| ≤ d − |J|`. -/
private lemma sum_supsets_neg_one_pow {C J : Finset ι} (hJC : J ⊆ C) {d : ℕ}
    (hJd : J.card ≤ d) :
    ∑ S ∈ (C.powerset.filter fun S => S.card ≤ d).filter (fun S => J ⊆ S),
        (-1 : ℂ) ^ (S \ J).card
      = ∑ T ∈ (C \ J).powerset.filter (fun T => T.card ≤ d - J.card), (-1 : ℂ) ^ T.card := by
  refine sum_nbij' (fun S => S \ J) (fun T => T ∪ J) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS ⊢
    obtain ⟨⟨hSC, hSd⟩, hJS⟩ := hS
    refine ⟨sdiff_subset_sdiff hSC subset_rfl, ?_⟩
    rw [card_sdiff_of_subset hJS]
    omega
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT ⊢
    obtain ⟨hTC, hTd⟩ := hT
    have hdisj : Disjoint T J := disjoint_of_subset_left hTC sdiff_disjoint
    refine ⟨⟨union_subset (hTC.trans sdiff_subset) hJC, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hdisj]
    omega
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.1 hS).2
  · intro T hT
    exact union_sdiff_cancel_right
      (disjoint_of_subset_left (mem_powerset.1 (mem_filter.1 hT).1) sdiff_disjoint)

/-- The signed count of the subsets of `s` of size at most `r`. -/
private lemma sum_filter_card_le_neg_one_pow (s : Finset ι) (r : ℕ) :
    ∑ T ∈ s.powerset.filter (fun T => T.card ≤ r), (-1 : ℂ) ^ T.card
      = ∑ k ∈ range (r + 1), (-1 : ℂ) ^ k * (s.card.choose k : ℂ) := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (r + 1))
    fun T hT => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hT).2)]
  refine sum_congr rfl fun k hk => ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hfib : (s.powerset.filter fun T => T.card ≤ r).filter (fun T => T.card = k)
      = s.powersetCard k := by
    ext T
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨hT, -⟩, hc⟩
      exact ⟨hT, hc⟩
    · rintro ⟨hT, hc⟩
      exact ⟨⟨hT, hc ▸ hkr⟩, hc⟩
  rw [hfib, sum_congr rfl fun T hT => by rw [(mem_powersetCard.1 hT).2], sum_const,
    card_powersetCard, nsmul_eq_mul]
  ring

end Helpers

/-! ## The map and its difference expansion -/

/-- **The map `P_C`** on workspace vectors:
`(P_C f)(z) = ∑_{S ⊆ C, |S| ≤ d} ∑_{J ⊆ S} (−1)^{|S ∖ J|} f(z, J)`. -/
theorem wvec_localMap_mul (C : T.Copy H) (d : ℕ) (f : JVec (negDist T H hE Fc q).Supp A)
    (y : (posDist T H hE Fc q C).Supp) :
    (posDist T H hE Fc q C).wvec (localMap T H hE Fc q C d * f) y
      = ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ d), ∑ J ∈ S.powerset,
          ((-1 : ℂ) ^ (S \ J).card) • (negDist T H hE Fc q).wvecAt f (setC C.1 J y.1) := by
  refine (wvec_weighted_mul T H hE Fc q C (fun y x =>
    ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ d), ∑ J ∈ S.powerset,
      (-1 : ℂ) ^ (S \ J).card * (if x.1 = setC C.1 J y.1 then 1 else 0))
    (fun _ _ => rfl) f y).trans ?_
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← Finset.smul_sum, sum_ite_smul_wvec]

/-- **The difference expansion**: `P_C f = ∑_{S ⊆ C, |S| ≤ d} ∂_S f`. -/
theorem localMap_mul_eq (C : T.Copy H) (d : ℕ) (f : JVec (negDist T H hE Fc q).Supp A) :
    localMap T H hE Fc q C d * f
      = ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ d), mixDiff T H hE Fc q C S f := by
  refine FinDist.eq_of_wvec (posDist T H hE Fc q C) fun y => ?_
  rw [wvec_localMap_mul, FinDist.wvec_sum]
  simp only [mixDiff, FinDist.wvec_sum, FinDist.wvec_smul, fSet, FinDist.wvec_ofWvec]

/-- **The coefficients of `P_C`**: `P_C f = ∑_{J ⊆ C, |J| ≤ d} c(|J|) f_J` with
`c(j) = ∑_{k ≤ d − j} (−1)^k C(m − j, k)`. -/
theorem wvec_localMap_mul_eq_coef (C : T.Copy H) (d : ℕ) (f : JVec (negDist T H hE Fc q).Supp A)
    (y : (posDist T H hE Fc q C).Supp) :
    (posDist T H hE Fc q C).wvec (localMap T H hE Fc q C d * f) y
      = ∑ J ∈ C.1.powerset.filter (fun J => J.card ≤ d),
          ((localCoef H.edgeFinset.card d J.card : ℤ) : ℂ)
            • (negDist T H hE Fc q).wvecAt f (setC C.1 J y.1) := by
  rw [wvec_localMap_mul, sum_comm' (t' := C.1.powerset.filter fun J => J.card ≤ d)
    (s' := fun J => (C.1.powerset.filter fun S => S.card ≤ d).filter fun S => J ⊆ S)]
  · refine sum_congr rfl fun J hJ => ?_
    obtain ⟨hJC, hJd⟩ := mem_filter.1 hJ
    rw [← sum_smul, sum_supsets_neg_one_pow (mem_powerset.1 hJC) hJd,
      sum_filter_card_le_neg_one_pow, card_sdiff_of_subset (mem_powerset.1 hJC),
      card_of_mem_slotCopies C.2, localCoef]
    push_cast
    rfl
  · intro S J
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hSC, hSd⟩, hJS⟩
      exact ⟨⟨⟨hSC, hSd⟩, hJS⟩, hJS.trans hSC, (card_le_card hJS).trans hSd⟩
    · rintro ⟨⟨⟨hSC, hSd⟩, hJS⟩, -⟩
      exact ⟨⟨hSC, hSd⟩, hJS⟩


/-- **Constant preservation** (`P_C 1 = 1`): `P_C |μ⟩ = |ν_C⟩` for `d < m`; the signed counts
`∑_{J ⊆ S} (−1)^{|S ∖ J|}` vanish except at `S = ∅`. -/
theorem localMap_mulVec_ket (C : T.Copy H) {d : ℕ} (hd : d < H.edgeFinset.card) :
    localMap T H hE Fc q C d *ᵥ (negDist T H hE Fc q).ket = (posDist T H hE Fc q C).ket := by
  funext y
  have hy := uniqueCopy_of_supp T H hE Fc q y
  have hpos : ∀ S ∈ C.1.powerset.filter (fun S => S.card ≤ d), ∀ J ∈ S.powerset,
      0 < (negDist T H hE Fc q).mass (setC C.1 J y.1) := by
    intro S hS J hJ
    obtain ⟨hSC, hSd⟩ := mem_filter.1 hS
    refine mass_pos_negDist_setC T H hE Fc q hy (Finset.ssubset_iff_subset_ne.2
      ⟨(mem_powerset.1 hJ).trans (mem_powerset.1 hSC), fun h => ?_⟩)
    have := (card_le_card (mem_powerset.1 hJ)).trans hSd
    rw [h, card_of_mem_slotCopies C.2] at this
    omega
  have hcoef : ∀ x : (negDist T H hE Fc q).Supp,
      localMap T H hE Fc q C d y x * (negDist T H hE Fc q).ket x
        = ((Real.sqrt ((posDist T H hE Fc q C).mass y) : ℝ) : ℂ) *
          ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ d), ∑ J ∈ S.powerset,
            (-1 : ℂ) ^ (S \ J).card * (if x.1 = setC C.1 J y.1 then 1 else 0) := by
    intro x
    have hμ : (Real.sqrt ((negDist T H hE Fc q).mass x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
    simp only [localMap, FinDist.ket]
    push_cast
    field_simp
  simp only [Matrix.mulVec, dotProduct, hcoef]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hS : ∀ S ∈ C.1.powerset.filter (fun S => S.card ≤ d),
      ∑ x : (negDist T H hE Fc q).Supp, ∑ J ∈ S.powerset,
          (-1 : ℂ) ^ (S \ J).card * (if x.1 = setC C.1 J y.1 then 1 else 0)
        = if S = ∅ then 1 else 0 := by
    intro S hS'
    rw [Finset.sum_comm, ← sum_powerset_neg_one_pow_sdiff S]
    refine sum_congr rfl fun J hJ => ?_
    rw [← Finset.mul_sum, FinDist.sum_ite_eq_one (negDist T H hE Fc q) (hpos S hS' J hJ), mul_one]
  rw [sum_congr rfl hS, sum_ite_eq' _ (∅ : Finset ι), ite_eq_left (mem_filter.2
    ⟨empty_mem_powerset _, by simp⟩), mul_one]
  rfl

/-! ## The query commutator: (16) of the notes -/

/-- **`e ∉ C`**: the inputs `(z, J)` agree with `y` at `e`, so `Q⁺_e P_C = P_C Q_e`. -/
theorem phaseComm_localMap_of_not_mem (C : T.Copy H) (d : ℕ) {e : ι} (he : e ∉ C.1) :
    phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
      (fun x : (negDist T H hE Fc q).Supp => x.1) (localMap T H hE Fc q C d) e = 0 := by
  ext y x
  simp only [phaseComm, readPhase, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.zero_apply]
  by_cases h : y.1 e = x.1 e
  · simp only [h]
    ring
  · have hU : ∀ U : Finset ι, x.1 ≠ setC C.1 U y.1 := fun U hx =>
      h (by rw [hx, setC_of_not_mem he])
    have h0 : localMap T H hE Fc q C d y x = 0 := by
      simp only [localMap]
      rw [sum_eq_zero fun S _ => sum_eq_zero fun J _ => by rw [ite_eq_right (hU J), mul_zero],
        mul_zero]
    rw [h0]
    ring

/-- The commutator keeps twice the terms `J ∌ e`; the sets `S ∋ e` cancel all but the `∂_S`
with `|S| = d`. -/
private lemma sum_low_insert {M : Type*} [AddCommGroup M] [Module ℂ M] {s : Finset ι} {e : ι}
    (he : e ∉ s) (d : ℕ) (F : Finset ι → M) :
    ∑ S ∈ (insert e s).powerset.filter (fun S => S.card ≤ d), ∑ J ∈ S.powerset,
        ((-1 : ℂ) ^ (S \ J).card) • ((if e ∈ J then (0 : ℂ) else 2) • F J)
      = (2 : ℂ) • ∑ S ∈ s.powersetCard d, ∑ J ∈ S.powerset, ((-1 : ℂ) ^ (S \ J).card) • F J := by
  have h1 : ∀ S ∈ s.powerset, ∑ J ∈ S.powerset,
        ((-1 : ℂ) ^ (S \ J).card) • ((if e ∈ J then (0 : ℂ) else 2) • F J)
      = (2 : ℂ) • ∑ J ∈ S.powerset, ((-1 : ℂ) ^ (S \ J).card) • F J := by
    intro S hS
    rw [smul_sum]
    refine sum_congr rfl fun J hJ => ?_
    have heJ : e ∉ J := fun h => he (mem_powerset.1 hS (mem_powerset.1 hJ h))
    rw [ite_eq_right heJ, smul_comm]
  have h2 : ∀ S ∈ s.powerset, ∑ J ∈ (insert e S).powerset,
        ((-1 : ℂ) ^ (insert e S \ J).card) • ((if e ∈ J then (0 : ℂ) else 2) • F J)
      = -((2 : ℂ) • ∑ J ∈ S.powerset, ((-1 : ℂ) ^ (S \ J).card) • F J) := by
    intro S hS
    have heS : e ∉ S := fun h => he (mem_powerset.1 hS h)
    rw [sum_powerset_insert_signed heS]
    rw [smul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun J hJ => ?_
    have heJ : e ∉ J := fun h => heS (mem_powerset.1 hJ h)
    rw [ite_eq_left (mem_insert_self e J), ite_eq_right heJ, zero_smul, zero_sub, smul_neg,
      smul_comm]
  rw [sum_filter, sum_powerset_insert he, powersetCard_eq_filter, sum_filter, smul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have heS : e ∉ S := fun h => he (mem_powerset.1 hS h)
  rw [h1 S hS, h2 S hS, card_insert_of_notMem heS]
  by_cases hlt : S.card < d
  · rw [ite_eq_left hlt.le, ite_eq_left (Nat.succ_le_of_lt hlt), ite_eq_right hlt.ne,
      add_neg_cancel, smul_zero]
  · by_cases heq : S.card = d
    · rw [ite_eq_left heq.le, ite_eq_right (by omega), ite_eq_left heq, add_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right heq, add_zero,
        smul_zero]

/-- **(16) of the notes**: for a slot `e ∈ C`,
`(Q⁺_e P_C − P_C Q_e) f = −2 ∑_{S ⊆ C ∖ {e}, |S| = d} ∂_S f`. -/
theorem phaseComm_localMap_mul_of_mem (C : T.Copy H) (d : ℕ) {e : ι} (he : e ∈ C.1)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
        (fun x : (negDist T H hE Fc q).Supp => x.1) (localMap T H hE Fc q C d) e * f
      = (-2 : ℂ) • ∑ S ∈ (C.1.erase e).powersetCard d, mixDiff T H hE Fc q C S f := by
  refine FinDist.eq_of_wvec (posDist T H hE Fc q C) fun y => ?_
  have hye : y.1 e = true := present_of_supp T H hE Fc q y e he
  rw [phaseComm, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, FinDist.wvec_sub,
    FinDist.wvec_readPhase_mul, wvec_localMap_mul, wvec_localMap_mul, FinDist.wvec_smul,
    FinDist.wvec_sum]
  simp only [FinDist.wvecAt_readPhase_mul, mixDiff, FinDist.wvec_sum, FinDist.wvec_smul, fSet,
    FinDist.wvec_ofWvec, hye, setC_of_mem he, ite_true]
  have hC : C.1.powerset.filter (fun S => S.card ≤ d)
      = (insert e (C.1.erase e)).powerset.filter (fun S => S.card ≤ d) := by
    rw [insert_erase he]
  have key := sum_low_insert (notMem_erase e C.1) d
    (fun J => (negDist T H hE Fc q).wvecAt f (setC C.1 J y.1))
  rw [← hC] at key
  have hcomb : ∀ S : Finset ι,
      ∑ J ∈ S.powerset, ((-1 : ℂ) ^ (S \ J).card) • (negDist T H hE Fc q).wvecAt f (setC C.1 J y.1)
        + ∑ J ∈ S.powerset, ((-1 : ℂ) ^ (S \ J).card) •
            ((if decide (e ∈ J) = true then (-1 : ℂ) else 1)
              • (negDist T H hE Fc q).wvecAt f (setC C.1 J y.1))
      = ∑ J ∈ S.powerset, ((-1 : ℂ) ^ (S \ J).card) •
          ((if e ∈ J then (0 : ℂ) else 2) • (negDist T H hE Fc q).wvecAt f (setC C.1 J y.1)) := by
    intro S
    rw [← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    by_cases h : e ∈ J
    · simp only [h, decide_true, ite_true]
      module
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      module
  rw [show ∀ a b : A → ℂ, (-1 : ℂ) • a - b = -(a + b) from fun a b => by module,
    ← sum_add_distrib, sum_congr rfl fun S _ => hcomb S, key]
  module

/-! ## The fibre formula and (5) of the notes -/

/-- **The fibre formula**: for a duplicate-free list `L` of slots, a set `B` of slots disjoint
from `L` with `B ∪ L ⊊ C`, and `J ⊆ L`, `(D_L f)(z, B ∪ J)` is
`∏_{i ∈ L} (1 − p if i ∈ J, −p if not) · ∑_{K ⊆ L} (−1)^{|L ∖ K|} f(z, B ∪ K)`. -/
theorem wvecAt_condDiffs_setC (C : T.Copy H) (y : (posDist T H hE Fc q C).Supp)
    (f : JVec (negDist T H hE Fc q).Supp A) (L : List ι) (hL : L.Nodup) (B : Finset ι)
    (hB : Disjoint B L.toFinset) (hBC : B ∪ L.toFinset ⊂ C.1) {J : Finset ι}
    (hJ : J ⊆ L.toFinset) :
    (negDist T H hE Fc q).wvecAt (condDiffs T H hE Fc q L * f) (setC C.1 (B ∪ J) y.1)
      = ((∏ i ∈ L.toFinset, (if i ∈ J then 1 - q.p else -q.p) : ℝ) : ℂ) •
          ∑ K ∈ L.toFinset.powerset, ((-1 : ℂ) ^ (L.toFinset \ K).card) •
            (negDist T H hE Fc q).wvecAt f (setC C.1 (B ∪ K) y.1) := by
  induction L generalizing B J with
  | nil =>
    have hJ0 : J = ∅ := subset_empty.1 (by simpa using hJ)
    subst hJ0
    simp [condDiffs]
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨hiL, hL⟩ := hL
    rw [List.toFinset_cons] at hB hBC hJ ⊢
    have his : i ∉ L.toFinset := fun h => hiL (List.mem_toFinset.1 h)
    have hiB : i ∉ B := fun h => disjoint_left.1 hB h (mem_insert_self i _)
    have hBs : Disjoint B L.toFinset := disjoint_of_subset_right (subset_insert i _) hB
    have hiC : i ∈ C.1 := hBC.subset (mem_union_right _ (mem_insert_self i _))
    have hJ's : J.erase i ⊆ L.toFinset := fun j hj => by
      obtain ⟨hji, hjJ⟩ := mem_erase.1 hj
      exact (mem_insert.1 (hJ hjJ)).resolve_left hji
    have hsub : insert i (B ∪ J) ⊆ B ∪ insert i L.toFinset := by
      intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · exact mem_union_right _ (mem_insert_self _ _)
      · rcases mem_union.1 hj with hjB | hjJ
        · exact mem_union_left _ hjB
        · exact mem_union_right _ (hJ hjJ)
    have e1 : insert i (B ∪ J) = insert i B ∪ J.erase i := by
      ext j
      simp only [mem_insert, mem_union, mem_erase]
      by_cases hj : j = i <;> simp [hj]
    have e2 : (B ∪ J).erase i = B ∪ J.erase i := by
      ext j
      simp only [mem_erase, mem_union]
      by_cases hj : j = i
      · subst hj
        simp [hiB]
      · simp [hj]
    have hB' : Disjoint (insert i B) L.toFinset := disjoint_insert_left.2 ⟨his, hBs⟩
    have hBC' : insert i B ∪ L.toFinset ⊂ C.1 := by
      have : insert i B ∪ L.toFinset = B ∪ insert i L.toFinset := by
        ext j
        simp only [mem_union, mem_insert]
        tauto
      rw [this]
      exact hBC
    have hBC0 : B ∪ L.toFinset ⊂ C.1 :=
      (union_subset_union subset_rfl (subset_insert i _)).trans_ssubset hBC
    have hBK : ∀ K : Finset ι, B ∪ insert i K = insert i B ∪ K := fun K => by
      ext j
      simp only [mem_union, mem_insert]
      tauto
    have hci : (if i ∈ B ∪ J then 1 - q.p else -q.p) = (if i ∈ J then 1 - q.p else -q.p) := by
      simp [hiB]
    have hprod : ∏ j ∈ L.toFinset, (if j ∈ J then 1 - q.p else -q.p)
        = ∏ j ∈ L.toFinset, (if j ∈ J.erase i then 1 - q.p else -q.p) :=
      prod_congr rfl fun j hj => by
        have hji : j ≠ i := fun h => his (h ▸ hj)
        simp [mem_erase, hji]
    rw [condDiffs_cons, Matrix.mul_assoc,
      wvecAt_condDiff_setC T H hE Fc q y hiC (hsub.trans_ssubset hBC), e1, e2,
      ih hL (insert i B) hB' hBC' hJ's, ih hL B hBs hBC0 hJ's, hci,
      sum_powerset_insert_signed his, prod_insert his, hprod]
    simp only [hBK, smul_sub, sum_sub_distrib, Complex.ofReal_mul, mul_smul]

/-- **(5) of the notes**: for a proper subset `S ⊊ C` and every ordering `L` of `S`,
`‖∂_S f‖²_{ν_C} ≤ (r_C / p^{|S|}) ‖D_L f‖²_μ`. -/
theorem jNormSq_mixDiff_le (C : T.Copy H) {S : Finset ι} (hS : S ⊂ C.1) {L : List ι}
    (hL : L.Nodup) (hLS : L.toFinset = S) (f : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (mixDiff T H hE Fc q C S f)
      ≤ rC T H hE Fc q C / q.p ^ S.card * jNormSq (condDiffs T H hE Fc q L * f) := by
  subst hLS
  have hp := q.pos
  have hp1 : 0 < 1 - q.p := by linarith [q.le_half]
  set s := L.toFinset with hs
  set g := condDiffs T H hE Fc q L * f with hg
  have hJC : ∀ J ∈ s.powerset, J ⊂ C.1 := fun J hJ => (mem_powerset.1 hJ).trans_ssubset hS
  set G : (negDist T H hE Fc q).Supp → ℝ :=
    fun x => (negDist T H hE Fc q).mass x * qNormSq ((negDist T H hE Fc q).wvec g x) with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    mul_nonneg ((negDist T H hE Fc q).mass_nonneg _) (qNormSq_nonneg _)
  set φ : (posDist T H hE Fc q C).Supp × ↥s.powerset → (negDist T H hE Fc q).Supp :=
    fun yJ => setPt T H hE Fc q (hJC yJ.2.1 yJ.2.2) yJ.1 with hφdef
  have hφ : Function.Injective φ := by
    rintro ⟨y, J⟩ ⟨y', J'⟩ h
    have hx : setC C.1 J.1 y.1 = setC C.1 J'.1 y'.1 := congrArg Subtype.val h
    have hJ : J = J' := by
      apply Subtype.ext
      ext i
      have hi1 : i ∈ J.1 → i ∈ C.1 := fun hi => (hJC J.1 J.2).subset hi
      have hi2 : i ∈ J'.1 → i ∈ C.1 := fun hi => (hJC J'.1 J'.2).subset hi
      have hxi := congrFun hx i
      constructor
      · intro hi
        rw [setC_of_mem (hi1 hi), setC_of_mem (hi1 hi)] at hxi
        simpa [hi] using hxi
      · intro hi
        rw [setC_of_mem (hi2 hi), setC_of_mem (hi2 hi)] at hxi
        simpa [hi] using hxi
    have hy : y = y' := by
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ C.1
      · rw [present_of_supp T H hE Fc q y i hi, present_of_supp T H hE Fc q y' i hi]
      · have hxi := congrFun hx i
        rwa [setC_of_not_mem hi, setC_of_not_mem hi] at hxi
    rw [hy, hJ]
  have key : ∀ y : (posDist T H hE Fc q C).Supp,
      (posDist T H hE Fc q C).mass y
          * qNormSq ((posDist T H hE Fc q C).wvec (mixDiff T H hE Fc q C s f) y)
        = rC T H hE Fc q C / q.p ^ s.card * ∑ J : ↥s.powerset, G (φ (y, J)) := by
    intro y
    have hy := uniqueCopy_of_supp T H hE Fc q y
    set d : A → ℂ := ∑ K ∈ s.powerset, ((-1 : ℂ) ^ (s \ K).card) •
      (negDist T H hE Fc q).wvecAt f (setC C.1 K y.1) with hd
    have hmix : (posDist T H hE Fc q C).wvec (mixDiff T H hE Fc q C s f) y = d := by
      simp only [mixDiff, FinDist.wvec_sum, FinDist.wvec_smul, fSet, FinDist.wvec_ofWvec, hd]
    have hGJ : ∀ J : ↥s.powerset, G (φ (y, J))
        = (negDist T H hE Fc q).mass (setC C.1 J.1 y.1)
          * (∏ i ∈ s, (if i ∈ J.1 then 1 - q.p else -q.p)) ^ 2 * qNormSq d := by
      intro J
      have hfib := wvecAt_condDiffs_setC T H hE Fc q C y f L hL ∅ (disjoint_empty_left _)
        (by rw [empty_union]; exact hS) (mem_powerset.1 J.2)
      simp only [empty_union] at hfib
      rw [← hg, ← hs, ← hd] at hfib
      rw [hG, hφdef]
      dsimp only
      rw [← FinDist.wvecAt_coe, setPt_coe, hfib, qNormSq_smul, Complex.normSq_ofReal]
      ring
    -- the `μ`-mass of the fibre
    have hsC : s ⊆ C.1 := hS.subset
    have hmass : ∑ J ∈ s.powerset, (negDist T H hE Fc q).mass (setC C.1 J y.1)
          * (∏ i ∈ s, (if i ∈ J then 1 - q.p else -q.p)) ^ 2
        = q.p ^ s.card * (negDist T H hE Fc q).mass (setC C.1 ∅ y.1) := by
      have hterm : ∀ J ∈ s.powerset, (negDist T H hE Fc q).mass (setC C.1 J y.1)
            * (∏ i ∈ s, (if i ∈ J then 1 - q.p else -q.p)) ^ 2
          = (1 - q.p) ^ (C.1 \ s).card
              * ((∏ i ∈ C.1ᶜ, if y.1 i then q.p else 1 - q.p) / Z T H hE Fc q)
              * ∏ i ∈ s, (if i ∈ J then q.p * (1 - q.p) ^ 2 else (1 - q.p) * q.p ^ 2) := by
        intro J hJ
        have hJs := mem_powerset.1 hJ
        rw [negDist_mass_setC T H hE Fc q hy (hJC J hJ), ← prod_sdiff hsC]
        have h1 : ∏ i ∈ C.1 \ s, (if i ∈ J then q.p else 1 - q.p)
            = (1 - q.p) ^ (C.1 \ s).card := by
          rw [prod_congr rfl fun i hi => ite_eq_right fun h => (mem_sdiff.1 hi).2 (hJs h),
            prod_const]
        have h2 : ∏ i ∈ s, (if i ∈ J then q.p * (1 - q.p) ^ 2 else (1 - q.p) * q.p ^ 2)
            = (∏ i ∈ s, (if i ∈ J then q.p else 1 - q.p))
              * (∏ i ∈ s, (if i ∈ J then 1 - q.p else -q.p)) ^ 2 := by
          rw [← prod_pow, ← prod_mul_distrib]
          refine prod_congr rfl fun i _ => ?_
          split_ifs <;> ring
        rw [h1, h2]
        ring
      rw [sum_congr rfl hterm, ← mul_sum, sum_prod_ite_powerset,
        negDist_mass_setC T H hE Fc q hy (hJC ∅ (empty_mem_powerset s))]
      have hab : q.p * (1 - q.p) ^ 2 + (1 - q.p) * q.p ^ 2 = q.p * (1 - q.p) := by ring
      have hcard : (C.1 \ s).card + s.card = C.1.card := card_sdiff_add_card_eq_card hsC
      simp only [notMem_empty, ite_false, prod_const]
      rw [hab, mul_pow, ← hcard, pow_add]
      ring
    rw [hmix, posDist_mass_eq T H hE Fc q hy, sum_congr rfl fun J _ => hGJ J, ← sum_mul,
      sum_coe_sort s.powerset (fun J => (negDist T H hE Fc q).mass (setC C.1 J y.1)
        * (∏ i ∈ s, (if i ∈ J then 1 - q.p else -q.p)) ^ 2), hmass]
    have hpk : q.p ^ s.card ≠ 0 := (pow_pos hp _).ne'
    field_simp
  rw [FinDist.jNormSq_eq_sum_wvec (posDist T H hE Fc q C), sum_congr rfl fun y _ => key y,
    ← mul_sum, FinDist.jNormSq_eq_sum_wvec (negDist T H hE Fc q) g]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (rC_pos T H hE Fc q C).le (by positivity))
  calc ∑ y, ∑ J : ↥s.powerset, G (φ (y, J)) = ∑ yJ, G (φ yJ) :=
        (Fintype.sum_prod_type' fun y J => G (φ (y, J))).symm
    _ ≤ ∑ x, G x := sum_comp_le_sum_of_injective hφ G hG0

/-! ## Cauchy–Schwarz -/

/-- **The local map in norm**: for `d < m` and any choice `o` of an ordering of each set `S`,
`‖P_C f‖² ≤ N ∑_{S ⊆ C, |S| ≤ d} (r_C / p^{|S|}) ‖D_{o(S)} f‖²`, `N` the number of sets `S`. -/
theorem jNormSq_localMap_mul_le (C : T.Copy H) {d : ℕ} (hd : d < H.edgeFinset.card)
    (o : Finset ι → List ι)
    (ho : ∀ S ∈ C.1.powerset.filter (fun S => S.card ≤ d), (o S).Nodup ∧ (o S).toFinset = S)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (localMap T H hE Fc q C d * f)
      ≤ (C.1.powerset.filter fun S => S.card ≤ d).card
          * ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ d),
              rC T H hE Fc q C / q.p ^ S.card * jNormSq (condDiffs T H hE Fc q (o S) * f) := by
  rw [localMap_mul_eq]
  refine (jNormSq_finsetSum_le _ _).trans ?_
  gcongr with S hS
  obtain ⟨hSC, hSd⟩ := mem_filter.1 hS
  refine jNormSq_mixDiff_le T H hE Fc q C (Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 hSC, ?_⟩)
    (ho S hS).1 (ho S hS).2 f
  rintro rfl
  rw [card_of_mem_slotCopies C.2] at hSd
  omega

/-- **(16) in norm**: for a slot `e ∈ C` and any choice `o` of an ordering of each set `S`,
`‖(Q⁺_e P_C − P_C Q_e) f‖² ≤ 4 C(m − 1, d) (r_C / p^d) ∑_{S ⊆ C ∖ {e}, |S| = d} ‖D_{o(S)} f‖²`. -/
theorem jNormSq_phaseComm_localMap_mul_le (C : T.Copy H) (d : ℕ) {e : ι} (he : e ∈ C.1)
    (o : Finset ι → List ι)
    (ho : ∀ S ∈ (C.1.erase e).powersetCard d, (o S).Nodup ∧ (o S).toFinset = S)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
        (fun x : (negDist T H hE Fc q).Supp => x.1) (localMap T H hE Fc q C d) e * f)
      ≤ 4 * ((H.edgeFinset.card - 1).choose d : ℝ) * (rC T H hE Fc q C / q.p ^ d)
          * ∑ S ∈ (C.1.erase e).powersetCard d, jNormSq (condDiffs T H hE Fc q (o S) * f) := by
  have hcard : ((C.1.erase e).powersetCard d).card = (H.edgeFinset.card - 1).choose d := by
    rw [card_powersetCard, card_erase_of_mem he, card_of_mem_slotCopies C.2]
  rw [phaseComm_localMap_mul_of_mem T H hE Fc q C d he f, jNormSq_smul]
  have h4 : Complex.normSq (-2) = 4 := by norm_num [Complex.normSq_apply]
  rw [h4]
  have h1 := jNormSq_finsetSum_le ((C.1.erase e).powersetCard d)
    fun S => mixDiff T H hE Fc q C S f
  rw [hcard] at h1
  have h2 : ∑ S ∈ (C.1.erase e).powersetCard d, jNormSq (mixDiff T H hE Fc q C S f)
      ≤ rC T H hE Fc q C / q.p ^ d
          * ∑ S ∈ (C.1.erase e).powersetCard d, jNormSq (condDiffs T H hE Fc q (o S) * f) := by
    rw [mul_sum]
    refine sum_le_sum fun S hS => ?_
    obtain ⟨hSs, hSd⟩ := mem_powersetCard.1 hS
    have hSC : S ⊂ C.1 := hSs.trans_ssubset (erase_ssubset he)
    have := jNormSq_mixDiff_le T H hE Fc q C hSC (ho S hS).1 (ho S hS).2 f
    rwa [hSd] at this
  calc 4 * jNormSq (∑ S ∈ (C.1.erase e).powersetCard d, mixDiff T H hE Fc q C S f)
      ≤ 4 * (((H.edgeFinset.card - 1).choose d : ℝ) * (rC T H hE Fc q C / q.p ^ d
          * ∑ S ∈ (C.1.erase e).powersetCard d, jNormSq (condDiffs T H hE Fc q (o S) * f))) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

end Extra

empty_family fSet mixDiff localMap condDiffs mixDiff_empty mixDiff_singleton condDiffs_nil
  condDiffs_cons wvec_localMap_mul localMap_mul_eq wvec_localMap_mul_eq_coef localMap_mulVec_ket
  phaseComm_localMap_of_not_mem phaseComm_localMap_mul_of_mem wvecAt_condDiffs_setC
  jNormSq_mixDiff_le jNormSq_localMap_mul_le jNormSq_phaseComm_localMap_mul_le

end QuantumQueryProblems.FourCycle.Subgraph
