import QuantumQueryProblems.FourCycle.Improved.ResolventSums
import QuantumQueryProblems.FourCycle.Improved.TwoStar
import QuantumQueryProblems.FourCycle.Lower.StarAverages

/-!
# Family sums before commuting (Milestone 5, part 3)

The improved lower bound sums its smoothing estimates over **admissible families** of
triples `(C, i, j)` (manuscript §6, Definition def:family): a vertex `u` belongs to every
first slot `i`, for each first slot `i` a vertex `v(i)` belongs to every second slot `j`
paired with it, and the pair map `(C,i,j) ↦ (i,j)` is injective. This file proves the
**second-difference family sum** (Lemma lem:before, equation eq:before2, in the resolvent
formulation of `RESOLVENT.md` §2): for the negative law `μ = negCB n q`, the threshold
degree event, a scale `R ≥ 1` and every joint vector `f` on every finite workspace,

`∑_{i ∈ B_u} ∑_{j ∈ S i} ‖F_{C(i,j)} D_j D_i f‖²
   ≤ 1176 R² ‖f‖² + (57456 R p² (D² + n) n³ + 256 p n⁴) b ‖f‖∞²`,

where `F_C = (I + H_C/R)⁻¹` is the rectangle average at scale `R`, `D = ⌈4np⌉` is the
degree threshold, `b` bounds the probability of the maximum-degree event, `p = q.p`, and
the family is given in grouped form: `S i` is the finset of second slots paired with the
first slot `i` (distinctness within a group is automatic), contained in the star of
`v i`, and every rectangle `C(i,j)` contains both `u` and `v i` among its four vertices
(so the star sum `L(i)` of `u` and `v i` is a partial sum of `H_{C(i,j)}`).

The proof follows the manuscript: per triple, the two-star estimate
`jNormSq_resolvent_partial_le` with the partial sum `L(i)`; then, per group, the first
resolvent sum `sum_jNormSq_resolvent_condDiff_le` at `D_i f`; then the energy calculus
`re_jInner_resolvent_energy_le` with `L(i) ⪰ L_u`; finally the second resolvent sum
`sum_re_jInner_condDiff_resolvent_le` over the first slots.

## Main results

* `sum_jNormSq_rectAvg_secondDiff_family_le` — the second-difference family sum
  (eq:before2).
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A]

/-! ## The good event -/

/-- Monotonicity of the probability of an event. -/
private lemma probOf_mono' {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    {s t : Ω → Prop} [DecidablePred s] [DecidablePred t] (h : ∀ ω, s ω → t ω) :
    ρ.probOf s ≤ ρ.probOf t := by
  unfold FinDist.probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hs : s ω
  · rw [ite_eq_left hs, ite_eq_left (h ω hs)]
  · rw [ite_eq_right hs]
    split_ifs
    exacts [ρ.mass_nonneg ω, le_rfl]

/-- The failure probability of the threshold-degree event, in the form the resolvent-sum
lemmas expect. -/
private lemma prob_filter_maxDegIn_le {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) :
    (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b := by
  rw [FinDist.prob_filter_eq_probOf _ (fun x => ¬ maxDegIn x ≤ dThr n q)]
  refine le_trans (probOf_mono' _ fun x hx => not_le.mp hx) hb

/-! ## Weight systems and interactions -/

/-- On the threshold-degree event, the interactions of any coordinate with a weight system of
pointwise mass at most two have total weight at most `6D²` (the pattern of
`sum_hC_interact_le`, for general weights). -/
private lemma sum_weighted_interact_le {x : Fin n × Fin n → Bool} {D : ℕ}
    (hx : maxDegIn x ≤ D) {w : Fin n × Fin n → ℝ} (hw2 : ∀ j, w j ≤ 2)
    (i : Fin n × Fin n) :
    ∑ j ∈ univ.erase i, w j * (if (negCB n q).Interact i j x then 1 else 0)
      ≤ 6 * (D : ℝ) ^ 2 := by
  calc ∑ j ∈ univ.erase i, w j * (if (negCB n q).Interact i j x then 1 else 0)
      ≤ ∑ j ∈ univ.erase i, 2 * (if (negCB n q).Interact i j x then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw2 j)
          (by split_ifs <;> norm_num)
    _ = 2 * (#((univ.erase i).filter fun j => (negCB n q).Interact i j x) : ℝ) := by
        rw [← mul_sum, sum_boole]
    _ ≤ 2 * ((3 * D ^ 2 : ℕ) : ℝ) := by
        gcongr
        exact_mod_cast card_interact_le q hx i
    _ = 6 * (D : ℝ) ^ 2 := by
        push_cast
        ring

/-- The sum of a star indicator is the size of the star. -/
private lemma sum_indicator_star (u : Vert n) :
    ∑ j, (if j ∈ star u then (1 : ℝ) else 0) = (n : ℝ) := by
  rw [sum_boole, filter_mem_eq_inter, univ_inter, card_star]

/-- The star operator is the `varOp` of the star indicator. -/
private lemma starOp_eq_varOp (w : Vert n) :
    starOp n q w
      = (negDist n q).varOp (fun k => if k ∈ star w then (1 : ℝ) else 0) := by
  have h : starOp n q w
      = ∑ j, if j ∈ star w then (negDist n q).condDiff j else 0 := by
    rw [starOp, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  rw [h, FinDist.varOp]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ star w
  · simp only [ite_eq_left hj, Complex.ofReal_one, one_smul]
  · simp only [ite_eq_right hj, Complex.ofReal_zero, zero_smul]

/-- A star indicator is pointwise at most the rectangle weight `h_C`, for rectangles
containing the star's vertex. -/
private lemma indicator_star_le_hC {C : Rect (Fin n) (Fin n)} {u : Vert n}
    (hu : u ∈ rectVerts C) (j : Fin n × Fin n) :
    (if j ∈ star u then (1 : ℝ) else 0) ≤ hC C j := by
  rw [hC_eq]
  rcases u with a | c
  · rw [rectVerts, Finset.inl_mem_disjSum] at hu
    by_cases hj : j.1 = a
    · have hrow : j.1 ∈ C.rows := by rw [hj]; exact hu
      rw [ite_eq_left (mem_star_inl.mpr hj), ite_eq_left hrow]
      split_ifs <;> norm_num
    · rw [ite_eq_right (fun h => hj (mem_star_inl.mp h))]
      split_ifs <;> norm_num
  · rw [rectVerts, Finset.inr_mem_disjSum] at hu
    by_cases hj : j.2 = c
    · have hcol : j.2 ∈ C.cols := by rw [hj]; exact hu
      rw [ite_eq_left (mem_star_inr.mpr hj), ite_eq_left hcol]
      split_ifs <;> norm_num
    · rw [ite_eq_right (fun h => hj (mem_star_inr.mp h))]
      split_ifs <;> norm_num

/-- The weight system of the partial sum over the distinct vertices `u` and `v`: the indicator
of the union of their stars (each slot counted once, even when the stars overlap). -/
private def lamTwo (u v : Vert n) : Fin n × Fin n → ℝ :=
  fun k => if k ∈ star u ∨ k ∈ star v then 1 else 0

/-- The two-star weight system is nonnegative and at most one. -/
private lemma lamTwo_nonneg_le_one (u v : Vert n) (k : Fin n × Fin n) :
    0 ≤ lamTwo u v k ∧ lamTwo u v k ≤ 1 := by
  unfold lamTwo
  split_ifs <;> simp

/-- The total weight of the two-star system is at most `2n`. -/
private lemma sum_lamTwo_le (u v : Vert n) :
    ∑ k, lamTwo u v k ≤ 2 * (n : ℝ) := by
  have hpt : ∀ k, lamTwo u v k
      ≤ (if k ∈ star u then (1 : ℝ) else 0) + (if k ∈ star v then (1 : ℝ) else 0) := by
    intro k
    unfold lamTwo
    by_cases huk : k ∈ star u
    · rw [ite_eq_left huk, ite_eq_left (Or.inl huk)]
      split_ifs <;> norm_num
    · by_cases hvk : k ∈ star v
      · rw [ite_eq_left hvk, ite_eq_left (Or.inr hvk)]
        split_ifs
        norm_num
      · rw [ite_eq_right huk, ite_eq_right hvk,
          ite_eq_right fun h => by rcases h with h | h; exacts [huk h, hvk h]]
        norm_num
  calc ∑ k, lamTwo u v k
      ≤ ∑ k, ((if k ∈ star u then (1 : ℝ) else 0)
        + (if k ∈ star v then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = ∑ k, (if k ∈ star u then (1 : ℝ) else 0)
        + ∑ k, (if k ∈ star v then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ = (n : ℝ) + (n : ℝ) := by
        rw [sum_indicator_star, sum_indicator_star]
    _ = 2 * (n : ℝ) := by ring

/-- The two-star weight system is dominated by the rectangle weight `h_C`, for rectangles
containing both vertices. -/
private lemma lamTwo_le_hC {C : Rect (Fin n) (Fin n)} {u v : Vert n}
    (hu : u ∈ rectVerts C) (hv : v ∈ rectVerts C) (k : Fin n × Fin n) :
    lamTwo u v k ≤ hC C k := by
  obtain ⟨h0, h1⟩ := lamTwo_nonneg_le_one u v k
  unfold lamTwo
  by_cases huk : k ∈ star u
  · have h2 : (if k ∈ star u then (1 : ℝ) else 0) ≤ hC C k := indicator_star_le_hC hu k
    rw [ite_eq_left huk] at h2
    rw [ite_eq_left (Or.inl huk)]
    exact h2
  · by_cases hvk : k ∈ star v
    · have h2 : (if k ∈ star v then (1 : ℝ) else 0) ≤ hC C k := indicator_star_le_hC hv k
      rw [ite_eq_left hvk] at h2
      rw [ite_eq_left (Or.inr hvk)]
      exact h2
    · rw [ite_eq_right fun h => by rcases h with h | h; exacts [huk h, hvk h]]
      exact hC_nonneg C k

/-- The star indicator of `u` is pointwise dominated by the two-star system. -/
private lemma indicator_star_le_lamTwo (u v : Vert n) (k : Fin n × Fin n) :
    (if k ∈ star u then (1 : ℝ) else 0) ≤ lamTwo u v k := by
  unfold lamTwo
  by_cases huk : k ∈ star u
  · rw [ite_eq_left huk, ite_eq_left (Or.inl huk)]
  · rw [ite_eq_right huk]
    split_ifs <;> norm_num

/-- On the threshold-degree event, a weight system of pointwise mass at most one has total
interaction weight at most `3D²` (the count version of `card_interact_le`). -/
private lemma sum_weight_le_one_interact_le {x : Fin n × Fin n → Bool} {D : ℕ}
    (hx : maxDegIn x ≤ D) {w : Fin n × Fin n → ℝ} (hw1 : ∀ j, w j ≤ 1)
    (i : Fin n × Fin n) :
    ∑ j ∈ univ.erase i, w j * (if (negCB n q).Interact i j x then 1 else 0)
      ≤ 3 * (D : ℝ) ^ 2 := by
  have hite : ∀ j, (0 : ℝ) ≤ if (negCB n q).Interact i j x then 1 else 0 := by
    intro j
    split_ifs <;> norm_num
  calc ∑ j ∈ univ.erase i, w j * (if (negCB n q).Interact i j x then 1 else 0)
      ≤ ∑ j ∈ univ.erase i, (if (negCB n q).Interact i j x then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hite j) (hw1 j)
    _ = (((univ.erase i).filter fun j => (negCB n q).Interact i j x).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ 3 * (D : ℝ) ^ 2 := by
        have h := card_interact_le q hx i
        exact_mod_cast h

/-- The star operator of `u` is dominated, in the Loewner order, by the two-star partial sum
`varOp (lamTwo u v)` (the remainder has nonnegative weights). -/
private lemma starOp_le_varOp_lamTwo (u v : Vert n) :
    starOp n q u ≤ (negDist n q).varOp (lamTwo u v) := by
  have hrest : ∀ k, 0 ≤ (if k ∈ star u then (0 : ℝ) else if k ∈ star v then 1 else 0) := by
    intro k
    split_ifs <;> norm_num
  have hfun : lamTwo u v = fun k => (if k ∈ star u then (1 : ℝ) else 0)
      + (if k ∈ star u then (0 : ℝ) else if k ∈ star v then 1 else 0) := by
    funext k
    unfold lamTwo
    by_cases huk : k ∈ star u
    · simp only [ite_eq_left huk, ite_eq_left (Or.inl huk)]
      norm_num
    · by_cases hvk : k ∈ star v
      · simp only [ite_eq_right huk, ite_eq_left (Or.inr hvk), ite_eq_left hvk]
        norm_num
      · simp only [ite_eq_right huk, ite_eq_right hvk,
          ite_eq_right (not_or.mpr ⟨huk, hvk⟩)]
        norm_num
  have hsplit : (negDist n q).varOp (lamTwo u v)
      = (negDist n q).varOp (fun k => if k ∈ star u then (1 : ℝ) else 0)
        + (negDist n q).varOp
          (fun k => if k ∈ star u then (0 : ℝ) else if k ∈ star v then 1 else 0) := by
    rw [hfun]
    exact varOp_add _ _ _
  rw [hsplit, starOp_eq_varOp]
  exact le_add_of_nonneg_right
    (Matrix.nonneg_iff_posSemidef.mpr (FinDist.varOp_posSemidef hrest))

/-! ## The energy calculus

The energy step for the family sum is the public `re_jInner_resolvent_energy_le` of
`ResolventSums.lean`, applied with `H = varOp (lamTwo u (v i))` and `H'' = starOp u`
(domination `starOp_le_varOp_lamTwo`); `resolvent R (starOp u) = starAvg n q R u`.

## Nonnegativity of the error prefix

The per-triple error term of `twoStar_rect_family` carries the numeric prefix
`2 p (2n)(4n) b R⁻²`, which is nonnegative whenever `b` and `R⁻²` are; contractions of the
sup-norm against this prefix preserve the inequality direction. -/

/-- The two-star error prefix is nonnegative. -/
private lemma error_prefix_nonneg {b R : ℝ} (hb0 : 0 ≤ b) (hR : 1 ≤ R) :
    0 ≤ 2 * q.p * (2 * (n : ℝ)) * (4 * (n : ℝ)) * b * (R⁻¹) ^ 2 := by
  have hp : 0 ≤ q.p := q.pos.le
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have h1 : 0 ≤ 2 * q.p := mul_nonneg (by norm_num) hp
  have h2 : 0 ≤ 2 * (n : ℝ) := by positivity
  have h3 : 0 ≤ 4 * (n : ℝ) := by positivity
  have h4 : 0 ≤ (R⁻¹) ^ 2 :=
    pow_nonneg (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one hR).le) 2
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) hb0) h4

/-- The two-star estimate with the full weight system supplied directly: if `lam` and `lam'`
are complementary nonnegative weights whose pointwise sum is `wfull`, the conclusion is
stated with `varOp wfull` instead of `varOp (lam + lam')`. -/
private lemma jNormSq_resolvent_split_le {ι A : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (μ : CondBern ι) (lam lam' wfull : ι → ℝ)
    (hsum : ∀ k, lam k + lam' k = wfull k)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i) {lmax lmax' : ℝ}
    (hlmax : ∑ i, lam i ≤ lmax) (hlmax' : ∑ i, lam' i ≤ lmax')
    (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ} (hb0 : 0 ≤ b)
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hdlam : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hdlam' : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
      ∑ j ∈ Finset.univ.erase i, lam' j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) {R : ℝ} (hR : 0 < R) (htpd : μ.p * d ≤ R)
    (v : JVec μ.dist.Supp A) :
    jNormSq (resolvent R (μ.dist.varOp wfull) * v)
      ≤ 21 * jNormSq (resolvent R (μ.dist.varOp lam) * v)
        + 2 * μ.p * lmax * lmax' * b * (R⁻¹) ^ 2 * μ.dist.infNormSq v := by
  have hw : wfull = (fun k => lam k + lam' k) := funext fun k => (hsum k).symm
  rw [hw]
  exact jNormSq_resolvent_partial_le μ lam lam' hlam hlam' hlmax hlmax' G hb0 hb hdlam hdlam'
    hd0 hR htpd v

/-- **Per-triple two-star bound.** For a rectangle `Cr` containing both vertices `u` and `v`
of a group, the rectangle average at scale `R ≥ 1` is dominated by the two-star average
`F_L = (I + L/R)⁻¹` with `L = varOp (lamTwo u v)`, up to the exceptional error. -/
private lemma twoStar_rect_family {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) {u v : Vert n} {Cr : Rect (Fin n) (Fin n)}
    (hu : u ∈ rectVerts Cr) (hv : v ∈ rectVerts Cr)
    (g : JVec (negDist n q).Supp A) :
    jNormSq (rectAvg n q R Cr * g)
      ≤ 21 * jNormSq (resolvent R ((negDist n q).varOp (lamTwo u v)) * g)
        + 2 * q.p * (2 * (n : ℝ)) * (4 * (n : ℝ)) * b * (R⁻¹) ^ 2
          * (negDist n q).infNormSq g := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlamnn : ∀ k, 0 ≤ lamTwo u v k := fun k => (lamTwo_nonneg_le_one u v k).1
  have hlam'nn : ∀ k, 0 ≤ hC Cr k - lamTwo u v k := fun k =>
    sub_nonneg.mpr (lamTwo_le_hC hu hv k)
  have hlmax : ∑ k, lamTwo u v k ≤ 2 * (n : ℝ) := sum_lamTwo_le u v
  have hlmax' : ∑ k, (hC Cr k - lamTwo u v k) ≤ 4 * (n : ℝ) := by
    rw [Finset.sum_sub_distrib, sum_hC]
    have hnn : 0 ≤ ∑ k, lamTwo u v k := Finset.sum_nonneg fun k _ => hlamnn k
    linarith
  have hIlam : ∀ x : (negCB n q).dist.Supp, maxDegIn x.1 ≤ dThr n q → ∀ m,
      ∑ k ∈ Finset.univ.erase m, lamTwo u v k
        * (if (negCB n q).Interact m k x.1 then 1 else 0)
        ≤ 6 * ((dThr n q : ℝ) ^ 2) := fun x hx m =>
    sum_weighted_interact_le hx (fun k => (lamTwo_nonneg_le_one u v k).2.trans (by norm_num)) m
  have hIlam' : ∀ x : (negCB n q).dist.Supp, maxDegIn x.1 ≤ dThr n q → ∀ m,
      ∑ k ∈ Finset.univ.erase m, (hC Cr k - lamTwo u v k)
        * (if (negCB n q).Interact m k x.1 then 1 else 0)
        ≤ 6 * ((dThr n q : ℝ) ^ 2) := fun x hx m =>
    sum_weighted_interact_le hx (fun k => by
      have h2 := hC_le_two Cr k
      have h0 := (lamTwo_nonneg_le_one u v k).1
      linarith) m
  have hpdR : (negCB n q).p * (6 * ((dThr n q : ℝ) ^ 2)) ≤ R := by
    have h6 := six_mul_p_mul_dThr_sq_le h1 h2
    have hring : (negCB n q).p * (6 * ((dThr n q : ℝ) ^ 2))
        = 6 * q.p * ((dThr n q : ℝ) ^ 2) := by
      change q.p * (6 * ((dThr n q : ℝ) ^ 2)) = 6 * q.p * ((dThr n q : ℝ) ^ 2)
      ring
    rw [hring]
    linarith
  have hunf : rectAvg n q R Cr = resolvent R ((negDist n q).varOp (hC Cr)) := rfl
  rw [hunf]
  exact jNormSq_resolvent_split_le (negCB n q) (lamTwo u v) (fun k => hC Cr k - lamTwo u v k)
    (hC Cr) (fun k => by ring) hlamnn hlam'nn hlmax hlmax'
    (fun x => maxDegIn x ≤ dThr n q) hb0 hbg hIlam hIlam' (by positivity) hR0 hpdR g

/-! ## The per-group bound -/

/-- The two-star weight is one on the star of the second vertex. -/
private lemma lamTwo_of_mem_star {u v : Vert n} {j : Fin n × Fin n} (hj : j ∈ star v) :
    lamTwo u v j = 1 := by
  unfold lamTwo
  rw [ite_eq_left (Or.inr hj)]

/-- **Per-group bound.** For a group of second slots `S` contained in the star of `vi`, with
rectangles `C j` containing both `u` and `vi`, the grouped sum of rectangle-average norms of
the conditioned vector `Dⱼ g` is at most `168 R` times the star-average energy of `u` at `g`,
plus two error terms: the first resolvent sum error at the two-star weight system
`lamTwo u vi`, and the per-triple two-star errors contracted by `‖Dⱼ g‖∞² ≤ 4‖g‖∞²` and
`#S ≤ n`. -/
private lemma family_group_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) {u vi : Vert n} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ star vi) {C : (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hCfam : ∀ j ∈ S, u ∈ rectVerts (C j) ∧ vi ∈ rectVerts (C j))
    (g : JVec (negDist n q).Supp A) :
    ∑ j ∈ S, jNormSq (rectAvg n q R (C j) * ((negDist n q).condDiff j * g))
      ≤ 168 * R * (jInner g (starAvg n q R u * g)).re
        + 672 * q.p ^ 2 * (18 * (dThr n q : ℝ) ^ 2 + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b
          * (negDist n q).infNormSq g
        + 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b * (negDist n q).infNormSq g := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlamnn : ∀ k, 0 ≤ lamTwo u vi k := fun k => (lamTwo_nonneg_le_one u vi k).1
  -- the energy of the two-star resolvent, dominated by the star average of `u`
  have henergy : (jInner (resolvent R ((negDist n q).varOp (lamTwo u vi)) * g)
        ((negDist n q).varOp (lamTwo u vi)
          * (resolvent R ((negDist n q).varOp (lamTwo u vi)) * g))).re
      ≤ R * (jInner g (starAvg n q R u * g)).re :=
    re_jInner_resolvent_energy_le hR0 (FinDist.varOp_posSemidef hlamnn)
      (Matrix.nonneg_iff_posSemidef.mp ((negCB n q).blockOp_nonneg (star u)))
      (starOp_le_varOp_lamTwo u vi) g
  -- the first resolvent sum at the two-star weight system
  have hIlam : ∀ x : (negCB n q).dist.Supp, maxDegIn x.1 ≤ dThr n q → ∀ m,
      ∑ k ∈ Finset.univ.erase m, lamTwo u vi k
        * (if (negCB n q).Interact m k x.1 then 1 else 0)
        ≤ 6 * ((dThr n q : ℝ) ^ 2) := fun x hx m =>
    sum_weighted_interact_le hx (fun k => (lamTwo_nonneg_le_one u vi k).2.trans (by norm_num)) m
  have htpd : (negCB n q).p * (6 * ((dThr n q : ℝ) ^ 2)) ≤ 1 := by
    have h6 := six_mul_p_mul_dThr_sq_le h1 h2
    have hring : (negCB n q).p * (6 * ((dThr n q : ℝ) ^ 2))
        = 6 * q.p * ((dThr n q : ℝ) ^ 2) := by
      change q.p * (6 * ((dThr n q : ℝ) ^ 2)) = 6 * q.p * ((dThr n q : ℝ) ^ 2)
      ring
    rw [hring]
    linarith
  have hfirst0 := sum_jNormSq_resolvent_condDiff_le (negCB n q) (lamTwo u vi) hlamnn
    (sum_lamTwo_le u vi) (fun x => maxDegIn x ≤ dThr n q) hbg hIlam
    (by positivity) hR htpd g
  have hfirst' : ∑ j, lamTwo u vi j
      * jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
        * ((negDist n q).condDiff j * g))
      ≤ 8 * (R * (jInner g (starAvg n q R u * g)).re)
        + 8 * q.p ^ 2 * (3 * (6 * ((dThr n q : ℝ) ^ 2)) + 2 * (n : ℝ))
          * (2 * (n : ℝ)) ^ 2 * b * (negDist n q).infNormSq g := by
    have h8 : 8 * (jInner (resolvent R ((negDist n q).varOp (lamTwo u vi)) * g)
          ((negDist n q).varOp (lamTwo u vi)
            * (resolvent R ((negDist n q).varOp (lamTwo u vi)) * g))).re
        ≤ 8 * (R * (jInner g (starAvg n q R u * g)).re) :=
      mul_le_mul_of_nonneg_left henergy (by norm_num)
    have hraw : ∑ j, lamTwo u vi j
        * jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
          * ((negDist n q).condDiff j * g))
      ≤ 8 * (jInner (resolvent R ((negDist n q).varOp (lamTwo u vi)) * g)
            ((negDist n q).varOp (lamTwo u vi)
              * (resolvent R ((negDist n q).varOp (lamTwo u vi)) * g))).re
        + 8 * q.p ^ 2 * (3 * (6 * ((dThr n q : ℝ) ^ 2)) + 2 * (n : ℝ))
          * (2 * (n : ℝ)) ^ 2 * b * (negDist n q).infNormSq g := hfirst0
    linarith
  -- the per-triple two-star bound, with the sup-norm contracted
  have hpt : ∀ j ∈ S, jNormSq (rectAvg n q R (C j) * ((negDist n q).condDiff j * g))
      ≤ 21 * jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
          * ((negDist n q).condDiff j * g))
        + 64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2 * (negDist n q).infNormSq g := by
    intro j hj
    have h2s := twoStar_rect_family hb0 hbg h1 h2 hR (hCfam j hj).1 (hCfam j hj).2
      ((negDist n q).condDiff j * g)
    have hinf := (negDist n q).infNormSq_condDiff_mul_le j g
    have hnn := error_prefix_nonneg (n := n) (q := q) hb0 hR
    have hE : 2 * q.p * (2 * (n : ℝ)) * (4 * (n : ℝ)) * b * (R⁻¹) ^ 2
        * (negDist n q).infNormSq ((negDist n q).condDiff j * g)
      ≤ 64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2 * (negDist n q).infNormSq g := by
      have h4 := mul_le_mul_of_nonneg_left hinf hnn
      rwa [show 2 * q.p * (2 * (n : ℝ)) * (4 * (n : ℝ)) * b * (R⁻¹) ^ 2
        * (4 * (negDist n q).infNormSq g)
        = 64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2 * (negDist n q).infNormSq g from by ring] at h4
    linarith
  -- sum the per-triple bounds over the group
  have hsumA : ∑ j ∈ S, jNormSq (rectAvg n q R (C j) * ((negDist n q).condDiff j * g))
      ≤ 21 * ∑ j ∈ S, jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
          * ((negDist n q).condDiff j * g))
        + 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b * (negDist n q).infNormSq g := by
    have hsumL : ∑ j ∈ S, jNormSq (rectAvg n q R (C j) * ((negDist n q).condDiff j * g))
      ≤ ∑ j ∈ S, (21 * jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
            * ((negDist n q).condDiff j * g)))
        + ∑ j ∈ S, (64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2
          * (negDist n q).infNormSq g) := by
      have hcomb := Finset.sum_le_sum (f := fun j => jNormSq (rectAvg n q R (C j)
        * ((negDist n q).condDiff j * g))) (g := fun j => 21 * jNormSq
        (resolvent R ((negDist n q).varOp (lamTwo u vi))
          * ((negDist n q).condDiff j * g))
        + 64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2 * (negDist n q).infNormSq g)
        (fun j hj => hpt j hj)
      rwa [Finset.sum_add_distrib] at hcomb
    have hmul21 : ∑ j ∈ S, (21 * jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
          * ((negDist n q).condDiff j * g)))
      = 21 * ∑ j ∈ S, jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
          * ((negDist n q).condDiff j * g)) := (Finset.mul_sum S _ 21).symm
    have hsum3 : ∑ j ∈ S, (64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2
        * (negDist n q).infNormSq g)
      = 64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2 * (negDist n q).infNormSq g
        * (S.card : ℝ) := by
      simp [Finset.sum_const, mul_comm]
    have hcard : (S.card : ℝ) ≤ (n : ℝ) := by
      have hc : S.card ≤ (star vi).card := Finset.card_le_card hS
      rw [card_star] at hc
      exact_mod_cast hc
    have hnnM : 0 ≤ 64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2
        * (negDist n q).infNormSq g := by
      have hp : 0 ≤ q.p := q.pos.le
      have hY : 0 ≤ (negDist n q).infNormSq g := (negDist n q).infNormSq_nonneg g
      have hR2 : 0 ≤ (R⁻¹) ^ 2 := pow_nonneg (inv_nonneg.mpr hR0.le) 2
      have hc1 : 0 ≤ 64 * q.p := mul_nonneg (by norm_num) hp
      have hc2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc1 hc2) hb0) hR2) hY
    have hmul : 64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2 * (negDist n q).infNormSq g
        * (S.card : ℝ)
      ≤ 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b * (negDist n q).infNormSq g := by
      have h5 := mul_le_mul_of_nonneg_left hcard hnnM
      rwa [show 64 * q.p * (n : ℝ) ^ 2 * b * (R⁻¹) ^ 2 * (negDist n q).infNormSq g
        * (n : ℝ) = 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b * (negDist n q).infNormSq g
        from by ring] at h5
    linarith
  -- domination of the group sum by the weighted sum
  have hdom : ∑ j ∈ S, jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
      * ((negDist n q).condDiff j * g))
    ≤ ∑ j, lamTwo u vi j
      * jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
        * ((negDist n q).condDiff j * g)) := by
    calc ∑ j ∈ S, jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
          * ((negDist n q).condDiff j * g))
        = ∑ j ∈ S, lamTwo u vi j
          * jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
            * ((negDist n q).condDiff j * g)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [lamTwo_of_mem_star (hS hj), one_mul]
      _ ≤ ∑ j, lamTwo u vi j
          * jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
            * ((negDist n q).condDiff j * g)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ =>
            mul_nonneg (hlamnn j) (jNormSq_nonneg _))
  -- scale the weighted-sum bound by 21
  have h21 : 21 * ∑ j ∈ S, jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
        * ((negDist n q).condDiff j * g))
      ≤ 168 * R * (jInner g (starAvg n q R u * g)).re
        + 672 * q.p ^ 2 * (18 * (dThr n q : ℝ) ^ 2 + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b
          * (negDist n q).infNormSq g := by
    have hd : 21 * ∑ j ∈ S, jNormSq (resolvent R ((negDist n q).varOp (lamTwo u vi))
        * ((negDist n q).condDiff j * g))
      ≤ 21 * (8 * (R * (jInner g (starAvg n q R u * g)).re)
          + 8 * q.p ^ 2 * (3 * (6 * ((dThr n q : ℝ) ^ 2)) + 2 * (n : ℝ))
            * (2 * (n : ℝ)) ^ 2 * b * (negDist n q).infNormSq g) :=
      mul_le_mul_of_nonneg_left (hdom.trans hfirst') (by norm_num)
    have hring : 21 * (8 * (R * (jInner g (starAvg n q R u * g)).re)
          + 8 * q.p ^ 2 * (3 * (6 * ((dThr n q : ℝ) ^ 2)) + 2 * (n : ℝ))
            * (2 * (n : ℝ)) ^ 2 * b * (negDist n q).infNormSq g)
      = 168 * R * (jInner g (starAvg n q R u * g)).re
        + 672 * q.p ^ 2 * (18 * (dThr n q : ℝ) ^ 2 + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b
          * (negDist n q).infNormSq g := by ring
    rwa [hring] at hd
  exact hsumA.trans (add_le_add h21 (le_refl _))

/-! ## The energy sum over first slots -/

/-- **Energy sum over the first slots.** For a set `B` of first slots contained in the star of
`u`, the sum of the star-average energies of the conditioned vectors `Dᵢ f` is at most the
second resolvent sum bound for the star weight system: `7 R ‖f‖²` plus the exceptional
error at `w_max = n`, `d = 3D²`. -/
lemma sum_family_energy_le {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) {u : Vert n} {B : Finset (Fin n × Fin n)}
    (hB : B ⊆ star u)
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, (jInner ((negDist n q).condDiff i * f)
        (starAvg n q R u * ((negDist n q).condDiff i * f))).re
      ≤ 7 * R * jNormSq f
        + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 2 * b
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set w : Fin n × Fin n → ℝ := fun k => if k ∈ star u then (1 : ℝ) else 0 with hwdef
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    by_cases hj : j ∈ star u <;> simp [hwdef, hj]
  have hw1 : ∀ j, w j ≤ 1 := by
    intro j
    by_cases hj : j ∈ star u <;> simp [hwdef, hj]
  have hW : ∑ j, w j ≤ (n : ℝ) := le_of_eq (sum_indicator_star u)
  have hstar : starAvg n q R u = resolvent R ((negDist n q).varOp w) := by
    rw [starAvg, starOp_eq_varOp, hwdef]
  have hPSD : ((negDist n q).varOp w).PosSemidef := FinDist.varOp_posSemidef hw
  have hFpos : 0 ≤ resolvent R ((negDist n q).varOp w) :=
    Matrix.nonneg_iff_posSemidef.mpr (resolvent_posDef hR0 hPSD).posSemidef
  rw [hstar]
  -- extend the sum to the full star, using nonnegativity of each quadratic form
  have hnn : ∀ i, 0 ≤ (jInner ((negDist n q).condDiff i * f)
      (resolvent R ((negDist n q).varOp w) * ((negDist n q).condDiff i * f))).re :=
    fun i => jInner_nonneg_of_nonneg hFpos _
  have hext : ∑ i ∈ B, (jInner ((negDist n q).condDiff i * f)
      (resolvent R ((negDist n q).varOp w) * ((negDist n q).condDiff i * f))).re
      ≤ ∑ i ∈ star u, (jInner ((negDist n q).condDiff i * f)
      (resolvent R ((negDist n q).varOp w) * ((negDist n q).condDiff i * f))).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hB fun i _ _ => hnn i
  -- rewrite the star sum as the weighted full sum
  have hconv : ∑ i ∈ star u, (jInner ((negDist n q).condDiff i * f)
      (resolvent R ((negDist n q).varOp w) * ((negDist n q).condDiff i * f))).re
      = ∑ i, w i * (jInner ((negDist n q).condDiff i * f)
      (resolvent R ((negDist n q).varOp w) * ((negDist n q).condDiff i * f))).re := by
    have hfil : ∑ i ∈ star u, (jInner ((negDist n q).condDiff i * f)
        (resolvent R ((negDist n q).varOp w) * ((negDist n q).condDiff i * f))).re
        = ∑ i ∈ Finset.univ.filter (fun k => k ∈ star u), (jInner
          ((negDist n q).condDiff i * f)
          (resolvent R ((negDist n q).varOp w) * ((negDist n q).condDiff i * f))).re := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ star u <;> simp [hwdef, hi]
  rw [hconv] at hext
  -- the second resolvent sum at the star weight system
  have hIlam : ∀ x : (negCB n q).dist.Supp, maxDegIn x.1 ≤ dThr n q → ∀ m,
      ∑ k ∈ Finset.univ.erase m, w k * (if (negCB n q).Interact m k x.1 then 1 else 0)
        ≤ 3 * ((dThr n q : ℝ) ^ 2) := fun x hx m => sum_weight_le_one_interact_le hx hw1 m
  have htpd : (negCB n q).p * (3 * ((dThr n q : ℝ) ^ 2)) ≤ 1 := by
    have hq := p_mul_dThr_sq_le h1 h2
    change q.p * (3 * ((dThr n q : ℝ) ^ 2)) ≤ 1
    nlinarith [q.pos.le]
  have hres2 := sum_re_jInner_condDiff_resolvent_le (negCB n q) w hw hW
    (fun x => maxDegIn x ≤ dThr n q) hbg hIlam (by positivity) hR htpd f
  rw [show (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
      * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f)
    = 7 * R * jNormSq f + 6 * q.p ^ 2 * (3 * (3 * ((dThr n q : ℝ) ^ 2)) + (n : ℝ))
      * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f from by ring]
  exact hext.trans hres2

/-! ## The error sums over first slots -/

/-- **Error sums over the first slots.** Summed over at most `n` first slots, the two
exceptional error terms of the per-group bound `family_group_le`, contracted by
`‖Dᵢ f‖∞² ≤ 4‖f‖∞²`, are at most `2688 p²(18D²+2n)n³b‖f‖∞² + 256 p n⁴ b‖f‖∞²` (using
`R ≥ 1` so that `R⁻² ≤ 1`). -/
private lemma sum_family_err_le {b R : ℝ} (hb0 : 0 ≤ b) (hR : 1 ≤ R)
    {B : Finset (Fin n × Fin n)} (hBcard : (B.card : ℝ) ≤ (n : ℝ))
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, (672 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b
        * (negDist n q).infNormSq ((negDist n q).condDiff i * f)
      + 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b
        * (negDist n q).infNormSq ((negDist n q).condDiff i * f))
      ≤ 2688 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 3 * b
          * (negDist n q).infNormSq f
        + 256 * q.p * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hD20 : (0 : ℝ) ≤ ((dThr n q : ℝ) ^ 2) := sq_nonneg _
  have hN0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hX := (negDist n q).infNormSq_nonneg f
  -- the sup-norm contraction summed over the first slots
  have hsumX : ∑ i ∈ B, (negDist n q).infNormSq ((negDist n q).condDiff i * f)
      ≤ 4 * (negDist n q).infNormSq f * (n : ℝ) := by
    calc ∑ i ∈ B, (negDist n q).infNormSq ((negDist n q).condDiff i * f)
        ≤ ∑ i ∈ B, 4 * (negDist n q).infNormSq f :=
          Finset.sum_le_sum fun i _ => (negDist n q).infNormSq_condDiff_mul_le i f
      _ = 4 * (negDist n q).infNormSq f * (B.card : ℝ) := by
          simp [Finset.sum_const, mul_comm]
      _ ≤ 4 * (negDist n q).infNormSq f * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hBcard (by positivity)
  -- nonnegativity of the two constant prefixes
  have hAnn : 0 ≤ 672 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 2
      * b := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (by linarith)) (sq_nonneg _)) hb0
  have hCnn : 0 ≤ 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) q.pos.le)
      (pow_nonneg hN0 3)) (pow_nonneg (inv_nonneg.mpr hR0.le) 2)) hb0
  -- the inverse-square contraction
  have hRinv1 : R⁻¹ ≤ 1 := by
    have h1 : R⁻¹ * 1 ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hR (inv_pos.mpr hR0).le
    rwa [mul_one, inv_mul_cancel₀ hR0.ne'] at h1
  have hinv2 : (R⁻¹) ^ 2 ≤ 1 := by
    have h1 : (R⁻¹) ^ 2 ≤ (R⁻¹) * 1 :=
      calc (R⁻¹) ^ 2 = (R⁻¹) * (R⁻¹) := by ring
        _ ≤ (R⁻¹) * 1 := mul_le_mul_of_nonneg_left hRinv1 (inv_nonneg.mpr hR0.le)
    rw [mul_one] at h1
    linarith
  rw [Finset.sum_add_distrib]
  -- the first error sum
  have h1 : ∑ i ∈ B, (672 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 2
      * b * (negDist n q).infNormSq ((negDist n q).condDiff i * f))
      = 672 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b
        * ∑ i ∈ B, (negDist n q).infNormSq ((negDist n q).condDiff i * f) :=
    (Finset.mul_sum B (fun i => (negDist n q).infNormSq ((negDist n q).condDiff i * f))
      (672 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b)).symm
  have h1' : 672 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b
      * ∑ i ∈ B, (negDist n q).infNormSq ((negDist n q).condDiff i * f)
      ≤ 2688 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 3 * b
        * (negDist n q).infNormSq f := by
    have hmul := mul_le_mul_of_nonneg_left hsumX hAnn
    have hring : 672 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b
        * (4 * (negDist n q).infNormSq f * (n : ℝ))
      = 2688 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 3 * b
        * (negDist n q).infNormSq f := by ring
    rwa [hring] at hmul
  -- the second error sum
  have h2 : ∑ i ∈ B, (64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b
      * (negDist n q).infNormSq ((negDist n q).condDiff i * f))
      = 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b
        * ∑ i ∈ B, (negDist n q).infNormSq ((negDist n q).condDiff i * f) :=
    (Finset.mul_sum B (fun i => (negDist n q).infNormSq ((negDist n q).condDiff i * f))
      (64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b)).symm
  have h2' : 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b
      * ∑ i ∈ B, (negDist n q).infNormSq ((negDist n q).condDiff i * f)
      ≤ 256 * q.p * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by
    have hmul := mul_le_mul_of_nonneg_left hsumX hCnn
    have hring : 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b
        * (4 * (negDist n q).infNormSq f * (n : ℝ))
      = (R⁻¹) ^ 2 * (256 * q.p * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f) := by ring
    rw [hring] at hmul
    have hnn2 : 0 ≤ 256 * q.p * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) q.pos.le)
        (pow_nonneg hN0 4)) hb0) hX
    exact hmul.trans (mul_le_of_le_one_left hnn2 hinv2)
  rw [h1, h2]
  linarith

/-! ## The second-difference family sum -/

/-- **Second-difference family sum** (manuscript §6, Lemma lem:before, equation eq:before2, in
the resolvent formulation of `RESOLVENT.md` §2). For an admissible family given in grouped
form — first slots `B` contained in the star of `u`, second slots `S i` contained in the star
of `v i`, and every rectangle `C i j` containing both `u` and `v i` — the sum of the
smoothed second differences obeys

`∑_{i ∈ B} ∑_{j ∈ S i} ‖F_{C(i,j)} D_j D_i f‖² ≤ 1176 R² ‖f‖² + (57456 R p² (D² + n) n³
+ 256 p n⁴) b ‖f‖∞²`,

where `F_C = rectAvg n q R C`, `D = dThr n q`, and `b` bounds the failure probability of the
threshold-degree event. Proof: per first slot, `family_group_le` with `g = Dᵢ f`; the energy
part is summed by `sum_family_energy_le` (the second resolvent sum at the star of `u`), the
error parts by `sum_family_err_le`. -/
theorem sum_jNormSq_rectAvg_secondDiff_family_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
        * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
      ≤ 1176 * R ^ 2 * jNormSq f
        + (57456 * R * q.p ^ 2 * ((dThr n q : ℝ) ^ 2 + (n : ℝ)) * (n : ℝ) ^ 3
            + 256 * q.p * (n : ℝ) ^ 4) * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have h168 : 0 ≤ 168 * R := mul_nonneg (by norm_num) hR0.le
  have hBcard : (B.card : ℝ) ≤ (n : ℝ) := by
    have hc : B.card ≤ (star u).card := Finset.card_le_card hB
    rw [card_star] at hc
    exact_mod_cast hc
  -- per first slot: the per-group bound at `g = Dᵢ f`
  have hper : ∀ i ∈ B, ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
      * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
      ≤ 168 * R * (jInner ((negDist n q).condDiff i * f)
          (starAvg n q R u * ((negDist n q).condDiff i * f))).re
        + (672 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b
          * (negDist n q).infNormSq ((negDist n q).condDiff i * f)
          + 64 * q.p * (n : ℝ) ^ 3 * (R⁻¹) ^ 2 * b
            * (negDist n q).infNormSq ((negDist n q).condDiff i * f)) := by
    intro i hi
    have h := family_group_le hb0 hbg h1 h2 hR (hfam i hi).1 (hfam i hi).2
      ((negDist n q).condDiff i * f)
    rw [add_assoc] at h
    exact h
  -- sum over the first slots and pull the energy constant out
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib] at hsum
  have hEpull : ∑ i ∈ B, (168 * R * (jInner ((negDist n q).condDiff i * f)
      (starAvg n q R u * ((negDist n q).condDiff i * f))).re)
      = 168 * R * ∑ i ∈ B, (jInner ((negDist n q).condDiff i * f)
      (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
    (Finset.mul_sum B (fun i => (jInner ((negDist n q).condDiff i * f)
      (starAvg n q R u * ((negDist n q).condDiff i * f))).re) (168 * R)).symm
  rw [hEpull] at hsum
  -- the energy part, via the second resolvent sum at the star of `u`
  have hE := sum_family_energy_le hbg h1 h2 hR hB f
  have hE' : 168 * R * ∑ i ∈ B, (jInner ((negDist n q).condDiff i * f)
      (starAvg n q R u * ((negDist n q).condDiff i * f))).re
      ≤ 1176 * R ^ 2 * jNormSq f
        + 1008 * R * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 2 * b
          * (negDist n q).infNormSq f := by
    have hmul := mul_le_mul_of_nonneg_left hE h168
    have hring : 168 * R * (7 * R * jNormSq f
        + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 2 * b
          * (negDist n q).infNormSq f)
      = 1176 * R ^ 2 * jNormSq f
        + 1008 * R * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 2 * b
          * (negDist n q).infNormSq f := by ring
    rwa [hring] at hmul
  -- the error part
  have herr := sum_family_err_le hb0 hR hBcard f
  have hfinal := hsum.trans (add_le_add hE' herr)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- `n = 0`: the family is empty and the right side is nonnegative
    have hBE : B = ∅ := by
      have hc : B.card ≤ (star u).card := Finset.card_le_card hB
      rw [card_star] at hc
      have h0 : B.card ≤ 0 := by omega
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    rw [hBE, Finset.sum_empty]
    refine add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg R))
      (jNormSq_nonneg f)) ?_
    have hp := q.pos.le
    have hD2 : (0 : ℝ) ≤ ((dThr n q : ℝ) ^ 2) := sq_nonneg _
    have hN0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hinn : 0 ≤ 57456 * R * q.p ^ 2 * (((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
        + 256 * q.p * (n : ℝ) ^ 4 := by
      refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) hR0.le) (sq_nonneg _)) (by linarith))
        (pow_nonneg hN0 3))
        (mul_nonneg (mul_nonneg (by norm_num) hp) (pow_nonneg hN0 4))
    exact mul_nonneg (mul_nonneg hinn hb0) ((negDist n q).infNormSq_nonneg f)
  · -- `1 ≤ n`: the constant comparison
    have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hRNm : 0 ≤ R * (n : ℝ) - R := by
      have h1 : R * (n : ℝ) - R = R * ((n : ℝ) - 1) := by ring
      rw [h1]
      exact mul_nonneg hR0.le (by linarith)
    have hNRm : 0 ≤ (n : ℝ) * (R - 1) := mul_nonneg hN0 (by linarith)
    have hRN0 : 0 ≤ R * (n : ℝ) := mul_nonneg hR0.le hN0
    have hbr1 : 0 ≤ 57456 * R * (n : ℝ) - 9072 * R - 48384 * (n : ℝ) := by
      have h1 : 57456 * R * (n : ℝ) - 9072 * R - 48384 * (n : ℝ)
          = 9072 * (R * (n : ℝ) - R) + 48384 * ((n : ℝ) * (R - 1)) := by ring
      rw [h1]
      exact add_nonneg (mul_nonneg (by norm_num) hRNm) (mul_nonneg (by norm_num) hNRm)
    have hbr2 : 0 ≤ 57456 * R * (n : ℝ) - 1008 * R - 5376 * (n : ℝ) := by
      have h1 : 57456 * R * (n : ℝ) - 1008 * R - 5376 * (n : ℝ)
          = 1008 * (R * (n : ℝ) - R) + 5376 * ((n : ℝ) * (R - 1))
            + 51072 * (R * (n : ℝ)) := by ring
      rw [h1]
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hRNm)
        (mul_nonneg (by norm_num) hNRm)) (mul_nonneg (by norm_num) hRN0)
    have hX : 0 ≤ (negDist n q).infNormSq f := (negDist n q).infNormSq_nonneg f
    have hc1 : 0 ≤ q.p ^ 2 * ((dThr n q : ℝ) ^ 2) * (n : ℝ) ^ 2
        * (57456 * R * (n : ℝ) - 9072 * R - 48384 * (n : ℝ)) * b
        * (negDist n q).infNormSq f :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (sq_nonneg _)) (sq_nonneg _)) hbr1) hb0) hX
    have hc2 : 0 ≤ q.p ^ 2 * (n : ℝ) ^ 3 * (57456 * R * (n : ℝ) - 1008 * R - 5376 * (n : ℝ))
        * b * (negDist n q).infNormSq f :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (pow_nonneg hN0 3)) hbr2) hb0) hX
    have hring2 : (57456 * R * q.p ^ 2 * (((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
        + 256 * q.p * (n : ℝ) ^ 4) * b * (negDist n q).infNormSq f
        = (1008 * R * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 2 * b
            * (negDist n q).infNormSq f)
          + (2688 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 3 * b
            * (negDist n q).infNormSq f)
          + (256 * q.p * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f)
          + (q.p ^ 2 * ((dThr n q : ℝ) ^ 2) * (n : ℝ) ^ 2
            * (57456 * R * (n : ℝ) - 9072 * R - 48384 * (n : ℝ)) * b
            * (negDist n q).infNormSq f)
          + (q.p ^ 2 * (n : ℝ) ^ 3 * (57456 * R * (n : ℝ) - 1008 * R - 5376 * (n : ℝ))
            * b * (negDist n q).infNormSq f) := by ring
    linarith

/-- **First-difference family sum** (manuscript §6, Lemma lem:before, equation eq:before1, in
the resolvent formulation). Under the hypotheses of the second-difference family sum, for the
same admissible family in grouped form,

`∑_{i ∈ B} ∑_{j ∈ S i} (‖F_{C(i,j)} Dᵢ f‖² + ‖F_{C(i,j)} Dⱼ f‖²) ≤ 14 n R ‖f‖²
+ 12 p² (9D² + n) n³ b ‖f‖∞²`.

Proof: for the first term, the order lemma `jNormSq_rectAvg_condDiff_le` bounds each smoothed
first difference by the star energy `⟨Dᵢ f, F_u Dᵢ f⟩` (independent of `j`), so the inner sum
is at most `n` times it, and `sum_family_energy_le` sums the energies. For the second term,
the same order lemma at the vertex `v i` and `sum_family_energy_le` at the star of `v i` bound
each group, and there are at most `n` groups. -/
theorem sum_jNormSq_rectAvg_firstDiff_family_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, (jNormSq (rectAvg n q R (C i j)
        * ((negDist n q).condDiff i * f))
      + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f)))
      ≤ 14 * (n : ℝ) * R * jNormSq f
        + 12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hN0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hD20 : (0 : ℝ) ≤ ((dThr n q : ℝ) ^ 2) := sq_nonneg _
  have hX : 0 ≤ (negDist n q).infNormSq f := (negDist n q).infNormSq_nonneg f
  have hBcard : (B.card : ℝ) ≤ (n : ℝ) := by
    have hc : B.card ≤ (star u).card := Finset.card_le_card hB
    rw [card_star] at hc
    exact_mod_cast hc
  -- the first term: order lemma at `u`, then the energy sum
  have hfirst : ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
      * ((negDist n q).condDiff i * f))
      ≤ (n : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
          * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) := by
    have hper : ∀ i ∈ B, ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
        * ((negDist n q).condDiff i * f))
        ≤ (n : ℝ) * (jInner ((negDist n q).condDiff i * f)
          (starAvg n q R u * ((negDist n q).condDiff i * f))).re := by
      intro i hi
      have hcard : ((S i).card : ℝ) ≤ (n : ℝ) := by
        have hc : (S i).card ≤ (star (v i)).card := Finset.card_le_card (hfam i hi).1
        rw [card_star] at hc
        exact_mod_cast hc
      have hEnn : 0 ≤ (jInner ((negDist n q).condDiff i * f)
          (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
        jInner_starAvg_nonneg hR0 u ((negDist n q).condDiff i * f)
      calc ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
            * ((negDist n q).condDiff i * f))
          ≤ ∑ j ∈ S i, (jInner ((negDist n q).condDiff i * f)
              (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
            Finset.sum_le_sum fun j hj => jNormSq_rectAvg_condDiff_le hR0 (C i j)
              ((hfam i hi).2 j hj).1 i f
        _ = ((S i).card : ℝ) * (jInner ((negDist n q).condDiff i * f)
              (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
            by simp [Finset.sum_const]
        _ ≤ (n : ℝ) * (jInner ((negDist n q).condDiff i * f)
              (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
            mul_le_mul_of_nonneg_right hcard hEnn
    calc ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff i * f))
        ≤ ∑ i ∈ B, ((n : ℝ) * (jInner ((negDist n q).condDiff i * f)
            (starAvg n q R u * ((negDist n q).condDiff i * f))).re) :=
          Finset.sum_le_sum hper
      _ = (n : ℝ) * ∑ i ∈ B, (jInner ((negDist n q).condDiff i * f)
            (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
          (Finset.mul_sum B (fun i => (jInner ((negDist n q).condDiff i * f)
            (starAvg n q R u * ((negDist n q).condDiff i * f))).re) (n : ℝ)).symm
      _ ≤ (n : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
            * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) :=
          mul_le_mul_of_nonneg_left (sum_family_energy_le hbg h1 h2 hR hB f) hN0
  -- the second term: order lemma at `v i`, then the energy sum per group
  have hsecond : ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
      * ((negDist n q).condDiff j * f))
      ≤ (n : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
          * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) := by
    have hper : ∀ i ∈ B, ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
        * ((negDist n q).condDiff j * f))
        ≤ 7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
          * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f := by
      intro i hi
      calc ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
            * ((negDist n q).condDiff j * f))
          ≤ ∑ j ∈ S i, (jInner ((negDist n q).condDiff j * f)
              (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re :=
            Finset.sum_le_sum fun j hj => jNormSq_rectAvg_condDiff_le hR0 (C i j)
              ((hfam i hi).2 j hj).2 j f
        _ ≤ ∑ j ∈ star (v i), (jInner ((negDist n q).condDiff j * f)
              (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re :=
            Finset.sum_le_sum_of_subset_of_nonneg (hfam i hi).1
              fun j _ _ => jInner_starAvg_nonneg hR0 (v i)
                ((negDist n q).condDiff j * f)
        _ ≤ 7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
              * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f :=
            sum_family_energy_le hbg h1 h2 hR (subset_rfl) f
    have hcardnn : 0 ≤ 7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
        * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f := by
      refine add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0.le)
        (jNormSq_nonneg f))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (sq_nonneg _)) (by linarith)) (sq_nonneg _)) hb0) hX)
    calc ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff j * f))
        ≤ ∑ i ∈ B, (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
            * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) :=
          Finset.sum_le_sum hper
      _ = (B.card : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
            * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) := by
            simp [Finset.sum_const]
            ring
      _ ≤ (n : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
            * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) :=
            mul_le_mul_of_nonneg_right hBcard hcardnn
  -- combine the two parts
  simp only [Finset.sum_add_distrib]
  refine (add_le_add hfirst hsecond).trans (le_of_eq ?_)
  ring

end QuantumQueryProblems.FourCycle.Improved
