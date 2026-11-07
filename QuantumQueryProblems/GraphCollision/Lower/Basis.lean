import QuantumQueryProblems.GraphCollision.Lower.Distributions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Block

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The bases indexed by independent sets (Lemma 6.2)

[CGKLPZ26, Section 6.1]. Centring the bits gives the point and line functions

    ξ_u = (x_u − p free_u(x)) / √(p p̄),     η_h = (x_h − r) / √(r r̄)

(`xi`, `eta`), with `p̄ = 1 − p` and `r̄ = 1 − r`. The basis functions are products over two
finite sets of points `S` and lines `T`, normalized by a power of `r̄`:

* negative, for `T ∩ N(S) = ∅` (`NegIdx`): `φ⁻_{S,T} = r̄^{−|N(S)|/2} ξ_S η_T` (`phiNeg`);
* positive, for an incident pair `e = (a, ℓ)`, `S` avoiding the points on `ℓ` and
  `T ∩ (N(a) ∪ N(S)) = ∅` (`PosIdx e`): `φ^{aℓ}_{S,T} = r̄^{−|N(S) \ N(a)|/2} ξ_S η_T`
  (`phiPos`).

**Lemma 6.2:** they are orthonormal for the inner products `E_{µ⁻}[f g]` and `E_{µ_{aℓ}}[f g]`
(`phiNeg_orthonormal`, `phiPos_orthonormal`), and complete: the index sets and the supports are
both independent sets of the same graph (`card_negIdx`, `card_posIdx`).

**The coordinate changes.** Columns of the adversary matrix are indexed by the negative inputs
(`NegSupp F`, the support of `µ⁻`), rows by the positive inputs, as the disjoint union over
incident pairs of the supports of `µ_{aℓ}` (`Σ e, PosSupp e`). The matrices taking basis
coordinates to input coordinates have entries `√µ(x) φ(x)`: `Uneg` and the block-diagonal `Upos`.
Both are orthogonal (`Uneg_transpose_mul`, `Uneg_mul_transpose`, `Upos_transpose_mul`,
`Upos_mul_transpose`). This is how weighted function norms become Euclidean norms of
coordinates (`sum_negMass_mul_sq`).

The hypotheses are `r, p ∈ (0, 1)`; the balance identity is not needed here.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The centred point function** `ξ_u = (x_u − p free_u(x)) / √(p p̄)` [CGKLPZ26, Section 6.1]. -/
def xi (p : ℝ) (x : IncVertex F → Bool) (u : F × F) : ℝ :=
  ((if x (Sum.inl u) = true then 1 else 0) - p * (if IsFree x u then 1 else 0)) /
    √(p * (1 - p))

/-- **The centred line function** `η_h = (x_h − r) / √(r r̄)` [CGKLPZ26, Section 6.1]. -/
def eta (r : ℝ) (x : IncVertex F → Bool) (h : F × F) : ℝ :=
  ((if x (Sum.inr h) = true then 1 else 0) - r) / √(r * (1 - r))

variable (F) in
/-- **The negative basis indices**: pairs `(S, T)` of point and line sets with `T ∩ N(S) = ∅`. -/
abbrev NegIdx : Type := {st : Finset (F × F) × Finset (F × F) // Disjoint st.2 (lineNbhd st.1)}

/-- **The negative basis** `φ⁻_{S,T} = r̄^{−|N(S)|/2} ξ_S η_T` [CGKLPZ26, Section 6.1]. -/
def phiNeg (r p : ℝ) (i : NegIdx F) (x : IncVertex F → Bool) : ℝ :=
  (∏ u ∈ i.1.1, xi p x u) * (∏ h ∈ i.1.2, eta r x h) / √((1 - r) ^ (lineNbhd i.1.1).card)

/-- **The positive basis indices** of `e = (a, ℓ)`: `S` contains no point on `ℓ`, and
`T ∩ (N(a) ∪ N(S)) = ∅`. -/
abbrev PosIdx (e : IncEdge F) : Type :=
  {st : Finset (F × F) × Finset (F × F) //
    Disjoint st.1 (pointsOn e.1.2) ∧ Disjoint st.2 (linesThrough e.1.1 ∪ lineNbhd st.1)}

/-- **The positive basis** `φ^{aℓ}_{S,T} = r̄^{−|N(S) \ N(a)|/2} ξ_S η_T`
[CGKLPZ26, Section 6.1]. -/
def phiPos (r p : ℝ) (e : IncEdge F) (j : PosIdx e) (y : IncVertex F → Bool) : ℝ :=
  (∏ u ∈ j.1.1, xi p y u) * (∏ h ∈ j.1.2, eta r y h) /
    √((1 - r) ^ (lineNbhd j.1.1 \ linesThrough e.1.1).card)

variable (F) in
/-- **The negative inputs**, the support of `µ⁻`: the columns of the adversary matrix. -/
abbrev NegSupp : Type := {x : IncVertex F → Bool // ¬ HasCollision (incGraph F) x}

/-- **The inputs whose only marked edge is `aℓ`**, the support of `µ_{aℓ}`. -/
abbrev PosSupp (e : IncEdge F) : Type := {y : IncVertex F → Bool // IsUniqueEdge e y}

/-- Decidable equality of the positive inputs, stated once so that instance search finds it
inside matrix instances. -/
instance : DecidableEq (Σ e : IncEdge F, PosSupp e) := inferInstance

/-! ## Lemma 6.2 -/

/-! ### Product sums over Bool-valued functions -/

/-- Splitting an input into its point bits `z` and its line bits `w`. -/
private theorem sum_split (f : (IncVertex F → Bool) → ℝ) :
    ∑ x, f x = ∑ w : F × F → Bool, ∑ z : F × F → Bool, f (Sum.elim z w) := by
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) f (fun zw => f (Sum.elim zw.1 zw.2))
    fun x => congrArg f (Sum.elim_comp_inl_inr x).symm, Fintype.sum_prod_type, Finset.sum_comm]

/-- A product of an `if` over a set and over its complement. -/
private theorem prod_ite_mem_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (f g : ι → ℝ) :
    ∏ i, (if i ∈ A then f i else g i) = (∏ i ∈ A, f i) * ∏ i ∈ univ \ A, g i := by
  rw [← Finset.prod_mul_prod_compl A, Finset.compl_eq_univ_sdiff]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => ite_eq_left hi
  · exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.1 hi).2

/-- Two finite sets that differ have an element in exactly one of them. -/
private theorem exists_not_mem_iff {ι : Type*} {S S' : Finset ι} (h : S ≠ S') :
    ∃ u, ¬ (u ∈ S ↔ u ∈ S') := by
  by_contra hc
  push Not at hc
  exact h (Finset.ext hc)

/-! ### The bit-level functions -/

/-- The weight of a point bit, given whether the point is uncovered (`fr`). -/
private def ptW (p : ℝ) (fr : Prop) [Decidable fr] (b : Bool) : ℝ :=
  if fr then bern p b else if b = true then 0 else 1

/-- The centred point function as a function of the bit, given whether the point is
uncovered (`fr`). -/
private def xiB (p : ℝ) (fr : Prop) [Decidable fr] (b : Bool) : ℝ :=
  ((if b = true then 1 else 0) - p * (if fr then 1 else 0)) / √(p * (1 - p))

/-- The centred line function as a function of the bit. -/
private def etaB (r : ℝ) (b : Bool) : ℝ :=
  ((if b = true then 1 else 0) - r) / √(r * (1 - r))

/-- A fixed bit has total weight one. -/
private theorem sum_ite_eq_bool (c : Bool) : ∑ b : Bool, (if b = c then (1 : ℝ) else 0) = 1 := by
  cases c <;> simp

/-- The centred line function has mean zero. -/
private theorem sum_bern_mul_etaB (r : ℝ) : ∑ b, bern r b * etaB r b = 0 := by
  simp only [Fintype.sum_bool, bern, etaB, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The centred line function has second moment one. -/
private theorem sum_bern_mul_etaB_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ b, bern r b * (etaB r b * etaB r b) = 1 := by
  have h1 : 0 < 1 - r := by linarith
  have hs : √(r * (1 - r)) * √(r * (1 - r)) = r * (1 - r) :=
    Real.mul_self_sqrt (mul_pos hr0 h1).le
  simp only [Fintype.sum_bool, bern, etaB, ite_true, Bool.false_eq_true, ite_false,
    div_mul_div_comm, hs]
  field_simp
  ring

/-- The point weights sum to one. -/
private theorem sum_ptW (p : ℝ) (fr : Prop) [Decidable fr] : ∑ b, ptW p fr b = 1 := by
  by_cases h : fr
  · simp only [ptW, ite_eq_left h, sum_bern]
  · simp [ptW, h]

/-- The centred point function has mean zero. -/
private theorem sum_ptW_mul_xiB (p : ℝ) (fr : Prop) [Decidable fr] :
    ∑ b, ptW p fr b * xiB p fr b = 0 := by
  by_cases h : fr
  · simp only [Fintype.sum_bool, ptW, xiB, bern, h, ite_true, Bool.false_eq_true, ite_false]
    ring
  · simp [ptW, xiB, h]

/-- The centred point function has second moment `free_u`. -/
private theorem sum_ptW_mul_xiB_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (fr : Prop)
    [Decidable fr] : ∑ b, ptW p fr b * (xiB p fr b * xiB p fr b) = if fr then 1 else 0 := by
  by_cases h : fr
  · have : ∀ b, xiB p fr b = etaB p b := fun b => by simp [xiB, etaB, h]
    simp only [ptW, ite_eq_left h, this]
    exact sum_bern_mul_etaB_sq hp0 hp1
  · simp [ptW, xiB, h]

/-! ### The two-stage computation -/

/-- The general mass: the line bits in `A` are fixed to `cA`, the other lines are
Bernoulli-`r`; the point bits in `B` are fixed to `cB`, the other points follow the sampling
rule. Both `µ⁻` and `µ_{aℓ}` have this form. -/
private def genMass (r p : ℝ) (A B : Finset (F × F)) (cA cB : F × F → Bool)
    (x : IncVertex F → Bool) : ℝ :=
  (∏ h, if h ∈ A then (if x (Sum.inr h) = cA h then 1 else 0) else bern r (x (Sum.inr h))) *
    ∏ u, if u ∈ B then (if x (Sum.inl u) = cB u then 1 else 0) else pointWeight p x u

/-- The factor of the point `u` in the point sum, for fixed line bits `w`. -/
private def ptG (p : ℝ) (B : Finset (F × F)) (cB : F × F → Bool) (S S' : Finset (F × F))
    (w : F × F → Bool) (u : F × F) (b : Bool) : ℝ :=
  (if u ∈ B then (if b = cB u then 1 else 0)
    else ptW p (IsFree (Sum.elim (fun _ => false) w) u) b) *
  ((if u ∈ S then xiB p (IsFree (Sum.elim (fun _ => false) w) u) b else 1) *
    (if u ∈ S' then xiB p (IsFree (Sum.elim (fun _ => false) w) u) b else 1))

/-- **Point stage, `S ≠ S'`**: the point sum vanishes. -/
private theorem prod_sum_ptG_of_ne (p : ℝ) (B : Finset (F × F)) (cB : F × F → Bool)
    {S S' : Finset (F × F)} (hSB : Disjoint S B) (hS'B : Disjoint S' B) (hS : S ≠ S')
    (w : F × F → Bool) : ∏ u, ∑ b, ptG p B cB S S' w u b = 0 := by
  obtain ⟨u, hu⟩ := exists_not_mem_iff hS
  refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
  by_cases h1 : u ∈ S
  · have h2 : u ∉ S' := fun h2 => hu ⟨fun _ => h2, fun _ => h1⟩
    have hB : u ∉ B := Finset.disjoint_left.1 hSB h1
    simp only [ptG, ite_eq_left h1, ite_eq_right h2, ite_eq_right hB, mul_one]
    exact sum_ptW_mul_xiB p _
  · have h2 : u ∈ S' := by tauto
    have hB : u ∉ B := Finset.disjoint_left.1 hS'B h2
    simp only [ptG, ite_eq_right h1, ite_eq_left h2, ite_eq_right hB, one_mul]
    exact sum_ptW_mul_xiB p _

/-- **Point stage, `S = S'`**: the point sum is the indicator that no line of `N(S)` is
marked. -/
private theorem prod_sum_ptG_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (B : Finset (F × F))
    (cB : F × F → Bool) {S : Finset (F × F)} (hSB : Disjoint S B) (w : F × F → Bool) :
    ∏ u, ∑ b, ptG p B cB S S w u b = ∏ h ∈ lineNbhd S, (if w h = false then 1 else 0) := by
  have hu : ∀ u, ∑ b, ptG p B cB S S w u b =
      if u ∈ S then (if IsFree (Sum.elim (fun _ => false) w) u then 1 else 0) else 1 := by
    intro u
    by_cases h1 : u ∈ S
    · have hB : u ∉ B := Finset.disjoint_left.1 hSB h1
      simp only [ptG, ite_eq_left h1, ite_eq_right hB]
      exact sum_ptW_mul_xiB_sq hp0 hp1 _
    · simp only [ptG, ite_eq_right h1, mul_one]
      split_ifs
      · exact sum_ite_eq_bool _
      · exact sum_ptW p _
  rw [Finset.prod_congr rfl fun u _ => hu u, Fintype.prod_ite_mem, Finset.prod_boole,
    Finset.prod_boole]
  have hiff : (∀ u ∈ S, IsFree (Sum.elim (fun _ => false) w) u) ↔
      ∀ h ∈ lineNbhd S, w h = false := by
    simp only [IsFree, lineNbhd, Finset.mem_biUnion, Sum.elim_inr]
    constructor
    · rintro h l ⟨u, hu, hlu⟩
      exact h u hu l hlu
    · intro h u hu l hlu
      exact h l ⟨u, hu, hlu⟩
  by_cases h1 : ∀ u ∈ S, IsFree (Sum.elim (fun _ => false) w) u
  · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hiff.2 h1)]

/-- The factor of the line `h` in the line sum. -/
private def lnG (r : ℝ) (A : Finset (F × F)) (cA : F × F → Bool) (N T T' : Finset (F × F))
    (h : F × F) (b : Bool) : ℝ :=
  (if h ∈ A then (if b = cA h then 1 else 0) else bern r b) *
    ((if h ∈ T then etaB r b else 1) * (if h ∈ T' then etaB r b else 1)) *
      (if h ∈ N then (if b = false then 1 else 0) else 1)

/-- **Line stage**: the line sum is `[T = T'] r̄^{|N \ A|}`. -/
private theorem prod_sum_lnG {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (A : Finset (F × F))
    (cA : F × F → Bool) {N T T' : Finset (F × F)} (hT : Disjoint T (A ∪ N))
    (hT' : Disjoint T' (A ∪ N)) (hA : ∀ h ∈ A, h ∈ N → cA h = false) :
    ∏ h, ∑ b, lnG r A cA N T T' h b = if T = T' then (1 - r) ^ (N \ A).card else 0 := by
  by_cases hTT : T = T'
  · subst hTT
    rw [ite_eq_left rfl, ← Finset.prod_const, ← Fintype.prod_ite_mem (N \ A)]
    refine Finset.prod_congr rfl fun h _ => ?_
    by_cases hhA : h ∈ A
    · have hhT : h ∉ T := fun hh => Finset.disjoint_left.1 hT hh (Finset.mem_union_left _ hhA)
      have hNA : h ∉ N \ A := fun hh => (Finset.mem_sdiff.1 hh).2 hhA
      simp only [lnG, ite_eq_left hhA, ite_eq_right hhT, ite_eq_right hNA, mul_one]
      by_cases hhN : h ∈ N
      · simp only [ite_eq_left hhN, hA h hhA hhN, Fintype.sum_bool]
        simp
      · simp only [ite_eq_right hhN, mul_one]
        exact sum_ite_eq_bool _
    · by_cases hhN : h ∈ N
      · have hhT : h ∉ T := fun hh =>
          Finset.disjoint_left.1 hT hh (Finset.mem_union_right _ hhN)
        have hNA : h ∈ N \ A := Finset.mem_sdiff.2 ⟨hhN, hhA⟩
        simp only [lnG, ite_eq_right hhA, ite_eq_right hhT, ite_eq_left hhN, ite_eq_left hNA,
          mul_one]
        simp [bern]
      · have hNA : h ∉ N \ A := fun hh => hhN (Finset.mem_sdiff.1 hh).1
        simp only [lnG, ite_eq_right hhA, ite_eq_right hhN, ite_eq_right hNA, mul_one]
        split_ifs
        · exact sum_bern_mul_etaB_sq hr0 hr1
        · simpa only [mul_one] using sum_bern r
  · rw [ite_eq_right hTT]
    obtain ⟨h, hh⟩ := exists_not_mem_iff hTT
    refine Finset.prod_eq_zero (Finset.mem_univ h) ?_
    by_cases h1 : h ∈ T
    · have h2 : h ∉ T' := fun h2 => hh ⟨fun _ => h2, fun _ => h1⟩
      have hAN : h ∉ A ∪ N := Finset.disjoint_left.1 hT h1
      rw [Finset.mem_union, not_or] at hAN
      simp only [lnG, ite_eq_left h1, ite_eq_right h2, ite_eq_right hAN.1, ite_eq_right hAN.2,
        mul_one]
      exact sum_bern_mul_etaB r
    · have h2 : h ∈ T' := by tauto
      have hAN : h ∉ A ∪ N := Finset.disjoint_left.1 hT' h2
      rw [Finset.mem_union, not_or] at hAN
      simp only [lnG, ite_eq_right h1, ite_eq_left h2, ite_eq_right hAN.1, ite_eq_right hAN.2,
        mul_one, one_mul]
      exact sum_bern_mul_etaB r

/-- **The two-stage computation behind Lemma 6.2**: under the general mass,
`E[ξ_S η_T ξ_{S'} η_{T'}] = [S = S'] [T = T'] r̄^{|N(S) \ A|}`. -/
private theorem sum_genMass_mul {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (A B : Finset (F × F)) (cA cB : F × F → Bool) {S T S' T' : Finset (F × F)}
    (hSB : Disjoint S B) (hS'B : Disjoint S' B)
    (hT : Disjoint T (A ∪ lineNbhd S)) (hT' : Disjoint T' (A ∪ lineNbhd S'))
    (hA : ∀ h ∈ A, h ∈ lineNbhd S → cA h = false) :
    ∑ x, genMass r p A B cA cB x * ((∏ u ∈ S, xi p x u) * ∏ h ∈ T, eta r x h) *
      ((∏ u ∈ S', xi p x u) * ∏ h ∈ T', eta r x h) =
    if S = S' ∧ T = T' then (1 - r) ^ (lineNbhd S \ A).card else 0 := by
  rw [sum_split]
  have hz : ∀ w, ∑ z : F × F → Bool, genMass r p A B cA cB (Sum.elim z w) *
      ((∏ u ∈ S, xi p (Sum.elim z w) u) * ∏ h ∈ T, eta r (Sum.elim z w) h) *
      ((∏ u ∈ S', xi p (Sum.elim z w) u) * ∏ h ∈ T', eta r (Sum.elim z w) h) =
      (∏ h, if h ∈ A then (if w h = cA h then 1 else 0) else bern r (w h)) *
        ((∏ h ∈ T, etaB r (w h)) * ∏ h ∈ T', etaB r (w h)) *
        ∏ u, ∑ b, ptG p B cB S S' w u b := by
    intro w
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hxi : ∀ u, xi p (Sum.elim z w) u =
        xiB p (IsFree (Sum.elim (fun _ => false) w) u) (z u) := fun _ => rfl
    have hpw : ∀ u, pointWeight p (Sum.elim z w) u =
        ptW p (IsFree (Sum.elim (fun _ => false) w) u) (z u) := fun _ => rfl
    have heta : ∀ h, eta r (Sum.elim z w) h = etaB r (w h) := fun _ => rfl
    simp only [genMass, hxi, hpw, heta, Sum.elim_inl, Sum.elim_inr, ptG,
      Finset.prod_mul_distrib, Fintype.prod_ite_mem]
    generalize (∏ x ∈ S, xiB p (IsFree (Sum.elim (fun _ => false) w) x) (z x)) = XS
    generalize (∏ x ∈ S', xiB p (IsFree (Sum.elim (fun _ => false) w) x) (z x)) = XS'
    generalize (∏ x ∈ T, etaB r (w x)) = ET
    generalize (∏ x ∈ T', etaB r (w x)) = ET'
    ac_rfl
  rw [Finset.sum_congr rfl fun w _ => hz w]
  by_cases hS : S = S'
  · subst hS
    simp only [prod_sum_ptG_self hp0 hp1 B cB hSB, true_and]
    have hw : ∀ w : F × F → Bool,
        (∏ h, if h ∈ A then (if w h = cA h then 1 else 0) else bern r (w h)) *
          ((∏ h ∈ T, etaB r (w h)) * ∏ h ∈ T', etaB r (w h)) *
          ∏ h ∈ lineNbhd S, (if w h = false then 1 else 0) =
        ∏ h, lnG r A cA (lineNbhd S) T T' h (w h) := by
      intro w
      simp only [lnG, Finset.prod_mul_distrib, Fintype.prod_ite_mem]
    rw [Finset.sum_congr rfl fun w _ => hw w, ← Fintype.prod_sum]
    exact prod_sum_lnG hr0 hr1 A cA hT hT' hA
  · simp only [prod_sum_ptG_of_ne p B cB hSB hS'B hS, mul_zero, Finset.sum_const_zero]
    rw [ite_eq_right fun h => hS h.1]

/-- `µ⁻` is the general mass with nothing fixed. -/
private theorem negMass_eq_genMass (r p : ℝ) (x : IncVertex F → Bool) :
    negMass F r p x = genMass r p ∅ ∅ (fun _ => false) (fun _ => false) x := by
  simp [negMass, genMass]

/-- **Lemma 6.2, negative part** [CGKLPZ26]: the functions `φ⁻_{S,T}` are orthonormal for
`⟨f, g⟩ = E_{µ⁻}[f g]`. -/
theorem phiNeg_orthonormal {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (i j : NegIdx F) :
    ∑ x, negMass F r p x * phiNeg r p i x * phiNeg r p j x = if i = j then 1 else 0 := by
  have hij : i = j ↔ i.1.1 = j.1.1 ∧ i.1.2 = j.1.2 := by rw [Subtype.ext_iff, Prod.ext_iff]
  have key := sum_genMass_mul hr0 hr1 hp0 hp1 ∅ ∅ (fun _ => false) (fun _ => false)
    (disjoint_empty_right i.1.1) (disjoint_empty_right j.1.1) (by simpa using i.2)
    (by simpa using j.2) (by simp)
  rw [sdiff_empty] at key
  simp only [phiNeg, negMass_eq_genMass]
  trans (∑ x, genMass r p ∅ ∅ (fun _ => false) (fun _ => false) x *
      ((∏ u ∈ i.1.1, xi p x u) * ∏ h ∈ i.1.2, eta r x h) *
      ((∏ u ∈ j.1.1, xi p x u) * ∏ h ∈ j.1.2, eta r x h)) *
    (√((1 - r) ^ (lineNbhd i.1.1).card) * √((1 - r) ^ (lineNbhd j.1.1).card))⁻¹
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  by_cases h : i = j
  · subst h
    have h1 : 0 < 1 - r := by linarith
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, Real.mul_self_sqrt (pow_nonneg h1.le _),
      mul_inv_cancel₀ (pow_ne_zero _ h1.ne')]
  · rw [ite_eq_right fun h' => h (hij.2 h'), ite_eq_right h, zero_mul]

/-- `µ_{aℓ}` is the general mass with the bits of `PlantedFixed` fixed. -/
private theorem posMass_eq_genMass (r p : ℝ) (e : IncEdge F) (y : IncVertex F → Bool) :
    posMass r p e y = genMass r p (linesThrough e.1.1) (pointsOn e.1.2)
      (fun h => decide (h = e.1.2)) (fun u => decide (u = e.1.1)) y := by
  have hPF : (if PlantedFixed e y then (1 : ℝ) else 0) =
      (∏ h ∈ linesThrough e.1.1, if y (Sum.inr h) = decide (h = e.1.2) then 1 else 0) *
        ∏ u ∈ pointsOn e.1.2, if y (Sum.inl u) = decide (u = e.1.1) then 1 else 0 := by
    rw [Finset.prod_boole, Finset.prod_boole, ite_zero_mul_ite_zero, one_mul]
    by_cases h : PlantedFixed e y
    · rw [ite_eq_left h, ite_eq_left ((plantedFixed_iff e y).1 h)]
    · rw [ite_eq_right h, ite_eq_right (mt (plantedFixed_iff e y).2 h)]
  simp only [posMass, genMass, prod_ite_mem_sdiff, hPF]
  ring

/-- **Lemma 6.2, positive part** [CGKLPZ26]: the functions `φ^{aℓ}_{S,T}` are orthonormal for
`⟨f, g⟩ = E_{µ_{aℓ}}[f g]`. -/
theorem phiPos_orthonormal {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) (i j : PosIdx e) :
    ∑ y, posMass r p e y * phiPos r p e i y * phiPos r p e j y = if i = j then 1 else 0 := by
  have hij : i = j ↔ i.1.1 = j.1.1 ∧ i.1.2 = j.1.2 := by rw [Subtype.ext_iff, Prod.ext_iff]
  have hA : ∀ h ∈ linesThrough e.1.1, h ∈ lineNbhd i.1.1 → decide (h = e.1.2) = false := by
    intro h _ hh
    rw [decide_eq_false_iff_not]
    rintro rfl
    obtain ⟨u, hu, hlu⟩ := Finset.mem_biUnion.1 hh
    exact Finset.disjoint_left.1 i.2.1 hu
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hlu).2⟩)
  have key := sum_genMass_mul hr0 hr1 hp0 hp1 (linesThrough e.1.1) (pointsOn e.1.2)
    (fun h => decide (h = e.1.2)) (fun u => decide (u = e.1.1)) i.2.1 j.2.1 i.2.2 j.2.2 hA
  simp only [phiPos, posMass_eq_genMass]
  trans (∑ y, genMass r p (linesThrough e.1.1) (pointsOn e.1.2)
      (fun h => decide (h = e.1.2)) (fun u => decide (u = e.1.1)) y *
      ((∏ u ∈ i.1.1, xi p y u) * ∏ h ∈ i.1.2, eta r y h) *
      ((∏ u ∈ j.1.1, xi p y u) * ∏ h ∈ j.1.2, eta r y h)) *
    (√((1 - r) ^ (lineNbhd i.1.1 \ linesThrough e.1.1).card) *
      √((1 - r) ^ (lineNbhd j.1.1 \ linesThrough e.1.1).card))⁻¹
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [key]
  by_cases h : i = j
  · subst h
    have h1 : 0 < 1 - r := by linarith
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, Real.mul_self_sqrt (pow_nonneg h1.le _),
      mul_inv_cancel₀ (pow_ne_zero _ h1.ne')]
  · rw [ite_eq_right fun h' => h (hij.2 h'), ite_eq_right h, zero_mul]



/-- The input marking exactly the points of `S` and the lines of `T`. -/
private def inputOfSets (S T : Finset (F × F)) : IncVertex F → Bool :=
  Sum.elim (fun u => decide (u ∈ S)) (fun h => decide (h ∈ T))

/-- The marked points of an input. -/
private def markedPts (x : IncVertex F → Bool) : Finset (F × F) :=
  univ.filter fun u => x (Sum.inl u) = true

/-- The marked lines of an input. -/
private def markedLines (x : IncVertex F → Bool) : Finset (F × F) :=
  univ.filter fun h => x (Sum.inr h) = true

variable (F) in
/-- The negative inputs are the negative basis indices: `x ↦ (marked points, marked lines)`. -/
private def negEquiv : NegSupp F ≃ NegIdx F where
  toFun x := ⟨(markedPts x.1, markedLines x.1), by
    rw [Finset.disjoint_left]
    intro h hT hS
    obtain ⟨u, hu, hinc⟩ := mem_lineNbhd.1 hS
    exact x.2 ⟨Sum.inl u, Sum.inr h, (incGraph_adj_inl_inr u h).2 hinc,
      by simpa [markedPts] using hu, by simpa [markedLines] using hT⟩⟩
  invFun i := ⟨inputOfSets i.1.1 i.1.2, by
    rintro ⟨v, w, hadj, hv, hw⟩
    rcases v with P | L <;> rcases w with Q | M
    · exact incGraph_not_adj_inl _ _ hadj
    · simp only [inputOfSets, Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq] at hv hw
      exact Finset.disjoint_left.1 i.2 hw
        (mem_lineNbhd.2 ⟨P, hv, (incGraph_adj_inl_inr P M).1 hadj⟩)
    · simp only [inputOfSets, Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq] at hv hw
      exact Finset.disjoint_left.1 i.2 hv
        (mem_lineNbhd.2 ⟨Q, hw, (incGraph_adj_inr_inl L Q).1 hadj⟩)
    · exact incGraph_not_adj_inr _ _ hadj⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    rcases v with u | h <;> simp [inputOfSets, markedPts, markedLines]
  right_inv i := by
    apply Subtype.ext
    ext a <;> simp [inputOfSets, markedPts, markedLines]

variable (F) in
/-- **Completeness, negative part** [CGKLPZ26, Lemma 6.2]: there are as many negative basis
indices as negative inputs (both are the independent sets of `G_q`). -/
theorem card_negIdx : Fintype.card (NegIdx F) = Fintype.card (NegSupp F) :=
  Fintype.card_congr (negEquiv F).symm

/-- The positive inputs of `e = (a, ℓ)` are its positive basis indices: remove `a` and `ℓ` from
the marked points and lines. -/
private def posEquiv (e : IncEdge F) : PosSupp e ≃ PosIdx e where
  toFun y := ⟨((markedPts y.1).erase e.1.1, (markedLines y.1).erase e.1.2), by
    obtain ⟨y, hya, hyl, huniq⟩ := y
    refine ⟨Finset.disjoint_left.2 fun u hu hon => ?_, Finset.disjoint_left.2 fun h hh hN => ?_⟩
    · simp only [markedPts, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu
      simp only [pointsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hon
      exact hu.1 (huniq u e.1.2 ⟨hon, hu.2, hyl⟩).1
    · simp only [markedLines, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and] at hh
      rcases Finset.mem_union.1 hN with hN | hN
      · simp only [linesThrough, Finset.mem_filter, Finset.mem_univ, true_and] at hN
        exact hh.1 (huniq e.1.1 h ⟨hN, hya, hh.2⟩).2
      · obtain ⟨u, hu, hinc⟩ := mem_lineNbhd.1 hN
        simp only [markedPts, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and] at hu
        exact hu.1 (huniq u h ⟨hinc, hu.2, hh.2⟩).1⟩
  invFun j := ⟨inputOfSets (insert e.1.1 j.1.1) (insert e.1.2 j.1.2), by
    refine ⟨by simp [inputOfSets], by simp [inputOfSets], ?_⟩
    rintro P L ⟨hinc, hP, hL⟩
    simp only [inputOfSets, Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq,
      Finset.mem_insert] at hP hL
    rcases hP with rfl | hP <;> rcases hL with rfl | hL
    · exact ⟨rfl, rfl⟩
    · exact absurd (Finset.mem_union_left _ (by simpa [linesThrough] using hinc))
        (Finset.disjoint_left.1 j.2.2 hL)
    · exact absurd (by simpa [pointsOn] using hinc) (Finset.disjoint_left.1 j.2.1 hP)
    · exact absurd (Finset.mem_union_right _ (mem_lineNbhd.2 ⟨P, hP, hinc⟩))
        (Finset.disjoint_left.1 j.2.2 hL)⟩
  left_inv y := by
    obtain ⟨y, hya, hyl, -⟩ := y
    apply Subtype.ext
    have hpa : e.1.1 ∈ markedPts y := by simpa [markedPts] using hya
    have hll : e.1.2 ∈ markedLines y := by simpa [markedLines] using hyl
    funext v
    rcases v with u | h
    · simp only [inputOfSets, Sum.elim_inl, Finset.insert_erase hpa]
      simp [markedPts]
    · simp only [inputOfSets, Sum.elim_inr, Finset.insert_erase hll]
      simp [markedLines]
  right_inv j := by
    have ha : e.1.1 ∉ j.1.1 := fun ha =>
      Finset.disjoint_left.1 j.2.1 ha (by simpa [pointsOn] using e.2)
    have hl : e.1.2 ∉ j.1.2 := fun hl =>
      Finset.disjoint_left.1 j.2.2 hl (Finset.mem_union_left _ (by simpa [linesThrough] using e.2))
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change (markedPts (inputOfSets _ _)).erase _ = _
      rw [show markedPts (inputOfSets (insert e.1.1 j.1.1) (insert e.1.2 j.1.2)) =
        insert e.1.1 j.1.1 by ext; simp [markedPts, inputOfSets], Finset.erase_insert ha]
    · change (markedLines (inputOfSets _ _)).erase _ = _
      rw [show markedLines (inputOfSets (insert e.1.1 j.1.1) (insert e.1.2 j.1.2)) =
        insert e.1.2 j.1.2 by ext; simp [markedLines, inputOfSets], Finset.erase_insert hl]

/-- **Completeness, positive part** [CGKLPZ26, Lemma 6.2]: there are as many positive basis
indices of `aℓ` as inputs whose only marked edge is `aℓ` (both are the independent sets of `G_q`
without the points on `ℓ` and the lines through `a`). -/
theorem card_posIdx (e : IncEdge F) : Fintype.card (PosIdx e) = Fintype.card (PosSupp e) :=
  Fintype.card_congr (posEquiv e).symm

/-! ## The coordinate changes -/

variable (F) in
/-- **`U⁻`** [CGKLPZ26, Section 6.1]: `U⁻_{x,(S,T)} = √µ⁻(x) φ⁻_{S,T}(x)`, from negative basis
coordinates to negative inputs. -/
def Uneg (r p : ℝ) : Matrix (NegSupp F) (NegIdx F) ℝ :=
  Matrix.of fun x i => √(negMass F r p x.1) * phiNeg r p i x.1

/-- The block of `U⁺` of an incident pair `e`: `√µ_e(y) φ^e_{S,T}(y)`. -/
def UposBlock (r p : ℝ) (e : IncEdge F) : Matrix (PosSupp e) (PosIdx e) ℝ :=
  Matrix.of fun y j => √(posMass r p e y.1) * phiPos r p e j y.1

variable (F) in
/-- **`U⁺`** [CGKLPZ26, Section 6.1]: block diagonal over the incident pairs, from positive basis
coordinates to positive inputs. -/
def Upos (r p : ℝ) : Matrix (Σ e : IncEdge F, PosSupp e) (Σ e : IncEdge F, PosIdx e) ℝ :=
  Matrix.blockDiagonal' (UposBlock r p)

/-- `µ⁻` vanishes off its support. -/
private lemma negMass_eq_zero_of_hasCollision {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {x : IncVertex F → Bool} (hx : HasCollision (incGraph F) x) :
    negMass F r p x = 0 :=
  le_antisymm (not_lt.1 fun h => (negMass_pos_iff hr0 hr1 hp0 hp1 x).1 h hx)
    (negMass_nonneg hr0.le hr1.le hp0.le hp1.le x)

/-- **`U⁻` is an isometry** [CGKLPZ26, Section 6.1], by Lemma 6.2. -/
theorem Uneg_transpose_mul {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (Uneg F r p)ᵀ * Uneg F r p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← phiNeg_orthonormal hr0 hr1 hp0 hp1 i j,
    ← Fintype.sum_subtype_add_sum_subtype (fun x => ¬ HasCollision (incGraph F) x)]
  have h0 : ∑ x : {x // ¬ ¬ HasCollision (incGraph F) x},
      negMass F r p x * phiNeg r p i x * phiNeg r p j x = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [negMass_eq_zero_of_hasCollision hr0 hr1 hp0 hp1 (not_not.1 x.2), zero_mul, zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Uneg, Matrix.transpose_apply, Matrix.of_apply]
  have h := Real.mul_self_sqrt (negMass_nonneg hr0.le hr1.le hp0.le hp1.le x.1)
  linear_combination phiNeg r p i x.1 * phiNeg r p j x.1 * h

/-- **`U⁻` is orthogonal**: an isometry between spaces of equal dimension (`card_negIdx`). -/
theorem Uneg_mul_transpose {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Uneg F r p * (Uneg F r p)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (card_negIdx F)).1
    (Uneg_transpose_mul hr0 hr1 hp0 hp1)

/-- `µ_{aℓ}` vanishes off its support. -/
private lemma posMass_eq_zero_of_not {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {y : IncVertex F → Bool} (hy : ¬ IsUniqueEdge e y) :
    posMass r p e y = 0 :=
  le_antisymm (not_lt.1 fun h => hy ((posMass_pos_iff hr0 hr1 hp0 hp1 e y).1 h))
    (posMass_nonneg hr0.le hr1.le hp0.le hp1.le e y)

/-- Each block of `U⁺` is an isometry, by Lemma 6.2. -/
theorem UposBlock_transpose_mul {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) : (UposBlock r p e)ᵀ * UposBlock r p e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← phiPos_orthonormal hr0 hr1 hp0 hp1 e i j,
    ← Fintype.sum_subtype_add_sum_subtype (fun y => IsUniqueEdge e y)]
  have h0 : ∑ y : {y // ¬ IsUniqueEdge e y},
      posMass r p e y * phiPos r p e i y * phiPos r p e j y = 0 :=
    Finset.sum_eq_zero fun y _ => by
      rw [posMass_eq_zero_of_not hr0 hr1 hp0 hp1 e y.2, zero_mul, zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [UposBlock, Matrix.transpose_apply, Matrix.of_apply]
  have h := Real.mul_self_sqrt (posMass_nonneg hr0.le hr1.le hp0.le hp1.le e y.1)
  linear_combination phiPos r p e i y.1 * phiPos r p e j y.1 * h

/-- **`U⁺` is an isometry** [CGKLPZ26, Section 6.1], by Lemma 6.2 in each block. -/
theorem Upos_transpose_mul {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (Upos F r p)ᵀ * Upos F r p = 1 := by
  rw [Upos, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
  simp only [UposBlock_transpose_mul hr0 hr1 hp0 hp1]
  exact Matrix.blockDiagonal'_one

/-- Each block of `U⁺` is orthogonal: an isometry between spaces of equal dimension. -/
theorem UposBlock_mul_transpose {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) : UposBlock r p e * (UposBlock r p e)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (card_posIdx e)).1
    (UposBlock_transpose_mul hr0 hr1 hp0 hp1 e)

/-- **`U⁺` is orthogonal**: each block is (`card_posIdx`). -/
theorem Upos_mul_transpose {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Upos F r p * (Upos F r p)ᵀ = 1 := by
  rw [Upos, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
  simp only [UposBlock_mul_transpose hr0 hr1 hp0 hp1]
  exact Matrix.blockDiagonal'_one

/-- **Weighted norms are Euclidean norms of coordinates**: the function `f = ∑ c_{S,T} φ⁻_{S,T}`
has `E_{µ⁻}[f²] = ∑ c_{S,T}²`. -/
theorem sum_negMass_mul_sq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (c : NegIdx F → ℝ) :
    ∑ x, negMass F r p x * (∑ i, c i * phiNeg r p i x) ^ 2 = ∑ i, c i ^ 2 := by
  have hexp : ∀ x, negMass F r p x * (∑ i, c i * phiNeg r p i x) ^ 2 =
      ∑ i, ∑ j, c i * c j * (negMass F r p x * phiNeg r p i x * phiNeg r p j x) := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun x _ => hexp x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, phiNeg_orthonormal hr0 hr1 hp0 hp1, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]

end

end QuantumQueryProblems.GraphCollision.Lower
