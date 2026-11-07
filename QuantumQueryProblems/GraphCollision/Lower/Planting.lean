import QuantumQueryProblems.GraphCollision.Lower.Basis

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The planting map (Lemma 6.3)

[CGKLPZ26, Section 6.1]. For a finite set `L` of lines, `z_L` is the unit vector indexed by the
subsets `J ⊆ L` with `z_L(J) = (−√r)^{|J|} r̄^{(|L|−|J|)/2}` (`zF`). It has unit norm
(`sum_zF_sq`), and it represents the condition that every line of `L` is unmarked, (6.2):

    ∑_{J ⊆ L} z_L(J) η_J = r̄^{−|L|/2} ∏_{h ∈ L} (1 − x_h)     (`sum_zF_mul_eta`).

For a positive row `(a, ℓ, S, T)` let `F = N(a) \ N(S)`. Then `ℓ ∈ F`, and `|F| ≥ q − |S|`
(6.3; `card_sdiff_lineNbhd`). **The planting map** `B` (`plantB r p e`, the block of `e = (a, ℓ)`)
is, on negative-basis coordinates `f`,

    (Bf)_{a,ℓ,S,T} = √p ∑_{J ⊆ F} z_F(J) f_{S, T ∪ J} + √p̄ f_{S ∪ {a}, T}.

**Lemma 6.3:** in function terms, `(B^{aℓ})*` sends a function `g` on positive inputs to the
function `x ↦ (r r̄)^{−1/2} g(plant_{aℓ}(x))` if `x_a = 1`, and to `0` if `x_a = 0`, on negative
inputs (`plantB_transpose_apply`). It needs the balance identity `p r̄^{q−1} = r`. Consequently
`B^{aℓ}` intertwines the query projections of every bit that planting preserves
(`posProjBlock_mul_plantB`), and `B^{aℓ} Π⁻_ℓ = 0` (`plantB_mul_negProj_line`).

The query projections are multiplication by `x_v`, written in the bases:
`Π⁻_v = (U⁻)ᵀ diag(x_v) U⁻` (`negProj`) and, block by block, `Π⁺_v` (`posProjBlock`, `posProj`).
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The subset vector** `z_L(J) = (−√r)^{|J|} r̄^{(|L|−|J|)/2}` [CGKLPZ26, Section 6.1], for
`J ⊆ L`. -/
def zF (r : ℝ) (L J : Finset (F × F)) : ℝ := (-√r) ^ J.card * √(1 - r) ^ (L.card - J.card)

/-- `z_L` is a unit vector, by the binomial theorem. -/
theorem sum_zF_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (L : Finset (F × F)) :
    ∑ J ∈ L.powerset, zF r L J ^ 2 = 1 := by
  have h : ∀ J ∈ L.powerset, zF r L J ^ 2 = r ^ J.card * (1 - r) ^ (L.card - J.card) := by
    intro J _
    rw [zF, mul_pow, ← pow_mul, ← pow_mul, mul_comm J.card, mul_comm (L.card - J.card),
      pow_mul, pow_mul, neg_sq, Real.sq_sqrt hr0, Real.sq_sqrt (by linarith)]
  rw [sum_congr rfl h, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

/-- `√(a ^ n) = √a ^ n` for `a ≥ 0`. -/
private lemma sqrt_pow' {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : √(a ^ n) = √a ^ n := by
  rw [show a ^ n = (√a ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ha],
    Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]

/-- **(6.2)** [CGKLPZ26]: `∑_{J ⊆ L} z_L(J) η_J = r̄^{−|L|/2} ∏_{h ∈ L} (1 − x_h)`. -/
theorem sum_zF_mul_eta {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (L : Finset (F × F))
    (x : IncVertex F → Bool) :
    ∑ J ∈ L.powerset, zF r L J * ∏ h ∈ J, eta r x h =
      (∏ h ∈ L, (if x (Sum.inr h) = true then 0 else 1)) / √((1 - r) ^ L.card) := by
  have hs : 0 < √(1 - r) := Real.sqrt_pos.2 (by linarith)
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0
  have h : ∀ J ∈ L.powerset, zF r L J * ∏ h ∈ J, eta r x h =
      (∏ h ∈ J, (-√r * eta r x h)) * ∏ h ∈ L \ J, √(1 - r) := by
    intro J hJ
    rw [zF, prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (mem_powerset.1 hJ)]
    ring
  rw [sum_congr rfl h, ← prod_add, sqrt_pow' (by linarith), ← prod_const, ← prod_div_distrib]
  refine prod_congr rfl fun h _ => ?_
  have h1 := Real.sq_sqrt (show 0 ≤ 1 - r by linarith)
  rw [eta, Real.sqrt_mul hr0.le]
  split_ifs <;> field_simp <;> linarith

/-- Two distinct points share at most one line. -/
private lemma card_linesThrough_inter_le_one {u a : F × F} (h : u ≠ a) :
    (linesThrough u ∩ linesThrough a).card ≤ 1 := by
  refine (card_le_card_of_injOn (fun h => (Sum.inr h : IncVertex F)) ?_ ?_).trans
    (card_commonNeighbors_inl_le_one h)
  · intro L hL
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_linesThrough] at hL
    simp only [mem_coe, mem_commonNeighbors_incGraph, incGraph_adj_inl_inr]
    exact hL
  · exact fun _ _ _ _ hLL => Sum.inr_injective hLL

/-- **(6.3)** [CGKLPZ26]: if `a ∉ S`, then at least `q − |S|` lines through `a` avoid `N(S)`,
since each point of `S` lies on at most one line through `a`. -/
theorem card_sdiff_lineNbhd {a : F × F} {S : Finset (F × F)} (ha : a ∉ S) :
    Fintype.card F - S.card ≤ (linesThrough a \ lineNbhd S).card := by
  have hle : (lineNbhd S ∩ linesThrough a).card ≤ S.card := by
    rw [lineNbhd, biUnion_inter]
    refine card_biUnion_le.trans ?_
    rw [card_eq_sum_ones]
    exact sum_le_sum fun u hu => card_linesThrough_inter_le_one (by rintro rfl; exact ha hu)
  rw [card_sdiff, card_linesThrough]
  omega

/-- **The planting map**, block `e = (a, ℓ)` [CGKLPZ26, Section 6.1]: with `F = N(a) \ N(S)`,
`(Bf)_{a,ℓ,S,T} = √p ∑_{J ⊆ F} z_F(J) f_{S, T ∪ J} + √p̄ f_{S ∪ {a}, T}`. The column `(S', T')`
receives the first term iff `S' = S`, `T ⊆ T'` and `T' \ T ⊆ F` (then `J = T' \ T`), and the
second iff `S' = S ∪ {a}` and `T' = T`. -/
def plantB (r p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i =>
    √p * (if i.1.1 = j.1.1 ∧ j.1.2 ⊆ i.1.2 ∧
        i.1.2 \ j.1.2 ⊆ linesThrough e.1.1 \ lineNbhd j.1.1
      then zF r (linesThrough e.1.1 \ lineNbhd j.1.1) (i.1.2 \ j.1.2) else 0) +
    √(1 - p) * (if i.1.1 = insert e.1.1 j.1.1 ∧ i.1.2 = j.1.2 then 1 else 0)

variable (F) in
/-- **The negative query projection** `Π⁻_v` [CGKLPZ26, Section 6.1]: multiplication by `x_v`,
in the negative basis. -/
def negProj (r p : ℝ) (v : IncVertex F) : Matrix (NegIdx F) (NegIdx F) ℝ :=
  (Uneg F r p)ᵀ * diagonal (fun x : NegSupp F => if x.1 v = true then (1 : ℝ) else 0) * Uneg F r p

/-- **The positive query projection**, block `e`: multiplication by `y_v` in the basis of
`µ_e`. -/
def posProjBlock (r p : ℝ) (e : IncEdge F) (v : IncVertex F) :
    Matrix (PosIdx e) (PosIdx e) ℝ :=
  (UposBlock r p e)ᵀ * diagonal (fun y : PosSupp e => if y.1 v = true then (1 : ℝ) else 0) *
    UposBlock r p e

variable (F) in
/-- **The positive query projection** `Π⁺_v` [CGKLPZ26, Section 6.1], on the direct sum of the
positive bases. -/
def posProj (r p : ℝ) (v : IncVertex F) :
    Matrix (Σ e : IncEdge F, PosIdx e) (Σ e : IncEdge F, PosIdx e) ℝ :=
  blockDiagonal' fun e => posProjBlock r p e v

/-- **The bits that planting `e = (a, ℓ)` preserves**: all but `x_ℓ` and the bits of the other
points on `ℓ`. -/
def Preserved (e : IncEdge F) (v : IncVertex F) : Prop :=
  v ≠ Sum.inr e.1.2 ∧ ∀ u ∈ pointsOn e.1.2, u ≠ e.1.1 → v ≠ Sum.inl u

/-- On a negative input, a marked point is uncovered. -/
private lemma isFree_of_marked {x : IncVertex F → Bool} (hx : ¬ HasCollision (incGraph F) x)
    {u : F × F} (hu : x (Sum.inl u) = true) : IsFree x u := by
  intro h hh
  by_contra hc
  exact hx ⟨Sum.inl u, Sum.inr h, (incGraph_adj_inl_inr _ _).2 (mem_linesThrough.1 hh), hu,
    by simpa using hc⟩

/-- On a negative input, a covered point has `ξ_u = 0`. -/
private lemma xi_eq_zero_of_not_isFree {p : ℝ} {x : IncVertex F → Bool}
    (hx : ¬ HasCollision (incGraph F) x) {u : F × F} (hu : ¬ IsFree x u) : xi p x u = 0 := by
  have hxu : x (Sum.inl u) = false := by
    by_contra hc
    exact hu (isFree_of_marked hx (by simpa using hc))
  simp [xi, hxu, hu]

/-- Planting does not change `η_h` for `h ≠ ℓ`. -/
private lemma eta_plant {r : ℝ} {e : IncEdge F} {x : IncVertex F → Bool} {h : F × F}
    (hh : h ≠ e.1.2) : eta r (plant e x) h = eta r x h := by
  simp [eta, plant, hh]

/-- Planting does not change `ξ_u` for a point `u` off `ℓ`. -/
private lemma xi_plant {p : ℝ} {e : IncEdge F} {x : IncVertex F → Bool} {u : F × F}
    (hu : u ∉ pointsOn e.1.2) : xi p (plant e x) u = xi p x u := by
  have h1 : plant e x (Sum.inl u) = x (Sum.inl u) := by simp [plant, hu]
  have h2 : IsFree (plant e x) u ↔ IsFree x u := by
    refine forall₂_congr fun h hh => ?_
    have : h ≠ e.1.2 := by
      rintro rfl
      exact hu (mem_pointsOn.2 (mem_linesThrough.1 hh))
    simp [plant, this]
  simp only [xi, h1, h2]

/-- The two terms of a row of `B φ⁻` share the factor `X Y / s^{k+f}`. -/
private lemma bracket_alg (sp sq X Y P ξ s : ℝ) (k f : ℕ) :
    sp * (X * Y / s ^ k * (P / s ^ f)) + sq * (ξ * X * Y / s ^ (k + f)) =
      X * Y / s ^ (k + f) * (sp * P + sq * ξ) := by
  rw [pow_add]
  ring

/-- **Lemma 6.3, one row**: `∑_i B_{j i} φ⁻_i(x) = [x_a] φ^{aℓ}_j(plant x) / √(r r̄)` on a negative
input `x`. -/
private lemma plantB_row {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) (j : PosIdx e)
    (x : NegSupp F) :
    ∑ i, plantB r p e j i * phiNeg r p i x.1 =
      if x.1 (Sum.inl e.1.1) = true then phiPos r p e j (plant e x.1) / √(r * (1 - r))
      else 0 := by
  obtain ⟨⟨S, T⟩, hS, hT⟩ := j
  obtain ⟨x, hx⟩ := x
  obtain ⟨⟨a, ℓ⟩, haℓ⟩ := e
  simp only at hS hT ⊢
  set Fa := linesThrough a \ lineNbhd S with hFa
  have haℓ' : a ∈ pointsOn ℓ := mem_pointsOn.2 haℓ
  have haS : a ∉ S := fun h => disjoint_left.1 hS h haℓ'
  have hTa : Disjoint T (linesThrough a) := (disjoint_union_right.1 hT).1
  have hTS : Disjoint T (lineNbhd S) := (disjoint_union_right.1 hT).2
  have hNins : lineNbhd (insert a S) = linesThrough a ∪ lineNbhd S := biUnion_insert ..
  let i₀ : NegIdx F := ⟨(insert a S, T), by rw [hNins]; exact hT⟩
  have h2 : ∑ i : NegIdx F, (if i.1.1 = insert a S ∧ i.1.2 = T then (1 : ℝ) else 0) *
      phiNeg r p i x = phiNeg r p i₀ x := by
    rw [Fintype.sum_eq_single i₀]
    · simp [i₀]
    · intro i hi
      split_ifs with hc
      · exact absurd (Subtype.ext (Prod.ext hc.1 hc.2)) hi
      · rw [zero_mul]
  have h1 : ∑ i : NegIdx F, (if i.1.1 = S ∧ T ⊆ i.1.2 ∧ i.1.2 \ T ⊆ Fa
      then zF r Fa (i.1.2 \ T) else 0) * phiNeg r p i x =
      ∑ J ∈ Fa.powerset, zF r Fa J * ((∏ u ∈ S, xi p x u) *
        ((∏ h ∈ T, eta r x h) * ∏ h ∈ J, eta r x h) / √((1 - r) ^ (lineNbhd S).card)) := by
    simp only [ite_mul, zero_mul]
    rw [← sum_filter]
    refine sum_bij (fun i _ => i.1.2 \ T) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact mem_powerset.2 hi.2.2
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
      apply Subtype.ext
      apply Prod.ext
      · rw [hi₁.1, hi₂.1]
      · rw [← union_sdiff_of_subset hi₁.2.1, heq, union_sdiff_of_subset hi₂.2.1]
    · intro J hJ
      have hJ' := mem_powerset.1 hJ
      have hJT : Disjoint T J :=
        disjoint_of_subset_right (hJ'.trans sdiff_subset) hTa
      refine ⟨⟨(S, T ∪ J), ?_⟩, ?_, ?_⟩
      · exact disjoint_union_left.2 ⟨hTS, disjoint_of_subset_left hJ' sdiff_disjoint⟩
      · refine mem_filter.2 ⟨mem_univ _, rfl, subset_union_left, ?_⟩
        rw [union_sdiff_cancel_left hJT]
        exact hJ'
      · exact union_sdiff_cancel_left hJT
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨hi1, hi2, -⟩ := hi
      rw [phiNeg, hi1, ← prod_sdiff hi2]
      ring
  have h1r : 0 ≤ 1 - r := by linarith
  have hsplit : ∑ i, plantB r p ⟨(a, ℓ), haℓ⟩ ⟨(S, T), hS, hT⟩ i * phiNeg r p i x =
      √p * ∑ J ∈ Fa.powerset, zF r Fa J * ((∏ u ∈ S, xi p x u) *
        ((∏ h ∈ T, eta r x h) * ∏ h ∈ J, eta r x h) / √((1 - r) ^ (lineNbhd S).card)) +
      √(1 - p) * phiNeg r p i₀ x := by
    rw [← h1, ← h2, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [plantB, of_apply, ← hFa]
    ring
  have h3 : ∑ J ∈ Fa.powerset, zF r Fa J * ((∏ u ∈ S, xi p x u) *
        ((∏ h ∈ T, eta r x h) * ∏ h ∈ J, eta r x h) / √((1 - r) ^ (lineNbhd S).card)) =
      (∏ u ∈ S, xi p x u) * (∏ h ∈ T, eta r x h) / √((1 - r) ^ (lineNbhd S).card) *
        ∑ J ∈ Fa.powerset, zF r Fa J * ∏ h ∈ J, eta r x h := by
    rw [mul_sum]
    exact sum_congr rfl fun J _ => by ring
  have h4 : phiNeg r p i₀ x = xi p x a * (∏ u ∈ S, xi p x u) * (∏ h ∈ T, eta r x h) /
      √((1 - r) ^ (lineNbhd (insert a S)).card) := by
    simp only [phiNeg, i₀]
    rw [prod_insert haS]
  have hℓT : ℓ ∉ T := fun h => disjoint_left.1 hTa h (mem_linesThrough.2 haℓ)
  have h5 : phiPos r p ⟨(a, ℓ), haℓ⟩ ⟨(S, T), hS, hT⟩ (plant ⟨(a, ℓ), haℓ⟩ x) =
      (∏ u ∈ S, xi p x u) * (∏ h ∈ T, eta r x h) /
        √((1 - r) ^ (lineNbhd S \ linesThrough a).card) := by
    have hxi : ∀ u ∈ S, xi p (plant ⟨(a, ℓ), haℓ⟩ x) u = xi p x u := fun u hu =>
      xi_plant (e := ⟨(a, ℓ), haℓ⟩) (disjoint_left.1 hS hu)
    have heta : ∀ h ∈ T, eta r (plant ⟨(a, ℓ), haℓ⟩ x) h = eta r x h := fun h hh =>
      eta_plant (e := ⟨(a, ℓ), haℓ⟩) (fun he => hℓT (by rw [← show h = ℓ from he]; exact hh))
    simp only [phiPos]
    rw [prod_congr rfl hxi, prod_congr rfl heta]
  have hc1 : (lineNbhd (insert a S)).card = (lineNbhd S).card + Fa.card := by
    rw [hNins, ← card_sdiff_add_card, add_comm]
  have hc2 : (lineNbhd S).card + Fa.card =
      (lineNbhd S \ linesThrough a).card + Fintype.card F := by
    rw [← hc1, hNins, ← card_linesThrough F a, card_sdiff_add_card, union_comm]
  have hkey : √(r * (1 - r)) = √p * √(1 - r) ^ Fintype.card F := by
    have : r * (1 - r) = p * (1 - r) ^ Fintype.card F := by
      calc r * (1 - r) = p * (1 - r) ^ (Fintype.card F - 1) * (1 - r) := by rw [hbal]
        _ = _ := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    rw [this, Real.sqrt_mul hp0.le, sqrt_pow' h1r]
  rw [hsplit, h3, sum_zF_mul_eta hr0 hr1, h4, h5, hc1, hkey]
  simp only [sqrt_pow' h1r]
  rw [bracket_alg, hc2, pow_add]
  by_cases hX : (∏ u ∈ S, xi p x u) = 0
  · simp [hX]
  have hNS : ∀ h ∈ lineNbhd S, x (Sum.inr h) = false := by
    intro h hh
    obtain ⟨u, hu, huh⟩ := mem_lineNbhd.1 hh
    by_contra hc
    exact prod_ne_zero_iff.1 hX u hu
      (xi_eq_zero_of_not_isFree hx (fun hf => hc (hf h (mem_linesThrough.2 huh))))
  have hP : ∏ h ∈ Fa, (if x (Sum.inr h) = true then (0 : ℝ) else 1) =
      if IsFree x a then 1 else 0 := by
    split_ifs with hfa
    · exact prod_eq_one fun h hh => by simp [hfa h (mem_sdiff.1 hh).1]
    · simp only [IsFree, not_forall, Bool.not_eq_false] at hfa
      obtain ⟨h, hh, hxh⟩ := hfa
      have hhS : h ∉ lineNbhd S := fun hS' => by simp [hNS h hS'] at hxh
      exact prod_eq_zero (mem_sdiff.2 ⟨hh, hhS⟩) (by simp [hxh])
  have hsp : 0 < √p := Real.sqrt_pos.2 hp0
  have hsq : 0 < √(1 - p) := Real.sqrt_pos.2 (by linarith)
  have hs : 0 < √(1 - r) := Real.sqrt_pos.2 (by linarith)
  rw [hP]
  by_cases hxa : x (Sum.inl a) = true
  · have hfa := isFree_of_marked hx hxa
    simp only [xi, hxa, hfa, ↓reduceIte, Real.sqrt_mul hp0.le]
    field_simp
    rw [Real.sq_sqrt hp0.le]
    ring
  · have hxa' : x (Sum.inl a) = false := by simpa using hxa
    simp only [hxa', Bool.false_eq_true, ↓reduceIte]
    refine mul_eq_zero_of_right _ ?_
    rw [xi, Real.sqrt_mul hp0.le]
    simp only [hxa', Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · field_simp
      rw [Real.sq_sqrt hp0.le]
      ring
    · simp

/-- **Lemma 6.3** [CGKLPZ26]: `(B^{aℓ})*` acts on functions by planting. If `c` is the vector of
positive-basis coordinates of `g = ∑_j c_j φ^{aℓ}_j`, then the function with negative-basis
coordinates `(B^{aℓ})ᵀ c` is, on every negative input `x`, `(r r̄)^{−1/2} g(plant_{aℓ}(x))` if
`x_a = 1` and `0` otherwise. -/
theorem plantB_transpose_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) (c : PosIdx e → ℝ)
    (x : NegSupp F) :
    ∑ i, ((plantB r p e)ᵀ *ᵥ c) i * phiNeg r p i x.1 =
      if x.1 (Sum.inl e.1.1) = true then
        (∑ j, c j * phiPos r p e j (plant e x.1)) / √(r * (1 - r))
      else 0 := by
  simp only [mulVec, dotProduct, transpose_apply, sum_mul]
  rw [sum_comm]
  have h : ∀ j, ∑ i, plantB r p e j i * c j * phiNeg r p i x.1 =
      c j * ∑ i, plantB r p e j i * phiNeg r p i x.1 := fun j => by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [h, plantB_row hr0 hr1 hp0 hp1 hbal]
  split_ifs
  · rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · simp

/-- Planting does not change a preserved bit. -/
private theorem plant_apply_of_preserved {e : IncEdge F} {v : IncVertex F} (hv : Preserved e v)
    (x : IncVertex F → Bool) : plant e x v = x v := by
  rcases v with u | h
  · have h' : ¬ (u ∈ pointsOn e.1.2 ∧ u ≠ e.1.1) := fun ⟨hu, hua⟩ => hv.2 u hu hua rfl
    simp [plant, h']
  · have h' : h ≠ e.1.2 := fun hh => hv.1 (hh ▸ rfl)
    simp [plant, h']

/-- The planting kernel `K_{x,y} = [x_a] [plant x = y] √µ⁻(x) / (√(r r̄) √µ_e(y))`, from positive
inputs to negative inputs. -/
private def plantK (r p : ℝ) (e : IncEdge F) : Matrix (NegSupp F) (PosSupp e) ℝ :=
  Matrix.of fun x y =>
    if x.1 (Sum.inl e.1.1) = true ∧ plant e x.1 = y.1 then
      √(negMass F r p x.1) / (√(r * (1 - r)) * √(posMass r p e y.1))
    else 0

/-- **Lemma 6.3 in matrix form**: `B (U⁻)ᵀ = (U⁺_e)ᵀ Kᵀ`. -/
private theorem plantB_mul_Uneg_transpose {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) :
    plantB r p e * (Uneg F r p)ᵀ = (UposBlock r p e)ᵀ * (plantK r p e)ᵀ := by
  ext j x
  have h6 := plantB_transpose_apply hr0 hr1 hp0 hp1 hbal e (Pi.single j 1) x
  simp only [mulVec_single_one, col_apply, transpose_apply] at h6
  simp only [mul_apply, transpose_apply, Uneg, UposBlock, plantK, of_apply]
  have hL : ∑ i, plantB r p e j i * (√(negMass F r p x.1) * phiNeg r p i x.1) =
      √(negMass F r p x.1) * ∑ i, plantB r p e j i * phiNeg r p i x.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hL, h6]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases ha : x.1 (Sum.inl e.1.1) = true
  · have hy := isUniqueEdge_plant e x.2 ha
    rw [Finset.sum_eq_single ⟨plant e x.1, hy⟩]
    · have hpos : 0 < posMass r p e (plant e x.1) := (posMass_pos_iff hr0 hr1 hp0 hp1 e _).2 hy
      have hs : √(posMass r p e (plant e x.1)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      simp only [ha, true_and, ↓reduceIte]
      field_simp
    · intro y _ hy'
      have hne : ¬ (x.1 (Sum.inl e.1.1) = true ∧ plant e x.1 = y.1) :=
        fun h => hy' (Subtype.ext h.2.symm)
      simp only [hne, ↓reduceIte, mul_zero]
    · simp
  · simp [ha]

/-- **Lemma 6.3, factored**: `B = (U⁺_e)ᵀ Kᵀ U⁻`, since `(U⁻)ᵀ U⁻ = 1`. -/
private theorem plantB_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) :
    plantB r p e = (UposBlock r p e)ᵀ * (plantK r p e)ᵀ * Uneg F r p := by
  calc plantB r p e = plantB r p e * ((Uneg F r p)ᵀ * Uneg F r p) := by
        rw [Uneg_transpose_mul hr0 hr1 hp0 hp1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, plantB_mul_Uneg_transpose hr0 hr1 hp0 hp1 hbal e]

/-- **Lemma 6.3, preserved bits** [CGKLPZ26]: `Π⁺_v B^{aℓ} = B^{aℓ} Π⁻_v` for every bit `v` that
planting `aℓ` preserves. -/
theorem posProjBlock_mul_plantB {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    {v : IncVertex F} (hv : Preserved e v) :
    posProjBlock r p e v * plantB r p e = plantB r p e * negProj F r p v := by
  have hDK : diagonal (fun y : PosSupp e => if y.1 v = true then (1 : ℝ) else 0) *
      (plantK r p e)ᵀ =
      (plantK r p e)ᵀ * diagonal (fun x : NegSupp F => if x.1 v = true then (1 : ℝ) else 0) := by
    ext y x
    simp only [diagonal_mul, mul_diagonal, transpose_apply, plantK, of_apply]
    by_cases h : x.1 (Sum.inl e.1.1) = true ∧ plant e x.1 = y.1
    · rw [← h.2, plant_apply_of_preserved hv]
      ring
    · simp only [h, ↓reduceIte, mul_zero, zero_mul]
  unfold posProjBlock negProj
  rw [plantB_eq hr0 hr1 hp0 hp1 hbal e]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (UposBlock r p e) (UposBlock r p e)ᵀ,
    UposBlock_mul_transpose hr0 hr1 hp0 hp1 e, Matrix.one_mul,
    ← Matrix.mul_assoc (Uneg F r p) (Uneg F r p)ᵀ, Uneg_mul_transpose hr0 hr1 hp0 hp1,
    Matrix.one_mul, ← Matrix.mul_assoc _ (plantK r p e)ᵀ, hDK, Matrix.mul_assoc]

/-- **Lemma 6.3, the planted line** [CGKLPZ26]: `B^{aℓ} Π⁻_ℓ = 0`, since `x_a x_ℓ = 0` on negative
inputs. -/
theorem plantB_mul_negProj_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) :
    plantB r p e * negProj F r p (Sum.inr e.1.2) = 0 := by
  have hKD : (plantK r p e)ᵀ *
      diagonal (fun x : NegSupp F => if x.1 (Sum.inr e.1.2) = true then (1 : ℝ) else 0) = 0 := by
    ext y x
    simp only [mul_diagonal, transpose_apply, plantK, of_apply, Matrix.zero_apply]
    by_cases h : x.1 (Sum.inl e.1.1) = true
    · have hl : x.1 (Sum.inr e.1.2) = false := by
        by_contra hl
        exact x.2 ⟨_, _, (incGraph_adj_inl_inr _ _).2 e.2, h, by simpa using hl⟩
      simp [hl]
    · simp [h]
  unfold negProj
  rw [plantB_eq hr0 hr1 hp0 hp1 hbal e]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Uneg F r p) (Uneg F r p)ᵀ, Uneg_mul_transpose hr0 hr1 hp0 hp1,
    Matrix.one_mul, ← Matrix.mul_assoc (plantK r p e)ᵀ, hKD, Matrix.zero_mul, Matrix.mul_zero]

end

end QuantumQueryProblems.GraphCollision.Lower
