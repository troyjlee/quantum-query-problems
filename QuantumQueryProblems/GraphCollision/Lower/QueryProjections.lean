import QuantumQueryProblems.GraphCollision.Lower.Adversary

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The local query projections (Lemma 6.5)

[CGKLPZ26, Section 6.2]. The query projections `Π⁻_v` (`negProj`) and `Π⁺_v` (`posProjBlock`)
are multiplication by the queried bit `x_v`, written in the bases of Lemma 6.2. Lemma 6.5
computes them entry by entry. Each formula has the shape `[i, j in the same block] · (block
entry)`, where the block of an index is given by an explicit base, so the local blocks are
exhaustive and pairwise orthogonal.

* **A line query** `v = h`. If `h ∈ N(S)`, the line is unmarked wherever `φ_{S,T}` is nonzero,
  and the column of `(S, T)` vanishes. Otherwise `(S, T)` lies in the two-coordinate block
  `(S, T \ {h})`, `(S, T ∪ {h})`, on which `Π⁻_h = I − z zᵀ` with `z = (√r̄, −√r)`
  (`lineCoef`, `negProj_line_apply`).
* **A point query** `v = u`. The index `(S, T)` lies in the block with base point set `S \ {u}`
  and base line set `T \ N(u)`. On this block, `Π⁻_u = m mᵀ` (6.7), where `m = √p z_F ⊕ √p̄`
  and `F = N(u) \ N(S \ {u})`: the coefficient of `(S, T)` is `√p̄` if `u ∈ S` (the point
  coordinate) and `√p z_F(T ∩ N(u))` otherwise (`pointCoef`, `negProj_point_apply`).
* **Positive spaces.** For the planted pair `e = (a, ℓ)`, the projections at `a` and `ℓ` are the
  identity and those at the other points on `ℓ` and the other lines through `a` are zero
  (these bits are fixed). The remaining queries follow the same formulas, with the lines of
  `N(a)` deleted from `F` (`posProjBlock_line_apply`, `posProjBlock_point_apply`).

The six positive cases are exhaustive: a point is `a`, another point on `ℓ`, or off `ℓ`; a line
is `ℓ`, another line through `a`, or not through `a`.

**Proofs.** Each projection is `Uᵀ diag(x_v) U` with `Uᵀ U = 1`. If `C` is the stated matrix, the
pointwise identity `x_v φ_j(x) = ∑_i C i j φ_i(x)` on the support says `diag(x_v) U = U C`, so the
projection is `Uᵀ U C = C`. On the support a marked point is uncovered (on positive inputs, for
points off `ℓ`), which kills `ξ_w` when a line through `w` is marked. For line queries the sum has
the two terms `j` and `j` with `h` toggled. For point queries the block is reindexed by
`J = T ∩ N(u) ⊆ F` plus the point coordinate, and
`∑_{J ⊆ F} z_F(J) η_J = ∏_{h ∈ F} (1 − x_h) / √(r̄^|F|)` (`sum_zF_mul_eta`) gives the block value
`ξ_{S'} η_{T'} x_u / √(p r̄^|N(S' ∪ {u})|)`.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The line query vector** `z = (√r̄, −√r)` [CGKLPZ26, Section 6.2], at an index whose line
set `T` does not contain (`√r̄`) or contains (`−√r`) the queried line `h`. -/
def lineCoef (r : ℝ) (T : Finset (F × F)) (h : F × F) : ℝ :=
  if h ∈ T then -√r else √(1 - r)

/-- **The point query vector** `m = √p z_F ⊕ √p̄` [CGKLPZ26, (6.7)] at the index `(S, T)`, for the
queried point `u`, after deleting the lines of `A`: `√p̄` if `u ∈ S`, and otherwise
`√p z_F(T ∩ N(u))` with `F = N(u) \ (N(S) ∪ A)`. Negative spaces use `A = ∅`; the positive space
of `(a, ℓ)` uses `A = N(a)`. -/
def pointCoef (r p : ℝ) (A : Finset (F × F)) (u : F × F) (S T : Finset (F × F)) : ℝ :=
  if u ∈ S then √(1 - p)
  else √p * zF r (linesThrough u \ (lineNbhd S ∪ A)) (T ∩ linesThrough u)

/-! ## Line queries by a pointwise identity -/

/-- Conjugating `diag(d)` by an isometry `U` gives `C` when `diag(d) U = U C` entrywise. -/
private theorem lq_conj_diagonal_eq {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {U : Matrix σ ι ℝ} (hU : Uᵀ * U = 1) (d : σ → ℝ) (C : Matrix ι ι ℝ)
    (hC : ∀ x j, d x * U x j = ∑ i, U x i * C i j) : Uᵀ * diagonal d * U = C := by
  have h : diagonal d * U = U * C := by
    ext x j
    rw [diagonal_mul, mul_apply]
    exact hC x j
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Two sets with the same erasure of `h` and the same membership of `h` are equal. -/
private theorem lq_eq_of_erase_eq {A B : Finset (F × F)} {h : F × F}
    (he : A.erase h = B.erase h) (hm : h ∈ A ↔ h ∈ B) : A = B := by
  ext t
  by_cases ht : t = h
  · subst ht
    exact hm
  · have h1 := Finset.ext_iff.1 he t
    simp only [Finset.mem_erase, ne_eq, ht, not_false_eq_true, true_and] at h1
    exact h1

/-- The centred line function satisfies `x_h = r + √r √r̄ η_h`. -/
private theorem lq_eta_mul {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (x : IncVertex F → Bool)
    (h : F × F) :
    eta r x h * (√r * √(1 - r)) = (if x (Sum.inr h) = true then 1 else 0) - r := by
  have hpos : 0 < √r * √(1 - r) :=
    mul_pos (Real.sqrt_pos.2 hr0) (Real.sqrt_pos.2 (by linarith))
  rw [eta, ← Real.sqrt_mul hr0.le]
  rw [← Real.sqrt_mul hr0.le] at hpos
  field_simp

/-- **The line query identity**: for a family `φ_i = ξ_{S i} η_{T i} / n(S i)` that is closed
under toggling the line `h` and whose marked points in `S j` are uncovered,
`x_h φ_j = ∑_i φ_i C_{ij}` with `C` the line query formula of Lemma 6.5. -/
private theorem lq_line_identity {ι : Type*} [Fintype ι] [DecidableEq ι] {r p : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (S T : ι → Finset (F × F)) (n : Finset (F × F) → ℝ)
    (hST : ∀ i i', S i = S i' → T i = T i' → i = i') (x : IncVertex F → Bool) (h : F × F)
    (j : ι) (hx : ∀ w ∈ S j, x (Sum.inl w) = true → IsFree x w)
    (htog : h ∉ lineNbhd (S j) →
      ∃ j', S j' = S j ∧ T j' = if h ∈ T j then (T j).erase h else insert h (T j)) :
    (if x (Sum.inr h) = true then (1 : ℝ) else 0) *
        ((∏ u ∈ S j, xi p x u) * (∏ t ∈ T j, eta r x t) / n (S j)) =
      ∑ i, (∏ u ∈ S i, xi p x u) * (∏ t ∈ T i, eta r x t) / n (S i) *
        (if h ∉ lineNbhd (S j) ∧ S i = S j ∧ (T i).erase h = (T j).erase h then
          (if i = j then 1 else 0) - lineCoef r (T i) h * lineCoef r (T j) h else 0) := by
  by_cases hN : h ∈ lineNbhd (S j)
  · rw [Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun hc => hc.1 hN, mul_zero]]
    by_cases hxh : x (Sum.inr h) = true
    · obtain ⟨w, hw, hwh⟩ := mem_lineNbhd.1 hN
      have hnf : ¬ IsFree x w := fun hf => by
        have := hf h (mem_linesThrough.2 hwh)
        simp [hxh] at this
      have hxw : x (Sum.inl w) = false := by
        by_contra hc
        exact hnf (hx w hw (by simpa using hc))
      have hxi : xi p x w = 0 := by simp [xi, hxw, hnf]
      rw [Finset.prod_eq_zero hw hxi]
      simp
    · simp [hxh]
  obtain ⟨j', hSj', hTj'⟩ := htog hN
  have hE' : (T j').erase h = (T j).erase h := by
    rw [hTj']
    split_ifs
    · exact Finset.erase_idem
    · exact Finset.erase_insert_eq_erase _ _
  have hM' : h ∈ T j' ↔ h ∉ T j := by
    rw [hTj']
    split_ifs with hT <;> simp [hT]
  have hne : j ≠ j' := fun heq => by
    rw [← heq] at hM'
    exact iff_not_self hM'
  have hothers : ∀ c, S c = S j → (T c).erase h = (T j).erase h → c = j ∨ c = j' := by
    intro c hS hE
    by_cases hc : h ∈ T c ↔ h ∈ T j
    · exact Or.inl (hST c j hS (lq_eq_of_erase_eq hE hc))
    · exact Or.inr (hST c j' (hS.trans hSj'.symm)
        (lq_eq_of_erase_eq (hE.trans hE'.symm) (by tauto)))
  rw [Fintype.sum_eq_add j j' hne fun c hc => by
    rw [ite_eq_right fun hc' => (hothers c hc'.2.1 hc'.2.2).elim hc.1 hc.2, mul_zero]]
  have hcj : h ∉ lineNbhd (S j) ∧ S j = S j ∧ (T j).erase h = (T j).erase h := ⟨hN, rfl, rfl⟩
  have hcj' : h ∉ lineNbhd (S j) ∧ S j' = S j ∧ (T j').erase h = (T j).erase h :=
    ⟨hN, hSj', hE'⟩
  rw [ite_eq_left hcj, ite_eq_left hcj', ite_eq_left (rfl : j = j), ite_eq_right hne.symm, hSj']
  have hη := lq_eta_mul hr0 hr1 x h
  have hb : (if x (Sum.inr h) = true then (1 : ℝ) else 0) *
      (if x (Sum.inr h) = true then (1 : ℝ) else 0) =
      (if x (Sum.inr h) = true then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hr' : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hr'' : √(1 - r) * √(1 - r) = 1 - r := Real.mul_self_sqrt (by linarith)
  have hss : √r * √(1 - r) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.2 hr0) (Real.sqrt_pos.2 (by linarith))).ne'
  set b := (if x (Sum.inr h) = true then (1 : ℝ) else 0)
  set P := ∏ u ∈ S j, xi p x u
  set N := n (S j)
  by_cases hT : h ∈ T j
  · have hT' : T j' = (T j).erase h := by rw [hTj', ite_eq_left hT]
    have hprod : ∏ t ∈ T j, eta r x t = eta r x h * ∏ t ∈ T j', eta r x t := by
      rw [hT', Finset.mul_prod_erase _ _ hT]
    have hj'h : h ∉ T j' := by rw [hT']; exact Finset.notMem_erase _ _
    simp only [lineCoef, ite_eq_left hT, ite_eq_right hj'h]
    rw [hprod]
    set E := ∏ t ∈ T j', eta r x t
    have key : b * eta r x h = (1 - r) * eta r x h + √r * √(1 - r) := by
      refine mul_right_cancel₀ hss ?_
      linear_combination (b - (1 - r)) * hη + hb - √(1 - r) * √(1 - r) * hr' - r * hr''
    linear_combination P * E / N * key + P * eta r x h * E / N * hr'
  · have hT' : T j' = insert h (T j) := by rw [hTj', ite_eq_right hT]
    have hprod : ∏ t ∈ T j', eta r x t = eta r x h * ∏ t ∈ T j, eta r x t := by
      rw [hT', Finset.prod_insert hT]
    have hj'h : h ∈ T j' := by rw [hT']; exact Finset.mem_insert_self _ _
    simp only [lineCoef, ite_eq_left hj'h, ite_eq_right hT]
    rw [hprod]
    set E := ∏ t ∈ T j, eta r x t
    linear_combination (-(P * E / N)) * hη + P * E / N * hr''

/-- On a negative input, a marked point is uncovered. -/
private theorem lq_isFree_of_marked {x : IncVertex F → Bool}
    (hx : ¬ HasCollision (incGraph F) x) {u : F × F} (hu : x (Sum.inl u) = true) :
    IsFree x u := by
  intro h hh
  by_contra hc
  exact hx ⟨Sum.inl u, Sum.inr h, (incGraph_adj_inl_inr _ _).2 (mem_linesThrough.1 hh), hu,
    by simpa using hc⟩

/-- On a positive input of `e = (a, ℓ)`, a marked point off `ℓ` is uncovered. -/
private theorem lq_isFree_of_marked_pos {e : IncEdge F} {y : IncVertex F → Bool}
    (hy : IsUniqueEdge e y) {u : F × F} (hu : u ∉ pointsOn e.1.2)
    (hyu : y (Sum.inl u) = true) : IsFree y u := by
  intro h hh
  by_contra hc
  have hua := (hy.2.2 u h ⟨mem_linesThrough.1 hh, hyu, by simpa using hc⟩).1
  exact hu (by rw [hua]; exact mem_pointsOn.2 e.2)

/-- Toggling a line `h ∉ N(S)` in a negative index gives a negative index. -/
private theorem lq_negIdx_toggle (h : F × F) (j : NegIdx F) (hN : h ∉ lineNbhd j.1.1) :
    ∃ j' : NegIdx F, j'.1.1 = j.1.1 ∧
      j'.1.2 = if h ∈ j.1.2 then j.1.2.erase h else insert h j.1.2 := by
  refine ⟨⟨(j.1.1, if h ∈ j.1.2 then j.1.2.erase h else insert h j.1.2), ?_⟩, rfl, rfl⟩
  change Disjoint (if h ∈ j.1.2 then j.1.2.erase h else insert h j.1.2) (lineNbhd j.1.1)
  split_ifs
  · exact j.2.mono_left (Finset.erase_subset _ _)
  · exact Finset.disjoint_insert_left.2 ⟨hN, j.2⟩

/-- Toggling a line `h ∉ N(a) ∪ N(S)` in a positive index of `(a, ℓ)` gives a positive index. -/
private theorem lq_posIdx_toggle {e : IncEdge F} {h : F × F} (hh : h ∉ linesThrough e.1.1)
    (j : PosIdx e) (hN : h ∉ lineNbhd j.1.1) :
    ∃ j' : PosIdx e, j'.1.1 = j.1.1 ∧
      j'.1.2 = if h ∈ j.1.2 then j.1.2.erase h else insert h j.1.2 := by
  refine ⟨⟨(j.1.1, if h ∈ j.1.2 then j.1.2.erase h else insert h j.1.2), j.2.1, ?_⟩, rfl, rfl⟩
  change Disjoint (if h ∈ j.1.2 then j.1.2.erase h else insert h j.1.2)
    (linesThrough e.1.1 ∪ lineNbhd j.1.1)
  split_ifs
  · exact j.2.2.mono_left (Finset.erase_subset _ _)
  · exact Finset.disjoint_insert_left.2
      ⟨fun hm => (Finset.mem_union.1 hm).elim hh hN, j.2.2⟩

/-! ## Negative spaces -/

/-- **Lemma 6.5, line queries** [CGKLPZ26]: if `h ∉ N(S)`, `Π⁻_h` acts on the two coordinates
`(S, T \ {h})`, `(S, T ∪ {h})` as `I − z zᵀ`, `z = (√r̄, −√r)`; if `h ∈ N(S)`, the column of
`(S, T)` is zero. -/
theorem negProj_line_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (h : F × F) (i j : NegIdx F) :
    negProj F r p (Sum.inr h) i j =
      if h ∉ lineNbhd j.1.1 ∧ i.1.1 = j.1.1 ∧ i.1.2.erase h = j.1.2.erase h then
        (if i = j then 1 else 0) - lineCoef r i.1.2 h * lineCoef r j.1.2 h
      else 0 := by
  have key : negProj F r p (Sum.inr h) = Matrix.of fun i j : NegIdx F =>
      if h ∉ lineNbhd j.1.1 ∧ i.1.1 = j.1.1 ∧ i.1.2.erase h = j.1.2.erase h then
        (if i = j then 1 else 0) - lineCoef r i.1.2 h * lineCoef r j.1.2 h
      else 0 := by
    refine lq_conj_diagonal_eq (Uneg_transpose_mul hr0 hr1 hp0 hp1) _ _ fun x j => ?_
    have hid := lq_line_identity (p := p) hr0 hr1 (fun i : NegIdx F => i.1.1) (fun i => i.1.2)
      (fun S => √((1 - r) ^ (lineNbhd S).card)) (fun i i' hS hT => Subtype.ext (Prod.ext hS hT))
      x.1 h j (fun w _ hw => lq_isFree_of_marked x.2 hw) (lq_negIdx_toggle h j)
    simp only [Uneg, Matrix.of_apply]
    rw [mul_left_comm]
    refine (congrArg (√(negMass F r p x.1) * ·) hid).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  rw [key, Matrix.of_apply]

/-! ## Point queries by a pointwise identity -/

/-- `√(a ^ n) = √a ^ n` for `a ≥ 0`. -/
private lemma npq_sqrt_pow {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : √(a ^ n) = √a ^ n := by
  rw [show a ^ n = (√a ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ha],
    Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]

/-- On a negative input, a covered point has `ξ_u = 0`. -/
private lemma npq_xi_eq_zero {p : ℝ} {x : IncVertex F → Bool}
    (hx : ¬ HasCollision (incGraph F) x) {u : F × F} (hu : ¬ IsFree x u) : xi p x u = 0 := by
  have hxu : x (Sum.inl u) = false := by
    by_contra hc
    exact hu (lq_isFree_of_marked hx (by simpa using hc))
  simp [xi, hxu, hu]

/-- On a negative input, if `ξ_S ≠ 0` then every line of `N(S)` is unmarked. -/
private lemma npq_lineNbhd_unmarked {p : ℝ} {x : IncVertex F → Bool}
    (hx : ¬ HasCollision (incGraph F) x) {S : Finset (F × F)}
    (hX : (∏ w ∈ S, xi p x w) ≠ 0) : ∀ h ∈ lineNbhd S, x (Sum.inr h) = false := by
  intro h hh
  obtain ⟨w, hw, hwh⟩ := mem_lineNbhd.1 hh
  by_contra hc
  exact prod_ne_zero_iff.1 hX w hw
    (npq_xi_eq_zero hx (fun hf => hc (hf h (mem_linesThrough.2 hwh))))

/-- If the lines of `N(S)` are unmarked, the lines of `N(u) \ N(S)` are all unmarked iff `u` is
uncovered. -/
private lemma npq_prod_free {x : IncVertex F → Bool} {S : Finset (F × F)} (u : F × F)
    (hNS : ∀ h ∈ lineNbhd S, x (Sum.inr h) = false) :
    ∏ h ∈ linesThrough u \ lineNbhd S, (if x (Sum.inr h) = true then (0 : ℝ) else 1) =
      if IsFree x u then 1 else 0 := by
  split_ifs with hfa
  · exact prod_eq_one fun h hh => by simp [hfa h (mem_sdiff.1 hh).1]
  · simp only [IsFree, not_forall, Bool.not_eq_false] at hfa
    obtain ⟨h, hh, hxh⟩ := hfa
    have hhS : h ∉ lineNbhd S := fun hS' => by simp [hNS h hS'] at hxh
    exact prod_eq_zero (mem_sdiff.2 ⟨hh, hhS⟩) (by simp [hxh])

/-- The common value of a point block with base `(S, T)`:
`ψ = x_u ξ_S η_T / (√p √(r̄^{|N(S)|}) √(r̄^{|F|}))`, `F = N(u) \ N(S)`. -/
private def npq_psi (r p : ℝ) (u : F × F) (S T : Finset (F × F)) (x : IncVertex F → Bool) : ℝ :=
  (if x (Sum.inl u) = true then 1 else 0) * ((∏ w ∈ S, xi p x w) * (∏ h ∈ T, eta r x h)) /
    (√p * √((1 - r) ^ (lineNbhd S).card) * √((1 - r) ^ (linesThrough u \ lineNbhd S).card))

/-- `|N(S ∪ {u})| = |N(S)| + |N(u) \ N(S)|`. -/
private lemma npq_card_lineNbhd_insert (u : F × F) (S : Finset (F × F)) :
    (lineNbhd (insert u S)).card = (lineNbhd S).card + (linesThrough u \ lineNbhd S).card := by
  rw [show lineNbhd (insert u S) = linesThrough u ∪ lineNbhd S from biUnion_insert ..,
    ← card_sdiff_add_card, add_comm]

/-- **The block value**: on a negative input, the block vector `m = √p z_F ⊕ √p̄` paired with the
basis functions of the block with base `(S, T)` gives `ψ`. -/
private lemma npq_block_value {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    {x : IncVertex F → Bool} (hx : ¬ HasCollision (incGraph F) x) (u : F × F)
    (S T : Finset (F × F)) :
    √p * ∑ J ∈ (linesThrough u \ lineNbhd S).powerset, zF r (linesThrough u \ lineNbhd S) J *
        ((∏ w ∈ S, xi p x w) * ((∏ h ∈ T, eta r x h) * ∏ h ∈ J, eta r x h) /
          √((1 - r) ^ (lineNbhd S).card)) +
      √(1 - p) * (xi p x u * (∏ w ∈ S, xi p x w) * (∏ h ∈ T, eta r x h) /
        √((1 - r) ^ (lineNbhd (insert u S)).card)) =
      npq_psi r p u S T x := by
  rw [npq_psi]
  set Fs := linesThrough u \ lineNbhd S with hFs
  set X := ∏ w ∈ S, xi p x w with hXdef
  set Y := ∏ h ∈ T, eta r x h with hYdef
  have h1r : 0 ≤ 1 - r := by linarith
  have h3 : ∑ J ∈ Fs.powerset, zF r Fs J * (X * (Y * ∏ h ∈ J, eta r x h) /
      √((1 - r) ^ (lineNbhd S).card)) =
      X * Y / √((1 - r) ^ (lineNbhd S).card) *
        ∑ J ∈ Fs.powerset, zF r Fs J * ∏ h ∈ J, eta r x h := by
    rw [mul_sum]
    exact sum_congr rfl fun J _ => by ring
  have hsN : √((1 - r) ^ (lineNbhd S).card) ≠ 0 :=
    (Real.sqrt_pos.2 (pow_pos (by linarith) _)).ne'
  have hsF : √((1 - r) ^ Fs.card) ≠ 0 := (Real.sqrt_pos.2 (pow_pos (by linarith) _)).ne'
  have hsp : √p ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
  have hsq : √(1 - p) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hins : √((1 - r) ^ (lineNbhd (insert u S)).card) =
      √((1 - r) ^ (lineNbhd S).card) * √((1 - r) ^ Fs.card) := by
    rw [npq_card_lineNbhd_insert, pow_add, Real.sqrt_mul (pow_nonneg h1r _)]
  rw [h3, sum_zF_mul_eta hr0 hr1, hins]
  by_cases hX : X = 0
  · simp [hX]
  rw [npq_prod_free u (npq_lineNbhd_unmarked hx hX)]
  by_cases hxu : x (Sum.inl u) = true
  · have hfa := lq_isFree_of_marked hx hxu
    have hxi : xi p x u = (1 - p) / (√p * √(1 - p)) := by
      simp [xi, hxu, hfa, Real.sqrt_mul hp0.le]
    rw [hxi, ite_eq_left hfa, ite_eq_left hxu]
    field_simp
    rw [Real.sq_sqrt hp0.le]
    ring
  · have hxu' : x (Sum.inl u) = false := by simpa using hxu
    have hxi : xi p x u = (0 - p * (if IsFree x u then 1 else 0)) / (√p * √(1 - p)) := by
      simp [xi, hxu', Real.sqrt_mul hp0.le]
    rw [hxi, ite_eq_right hxu]
    split_ifs
    · field_simp
      rw [Real.sq_sqrt hp0.le]
      ring
    · simp

/-- **One coordinate of a point block**: on a negative input, `x_u φ_j = m_j ψ`, where `ψ` is the
value of the block of `j`, with base `(S \ {u}, T \ N(u))`. -/
private lemma npq_mul_phiNeg {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    {x : IncVertex F → Bool} (hx : ¬ HasCollision (incGraph F) x) (u : F × F) (j : NegIdx F) :
    (if x (Sum.inl u) = true then 1 else 0) * phiNeg r p j x =
      pointCoef r p ∅ u j.1.1 j.1.2 *
        npq_psi r p u (j.1.1.erase u) (j.1.2 \ linesThrough u) x := by
  obtain ⟨⟨S, T⟩, hST⟩ := j
  simp only at hST ⊢
  have h1r : 0 < 1 - r := by linarith
  have hsp : √p ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
  have hsq : √(1 - p) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hs : √(1 - r) ≠ 0 := (Real.sqrt_pos.2 h1r).ne'
  have hsr : √r ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
  by_cases huS : u ∈ S
  · have hsub : linesThrough u ⊆ lineNbhd S := subset_biUnion_of_mem linesThrough huS
    have hT : T \ linesThrough u = T :=
      sdiff_eq_self_of_disjoint (disjoint_of_subset_right hsub hST)
    have hN : (lineNbhd S).card = (lineNbhd (S.erase u)).card +
        (linesThrough u \ lineNbhd (S.erase u)).card := by
      rw [← npq_card_lineNbhd_insert, insert_erase huS]
    simp only [phiNeg, pointCoef, ite_eq_left huS, hT, npq_psi, ← mul_prod_erase S _ huS, hN,
      pow_add, Real.sqrt_mul (pow_nonneg h1r.le _)]
    have hsN : √((1 - r) ^ (lineNbhd (S.erase u)).card) ≠ 0 :=
      (Real.sqrt_pos.2 (pow_pos h1r _)).ne'
    have hsF : √((1 - r) ^ (linesThrough u \ lineNbhd (S.erase u)).card) ≠ 0 :=
      (Real.sqrt_pos.2 (pow_pos h1r _)).ne'
    by_cases hxu : x (Sum.inl u) = true
    · have hfa := lq_isFree_of_marked hx hxu
      have hxi : xi p x u = (1 - p) / (√p * √(1 - p)) := by
        simp [xi, hxu, hfa, Real.sqrt_mul hp0.le]
      rw [hxi, ite_eq_left hxu]
      field_simp
      rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - p)]
    · simp [hxu]
  · have hSe : S.erase u = S := erase_eq_of_notMem huS
    have hJF : T ∩ linesThrough u ⊆ linesThrough u \ lineNbhd S := fun h hh => by
      rw [mem_inter] at hh
      exact mem_sdiff.2 ⟨hh.2, fun hN => disjoint_left.1 hST hh.1 hN⟩
    simp only [phiNeg, pointCoef, ite_eq_right huS, hSe, npq_psi, union_empty,
      ← prod_inter_mul_prod_sdiff T (linesThrough u)]
    by_cases hxu : x (Sum.inl u) = true
    · have hfa := lq_isFree_of_marked hx hxu
      have heta : ∀ h ∈ T ∩ linesThrough u, eta r x h = -√r / √(1 - r) := by
        intro h hh
        have hxh : x (Sum.inr h) = false := hfa h (mem_inter.1 hh).2
        simp only [eta, hxh, Bool.false_eq_true, ↓reduceIte, Real.sqrt_mul hr0.le]
        field_simp
        rw [Real.sq_sqrt hr0.le]
        ring
      rw [prod_congr rfl heta, prod_const, ite_eq_left hxu, zF, npq_sqrt_pow h1r.le,
        npq_sqrt_pow h1r.le]
      set k := (T ∩ linesThrough u).card
      set f := (linesThrough u \ lineNbhd S).card
      have hkf : f = f - k + k := (Nat.sub_add_cancel (card_le_card hJF)).symm
      rw [hkf, pow_add, Nat.add_sub_cancel, div_pow]
      field_simp
    · simp [hxu]

/-- **The block of a base**: for a base `(S, T)` (`u ∉ S`, `T ∩ N(u) = ∅`), the coefficient
`[i in the block] m_i` splits into the line part `√p z_F(T_i \ T)` (`S_i = S`, `T ⊆ T_i`,
`T_i \ T ⊆ F`) and the point part `√p̄` (`S_i = S ∪ {u}`, `T_i = T`). -/
private lemma npq_coef_split {r p : ℝ} {u : F × F} {S T : Finset (F × F)} (huS : u ∉ S)
    (hTu : Disjoint T (linesThrough u)) (i : NegIdx F) :
    (if i.1.1.erase u = S ∧ i.1.2 \ linesThrough u = T then
      pointCoef r p ∅ u i.1.1 i.1.2 else 0) =
      √p * (if i.1.1 = S ∧ T ⊆ i.1.2 ∧ i.1.2 \ T ⊆ linesThrough u \ lineNbhd S then
        zF r (linesThrough u \ lineNbhd S) (i.1.2 \ T) else 0) +
      √(1 - p) * (if i.1.1 = insert u S ∧ i.1.2 = T then 1 else 0) := by
  obtain ⟨⟨S₀, T₀⟩, hi⟩ := i
  simp only at hi ⊢
  by_cases hu : u ∈ S₀
  · have hsub : linesThrough u ⊆ lineNbhd S₀ := subset_biUnion_of_mem linesThrough hu
    have hT₀ : T₀ \ linesThrough u = T₀ :=
      sdiff_eq_self_of_disjoint (disjoint_of_subset_right hsub hi)
    have hA : ¬ (S₀ = S ∧ T ⊆ T₀ ∧ T₀ \ T ⊆ linesThrough u \ lineNbhd S) :=
      fun h => huS (h.1 ▸ hu)
    have hiff : S₀.erase u = S ↔ S₀ = insert u S :=
      ⟨fun h => by rw [← h, insert_erase hu], fun h => by rw [h, erase_insert huS]⟩
    rw [hT₀, pointCoef, ite_eq_left hu, ite_eq_right hA]
    by_cases hB : S₀ = insert u S ∧ T₀ = T
    · rw [ite_eq_left ⟨hiff.2 hB.1, hB.2⟩, ite_eq_left hB]
      ring
    · rw [ite_eq_right fun h => hB ⟨hiff.1 h.1, h.2⟩, ite_eq_right hB]
      ring
  · have hB : ¬ (S₀ = insert u S ∧ T₀ = T) := fun h => hu (h.1 ▸ mem_insert_self u S)
    rw [erase_eq_of_notMem hu, pointCoef, ite_eq_right hu, ite_eq_right hB, union_empty]
    by_cases hS : S₀ = S
    · subst hS
      by_cases hc : T₀ \ linesThrough u = T
      · have hTT : T ⊆ T₀ := hc ▸ sdiff_subset
        have hdiff : T₀ \ T = T₀ ∩ linesThrough u := by rw [← hc, sdiff_sdiff_self_left]
        have hsub : T₀ \ T ⊆ linesThrough u \ lineNbhd S₀ := by
          rw [hdiff]
          intro h hh
          rw [mem_inter] at hh
          exact mem_sdiff.2 ⟨hh.2, fun hN => disjoint_left.1 hi hh.1 hN⟩
        rw [ite_eq_left ⟨rfl, hc⟩, ite_eq_left ⟨rfl, hTT, hsub⟩, hdiff]
        ring
      · have hA : ¬ (S₀ = S₀ ∧ T ⊆ T₀ ∧ T₀ \ T ⊆ linesThrough u \ lineNbhd S₀) := by
          rintro ⟨-, hTT, hsub⟩
          refine hc (ext fun h => ⟨fun hh => ?_, fun hh => ?_⟩)
          · rw [mem_sdiff] at hh
            by_contra hhT
            exact hh.2 (mem_sdiff.1 (hsub (mem_sdiff.2 ⟨hh.1, hhT⟩))).1
          · exact mem_sdiff.2 ⟨hTT hh, disjoint_left.1 hTu hh⟩
        rw [ite_eq_right fun h => hc h.2, ite_eq_right hA]
        ring
    · rw [ite_eq_right fun h => hS h.1, ite_eq_right fun h => hS h.1]
      ring

/-- **The block sum**: on a negative input, `∑_{i in the block of (S, T)} m_i φ_i = ψ`. -/
private lemma npq_block_sum {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    {x : IncVertex F → Bool} (hx : ¬ HasCollision (incGraph F) x) {u : F × F}
    {S T : Finset (F × F)} (huS : u ∉ S) (hTu : Disjoint T (linesThrough u))
    (hTS : Disjoint T (lineNbhd S)) :
    ∑ i : NegIdx F, (if i.1.1.erase u = S ∧ i.1.2 \ linesThrough u = T then
      pointCoef r p ∅ u i.1.1 i.1.2 else 0) * phiNeg r p i x = npq_psi r p u S T x := by
  set Fa := linesThrough u \ lineNbhd S with hFa
  have hNins : lineNbhd (insert u S) = linesThrough u ∪ lineNbhd S := biUnion_insert ..
  let i₀ : NegIdx F := ⟨(insert u S, T), by rw [hNins]; exact disjoint_union_right.2 ⟨hTu, hTS⟩⟩
  have h2 : ∑ i : NegIdx F, (if i.1.1 = insert u S ∧ i.1.2 = T then (1 : ℝ) else 0) *
      phiNeg r p i x = xi p x u * (∏ w ∈ S, xi p x w) * (∏ h ∈ T, eta r x h) /
        √((1 - r) ^ (lineNbhd (insert u S)).card) := by
    rw [Fintype.sum_eq_single i₀]
    · simp [i₀, phiNeg, prod_insert huS]
    · intro i hi
      split_ifs with hc
      · exact absurd (Subtype.ext (Prod.ext hc.1 hc.2)) hi
      · rw [zero_mul]
  have h1 : ∑ i : NegIdx F, (if i.1.1 = S ∧ T ⊆ i.1.2 ∧ i.1.2 \ T ⊆ Fa
      then zF r Fa (i.1.2 \ T) else 0) * phiNeg r p i x =
      ∑ J ∈ Fa.powerset, zF r Fa J * ((∏ w ∈ S, xi p x w) *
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
        disjoint_of_subset_right (hJ'.trans sdiff_subset) hTu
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
  rw [← npq_block_value hr0 hr1 hp0 hp1 hx u S T, ← hFa, ← h1, ← h2, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [npq_coef_split huS hTu i]
  ring

/-- **Lemma 6.5, point queries** [CGKLPZ26, (6.7)]: `Π⁻_u` is block diagonal, the block of
`(S, T)` having base `(S \ {u}, T \ N(u))`, and it is `m mᵀ` on each block. -/
theorem negProj_point_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) (i j : NegIdx F) :
    negProj F r p (Sum.inl u) i j =
      if i.1.1.erase u = j.1.1.erase u ∧ i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
        pointCoef r p ∅ u i.1.1 i.1.2 * pointCoef r p ∅ u j.1.1 j.1.2
      else 0 := by
  set C : Matrix (NegIdx F) (NegIdx F) ℝ := Matrix.of fun i j =>
    if i.1.1.erase u = j.1.1.erase u ∧ i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
      pointCoef r p ∅ u i.1.1 i.1.2 * pointCoef r p ∅ u j.1.1 j.1.2
    else 0 with hC
  have hDU : diagonal (fun x : NegSupp F => if x.1 (Sum.inl u) = true then (1 : ℝ) else 0) *
      Uneg F r p = Uneg F r p * C := by
    ext x j
    rw [diagonal_mul, mul_apply]
    simp only [Uneg, of_apply, hC]
    have hTS : Disjoint (j.1.2 \ linesThrough u) (lineNbhd (j.1.1.erase u)) :=
      disjoint_of_subset_left sdiff_subset
        (disjoint_of_subset_right (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))
          j.2)
    have hblock := npq_block_sum hr0 hr1 hp0 hp1 x.2 (notMem_erase u j.1.1) sdiff_disjoint hTS
    calc (if x.1 (Sum.inl u) = true then (1 : ℝ) else 0) *
          (√(negMass F r p x.1) * phiNeg r p j x.1)
        = √(negMass F r p x.1) *
          ((if x.1 (Sum.inl u) = true then 1 else 0) * phiNeg r p j x.1) := by ring
      _ = √(negMass F r p x.1) * (pointCoef r p ∅ u j.1.1 j.1.2 *
          ∑ i : NegIdx F, (if i.1.1.erase u = j.1.1.erase u ∧
            i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
              pointCoef r p ∅ u i.1.1 i.1.2 else 0) * phiNeg r p i x.1) := by
        rw [npq_mul_phiNeg hr0 hr1 hp0 hp1 x.2 u j, hblock]
      _ = _ := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
  have hP : negProj F r p (Sum.inl u) = C := by
    rw [negProj, Matrix.mul_assoc, hDU, ← Matrix.mul_assoc, Uneg_transpose_mul hr0 hr1 hp0 hp1,
      Matrix.one_mul]
  rw [hP, hC, of_apply]

/-! ## Positive spaces -/

/-- **Lemma 6.5, the planted point** [CGKLPZ26]: `y_a = 1` on the support of `µ_{aℓ}`, so
`Π⁺_a` is the identity. -/
theorem posProjBlock_planted_point {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) : posProjBlock r p e (Sum.inl e.1.1) = 1 := by
  have hd : (diagonal fun y : PosSupp e => if y.1 (Sum.inl e.1.1) = true then (1 : ℝ) else 0) =
      1 := by
    rw [← diagonal_one]
    congr 1
    funext y
    rw [ite_eq_left y.2.1]
  rw [posProjBlock, hd, Matrix.mul_one, UposBlock_transpose_mul hr0 hr1 hp0 hp1]

/-- **Lemma 6.5, the planted line** [CGKLPZ26]: `Π⁺_ℓ` is the identity. -/
theorem posProjBlock_planted_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) : posProjBlock r p e (Sum.inr e.1.2) = 1 := by
  have hd : (diagonal fun y : PosSupp e => if y.1 (Sum.inr e.1.2) = true then (1 : ℝ) else 0) =
      1 := by
    rw [← diagonal_one]
    congr 1
    funext y
    rw [ite_eq_left y.2.2.1]
  rw [posProjBlock, hd, Matrix.mul_one, UposBlock_transpose_mul hr0 hr1 hp0 hp1]

/-- **Lemma 6.5, the other points on the planted line** [CGKLPZ26]: they are unmarked on the
support of `µ_{aℓ}`, so their projections are zero. -/
theorem posProjBlock_point_on_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∈ pointsOn e.1.2) (hua : u ≠ e.1.1) :
    posProjBlock r p e (Sum.inl u) = 0 := by
  refine lq_conj_diagonal_eq (UposBlock_transpose_mul hr0 hr1 hp0 hp1 e) _ 0 fun y j => ?_
  rw [ite_eq_right fun hc => hua (y.2.2.2 u e.1.2 ⟨mem_pointsOn.1 hu, hc, y.2.2.1⟩).1,
    zero_mul]
  simp

/-- **Lemma 6.5, the other lines through the planted point** [CGKLPZ26]: their projections are
zero. -/
theorem posProjBlock_line_through {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hh : h ∈ linesThrough e.1.1) (hhl : h ≠ e.1.2) :
    posProjBlock r p e (Sum.inr h) = 0 := by
  refine lq_conj_diagonal_eq (UposBlock_transpose_mul hr0 hr1 hp0 hp1 e) _ 0 fun y j => ?_
  rw [ite_eq_right fun hc => hhl (y.2.2.2 e.1.1 h ⟨mem_linesThrough.1 hh, y.2.1, hc⟩).2,
    zero_mul]
  simp

/-- **Lemma 6.5, positive line queries** [CGKLPZ26]: for a line `h` not through `a`, the formula
of `negProj_line_apply`. -/
theorem posProjBlock_line_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hh : h ∉ linesThrough e.1.1) (i j : PosIdx e) :
    posProjBlock r p e (Sum.inr h) i j =
      if h ∉ lineNbhd j.1.1 ∧ i.1.1 = j.1.1 ∧ i.1.2.erase h = j.1.2.erase h then
        (if i = j then 1 else 0) - lineCoef r i.1.2 h * lineCoef r j.1.2 h
      else 0 := by
  have key : posProjBlock r p e (Sum.inr h) = Matrix.of fun i j : PosIdx e =>
      if h ∉ lineNbhd j.1.1 ∧ i.1.1 = j.1.1 ∧ i.1.2.erase h = j.1.2.erase h then
        (if i = j then 1 else 0) - lineCoef r i.1.2 h * lineCoef r j.1.2 h
      else 0 := by
    refine lq_conj_diagonal_eq (UposBlock_transpose_mul hr0 hr1 hp0 hp1 e) _ _ fun y j => ?_
    have hid := lq_line_identity (p := p) hr0 hr1 (fun i : PosIdx e => i.1.1) (fun i => i.1.2)
      (fun S => √((1 - r) ^ (lineNbhd S \ linesThrough e.1.1).card))
      (fun i i' hS hT => Subtype.ext (Prod.ext hS hT)) y.1 h j
      (fun w hw hyw => lq_isFree_of_marked_pos y.2 (Finset.disjoint_left.1 j.2.1 hw) hyw)
      (lq_posIdx_toggle hh j)
    simp only [UposBlock, Matrix.of_apply]
    rw [mul_left_comm]
    refine (congrArg (√(posMass r p e y.1) * ·) hid).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  rw [key, Matrix.of_apply]

/-- On the support of `µ_{aℓ}`, a line through `a` other than `ℓ` is unmarked. -/
private lemma ppq_line_false {e : IncEdge F} {y : IncVertex F → Bool} (hy : IsUniqueEdge e y)
    {h : F × F} (hh : h ∈ linesThrough e.1.1) (hne : h ≠ e.1.2) : y (Sum.inr h) = false := by
  by_contra hc
  exact hne (hy.2.2 e.1.1 h ⟨mem_linesThrough.1 hh, hy.1, by simpa using hc⟩).2

/-- On the support of `µ_{aℓ}`, a covered point off `ℓ` has `ξ_w = 0`. -/
private lemma ppq_xi_eq_zero {p : ℝ} {e : IncEdge F} {y : IncVertex F → Bool}
    (hy : IsUniqueEdge e y) {w : F × F} (hw : w ∉ pointsOn e.1.2) (hf : ¬ IsFree y w) :
    xi p y w = 0 := by
  have hyw : y (Sum.inl w) = false := by
    by_contra hc
    exact hf (lq_isFree_of_marked_pos hy hw (by simpa using hc))
  simp [xi, hyw, hf]

/-- On the support of `µ_{aℓ}`, if `ξ_{S'} ≠ 0` (with `S'` off `ℓ`) and `u ∉ ℓ`, the lines of
`N(u) ∩ (N(S') ∪ N(a))` are unmarked, so `∏_{h ∈ F} (1 − y_h) = free_u(y)` for
`F = N(u) \ (N(S') ∪ N(a))`. -/
private lemma ppq_prod_eq_free {p : ℝ} {e : IncEdge F} {y : IncVertex F → Bool}
    (hy : IsUniqueEdge e y) {u : F × F} (hu : u ∉ pointsOn e.1.2) {S' : Finset (F × F)}
    (hS : Disjoint S' (pointsOn e.1.2)) (hX : ∏ w ∈ S', xi p y w ≠ 0) :
    ∏ h ∈ linesThrough u \ (lineNbhd S' ∪ linesThrough e.1.1),
        (if y (Sum.inr h) = true then (0 : ℝ) else 1) = if IsFree y u then 1 else 0 := by
  have hNS : ∀ h ∈ lineNbhd S', y (Sum.inr h) = false := by
    intro h hh
    obtain ⟨w, hw, hwh⟩ := mem_lineNbhd.1 hh
    by_contra hc
    exact prod_ne_zero_iff.1 hX w hw
      (ppq_xi_eq_zero hy (disjoint_left.1 hS hw) fun hf => hc (hf h (mem_linesThrough.2 hwh)))
  have hNA : ∀ h ∈ linesThrough u, h ∈ linesThrough e.1.1 → y (Sum.inr h) = false := by
    intro h hhu hha
    refine ppq_line_false hy hha fun hne => hu ?_
    rw [← hne]
    exact mem_pointsOn.2 (mem_linesThrough.1 hhu)
  split_ifs with hfu
  · exact prod_eq_one fun h hh => by simp [hfu h (mem_sdiff.1 hh).1]
  · simp only [IsFree, not_forall, Bool.not_eq_false] at hfu
    obtain ⟨h, hh, hyh⟩ := hfu
    have hhS : h ∉ lineNbhd S' := fun hS' => by simp [hNS h hS'] at hyh
    have hhA : h ∉ linesThrough e.1.1 := fun hA => by simp [hNA h hh hA] at hyh
    exact prod_eq_zero (mem_sdiff.2 ⟨hh, by simp [hhS, hhA]⟩) (by simp [hyh])

/-- On the support of `µ_{aℓ}`, for `u ∉ ℓ`: `√p free_u + √p̄ ξ_u = y_u / √p`. -/
private lemma ppq_combine {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e : IncEdge F}
    {y : IncVertex F → Bool} (hy : IsUniqueEdge e y) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    √p * (if IsFree y u then 1 else 0) + √(1 - p) * xi p y u =
      (if y (Sum.inl u) = true then 1 else 0) / √p := by
  have hsp : 0 < √p := Real.sqrt_pos.2 hp0
  have hsq : 0 < √(1 - p) := Real.sqrt_pos.2 (by linarith)
  have hpp := Real.sq_sqrt hp0.le
  rw [xi, Real.sqrt_mul hp0.le]
  by_cases hyu : y (Sum.inl u) = true
  · simp only [hyu, lq_isFree_of_marked_pos hy hu hyu, ↓reduceIte]
    field_simp
    linarith
  · by_cases hf : IsFree y u
    · simp only [hyu, hf, ↓reduceIte]
      field_simp
      linarith
    · simp [hyu, hf]

/-- `N(S' ∪ {u}) \ N(a) = (N(S') \ N(a)) ⊔ (N(u) \ (N(S') ∪ N(a)))`, counted. -/
private lemma ppq_card (A : Finset (F × F)) (u : F × F) (S' : Finset (F × F)) :
    (lineNbhd (insert u S') \ A).card =
      (lineNbhd S' \ A).card + (linesThrough u \ (lineNbhd S' ∪ A)).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext h
    simp only [lineNbhd, biUnion_insert, mem_sdiff, mem_union]
    tauto
  · rw [disjoint_left]
    intro h h1 h2
    simp only [mem_sdiff, mem_union] at h1 h2
    tauto

/-- **The block sum, reindexed.** For a base `(S', T')` (`u ∉ S'`, `S'` off `ℓ`, `T'` off
`N(a) ∪ N(S') ∪ N(u)`), the indices `i` with base `(S', T')` are the `(S', T' ∪ J)`, `J ⊆ F`
(coefficient `√p z_F(J)`), and `(S' ∪ {u}, T')` (coefficient `√p̄`), `F = N(u) \ (N(S') ∪ N(a))`.
-/
private lemma ppq_block_sum_raw (r p : ℝ) (e : IncEdge F) {u : F × F}
    (hu : u ∉ pointsOn e.1.2) {S' T' : Finset (F × F)} (huS : u ∉ S')
    (hS : Disjoint S' (pointsOn e.1.2)) (hTA : Disjoint T' (linesThrough e.1.1))
    (hTS : Disjoint T' (lineNbhd S')) (hTu : Disjoint T' (linesThrough u))
    (y : IncVertex F → Bool) :
    ∑ i : PosIdx e, (if i.1.1.erase u = S' ∧ i.1.2 \ linesThrough u = T' then
        pointCoef r p (linesThrough e.1.1) u i.1.1 i.1.2 * phiPos r p e i y else 0) =
      √p * ∑ J ∈ (linesThrough u \ (lineNbhd S' ∪ linesThrough e.1.1)).powerset,
          zF r (linesThrough u \ (lineNbhd S' ∪ linesThrough e.1.1)) J *
            ((∏ w ∈ S', xi p y w) * ((∏ h ∈ T', eta r y h) * ∏ h ∈ J, eta r y h) /
              √((1 - r) ^ (lineNbhd S' \ linesThrough e.1.1).card)) +
      √(1 - p) * (xi p y u * (∏ w ∈ S', xi p y w) * (∏ h ∈ T', eta r y h) /
              √((1 - r) ^ (lineNbhd (insert u S') \ linesThrough e.1.1).card)) := by
  set A := linesThrough e.1.1
  have hNins : lineNbhd (insert u S') = linesThrough u ∪ lineNbhd S' := biUnion_insert ..
  -- the point coordinate `(S' ∪ {u}, T')`
  have hT₂ : Disjoint T' (A ∪ lineNbhd (insert u S')) := by
    rw [hNins]
    exact disjoint_union_right.2 ⟨hTA, disjoint_union_right.2 ⟨hTu, hTS⟩⟩
  let i₂ : PosIdx e := ⟨(insert u S', T'), disjoint_insert_left.2 ⟨hu, hS⟩, hT₂⟩
  -- split the block into its two kinds of coordinates
  have hsplit : ∀ i : PosIdx e,
      (if i.1.1.erase u = S' ∧ i.1.2 \ linesThrough u = T' then
        pointCoef r p A u i.1.1 i.1.2 * phiPos r p e i y else 0) =
      (if i.1.1 = S' ∧ i.1.2 \ linesThrough u = T' then
        pointCoef r p A u i.1.1 i.1.2 * phiPos r p e i y else 0) +
      (if i = i₂ then pointCoef r p A u i.1.1 i.1.2 * phiPos r p e i y else 0) := by
    intro i
    by_cases hui : u ∈ i.1.1
    · have h1 : ¬ (i.1.1 = S' ∧ i.1.2 \ linesThrough u = T') := fun h => huS (h.1 ▸ hui)
      have hdis : Disjoint i.1.2 (linesThrough u) :=
        disjoint_of_subset_right ((subset_biUnion_of_mem linesThrough hui).trans
          subset_union_right) i.2.2
      have h2 : (i.1.1.erase u = S' ∧ i.1.2 \ linesThrough u = T') ↔ i = i₂ := by
        constructor
        · rintro ⟨h1, h2⟩
          apply Subtype.ext
          apply Prod.ext
          · change i.1.1 = insert u S'
            rw [← h1, insert_erase hui]
          · change i.1.2 = T'
            rw [← h2, sdiff_eq_self_of_disjoint hdis]
        · rintro rfl
          exact ⟨erase_insert huS, sdiff_eq_self_of_disjoint hTu⟩
      rw [ite_eq_right h1, zero_add]
      exact if_congr h2 rfl rfl
    · have h1 : i.1.1.erase u = i.1.1 := erase_eq_of_notMem hui
      have h2 : i ≠ i₂ := by
        rintro rfl
        exact hui (mem_insert_self u S')
      rw [h1, ite_eq_right h2, add_zero]
  rw [sum_congr rfl fun i _ => hsplit i, sum_add_distrib, Fintype.sum_ite_eq']
  congr 1
  · -- the line coordinates `(S', T' ∪ J)`, `J ⊆ F`
    rw [← sum_filter, mul_sum]
    refine sum_bij (fun i _ => i.1.2 ∩ linesThrough u) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      refine mem_powerset.2 fun h hh => ?_
      have hh' := mem_inter.1 hh
      have hdis := i.2.2
      rw [hi.1] at hdis
      refine mem_sdiff.2 ⟨hh'.2, fun hmem => disjoint_left.1 hdis hh'.1 ?_⟩
      rw [mem_union] at hmem ⊢
      exact hmem.symm
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
      apply Subtype.ext
      apply Prod.ext
      · rw [hi₁.1, hi₂.1]
      · rw [← sdiff_union_inter i₁.1.2 (linesThrough u), hi₁.2, heq,
          ← hi₂.2, sdiff_union_inter]
    · intro J hJ
      have hJ' := mem_powerset.1 hJ
      have hJu : J ⊆ linesThrough u := hJ'.trans sdiff_subset
      have hJd : Disjoint J (A ∪ lineNbhd S') := by
        rw [union_comm]
        exact disjoint_of_subset_left hJ' sdiff_disjoint
      refine ⟨⟨(S', T' ∪ J), hS, disjoint_union_left.2
        ⟨disjoint_union_right.2 ⟨hTA, hTS⟩, hJd⟩⟩, ?_, ?_⟩
      · refine mem_filter.2 ⟨mem_univ _, rfl, ?_⟩
        change (T' ∪ J) \ linesThrough u = T'
        rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hTu,
          sdiff_eq_empty_iff_subset.2 hJu, union_empty]
      · change (T' ∪ J) ∩ linesThrough u = J
        rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hTu, empty_union,
          inter_eq_left.2 hJu]
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have hui : u ∉ i.1.1 := fun h => huS (hi.1 ▸ h)
      rw [pointCoef, ite_eq_right hui, phiPos, hi.1,
        ← prod_inter_mul_prod_sdiff i.1.2 (linesThrough u), hi.2]
      ring
  · -- the point coordinate
    simp only [i₂, pointCoef, phiPos, mem_insert_self, ↓reduceIte, prod_insert huS]

/-- **The block sum in closed form**: with `g = ξ_{S'} η_{T'}`, `k = |N(S') \ N(a)|`,
`F = N(u) \ (N(S') ∪ N(a))`, it is `g / √r̄^{k+|F|} · (√p ∏_{h ∈ F} (1 − y_h) + √p̄ ξ_u)`. -/
private lemma ppq_block_sum {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : IncEdge F) {u : F × F}
    (hu : u ∉ pointsOn e.1.2) {S' T' : Finset (F × F)} (huS : u ∉ S')
    (hS : Disjoint S' (pointsOn e.1.2)) (hTA : Disjoint T' (linesThrough e.1.1))
    (hTS : Disjoint T' (lineNbhd S')) (hTu : Disjoint T' (linesThrough u))
    (y : IncVertex F → Bool) :
    ∑ i : PosIdx e, (if i.1.1.erase u = S' ∧ i.1.2 \ linesThrough u = T' then
        pointCoef r p (linesThrough e.1.1) u i.1.1 i.1.2 * phiPos r p e i y else 0) =
      (∏ w ∈ S', xi p y w) * (∏ h ∈ T', eta r y h) /
        √(1 - r) ^ ((lineNbhd S' \ linesThrough e.1.1).card +
          (linesThrough u \ (lineNbhd S' ∪ linesThrough e.1.1)).card) *
        (√p * ∏ h ∈ linesThrough u \ (lineNbhd S' ∪ linesThrough e.1.1),
            (if y (Sum.inr h) = true then (0 : ℝ) else 1) + √(1 - p) * xi p y u) := by
  have h1r : 0 ≤ 1 - r := by linarith
  have hs : 0 < √(1 - r) := Real.sqrt_pos.2 (by linarith)
  rw [ppq_block_sum_raw r p e hu huS hS hTA hTS hTu y, ppq_card]
  have h3 : ∀ (L : Finset (F × F)) (X Y Z : ℝ),
      ∑ J ∈ L.powerset, zF r L J * (X * (Y * ∏ h ∈ J, eta r y h) / Z) =
        X * Y / Z * ∑ J ∈ L.powerset, zF r L J * ∏ h ∈ J, eta r y h := by
    intro L X Y Z
    rw [mul_sum]
    exact sum_congr rfl fun J _ => by ring
  rw [h3, sum_zF_mul_eta hr0 hr1]
  simp only [npq_sqrt_pow h1r]
  rw [pow_add]
  field_simp

/-- **The pointwise identity behind (6.7)**, positive spaces: on the support of `µ_{aℓ}` and for
`u ∉ ℓ`, `y_u φ_j(y) = ∑_i C_{ij} φ_i(y)`, where `C` is the stated block matrix `m mᵀ`. -/
private lemma ppq_pointwise {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) {y : IncVertex F → Bool}
    (hy : IsUniqueEdge e y) (j : PosIdx e) :
    (if y (Sum.inl u) = true then 1 else 0) * phiPos r p e j y =
      ∑ i : PosIdx e, phiPos r p e i y *
        (if i.1.1.erase u = j.1.1.erase u ∧ i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
          pointCoef r p (linesThrough e.1.1) u i.1.1 i.1.2 *
            pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2 else 0) := by
  have hR : ∑ i : PosIdx e, phiPos r p e i y *
      (if i.1.1.erase u = j.1.1.erase u ∧ i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
        pointCoef r p (linesThrough e.1.1) u i.1.1 i.1.2 *
          pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2 else 0) =
      pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2 *
        ∑ i : PosIdx e, (if i.1.1.erase u = j.1.1.erase u ∧
          i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
          pointCoef r p (linesThrough e.1.1) u i.1.1 i.1.2 * phiPos r p e i y else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hR]
  obtain ⟨⟨S, T⟩, hS, hT⟩ := j
  dsimp only
  have hTA : Disjoint T (linesThrough e.1.1) := (disjoint_union_right.1 hT).1
  have hTN : Disjoint T (lineNbhd S) := (disjoint_union_right.1 hT).2
  have hS' : Disjoint (S.erase u) (pointsOn e.1.2) :=
    disjoint_of_subset_left (erase_subset u S) hS
  have hNS' : lineNbhd (S.erase u) ⊆ lineNbhd S :=
    biUnion_subset_biUnion_of_subset_left _ (erase_subset u S)
  have hT'A : Disjoint (T \ linesThrough u) (linesThrough e.1.1) :=
    disjoint_of_subset_left sdiff_subset hTA
  have hT'S : Disjoint (T \ linesThrough u) (lineNbhd (S.erase u)) :=
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hNS' hTN)
  rw [ppq_block_sum hr0 hr1 e hu (notMem_erase u S) hS' hT'A hT'S sdiff_disjoint y]
  by_cases hX : ∏ w ∈ S.erase u, xi p y w = 0
  · obtain ⟨w, hw, hw0⟩ := prod_eq_zero_iff.1 hX
    have hX' : ∏ w ∈ S, xi p y w = 0 := prod_eq_zero (mem_of_mem_erase hw) hw0
    simp [phiPos, hX, hX']
  rw [ppq_prod_eq_free hy hu hS' hX, ppq_combine hp0 hp1 hy hu]
  by_cases hyu : y (Sum.inl u) = true
  swap
  · simp [hyu]
  have hfu := lq_isFree_of_marked_pos hy hu hyu
  have h1r : 0 ≤ 1 - r := by linarith
  have hs : 0 < √(1 - r) := Real.sqrt_pos.2 (by linarith)
  have hsp : 0 < √p := Real.sqrt_pos.2 hp0
  have hsq : 0 < √(1 - p) := Real.sqrt_pos.2 (by linarith)
  simp only [hyu, ↓reduceIte, one_mul]
  by_cases hui : u ∈ S
  · -- the point coordinate `u ∈ S`
    have hTu : Disjoint T (linesThrough u) :=
      disjoint_of_subset_right (subset_biUnion_of_mem linesThrough hui) hTN
    have hc := ppq_card (linesThrough e.1.1) u (S.erase u)
    rw [insert_erase hui] at hc
    have hxu : xi p y u = √(1 - p) / √p := by
      rw [xi, ite_eq_left hyu, ite_eq_left hfu, Real.sqrt_mul hp0.le]
      field_simp
      rw [Real.sq_sqrt (by linarith)]
    rw [pointCoef, ite_eq_left hui, phiPos, sdiff_eq_self_of_disjoint hTu,
      ← mul_prod_erase S _ hui, npq_sqrt_pow h1r, hc, hxu]
    field_simp
  · -- the line coordinates `u ∉ S`
    rw [erase_eq_of_notMem hui]
    have hJF : T ∩ linesThrough u ⊆ linesThrough u \ (lineNbhd S ∪ linesThrough e.1.1) := by
      intro h hh
      have hh' := mem_inter.1 hh
      refine mem_sdiff.2 ⟨hh'.2, fun hmem => disjoint_left.1 hT hh'.1 ?_⟩
      rw [mem_union] at hmem ⊢
      exact hmem.symm
    have hηJ : ∏ h ∈ T ∩ linesThrough u, eta r y h =
        (-√r) ^ (T ∩ linesThrough u).card / √(1 - r) ^ (T ∩ linesThrough u).card := by
      rw [← div_pow, ← prod_const]
      refine prod_congr rfl fun h hh => ?_
      rw [eta, hfu h (mem_inter.1 hh).2, Real.sqrt_mul hr0.le]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp
      rw [Real.sq_sqrt hr0.le]
      ring
    rw [pointCoef, ite_eq_right hui, phiPos, ← prod_inter_mul_prod_sdiff T (linesThrough u), hηJ,
      zF, npq_sqrt_pow h1r]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (card_le_card hJF)
    rw [hd, Nat.add_sub_cancel_left]
    field_simp
    ring

/-- **Lemma 6.5, positive point queries** [CGKLPZ26]: for a point `u` off `ℓ`, the formula of
`negProj_point_apply` with the lines of `N(a)` deleted from `F`. -/
theorem posProjBlock_point_apply {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) (i j : PosIdx e) :
    posProjBlock r p e (Sum.inl u) i j =
      if i.1.1.erase u = j.1.1.erase u ∧ i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
        pointCoef r p (linesThrough e.1.1) u i.1.1 i.1.2 *
          pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2
      else 0 := by
  let C : Matrix (PosIdx e) (PosIdx e) ℝ := Matrix.of fun i j =>
    if i.1.1.erase u = j.1.1.erase u ∧ i.1.2 \ linesThrough u = j.1.2 \ linesThrough u then
      pointCoef r p (linesThrough e.1.1) u i.1.1 i.1.2 *
        pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2
    else 0
  have hDU : diagonal (fun y : PosSupp e => if y.1 (Sum.inl u) = true then (1 : ℝ) else 0) *
      UposBlock r p e = UposBlock r p e * C := by
    ext y j
    rw [diagonal_mul, mul_apply]
    simp only [UposBlock, C, of_apply]
    have hpt := ppq_pointwise hr0 hr1 hp0 hp1 e hu y.2 j
    calc (if y.1 (Sum.inl u) = true then (1 : ℝ) else 0) *
          (√(posMass r p e y.1) * phiPos r p e j y.1)
        = √(posMass r p e y.1) *
          ((if y.1 (Sum.inl u) = true then 1 else 0) * phiPos r p e j y.1) := by ring
      _ = _ := by
        rw [hpt, mul_sum]
        exact sum_congr rfl fun i _ => by ring
  have hP : posProjBlock r p e (Sum.inl u) = C := by
    rw [posProjBlock, Matrix.mul_assoc, hDU, ← Matrix.mul_assoc,
      UposBlock_transpose_mul hr0 hr1 hp0 hp1 e, Matrix.one_mul]
  rw [hP]
  rfl

end

end QuantumQueryProblems.GraphCollision.Lower
