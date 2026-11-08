import QuantumQueryProblems.GraphCollision.Lower.IndexCount

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Queries on the planted line (Lemma 6.8)

[CGKLPZ26, Section 6.2]. Fix a planted pair `e = (a, ℓ)` and write `F = N(a) \ N(S)` for the lines
through `a` that a positive row `(S, T)` leaves free, and `H = F \ {ℓ}`
(`plantedRest`).

**The two terms of `B`.** The planting map is the subset term plus the point removal term:
`B = B_sub + B_pt` (`plantB_eq_add`), with `(B_sub f)_{S,T} = √p ∑_{J ⊆ F} z_F(J) f_{S, T ∪ J}`
and `(B_pt f)_{S,T} = √p̄ f_{S ∪ {a}, T}`.

**The query isometries.** A line query `h` acts on the pairs `(S', T')`, `(S', T' ∪ {h})` with
`h ∉ N(S') ∪ T'`; `Z_h` (`lineLift`) maps each such base to the vector `z = (√r̄, −√r)` on its pair,
and `I − Π⁻_h = Z_h Z_hᵀ` on the coordinates where `h` is free (`one_sub_negProj_line`). A point
query `u` acts on blocks with base `(S', T')`, `u ∉ S'`, `T' ∩ N(u) = ∅`; `M_u` (`pointLift`) maps
each base to the vector `m = √p z_F ⊕ √p̄` of (6.7) on its block, and `Π⁻_u = M_u M_uᵀ`
(`negProj_point_eq`). Both are isometries on their bases (`norm_lineLift_le`,
`norm_pointLift_le`).

**(6.8).** Let `g = B_sub + C` be the part of a row of `B + C` without the point index `a`, and
`g z` its contraction with `z` in the `ℓ` coordinate, i.e. `g Z_ℓ`. Then
`g z = √p (z_H − r̄^{|H|/2} e_∅) + ϵ_∅ e_∅` with `ϵ_∅ = √p r̄^{(|F|−1)/2} − √r`
(`plantSub_add_corrC_mul_lineLift`): the nonempty part (`contractNonempty`, norm at most `√p`,
`norm_contractNonempty_le`) and the empty part (`contractEmpty`). The correction `C` contributes
the `−√r` in `ϵ_∅`. For a query to `ℓ`, `g (I − Π⁻_ℓ) = (g z) z*`
(`plantSub_add_corrC_mul_one_sub_negProj_line`).

**The cancellation.** With `c = |N(a) ∩ N(S)|`, the balance identity `p r̄^{q−1} = r` gives
`ϵ_∅ = √p r̄^{(q−c−1)/2} (1 − r̄^{c/2})`: it vanishes when `c = 0` (`emptyCoef_eq_zero`), and
`0 ≤ ϵ_∅ ≤ √p r c` (`emptyCoef_nonneg`, `emptyCoef_le`), where `c ≤ |S|`
(`card_linesThrough_inter_lineNbhd_le`).

**(6.9).** For a query to `u ∈ ℓ \ {a}`, let `F_u = N(u) \ (N(S) ∪ N(a))`. Grouping the output
line indices in `F_u` (`rowShift`, an isometry on its bases, `norm_rowShift_le`) gives
`g Π⁻_u = √p · (grouping) (g z) M_uᵀ` (`plantSub_add_corrC_mul_negProj_point`): the point query
multiplies the norm of each term of (6.8) by `√p`.

Norms are `L²` operator norms.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Norm bounds from orthogonal rows or columns -/

/-- **Orthogonal columns**, the computation: `∑_a (M y)_a² = ∑_i y_i² ‖col i‖²`. -/
private lemma cn_sum_mulVec_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (horth : ∀ i j, i ≠ j → ∑ a, M a i * M a j = 0) (y : n → ℝ) :
    ∑ a, (M *ᵥ y) a ^ 2 = ∑ i, y i ^ 2 * ∑ a, M a i ^ 2 := by
  calc ∑ a, (M *ᵥ y) a ^ 2 = ∑ a, ∑ i, ∑ j, y i * y j * (M a i * M a j) := by
        refine sum_congr rfl fun a _ => ?_
        simp only [mulVec, dotProduct, sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, y i * y j * ∑ a, M a i * M a j := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        simp only [mul_sum]
    _ = ∑ i, y i ^ 2 * ∑ a, M a i ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single i (fun j _ hj => by rw [horth i j (Ne.symm hj), mul_zero])
          (fun h => absurd (mem_univ i) h)]
        simp only [sq]

/-- **Orthogonal columns**, the bound `‖M‖ ≤ w` (stated before its row form). -/
private lemma cn_norm_le_of_cols {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {w : ℝ} (hw : 0 ≤ w)
    (horth : ∀ i j, i ≠ j → ∑ a, M a i * M a j = 0) (hcol : ∀ i, ∑ a, M a i ^ 2 ≤ w ^ 2) :
    ‖M‖ ≤ w := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hw fun x => ?_
  change ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ x)‖ ≤ w * ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp only [Real.norm_eq_abs, sq_abs]
  change ∑ a, (M *ᵥ x) a ^ 2 ≤ _
  rw [cn_sum_mulVec_sq M horth]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm (w ^ 2)]
  exact mul_le_mul_of_nonneg_left (hcol i) (sq_nonneg _)

/-- **Orthogonal rows**: if distinct rows of `M` are orthogonal and every row has squared norm at
most `w²`, then `‖M‖ ≤ w`. -/
theorem norm_le_of_rows_orthogonal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) {w : ℝ} (hw : 0 ≤ w)
    (horth : ∀ a b, a ≠ b → ∑ i, M a i * M b i = 0) (hrow : ∀ a, ∑ i, M a i ^ 2 ≤ w ^ 2) :
    ‖M‖ ≤ w := by
  rw [← l2_opNorm_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact cn_norm_le_of_cols Mᵀ hw horth hrow

/-- **Orthogonal columns**: if distinct columns of `M` are orthogonal and every column has
squared norm at most `w²`, then `‖M‖ ≤ w`. -/
theorem norm_le_of_cols_orthogonal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) {w : ℝ} (hw : 0 ≤ w)
    (horth : ∀ i j, i ≠ j → ∑ a, M a i * M a j = 0) (hcol : ∀ i, ∑ a, M a i ^ 2 ≤ w ^ 2) :
    ‖M‖ ≤ w :=
  cn_norm_le_of_cols M hw horth hcol

/-- A sum of squares is at most a sum over an injective image of the support. -/
private lemma cn_sum_sq_le_of_injOn {ι κ : Type*} [Fintype ι] [DecidableEq κ] (v : ι → ℝ)
    (g : ι → κ) (t : Finset κ) (f : κ → ℝ) (hg : ∀ i, v i ≠ 0 → g i ∈ t)
    (hinj : ∀ i j, v i ≠ 0 → v j ≠ 0 → g i = g j → i = j) (hf : ∀ k ∈ t, 0 ≤ f k)
    (hv : ∀ i, v i ≠ 0 → v i ^ 2 ≤ f (g i)) : ∑ i, v i ^ 2 ≤ ∑ k ∈ t, f k := by
  rw [← sum_filter_ne_zero]
  have hs : ∀ i ∈ univ.filter (fun i => v i ^ 2 ≠ 0), v i ≠ 0 := fun i hi h0 =>
    (mem_filter.1 hi).2 (by rw [h0]; ring)
  calc ∑ i ∈ univ.filter (fun i => v i ^ 2 ≠ 0), v i ^ 2
      ≤ ∑ i ∈ univ.filter (fun i => v i ^ 2 ≠ 0), f (g i) :=
        sum_le_sum fun i hi => hv i (hs i hi)
    _ = ∑ k ∈ (univ.filter (fun i => v i ^ 2 ≠ 0)).image g, f k :=
        (sum_image fun i hi j hj hij => hinj i j (hs i hi) (hs j hj) hij).symm
    _ ≤ ∑ k ∈ t, f k := sum_le_sum_of_subset_of_nonneg
        (image_subset_iff.2 fun i hi => hg i (hs i hi)) fun k hk _ => hf k hk

/-- The condition of a nonzero `if … then a else 0`. -/
private lemma cn_of_ite_ne {P : Prop} [Decidable P] {a : ℝ} (h : (if P then a else 0) ≠ 0) :
    P := by
  by_contra hP
  exact h (by simp [hP])

/-- **Columns with disjoint supports**: if every row has at most one nonzero entry and every
column has squared norm at most `w²`, then `‖M‖ ≤ w`. -/
private lemma cn_norm_le_of_cols_disjoint {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hdisj : ∀ a i j, M a i ≠ 0 → M a j ≠ 0 → i = j) (hcol : ∀ i, ∑ a, M a i ^ 2 ≤ w ^ 2) :
    ‖M‖ ≤ w :=
  norm_le_of_cols_orthogonal M hw (fun i j hij => sum_eq_zero fun a _ => by
    by_cases hi : M a i = 0
    · rw [hi, zero_mul]
    · by_cases hj : M a j = 0
      · rw [hj, mul_zero]
      · exact absurd (hdisj a i j hi hj) hij) hcol

/-- **Rows with disjoint supports**: if every column has at most one nonzero entry and every
row has squared norm at most `w²`, then `‖M‖ ≤ w`. -/
private lemma cn_norm_le_of_rows_disjoint {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hdisj : ∀ a b i, M a i ≠ 0 → M b i ≠ 0 → a = b) (hrow : ∀ a, ∑ i, M a i ^ 2 ≤ w ^ 2) :
    ‖M‖ ≤ w := by
  rw [← l2_opNorm_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact cn_norm_le_of_cols_disjoint Mᵀ hw (fun i a b => hdisj a b i) hrow

/-! ## The two terms of the planting map -/

/-- **The subset term of the planting map** [CGKLPZ26, Section 6.1], block `e = (a, ℓ)`:
`√p ∑_{J ⊆ F} z_F(J) f_{S, T ∪ J}` with `F = N(a) \ N(S)`. -/
def plantSub (r p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i =>
    √p * (if i.1.1 = j.1.1 ∧ j.1.2 ⊆ i.1.2 ∧
        i.1.2 \ j.1.2 ⊆ linesThrough e.1.1 \ lineNbhd j.1.1
      then zF r (linesThrough e.1.1 \ lineNbhd j.1.1) (i.1.2 \ j.1.2) else 0)

/-- **The point removal term of the planting map** [CGKLPZ26, Section 6.1], block `e = (a, ℓ)`:
`√p̄ f_{S ∪ {a}, T}`. -/
def plantPt (p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => √(1 - p) * (if i.1.1 = insert e.1.1 j.1.1 ∧ i.1.2 = j.1.2 then 1 else 0)

/-- `B = B_sub + B_pt`. -/
theorem plantB_eq_add (r p : ℝ) (e : IncEdge F) :
    plantB r p e = plantSub r p e + plantPt p e := by
  ext j i
  simp only [plantB, plantSub, plantPt, Matrix.add_apply, Matrix.of_apply]

/-! ## The query isometries -/

/-- **The line query isometry** `Z_h` [CGKLPZ26, Lemma 6.5]: the column of a base `(S', T')` with
`h ∉ N(S')` and `h ∉ T'` is `z = (√r̄, −√r)` on the two indices `(S', T')`, `(S', T' ∪ {h})`; the
other columns are zero. -/
def lineLift (r : ℝ) (h : F × F) : Matrix (NegIdx F) (NegIdx F) ℝ :=
  Matrix.of fun i i' =>
    if h ∉ lineNbhd i'.1.1 ∧ h ∉ i'.1.2 ∧ i.1.1 = i'.1.1 ∧ i.1.2.erase h = i'.1.2 then
      lineCoef r i.1.2 h
    else 0

/-- **The point query isometry** `M_u` [CGKLPZ26, (6.7)]: the column of a base `(S', T')` with
`u ∉ S'` and `T' ∩ N(u) = ∅` is the vector `m = √p z_F ⊕ √p̄` on its block, the indices `i` with
`S_i \ {u} = S'` and `T_i \ N(u) = T'`; the other columns are zero. -/
def pointLift (r p : ℝ) (u : F × F) : Matrix (NegIdx F) (NegIdx F) ℝ :=
  Matrix.of fun i i' =>
    if u ∉ i'.1.1 ∧ Disjoint i'.1.2 (linesThrough u) ∧ i.1.1.erase u = i'.1.1 ∧
        i.1.2 \ linesThrough u = i'.1.2 then
      pointCoef r p ∅ u i.1.1 i.1.2
    else 0

/-- The base `(S, T \ {h})` of the line-query pair of an index. -/
private def cn_lineBase (h : F × F) (i : NegIdx F) : NegIdx F :=
  ⟨(i.1.1, i.1.2.erase h), disjoint_of_subset_left (erase_subset _ _) i.2⟩

/-- `Z_h` reads, in the row of `i`, only the base `(S_i, T_i \ {h})`, and only if `h ∉ N(S_i)`. -/
private lemma cn_lineLift_apply (r : ℝ) (h : F × F) (i i' : NegIdx F) :
    lineLift r h i i' =
      if h ∉ lineNbhd i.1.1 ∧ cn_lineBase h i = i' then lineCoef r i.1.2 h else 0 := by
  by_cases hc : h ∉ lineNbhd i.1.1 ∧ cn_lineBase h i = i'
  · obtain ⟨hN, rfl⟩ := hc
    rw [ite_eq_left ⟨hN, rfl⟩]
    exact ite_eq_left ⟨hN, notMem_erase h _, rfl, rfl⟩
  · rw [ite_eq_right hc]
    refine ite_eq_right fun hc' => hc ⟨?_, Subtype.ext (Prod.ext hc'.2.2.1 hc'.2.2.2)⟩
    rw [hc'.2.2.1]
    exact hc'.1

/-- **Lemma 6.5 through `Z_h`** [CGKLPZ26]: `I − Π⁻_h = Z_h Z_hᵀ + diag(1[h ∈ N(S)])`. -/
theorem one_sub_negProj_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (h : F × F) :
    1 - negProj F r p (Sum.inr h) =
      lineLift r h * (lineLift r h)ᵀ +
        diagonal fun i : NegIdx F => if h ∈ lineNbhd i.1.1 then 1 else 0 := by
  ext i j
  rw [Matrix.sub_apply, Matrix.add_apply, negProj_line_apply hr0 hr1 hp0 hp1, one_apply,
    diagonal_apply, mul_apply]
  simp only [transpose_apply]
  by_cases hN : h ∈ lineNbhd i.1.1
  · rw [sum_eq_zero fun i' _ => by
      rw [cn_lineLift_apply, ite_eq_right (fun hc => hc.1 hN), zero_mul]]
    have hc : ¬ (h ∉ lineNbhd j.1.1 ∧ i.1.1 = j.1.1 ∧ i.1.2.erase h = j.1.2.erase h) :=
      fun hc => hc.1 (hc.2.1 ▸ hN)
    rw [ite_eq_right hc]
    by_cases hij : i = j
    · subst hij
      simp [hN]
    · simp [hij]
  · rw [sum_eq_single (cn_lineBase h i) (fun i' _ hi' => by
        rw [cn_lineLift_apply, ite_eq_right (fun hc => hi' hc.2.symm), zero_mul])
      (fun hb => absurd (mem_univ _) hb)]
    have e1 : h ∉ lineNbhd i.1.1 ∧ cn_lineBase h i = cn_lineBase h i := ⟨hN, rfl⟩
    rw [cn_lineLift_apply, cn_lineLift_apply, ite_eq_left e1]
    have hdiag : (if i = j then (if h ∈ lineNbhd i.1.1 then (1 : ℝ) else 0) else 0) = 0 := by
      split_ifs <;> rfl
    rw [hdiag, add_zero]
    by_cases hc : h ∉ lineNbhd j.1.1 ∧ i.1.1 = j.1.1 ∧ i.1.2.erase h = j.1.2.erase h
    · have e2 : h ∉ lineNbhd j.1.1 ∧ cn_lineBase h j = cn_lineBase h i :=
        ⟨hc.1, Subtype.ext (Prod.ext hc.2.1.symm hc.2.2.symm)⟩
      rw [ite_eq_left hc, ite_eq_left e2]
      ring
    · have hc' : ¬ (h ∉ lineNbhd j.1.1 ∧ cn_lineBase h j = cn_lineBase h i) := by
        rintro ⟨h1, h2⟩
        have h3 := Prod.mk.inj (congrArg Subtype.val h2)
        exact hc ⟨h1, h3.1.symm, h3.2.symm⟩
      have hij : i ≠ j := by
        rintro rfl
        exact hc ⟨hN, rfl, rfl⟩
      rw [ite_eq_right hc, ite_eq_right hc', ite_eq_right hij]
      ring

/-- The base `(S \ {u}, T \ N(u))` of the point-query block of an index. -/
private def cn_pointBase (u : F × F) (i : NegIdx F) : NegIdx F :=
  ⟨(i.1.1.erase u, i.1.2 \ linesThrough u), disjoint_of_subset_left sdiff_subset
    (disjoint_of_subset_right (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)) i.2)⟩

/-- `M_u` reads, in the row of `i`, only the base `(S_i \ {u}, T_i \ N(u))`. -/
private lemma cn_pointLift_apply (r p : ℝ) (u : F × F) (i i' : NegIdx F) :
    pointLift r p u i i' =
      if cn_pointBase u i = i' then pointCoef r p ∅ u i.1.1 i.1.2 else 0 := by
  by_cases hb : cn_pointBase u i = i'
  · subst hb
    rw [ite_eq_left rfl]
    exact ite_eq_left ⟨notMem_erase u _, sdiff_disjoint, rfl, rfl⟩
  · rw [ite_eq_right hb]
    exact ite_eq_right fun hc => hb (Subtype.ext (Prod.ext hc.2.2.1 hc.2.2.2))

/-- **(6.7) through `M_u`** [CGKLPZ26]: `Π⁻_u = M_u M_uᵀ`. -/
theorem negProj_point_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) :
    negProj F r p (Sum.inl u) = pointLift r p u * (pointLift r p u)ᵀ := by
  ext i j
  rw [negProj_point_apply hr0 hr1 hp0 hp1, mul_apply,
    sum_eq_single (cn_pointBase u i) (fun i' _ hi' => by
        rw [cn_pointLift_apply, ite_eq_right (Ne.symm hi'), zero_mul])
      (fun hb => absurd (mem_univ _) hb)]
  have e1 : cn_pointBase u i = cn_pointBase u i := rfl
  rw [transpose_apply, cn_pointLift_apply, cn_pointLift_apply, ite_eq_left e1]
  by_cases hb : cn_pointBase u j = cn_pointBase u i
  · have hb' := Prod.mk.inj (congrArg Subtype.val hb)
    have e2 : i.1.1.erase u = j.1.1.erase u ∧ i.1.2 \ linesThrough u = j.1.2 \ linesThrough u :=
      ⟨hb'.1.symm, hb'.2.symm⟩
    rw [ite_eq_left hb, ite_eq_left e2]
  · have e2 : ¬ (i.1.1.erase u = j.1.1.erase u ∧
        i.1.2 \ linesThrough u = j.1.2 \ linesThrough u) := fun h12 =>
      hb (Subtype.ext (Prod.ext h12.1.symm h12.2.symm))
    rw [ite_eq_right hb, mul_zero, ite_eq_right e2]

/-- `‖Z_h‖ ≤ 1`: its nonzero columns are orthonormal. -/
theorem norm_lineLift_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (h : F × F) :
    ‖lineLift r h‖ ≤ 1 := by
  refine cn_norm_le_of_cols_disjoint _ zero_le_one (fun i i' j' hi hj => ?_) fun i' => ?_
  · have hi' := cn_of_ite_ne hi
    have hj' := cn_of_ite_ne hj
    exact Subtype.ext (Prod.ext (hi'.2.2.1.symm.trans hj'.2.2.1)
      (hi'.2.2.2.symm.trans hj'.2.2.2))
  · rw [one_pow]
    calc ∑ i, lineLift r h i i' ^ 2 ≤ ∑ b : Bool, cond b r (1 - r) := by
          refine cn_sum_sq_le_of_injOn _ (fun i : NegIdx F => decide (h ∈ i.1.2)) univ _
            (fun _ _ => mem_univ _) (fun i j hi hj hij => ?_) (fun b _ => ?_) fun i hi => ?_
          · have hi' := cn_of_ite_ne hi
            have hj' := cn_of_ite_ne hj
            simp only [decide_eq_decide] at hij
            refine Subtype.ext (Prod.ext (hi'.2.2.1.trans hj'.2.2.1.symm) ?_)
            have h2 : i.1.2.erase h = j.1.2.erase h := hi'.2.2.2.trans hj'.2.2.2.symm
            by_cases hT : h ∈ i.1.2
            · rw [← insert_erase hT, ← insert_erase (hij.1 hT), h2]
            · rw [← erase_eq_of_notMem hT, ← erase_eq_of_notMem (mt hij.2 hT), h2]
          · cases b with
            | false => simpa using hr1.le
            | true => simpa using hr0.le
          · have hval : lineLift r h i i' = lineCoef r i.1.2 h := ite_eq_left (cn_of_ite_ne hi)
            rw [hval, lineCoef]
            by_cases hT : h ∈ i.1.2
            · simp [hT, Real.sq_sqrt hr0.le]
            · simp [hT, Real.sq_sqrt (sub_nonneg.2 hr1.le)]
      _ = 1 := by simp

/-- `‖M_u‖ ≤ 1`: its nonzero columns are orthonormal. -/
theorem norm_pointLift_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) :
    ‖pointLift r p u‖ ≤ 1 := by
  refine cn_norm_le_of_cols_disjoint _ zero_le_one (fun i i' j' hi hj => ?_) fun i' => ?_
  · have hi' := cn_of_ite_ne hi
    have hj' := cn_of_ite_ne hj
    exact Subtype.ext (Prod.ext (hi'.2.2.1.symm.trans hj'.2.2.1)
      (hi'.2.2.2.symm.trans hj'.2.2.2))
  · rw [one_pow]
    calc ∑ i, pointLift r p u i i' ^ 2 ≤
        ∑ o ∈ insertNone (linesThrough u \ lineNbhd i'.1.1).powerset,
          Option.elim o (1 - p) fun J => p * zF r (linesThrough u \ lineNbhd i'.1.1) J ^ 2 := by
          refine cn_sum_sq_le_of_injOn _
            (fun i : NegIdx F => if u ∈ i.1.1 then none else some (i.1.2 ∩ linesThrough u)) _ _
            (fun i hi => ?_) (fun i j hi hj hij => ?_) (fun o _ => ?_) fun i hi => ?_
          · have hi' := cn_of_ite_ne hi
            rw [mem_insertNone]
            intro J hJ
            by_cases hu : u ∈ i.1.1
            · simp [hu] at hJ
            · simp only [hu, ↓reduceIte, Option.mem_def, Option.some.injEq] at hJ
              rw [mem_powerset, ← hJ, ← hi'.2.2.1, erase_eq_of_notMem hu]
              exact fun _ hh => mem_sdiff.2 ⟨(mem_inter.1 hh).2,
                disjoint_left.1 i.2 (mem_inter.1 hh).1⟩
          · have hi' := cn_of_ite_ne hi
            have hj' := cn_of_ite_ne hj
            have hS : i.1.1.erase u = j.1.1.erase u := hi'.2.2.1.trans hj'.2.2.1.symm
            have hT : i.1.2 \ linesThrough u = j.1.2 \ linesThrough u :=
              hi'.2.2.2.trans hj'.2.2.2.symm
            have hdis : ∀ k : NegIdx F, u ∈ k.1.1 → Disjoint k.1.2 (linesThrough u) :=
              fun k hk => k.2.mono_right fun _ hh => mem_lineNbhd.2 ⟨u, hk, mem_linesThrough.1 hh⟩
            by_cases hu : u ∈ i.1.1 <;> by_cases hu' : u ∈ j.1.1
            · refine Subtype.ext (Prod.ext ?_ ?_)
              · rw [← insert_erase hu, ← insert_erase hu', hS]
              · rw [← sdiff_eq_self_of_disjoint (hdis i hu),
                  ← sdiff_eq_self_of_disjoint (hdis j hu'), hT]
            · simp [hu, hu'] at hij
            · simp [hu, hu'] at hij
            · simp only [hu, hu', ↓reduceIte, Option.some.injEq] at hij
              refine Subtype.ext (Prod.ext ?_ ?_)
              · rw [← erase_eq_of_notMem hu, ← erase_eq_of_notMem hu', hS]
              · rw [← sdiff_union_inter i.1.2 (linesThrough u),
                  ← sdiff_union_inter j.1.2 (linesThrough u), hT, hij]
          · cases o with
            | none => simpa using hp1.le
            | some J => exact mul_nonneg hp0.le (sq_nonneg _)
          · have hi' := cn_of_ite_ne hi
            have hval : pointLift r p u i i' = pointCoef r p ∅ u i.1.1 i.1.2 := ite_eq_left hi'
            rw [hval, pointCoef]
            by_cases hu : u ∈ i.1.1
            · simp only [hu, ↓reduceIte, Option.elim_none]
              rw [Real.sq_sqrt (by linarith)]
            · have hS : i'.1.1 = i.1.1 := by rw [← hi'.2.2.1, erase_eq_of_notMem hu]
              simp only [hu, ↓reduceIte, Option.elim_some, union_empty, hS]
              rw [mul_pow, Real.sq_sqrt hp0.le]
      _ = 1 := by
          rw [sum_insertNone, Option.elim_none]
          simp only [Option.elim_some]
          rw [← mul_sum, sum_zF_sq hr0.le hr1.le]
          ring

/-! ## (6.8) -/

/-- `H = F \ {ℓ}`, with `F = N(a) \ N(S)`: the free lines through `a` other than `ℓ`. -/
def plantedRest (e : IncEdge F) (S : Finset (F × F)) : Finset (F × F) :=
  (linesThrough e.1.1 \ lineNbhd S).erase e.1.2

/-- **The empty subset coefficient** `ϵ_∅ = √p r̄^{(|F|−1)/2} − √r` [CGKLPZ26, (6.8)], with
`F = N(a) \ N(S)`. -/
def emptyCoef (r p : ℝ) (e : IncEdge F) (S : Finset (F × F)) : ℝ :=
  √p * √(1 - r) ^ ((linesThrough e.1.1 \ lineNbhd S).card - 1) - √r

/-- **The nonempty part of `g z`** [CGKLPZ26, (6.8)]: the row `(S, T)` is `√p z_H(J)` at the
index `(S, T ∪ J)`, for every nonempty `J ⊆ H`. -/
def contractNonempty (r p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i =>
    if i.1.1 = j.1.1 ∧ j.1.2 ⊆ i.1.2 ∧ (i.1.2 \ j.1.2).Nonempty ∧
        i.1.2 \ j.1.2 ⊆ plantedRest e j.1.1 then
      √p * zF r (plantedRest e j.1.1) (i.1.2 \ j.1.2)
    else 0

/-- **The empty part of `g z`** [CGKLPZ26, (6.8)]: the row `(S, T)` is `ϵ_∅` at the index
`(S, T)`. -/
def contractEmpty (r p : ℝ) (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => if i.1 = j.1 then emptyCoef r p e j.1.1 else 0

/-- `ℓ` is a line through `a`. -/
private lemma cx_ell_mem (e : IncEdge F) : e.1.2 ∈ linesThrough e.1.1 :=
  mem_linesThrough.2 e.2

/-- A point set avoiding the points of `ℓ` does not cover `ℓ`. -/
private lemma cx_ell_notMem_lineNbhd {e : IncEdge F} {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) : e.1.2 ∉ lineNbhd S := by
  intro h
  obtain ⟨u, hu, hinc⟩ := mem_lineNbhd.1 h
  exact disjoint_left.1 hS hu (mem_pointsOn.2 hinc)

/-- A positive line set does not contain `ℓ`. -/
private lemma cx_ell_notMem_T {e : IncEdge F} (j : PosIdx e) : e.1.2 ∉ j.1.2 := fun h =>
  disjoint_left.1 j.2.2 h (mem_union_left _ (cx_ell_mem e))

/-- `ℓ ∈ F = N(a) \ N(S)`. -/
private lemma cx_ell_mem_F {e : IncEdge F} {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) : e.1.2 ∈ linesThrough e.1.1 \ lineNbhd S :=
  mem_sdiff.2 ⟨cx_ell_mem e, cx_ell_notMem_lineNbhd hS⟩

/-- `F = H ∪ {ℓ}`. -/
private lemma cx_F_eq {e : IncEdge F} {S : Finset (F × F)} (hS : Disjoint S (pointsOn e.1.2)) :
    linesThrough e.1.1 \ lineNbhd S = insert e.1.2 (plantedRest e S) :=
  (insert_erase (cx_ell_mem_F hS)).symm

/-- `ℓ ∉ H`. -/
private lemma cx_ell_notMem_H (e : IncEdge F) (S : Finset (F × F)) : e.1.2 ∉ plantedRest e S :=
  notMem_erase _ _

/-- Adding a line `h ∉ L` to `L` multiplies `z_L(J)` by `√r̄`. -/
private lemma cx_zF_insert (r : ℝ) {h : F × F} {L J : Finset (F × F)} (hL : h ∉ L)
    (hJ : J ⊆ L) : zF r (insert h L) J = zF r L J * √(1 - r) := by
  have := card_le_card hJ
  rw [zF, zF, card_insert_of_notMem hL,
    show L.card + 1 - J.card = L.card - J.card + 1 by omega, pow_succ]
  ring

/-- Adding a line `h ∉ L` to both `L` and `J` multiplies `z_L(J)` by `−√r`. -/
private lemma cx_zF_insert_insert (r : ℝ) {h : F × F} {L J : Finset (F × F)} (hL : h ∉ L)
    (hJ : J ⊆ L) : zF r (insert h L) (insert h J) = zF r L J * (-√r) := by
  have hJ' : h ∉ J := fun hh => hL (hJ hh)
  rw [zF, zF, card_insert_of_notMem hL, card_insert_of_notMem hJ', Nat.add_sub_add_right,
    pow_succ]
  ring

/-- The column of a valid base `i'` of `Z_h`: `∑_i G_i Z_h(i, i') = √r̄ G_{i'} − √r G_{i' + h}`. -/
private lemma cx_sum_lineLift (r : ℝ) (h : F × F) (G : NegIdx F → ℝ) (i' : NegIdx F)
    (hS : h ∉ lineNbhd i'.1.1) (hT : h ∉ i'.1.2) :
    ∑ i, G i * lineLift r h i i' =
      G i' * √(1 - r) +
        G ⟨(i'.1.1, insert h i'.1.2), disjoint_insert_left.2 ⟨hS, i'.2⟩⟩ * (-√r) := by
  have hne : i' ≠ ⟨(i'.1.1, insert h i'.1.2), disjoint_insert_left.2 ⟨hS, i'.2⟩⟩ := by
    intro heq
    apply hT
    rw [heq]
    exact mem_insert_self _ _
  rw [Fintype.sum_eq_add _ _ hne]
  · simp [lineLift, lineCoef, erase_insert hT, hS, hT]
  · rintro x ⟨hx1, hx2⟩
    simp only [lineLift, of_apply]
    split_ifs with hc
    · exfalso
      obtain ⟨-, -, hS', hT'⟩ := hc
      by_cases hx : h ∈ x.1.2
      · exact hx2 (Subtype.ext (Prod.ext hS'
          ((insert_erase hx).symm.trans (congrArg (insert h) hT'))))
      · exact hx1 (Subtype.ext (Prod.ext hS' ((erase_eq_of_notMem hx).symm.trans hT')))
    · rw [mul_zero]

/-- The (6.8) entry for a valid `ℓ`-base `i'`: `√r̄ g(j, i') − √r g(j, i' + ℓ)` is the entry of
`contractNonempty + contractEmpty`. -/
private lemma cx_entry68 {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : IncEdge F) (j : PosIdx e)
    (i' : NegIdx F) (hS : e.1.2 ∉ lineNbhd i'.1.1) (hT : e.1.2 ∉ i'.1.2) :
    (plantSub r p e + corrC e) j i' * √(1 - r) +
        (plantSub r p e + corrC e) j ⟨(i'.1.1, insert e.1.2 i'.1.2),
          disjoint_insert_left.2 ⟨hS, i'.2⟩⟩ * (-√r) =
      (contractNonempty r p e + contractEmpty r p e) j i' := by
  have hℓT := cx_ell_notMem_T j
  have hFe := cx_F_eq j.2.1
  have hsr : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hsr' : √(1 - r) * √(1 - r) = 1 - r := Real.mul_self_sqrt (by linarith)
  simp only [Matrix.add_apply, plantSub, corrC, contractNonempty, contractEmpty, of_apply]
  by_cases hSS : i'.1.1 = j.1.1
  swap
  · have hne : ¬ (i'.1 = j.1) := fun h => hSS (congrArg Prod.fst h)
    simp [hSS, hne]
  have hins : insert e.1.2 i'.1.2 = insert e.1.2 j.1.2 ↔ i'.1.2 = j.1.2 := by
    constructor
    · intro h
      rw [← erase_insert hT, h, erase_insert hℓT]
    · intro h
      rw [h]
  have hne1 : i'.1.2 ≠ insert e.1.2 j.1.2 := fun h => hT (h ▸ mem_insert_self _ _)
  have hsd : insert e.1.2 i'.1.2 \ j.1.2 = insert e.1.2 (i'.1.2 \ j.1.2) :=
    insert_sdiff_of_notMem _ hℓT
  have hsubins : j.1.2 ⊆ insert e.1.2 i'.1.2 ↔ j.1.2 ⊆ i'.1.2 :=
    ⟨fun h x hx => (mem_insert.1 (h hx)).resolve_left (fun hx' => hℓT (hx' ▸ hx)),
      fun h => h.trans (subset_insert _ _)⟩
  have hJF : i'.1.2 \ j.1.2 ⊆ linesThrough e.1.1 \ lineNbhd j.1.1 ↔
      i'.1.2 \ j.1.2 ⊆ plantedRest e j.1.1 := by
    rw [plantedRest, subset_erase]
    exact ⟨fun h => ⟨h, fun h' => hT (mem_sdiff.1 h').1⟩, fun h => h.1⟩
  have hJF' : insert e.1.2 (i'.1.2 \ j.1.2) ⊆ linesThrough e.1.1 \ lineNbhd j.1.1 ↔
      i'.1.2 \ j.1.2 ⊆ plantedRest e j.1.1 := by
    rw [insert_subset_iff, hJF]
    exact ⟨fun h => h.2, fun h => ⟨cx_ell_mem_F j.2.1, h⟩⟩
  simp only [hSS, true_and, hne1, ite_false, hsd, hsubins, hJF, hJF', hins, Prod.ext_iff]
  rw [hFe]
  by_cases hc : j.1.2 ⊆ i'.1.2 ∧ i'.1.2 \ j.1.2 ⊆ plantedRest e j.1.1
  · rw [ite_eq_left hc, ite_eq_left hc, cx_zF_insert r (cx_ell_notMem_H e _) hc.2,
      cx_zF_insert_insert r (cx_ell_notMem_H e _) hc.2]
    by_cases hTT : i'.1.2 = j.1.2
    · have hemp : ¬ (i'.1.2 \ j.1.2).Nonempty := by
        rw [hTT, sdiff_self]
        exact not_nonempty_empty
      rw [ite_eq_left hTT, ite_eq_left hTT, ite_eq_right (fun h => hemp h.2.1), emptyCoef, hFe,
        card_insert_of_notMem (cx_ell_notMem_H e _), Nat.add_sub_cancel, hTT, sdiff_self,
        bot_eq_empty, zF, card_empty, pow_zero, one_mul, Nat.sub_zero]
      linear_combination (√p * √(1 - r) ^ (plantedRest e j.1.1).card) * (hsr' + hsr)
    · have hne : (i'.1.2 \ j.1.2).Nonempty :=
        sdiff_nonempty.2 (fun h => hTT (subset_antisymm h hc.1))
      rw [ite_eq_right hTT, ite_eq_right hTT, ite_eq_left ⟨hc.1, hne, hc.2⟩]
      linear_combination (√p * zF r (plantedRest e j.1.1) (i'.1.2 \ j.1.2)) * (hsr' + hsr)
  · have hTT : i'.1.2 ≠ j.1.2 := fun h =>
      hc ⟨by rw [h], by rw [h, sdiff_self]; exact empty_subset _⟩
    rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hTT, ite_eq_right hTT,
      ite_eq_right (fun h => hc ⟨h.1, h.2.2⟩)]
    ring

/-- Outside the valid `ℓ`-bases, the columns of `contractNonempty + contractEmpty` vanish. -/
private lemma cx_rhs68_eq_zero {r p : ℝ} (e : IncEdge F) (j : PosIdx e) (i' : NegIdx F)
    (h : ¬ (e.1.2 ∉ lineNbhd i'.1.1 ∧ e.1.2 ∉ i'.1.2)) :
    (contractNonempty r p e + contractEmpty r p e) j i' = 0 := by
  have h1 : ¬ (i'.1.1 = j.1.1 ∧ j.1.2 ⊆ i'.1.2 ∧ (i'.1.2 \ j.1.2).Nonempty ∧
      i'.1.2 \ j.1.2 ⊆ plantedRest e j.1.1) := by
    rintro ⟨hSS, -, -, hJH⟩
    apply h
    refine ⟨hSS ▸ cx_ell_notMem_lineNbhd j.2.1, fun hT => ?_⟩
    by_cases hj : e.1.2 ∈ j.1.2
    · exact cx_ell_notMem_T j hj
    · exact cx_ell_notMem_H e _ (hJH (mem_sdiff.2 ⟨hT, hj⟩))
  have h2 : ¬ (i'.1 = j.1) := by
    intro hc
    apply h
    rw [hc]
    exact ⟨cx_ell_notMem_lineNbhd j.2.1, cx_ell_notMem_T j⟩
  simp only [Matrix.add_apply, contractNonempty, contractEmpty, of_apply]
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

/-- **(6.8)** [CGKLPZ26, Lemma 6.8]: `g z = √p (z_H − r̄^{|H|/2} e_∅) + ϵ_∅ e_∅`, where
`g = B_sub + C` and `g z = g Z_ℓ`. The correction `C` contributes `−√r` to `ϵ_∅`. -/
theorem plantSub_add_corrC_mul_lineLift {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : IncEdge F) :
    (plantSub r p e + corrC e) * lineLift r e.1.2 =
      contractNonempty r p e + contractEmpty r p e := by
  ext j i'
  rw [mul_apply]
  by_cases hv : e.1.2 ∉ lineNbhd i'.1.1 ∧ e.1.2 ∉ i'.1.2
  · rw [cx_sum_lineLift r e.1.2 _ i' hv.1 hv.2]
    exact cx_entry68 hr0 hr1 e j i' hv.1 hv.2
  · rw [cx_rhs68_eq_zero e j i' hv]
    refine sum_eq_zero fun i _ => ?_
    simp only [lineLift, of_apply]
    rw [ite_eq_right (fun h => hv ⟨h.1, h.2.1⟩), mul_zero]

/-- Every nonzero entry `g(j, i)` of `g = B_sub + C` has `S_i = S_j`. -/
private lemma cx_g_eq_zero_of_ne {r p : ℝ} (e : IncEdge F) (j : PosIdx e) (i : NegIdx F)
    (h : i.1.1 ≠ j.1.1) : (plantSub r p e + corrC e) j i = 0 := by
  simp only [Matrix.add_apply, plantSub, corrC, of_apply]
  rw [ite_eq_right (fun hc => h hc.1), ite_eq_right (fun hc => h hc.1), mul_zero, add_zero]

/-- `g · diag(1[ℓ ∈ N(S)]) = 0`: every nonzero entry of `g` has `S_i = S_j` and `ℓ ∉ N(S_j)`. -/
private lemma cx_g_mul_diag {r p : ℝ} (e : IncEdge F) :
    (plantSub r p e + corrC e) *
      diagonal (fun i : NegIdx F => if e.1.2 ∈ lineNbhd i.1.1 then (1 : ℝ) else 0) = 0 := by
  ext j i
  rw [mul_diagonal, Matrix.zero_apply]
  by_cases h : e.1.2 ∈ lineNbhd i.1.1
  · rw [cx_g_eq_zero_of_ne e j i (fun hS => cx_ell_notMem_lineNbhd j.2.1 (hS ▸ h)), zero_mul]
  · rw [ite_eq_right h, mul_zero]

/-- **Lemma 6.8, the query to `ℓ`** [CGKLPZ26]: `g (I − Π⁻_ℓ) = (g z) z*`. -/
theorem plantSub_add_corrC_mul_one_sub_negProj_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (e : IncEdge F) :
    (plantSub r p e + corrC e) * (1 - negProj F r p (Sum.inr e.1.2)) =
      (contractNonempty r p e + contractEmpty r p e) * (lineLift r e.1.2)ᵀ := by
  rw [one_sub_negProj_line hr0 hr1 hp0 hp1, Matrix.mul_add, ← Matrix.mul_assoc,
    plantSub_add_corrC_mul_lineLift hr0 hr1, cx_g_mul_diag, add_zero]

/-- A row `(S, T)` of `contractNonempty` reads only indices `(S, T ∪ J)` with `J ⊆ N(a)`, so the
index determines `T = T_i \ N(a)`. -/
private lemma cn_eq_sdiff_of_subset {e : IncEdge F} (j : PosIdx e) {T : Finset (F × F)}
    (hT : j.1.2 ⊆ T) (hJ : T \ j.1.2 ⊆ plantedRest e j.1.1) :
    j.1.2 = T \ linesThrough e.1.1 := by
  ext x
  rw [mem_sdiff]
  constructor
  · intro hx
    exact ⟨hT hx, fun hx' => disjoint_left.1 j.2.2 hx (mem_union_left _ hx')⟩
  · rintro ⟨hx, hx'⟩
    by_contra hxj
    have h1 := hJ (mem_sdiff.2 ⟨hx, hxj⟩)
    rw [plantedRest, mem_erase, mem_sdiff] at h1
    exact hx' h1.2.1

/-- The nonempty part of `g z` has norm at most `√p`: its rows read disjoint sets of indices,
and deleting the empty coordinate from the unit vector `z_H` leaves norm at most one. -/
theorem norm_contractNonempty_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (e : IncEdge F) :
    ‖contractNonempty r p e‖ ≤ √p := by
  refine cn_norm_le_of_rows_disjoint _ (Real.sqrt_nonneg _) (fun j k i hj hk => ?_) fun j => ?_
  · have hj' := cn_of_ite_ne hj
    have hk' := cn_of_ite_ne hk
    exact Subtype.ext (Prod.ext (hj'.1.symm.trans hk'.1)
      ((cn_eq_sdiff_of_subset j hj'.2.1 hj'.2.2.2).trans
        (cn_eq_sdiff_of_subset k hk'.2.1 hk'.2.2.2).symm))
  · rw [Real.sq_sqrt hp0.le]
    calc ∑ i, contractNonempty r p e j i ^ 2 ≤
        ∑ J ∈ (plantedRest e j.1.1).powerset, p * zF r (plantedRest e j.1.1) J ^ 2 := by
          refine cn_sum_sq_le_of_injOn _ (fun i : NegIdx F => i.1.2 \ j.1.2) _ _
            (fun i hi => mem_powerset.2 (cn_of_ite_ne hi).2.2.2) (fun i k hi hk hik => ?_)
            (fun J _ => mul_nonneg hp0.le (sq_nonneg _)) fun i hi => ?_
          · have hi' := cn_of_ite_ne hi
            have hk' := cn_of_ite_ne hk
            refine Subtype.ext (Prod.ext (hi'.1.trans hk'.1.symm) ?_)
            rw [← union_sdiff_of_subset hi'.2.1, ← union_sdiff_of_subset hk'.2.1]
            exact congrArg _ hik
          · have hval : contractNonempty r p e j i =
                √p * zF r (plantedRest e j.1.1) (i.1.2 \ j.1.2) := ite_eq_left (cn_of_ite_ne hi)
            rw [hval, mul_pow, Real.sq_sqrt hp0.le]
      _ = p := by rw [← mul_sum, sum_zF_sq hr0.le hr1.le, mul_one]

/-! ## The cancellation -/

/-- Two distinct points share at most one line. -/
private lemma cn_card_linesThrough_inter_le_one {u a : F × F} (h : u ≠ a) :
    (linesThrough u ∩ linesThrough a).card ≤ 1 := by
  refine (card_le_card_of_injOn (fun h => (Sum.inr h : IncVertex F)) ?_ ?_).trans
    (card_commonNeighbors_inl_le_one h)
  · intro L hL
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_linesThrough] at hL
    simp only [mem_coe, mem_commonNeighbors_incGraph, incGraph_adj_inl_inr]
    exact hL
  · exact fun _ _ _ _ hLL => Sum.inr_injective hLL

/-- **(6.3), the covered lines**: if `a ∉ S`, at most `|S|` lines through `a` meet `N(S)`. -/
theorem card_linesThrough_inter_lineNbhd_le {a : F × F} {S : Finset (F × F)} (ha : a ∉ S) :
    (linesThrough a ∩ lineNbhd S).card ≤ S.card := by
  rw [inter_comm, lineNbhd, biUnion_inter]
  refine card_biUnion_le.trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun u hu => cn_card_linesThrough_inter_le_one (by rintro rfl; exact ha hu)

/-- The balance identity under a square root: `√r = √p · √r̄^{q−1}`. -/
private lemma cn_sqrt_balance {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) :
    √r = √p * √(1 - r) ^ (Fintype.card F - 1) := by
  rw [Real.sqrt_eq_iff_eq_sq hr0.le (by positivity), mul_pow, ← pow_mul, mul_comm _ 2, pow_mul,
    Real.sq_sqrt hp0.le, Real.sq_sqrt (by linarith), hbal]

/-- `|N(a) \ N(S)| + |N(a) ∩ N(S)| = q`. -/
private lemma cn_card_free_add (e : IncEdge F) (S : Finset (F × F)) :
    (linesThrough e.1.1 \ lineNbhd S).card + (linesThrough e.1.1 ∩ lineNbhd S).card =
      Fintype.card F := by
  rw [card_sdiff_add_card_inter, card_linesThrough]

/-- If `S` avoids `ℓ`, then `ℓ ∈ N(a) \ N(S)`. -/
private lemma cn_mem_free (e : IncEdge F) {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) : e.1.2 ∈ linesThrough e.1.1 \ lineNbhd S := by
  rw [mem_sdiff, mem_linesThrough, mem_lineNbhd]
  refine ⟨e.2, ?_⟩
  rintro ⟨u, hu, hul⟩
  exact disjoint_left.1 hS hu (mem_pointsOn.2 hul)

/-- **The factored empty coefficient**: `ϵ_∅ = √p r̄^{(|F|−1)/2} (1 − r̄^{c/2})`, with
`F = N(a) \ N(S)` and `c = |N(a) ∩ N(S)|`. -/
private lemma cn_emptyCoef_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) :
    emptyCoef r p e S = √p * √(1 - r) ^ ((linesThrough e.1.1 \ lineNbhd S).card - 1) *
      (1 - √(1 - r) ^ (linesThrough e.1.1 ∩ lineNbhd S).card) := by
  have hc := cn_card_free_add e S
  have hf := card_pos.2 ⟨_, cn_mem_free e hS⟩
  have hq : Fintype.card F - 1 = ((linesThrough e.1.1 \ lineNbhd S).card - 1) +
      (linesThrough e.1.1 ∩ lineNbhd S).card := by omega
  rw [emptyCoef, cn_sqrt_balance hr0 hr1 hp0 hbal, hq, pow_add]
  ring

/-- **The cancellation** [CGKLPZ26, Section 6.1]: if no line through `a` is covered by `S`, the
subset term of `B` and the correction `C` cancel at the empty subset: `ϵ_∅ = 0`. -/
theorem emptyCoef_eq_zero {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {S : Finset (F × F)}
    (hS : Disjoint (linesThrough e.1.1) (lineNbhd S)) :
    emptyCoef r p e S = 0 := by
  rw [emptyCoef, hS.sdiff_eq_left, card_linesThrough, cn_sqrt_balance hr0 hr1 hp0 hbal,
    sub_self]

/-- `ϵ_∅ ≥ 0` for a positive row, whose point set avoids `ℓ`. -/
theorem emptyCoef_nonneg {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) :
    0 ≤ emptyCoef r p e S := by
  have hX1 : √(1 - r) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  rw [cn_emptyCoef_eq hr0 hr1 hp0 hbal e hS]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ (Real.sqrt_nonneg _) hX1))

/-- **The remaining coefficient** [CGKLPZ26, proof of Lemma 6.9]: `ϵ_∅ ≤ √p r c` with
`c = |N(a) ∩ N(S)|`, since `ϵ_∅ = √p r̄^{(q−c−1)/2} (1 − r̄^{c/2})` and `1 − r̄^{c/2} ≤ c r`. -/
theorem emptyCoef_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) :
    emptyCoef r p e S ≤ √p * r * (linesThrough e.1.1 ∩ lineNbhd S).card := by
  rw [cn_emptyCoef_eq hr0 hr1 hp0 hbal e hS]
  set c := (linesThrough e.1.1 ∩ lineNbhd S).card
  set X := √(1 - r)
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hX1 : X ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hXX : X ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  -- `X ^ c ≥ (X ^ 2) ^ c = (1 - r) ^ c ≥ 1 − c r`
  have h1 : (1 - r) ^ c ≤ X ^ c := by
    rw [← hXX]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
  have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -r by linarith) c
  rw [← sub_eq_add_neg] at h2
  have h3 : 1 - X ^ c ≤ c * r := by linarith
  have h4 : X ^ ((linesThrough e.1.1 \ lineNbhd S).card - 1) ≤ 1 := pow_le_one₀ hX0 hX1
  have h6 : 0 ≤ 1 - X ^ c := sub_nonneg.2 (pow_le_one₀ hX0 hX1)
  calc √p * X ^ ((linesThrough e.1.1 \ lineNbhd S).card - 1) * (1 - X ^ c)
      ≤ √p * 1 * (c * r) := by gcongr
    _ = √p * r * c := by ring

/-! ## (6.9) -/

/-- **Grouping the output line indices through `u`** [CGKLPZ26, (6.9)], block `e = (a, ℓ)`: the
row `(S, T)` reads the base `(S, T \ N(u))` with coefficient `z_{F_u}(T ∩ N(u))`, where
`F_u = N(u) \ (N(S) ∪ N(a))`. -/
def rowShift (r : ℝ) (e : IncEdge F) (u : F × F) : Matrix (PosIdx e) (PosIdx e) ℝ :=
  Matrix.of fun j j' =>
    if j'.1.1 = j.1.1 ∧ j'.1.2 = j.1.2 \ linesThrough u then
      zF r (linesThrough u \ (lineNbhd j.1.1 ∪ linesThrough e.1.1)) (j.1.2 ∩ linesThrough u)
    else 0

/-- `‖rowShift‖ ≤ 1`: its nonzero columns are the unit vectors `z_{F_u}`. -/
theorem norm_rowShift_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : IncEdge F) (u : F × F) :
    ‖rowShift r e u‖ ≤ 1 := by
  refine cn_norm_le_of_cols_disjoint _ zero_le_one (fun j j₁ j₂ h₁ h₂ => ?_) fun j' => ?_
  · have h₁' := cn_of_ite_ne h₁
    have h₂' := cn_of_ite_ne h₂
    exact Subtype.ext (Prod.ext (h₁'.1.trans h₂'.1.symm) (h₁'.2.trans h₂'.2.symm))
  · rw [one_pow]
    calc ∑ j, rowShift r e u j j' ^ 2 ≤
        ∑ K ∈ (linesThrough u \ (lineNbhd j'.1.1 ∪ linesThrough e.1.1)).powerset,
          zF r (linesThrough u \ (lineNbhd j'.1.1 ∪ linesThrough e.1.1)) K ^ 2 := by
          refine cn_sum_sq_le_of_injOn _ (fun j : PosIdx e => j.1.2 ∩ linesThrough u) _ _
            (fun j hj => ?_) (fun j k hj hk hjk => ?_) (fun K _ => sq_nonneg _) fun j hj => ?_
          · have hj' := cn_of_ite_ne hj
            rw [mem_powerset, hj'.1]
            intro x hx
            rw [mem_inter] at hx
            refine mem_sdiff.2 ⟨hx.2, fun hx' => disjoint_left.1 j.2.2 hx.1 ?_⟩
            rw [mem_union] at hx' ⊢
            exact hx'.symm
          · have hj' := cn_of_ite_ne hj
            have hk' := cn_of_ite_ne hk
            refine Subtype.ext (Prod.ext (hj'.1.symm.trans hk'.1) ?_)
            rw [← sdiff_union_inter j.1.2 (linesThrough u),
              ← sdiff_union_inter k.1.2 (linesThrough u), ← hj'.2, ← hk'.2]
            exact congrArg _ hjk
          · have hj' := cn_of_ite_ne hj
            have hval : rowShift r e u j j' = zF r
                (linesThrough u \ (lineNbhd j.1.1 ∪ linesThrough e.1.1))
                (j.1.2 ∩ linesThrough u) := ite_eq_left hj'
            rw [hval, hj'.1]
      _ = 1 := sum_zF_sq hr0.le hr1.le _

/-- Two distinct points `u ≠ a` on `ℓ` share only the line `ℓ`. -/
private lemma cx_eq_ell {e : IncEdge F} {u : F × F} (hu : u ∈ pointsOn e.1.2) (hua : u ≠ e.1.1)
    {h : F × F} (h1 : h ∈ linesThrough u) (h2 : h ∈ linesThrough e.1.1) : h = e.1.2 := by
  have hmem : ∀ h' : F × F, h' ∈ linesThrough u → h' ∈ linesThrough e.1.1 →
      (Sum.inr h' : IncVertex F) ∈
        GraphCollision.commonNeighbors (incGraph F) (Sum.inl u) (Sum.inl e.1.1) :=
    fun h' h1 h2 => mem_commonNeighbors_incGraph.2
      ⟨(incGraph_adj_inl_inr _ _).2 (mem_linesThrough.1 h1),
        (incGraph_adj_inl_inr _ _).2 (mem_linesThrough.1 h2)⟩
  exact Sum.inr_injective (card_le_one.1 (card_commonNeighbors_inl_le_one hua) _
    (hmem h h1 h2) _ (hmem _ (mem_linesThrough.2 (mem_pointsOn.1 hu)) (cx_ell_mem e)))

/-- `H` contains no line through a point `u ∈ ℓ \ {a}`. -/
private lemma cx_H_disj {e : IncEdge F} {u : F × F} (hu : u ∈ pointsOn e.1.2) (hua : u ≠ e.1.1)
    (S : Finset (F × F)) : Disjoint (plantedRest e S) (linesThrough u) := by
  refine disjoint_left.2 fun h hH hu' => ?_
  obtain ⟨hne, hh⟩ := mem_erase.1 hH
  exact hne (cx_eq_ell hu hua hu' (mem_sdiff.1 hh).1)

/-- For `u ∈ ℓ \ {a}`: `N(u) \ N(S) = {ℓ} ∪ F_u`, with `F_u = N(u) \ (N(S) ∪ N(a))`. -/
private lemma cx_Nu_eq {e : IncEdge F} {u : F × F} (hu : u ∈ pointsOn e.1.2) (hua : u ≠ e.1.1)
    {S : Finset (F × F)} (hS : Disjoint S (pointsOn e.1.2)) :
    linesThrough u \ (lineNbhd S ∪ ∅) =
      insert e.1.2 (linesThrough u \ (lineNbhd S ∪ linesThrough e.1.1)) := by
  ext h
  simp only [mem_sdiff, mem_union, mem_insert, notMem_empty, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases ha : h ∈ linesThrough e.1.1
    · exact Or.inl (cx_eq_ell hu hua h1 ha)
    · exact Or.inr ⟨h1, fun h' => h'.elim h2 ha⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨mem_linesThrough.2 (mem_pointsOn.1 hu), cx_ell_notMem_lineNbhd hS⟩
    · exact ⟨h1, fun h' => h2 (Or.inl h')⟩

/-- `(T ∪ K) \ N = T` when `T ∩ N = ∅` and `K ⊆ N`. -/
private lemma cx_union_sdiff {T K N : Finset (F × F)} (hT : Disjoint T N) (hK : K ⊆ N) :
    (T ∪ K) \ N = T := by
  rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hT, sdiff_eq_empty_iff_subset.2 hK,
    union_empty]

/-- `(T ∪ K) ∩ N = K` when `T ∩ N = ∅` and `K ⊆ N`. -/
private lemma cx_union_inter {T K N : Finset (F × F)} (hT : Disjoint T N) (hK : K ⊆ N) :
    (T ∪ K) ∩ N = K := by
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hT, inter_eq_left.2 hK,
    empty_union]

/-- Cancelling a common disjoint part: `A ∪ K = B ∪ K` implies `A = B`. -/
private lemma cx_union_cancel {A B K : Finset (F × F)} (hA : Disjoint A K) (hB : Disjoint B K)
    (h : A ∪ K = B ∪ K) : A = B := by
  rw [← union_sdiff_cancel_right hA, h, union_sdiff_cancel_right hB]

/-- Shifting the line sets of both indices of `g` by a set `K` (disjoint from both, `ℓ ∉ K`)
does not change the entry. -/
private lemma cx_g_shift {r p : ℝ} (e : IncEdge F) (j j₀ : PosIdx e) (i i₂ : NegIdx F)
    (K : Finset (F × F)) (hS : j₀.1.1 = j.1.1) (hSi : i.1.1 = i₂.1.1)
    (hTj : j.1.2 = j₀.1.2 ∪ K) (hTi : i.1.2 = i₂.1.2 ∪ K) (hK1 : Disjoint K j₀.1.2)
    (hK2 : Disjoint K i₂.1.2) (hℓK : e.1.2 ∉ K) :
    (plantSub r p e + corrC e) j i = (plantSub r p e + corrC e) j₀ i₂ := by
  have e1 : j.1.2 ⊆ i.1.2 ↔ j₀.1.2 ⊆ i₂.1.2 := by
    rw [hTj, hTi]
    refine ⟨fun h x hx => ?_, fun h => union_subset_union h subset_rfl⟩
    rcases mem_union.1 (h (mem_union_left _ hx)) with h' | h'
    · exact h'
    · exact absurd hx (disjoint_left.1 hK1 h')
  have e2 : i.1.2 \ j.1.2 = i₂.1.2 \ j₀.1.2 := by
    rw [hTj, hTi]
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact absurd (Or.inr h1) h2
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl h1, fun h => h.elim h2 (fun h' => disjoint_left.1 hK2 h' h1)⟩
  have e3 : i.1.2 = insert e.1.2 j.1.2 ↔ i₂.1.2 = insert e.1.2 j₀.1.2 := by
    rw [hTi, hTj, ← insert_union]
    exact ⟨cx_union_cancel hK2.symm (disjoint_insert_left.2 ⟨hℓK, hK1.symm⟩),
      fun h => by rw [h]⟩
  simp only [Matrix.add_apply, plantSub, corrC, of_apply, e1, e2, e3, hSi, ← hS]

/-- The rows of `rowShift * X`: the row `(S, T)` is `z_{F_u}(T ∩ N(u))` times the row
`(S, T \ N(u))` of `X`. -/
private lemma cx_rowShift_mul_apply (r : ℝ) (e : IncEdge F) (u : F × F)
    (X : Matrix (PosIdx e) (NegIdx F) ℝ) (j j₀ : PosIdx e) (i' : NegIdx F)
    (hj₀ : j₀.1 = (j.1.1, j.1.2 \ linesThrough u)) :
    (rowShift r e u * X) j i' =
      zF r (linesThrough u \ (lineNbhd j.1.1 ∪ linesThrough e.1.1)) (j.1.2 ∩ linesThrough u) *
        X j₀ i' := by
  rw [mul_apply, Fintype.sum_eq_single j₀]
  · simp [rowShift, hj₀]
  · intro j' hj'
    simp only [rowShift, of_apply]
    rw [ite_eq_right (fun hc => hj' (Subtype.ext ((Prod.ext hc.1 hc.2 :
      j'.1 = (j.1.1, j.1.2 \ linesThrough u)).trans hj₀.symm))), zero_mul]

/-- **(6.9) before the last factor**: for `u ∈ ℓ \ {a}`, `g M_u = √p · rowShift (g Z_ℓ)`. -/
private lemma cx_g_mul_pointLift {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : IncEdge F)
    {u : F × F} (hu : u ∈ pointsOn e.1.2) (hua : u ≠ e.1.1) :
    (plantSub r p e + corrC e) * pointLift r p u =
      √p • (rowShift r e u * (contractNonempty r p e + contractEmpty r p e)) := by
  ext j i'
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : PosIdx e, j₀.1 = (j.1.1, j.1.2 \ linesThrough u) :=
    ⟨⟨(j.1.1, j.1.2 \ linesThrough u), j.2.1, disjoint_of_subset_left sdiff_subset j.2.2⟩, rfl⟩
  have hj₀S : j₀.1.1 = j.1.1 := by rw [hj₀]
  have hj₀T : j₀.1.2 = j.1.2 \ linesThrough u := by rw [hj₀]
  rw [Matrix.smul_apply, smul_eq_mul, cx_rowShift_mul_apply r e u _ j j₀ i' hj₀, mul_apply]
  have huS : u ∉ j.1.1 := fun h => disjoint_left.1 j.2.1 h hu
  have hℓu : e.1.2 ∈ linesThrough u := mem_linesThrough.2 (mem_pointsOn.1 hu)
  by_cases hv : u ∉ i'.1.1 ∧ Disjoint i'.1.2 (linesThrough u) ∧ i'.1.1 = j.1.1
  · obtain ⟨huS', hdisj, hSS⟩ := hv
    have hℓS : e.1.2 ∉ lineNbhd i'.1.1 := hSS ▸ cx_ell_notMem_lineNbhd j.2.1
    have hℓT : e.1.2 ∉ i'.1.2 := fun h => disjoint_left.1 hdisj h hℓu
    have h68 := congrFun (congrFun (plantSub_add_corrC_mul_lineLift (p := p) hr0 hr1 e) j₀) i'
    rw [mul_apply, cx_sum_lineLift r e.1.2 _ i' hℓS hℓT] at h68
    rw [← h68]
    set K₀ := j.1.2 ∩ linesThrough u
    have hK₀N : K₀ ⊆ linesThrough u := inter_subset_right
    have hℓK : e.1.2 ∉ K₀ := fun h => cx_ell_notMem_T j (mem_inter.1 h).1
    have hK₀T : Disjoint K₀ i'.1.2 := disjoint_of_subset_left hK₀N hdisj.symm
    have hK₀S : Disjoint K₀ (lineNbhd i'.1.1) := hSS ▸
      disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right subset_union_right j.2.2)
    have hK₀F : K₀ ⊆ linesThrough u \ (lineNbhd j.1.1 ∪ linesThrough e.1.1) := by
      intro x hx
      obtain ⟨hxT, hxu⟩ := mem_inter.1 hx
      refine mem_sdiff.2 ⟨hxu, fun hx' => disjoint_left.1 j.2.2 hxT ?_⟩
      rw [mem_union] at hx' ⊢
      exact hx'.symm
    have hTj : j.1.2 = j₀.1.2 ∪ K₀ := by
      rw [hj₀T]
      exact (sdiff_union_inter _ _).symm
    have hK1 : Disjoint K₀ j₀.1.2 := by
      rw [hj₀T]
      exact disjoint_of_subset_left hK₀N disjoint_sdiff
    obtain ⟨ia, hia⟩ : ∃ ia : NegIdx F, ia.1 = (i'.1.1, i'.1.2 ∪ K₀) :=
      ⟨⟨(i'.1.1, i'.1.2 ∪ K₀), disjoint_union_left.2 ⟨i'.2, hK₀S⟩⟩, rfl⟩
    obtain ⟨ib, hib⟩ : ∃ ib : NegIdx F, ib.1 = (i'.1.1, insert e.1.2 (i'.1.2 ∪ K₀)) :=
      ⟨⟨(i'.1.1, insert e.1.2 (i'.1.2 ∪ K₀)),
        disjoint_insert_left.2 ⟨hℓS, disjoint_union_left.2 ⟨i'.2, hK₀S⟩⟩⟩, rfl⟩
    have hab : ia ≠ ib := by
      intro h
      have h1 : e.1.2 ∈ ib.1.2 := by
        rw [hib]
        exact mem_insert_self _ _
      rw [← h, hia] at h1
      rcases mem_union.1 h1 with h2 | h2
      · exact hℓT h2
      · exact hℓK h2
    -- the indices of the block of `i'` read by the row `j` of `g`
    have key : ∀ x : NegIdx F, x.1.1 = j.1.1 → x.1.2 \ linesThrough u = i'.1.2 →
        x.1.2 ∩ linesThrough u ⊆ insert e.1.2 K₀ → K₀ ⊆ x.1.2 → x = ia ∨ x = ib := by
      intro x hSx hxT hA hB
      have hsplit : x.1.2 = i'.1.2 ∪ (x.1.2 ∩ linesThrough u) := by
        rw [← hxT, sdiff_union_inter]
      by_cases hℓx : e.1.2 ∈ x.1.2
      · right
        have hxu : x.1.2 ∩ linesThrough u = insert e.1.2 K₀ :=
          subset_antisymm hA
            (insert_subset (mem_inter.2 ⟨hℓx, hℓu⟩) (subset_inter hB hK₀N))
        apply Subtype.ext
        rw [hib]
        exact Prod.ext (hSx.trans hSS.symm) (by rw [hsplit, hxu, union_insert])
      · left
        have hxu : x.1.2 ∩ linesThrough u = K₀ :=
          subset_antisymm (fun y hy => (mem_insert.1 (hA hy)).resolve_left
            (fun h => hℓx (h ▸ (mem_inter.1 hy).1))) (subset_inter hB hK₀N)
        apply Subtype.ext
        rw [hia]
        exact Prod.ext (hSx.trans hSS.symm) (by rw [hsplit, hxu])
    rw [Fintype.sum_eq_add ia ib hab]
    · have hFu : linesThrough u \ (lineNbhd i'.1.1 ∪ ∅) =
          insert e.1.2 (linesThrough u \ (lineNbhd j.1.1 ∪ linesThrough e.1.1)) := by
        rw [hSS]
        exact cx_Nu_eq hu hua j.2.1
      have hℓFu : e.1.2 ∉ linesThrough u \ (lineNbhd j.1.1 ∪ linesThrough e.1.1) :=
        fun h => (mem_sdiff.1 h).2 (mem_union_right _ (cx_ell_mem e))
      have eMa : pointLift r p u ia i' =
          √p * (zF r (linesThrough u \ (lineNbhd j.1.1 ∪ linesThrough e.1.1)) K₀ *
            √(1 - r)) := by
        simp only [pointLift, of_apply, hia]
        rw [ite_eq_left ⟨huS', hdisj, erase_eq_of_notMem huS', cx_union_sdiff hdisj hK₀N⟩,
          pointCoef, ite_eq_right huS', cx_union_inter hdisj hK₀N, hFu,
          cx_zF_insert r hℓFu hK₀F]
      have eMb : pointLift r p u ib i' =
          √p * (zF r (linesThrough u \ (lineNbhd j.1.1 ∪ linesThrough e.1.1)) K₀ *
            (-√r)) := by
        simp only [pointLift, of_apply, hib]
        rw [ite_eq_left ⟨huS', hdisj, erase_eq_of_notMem huS',
            by rw [insert_sdiff_of_mem _ hℓu, cx_union_sdiff hdisj hK₀N]⟩,
          pointCoef, ite_eq_right huS', insert_inter_of_mem hℓu, cx_union_inter hdisj hK₀N, hFu,
          cx_zF_insert_insert r hℓFu hK₀F]
      have e1 : (plantSub r p e + corrC e) j ia = (plantSub r p e + corrC e) j₀ i' :=
        cx_g_shift e j j₀ ia i' K₀ hj₀S (by rw [hia]) hTj (by rw [hia]) hK1 hK₀T hℓK
      have e2 : (plantSub r p e + corrC e) j ib = (plantSub r p e + corrC e) j₀
          ⟨(i'.1.1, insert e.1.2 i'.1.2), disjoint_insert_left.2 ⟨hℓS, i'.2⟩⟩ :=
        cx_g_shift e j j₀ ib _ K₀ hj₀S (by rw [hib]) hTj
          (by rw [hib]; exact (insert_union _ _ _).symm) hK1
          (disjoint_insert_right.2 ⟨hℓK, hK₀T⟩) hℓK
      rw [e1, e2, eMa, eMb]
      ring
    · rintro x ⟨hxa, hxb⟩
      by_cases hSx : x.1.1 = j.1.1
      swap
      · rw [cx_g_eq_zero_of_ne e j x hSx, zero_mul]
      by_cases hxT : x.1.2 \ linesThrough u = i'.1.2
      swap
      · simp only [pointLift, of_apply]
        rw [ite_eq_right (fun h => hxT h.2.2.2), mul_zero]
      have hsub : ¬ (x.1.1 = j.1.1 ∧ j.1.2 ⊆ x.1.2 ∧
          x.1.2 \ j.1.2 ⊆ linesThrough e.1.1 \ lineNbhd j.1.1) := by
        rintro ⟨-, h1, h2⟩
        refine (key x hSx hxT ?_ (inter_subset_left.trans h1)).elim hxa hxb
        intro y hy
        obtain ⟨hyx, hyu⟩ := mem_inter.1 hy
        by_cases hyj : y ∈ j.1.2
        · exact mem_insert_of_mem (mem_inter.2 ⟨hyj, hyu⟩)
        · rw [cx_eq_ell hu hua hyu (mem_sdiff.1 (h2 (mem_sdiff.2 ⟨hyx, hyj⟩))).1]
          exact mem_insert_self _ _
      have hcor : ¬ (x.1.1 = j.1.1 ∧ x.1.2 = insert e.1.2 j.1.2) := by
        rintro ⟨-, h1⟩
        refine (key x hSx hxT ?_ ?_).elim hxa hxb
        · intro y hy
          obtain ⟨hyx, hyu⟩ := mem_inter.1 hy
          rw [h1, mem_insert] at hyx
          rcases hyx with rfl | hyj
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_inter.2 ⟨hyj, hyu⟩)
        · rw [h1]
          exact inter_subset_left.trans (subset_insert _ _)
      simp only [Matrix.add_apply, plantSub, corrC, of_apply]
      rw [ite_eq_right hsub, ite_eq_right hcor, mul_zero, add_zero, zero_mul]
  · have hR : (contractNonempty r p e + contractEmpty r p e) j₀ i' = 0 := by
      have h1 : ¬ (i'.1.1 = j₀.1.1 ∧ j₀.1.2 ⊆ i'.1.2 ∧ (i'.1.2 \ j₀.1.2).Nonempty ∧
          i'.1.2 \ j₀.1.2 ⊆ plantedRest e j₀.1.1) := by
        rintro ⟨hSS, -, -, hJH⟩
        rw [hj₀S] at hSS hJH
        rw [hj₀T] at hJH
        refine hv ⟨by rw [hSS]; exact huS, disjoint_left.2 fun y hy hyu => ?_, hSS⟩
        by_cases hy0 : y ∈ j.1.2 \ linesThrough u
        · exact (mem_sdiff.1 hy0).2 hyu
        · exact disjoint_left.1 (cx_H_disj hu hua j.1.1) (hJH (mem_sdiff.2 ⟨hy, hy0⟩)) hyu
      have h2 : ¬ (i'.1 = j₀.1) := by
        intro hc
        rw [hj₀] at hc
        refine hv ⟨?_, ?_, ?_⟩
        · rw [hc]
          exact huS
        · rw [hc]
          exact sdiff_disjoint
        · rw [hc]
      simp only [Matrix.add_apply, contractNonempty, contractEmpty, of_apply]
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    rw [hR, mul_zero, mul_zero]
    refine sum_eq_zero fun i _ => ?_
    by_cases hSi : i.1.1 = j.1.1
    · simp only [pointLift, of_apply]
      rw [ite_eq_right (fun h => hv ⟨h.1, h.2.1,
        by rw [← h.2.2.1, hSi, erase_eq_of_notMem huS]⟩), mul_zero]
    · rw [cx_g_eq_zero_of_ne e j i hSi, zero_mul]

/-- **(6.9)** [CGKLPZ26, Lemma 6.8]: for a query to `u ∈ ℓ \ {a}`,
`g Π⁻_u = √p · (grouping by F_u) (g z) M_uᵀ`. -/
theorem plantSub_add_corrC_mul_negProj_point {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∈ pointsOn e.1.2)
    (hua : u ≠ e.1.1) :
    (plantSub r p e + corrC e) * negProj F r p (Sum.inl u) =
      √p • (rowShift r e u * (contractNonempty r p e + contractEmpty r p e) *
        (pointLift r p u)ᵀ) := by
  rw [negProj_point_eq hr0 hr1 hp0 hp1, ← Matrix.mul_assoc, cx_g_mul_pointLift hr0 hr1 e hu hua,
    Matrix.smul_mul]

end

end QuantumQueryProblems.GraphCollision.Lower
