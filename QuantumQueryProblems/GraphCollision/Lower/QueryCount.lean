import QuantumQueryProblems.GraphCollision.Lower.QueryCases
import QuantumQueryComplexity.Quantum.LowerBound.WeightedCounting

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The counting of Lemma 6.9, case by case

[CGKLPZ26, Section 6.2, Lemma 6.7 and the proof of Lemma 6.9]. Each contribution of `QueryCases`
stacks one local map per planted pair. Distinct planted pairs have orthogonal targets, so the
library's weighted counting (Lemma 6.7) applies (`sum_sq_stackRows_mulVec_le`): if every local
map has norm at most `w` and reads only sources satisfying a predicate `R e`, then a source `i`
receives squared weight `w² · #{e : R e i}`. The two empty parts have a local norm that depends on
the point set `S` of the row, and use the local blocks of fixed `S` instead
(`sum_sq_stackRows_mulVec_le_keyed`).

For a source `(S, T)` write `s = |S|`, `t = |T|`, `q = |F|`. Each case below has a **local norm
bound** and a **support** statement (which sources a local map reads), an **incidence count**
(how many planted pairs can read a given source), and the resulting **weighted bound**:

| contribution | local norm | support | count | squared weight |
|---|---|---|---|---|
| `errPtPlanted` | partial matching, `‖I − Π⁻_u‖ ≤ 1` | — | `≤ 1` target | `1` |
| `errPtRemoval` | `√(p p̄)` | `a ∈ S` | `≤ s` | `p s` |
| `errPtEmpty` | `p r c` per point set | `S_i \ {u} = S` | `q (q − 1)` | `q² p² r² s²` |
| `errPtNonempty` | `p` | `T ∩ N(a) \ {ℓ} ≠ ∅` | `≤ q t` | `q p² t` |
| `errPtOff` | `2 √(2 p r)` | `ℓ ∈ T` | `≤ q t` | `8 q p r t` |
| `errLnPlanted` | partial matching, `√p̄ ≤ 1` | — | `≤ 1` target | `1` |
| `errLnNonempty` | `√p` | `T ∩ N(a) \ {ℓ} ≠ ∅` | `≤ t` | `p t` |
| `errLnEmpty` | `√p r c` per point set | `S_i = S` | `q` | `q p r² s²` |
| `errLnThrough` | `√r` | `ℓ ∈ T` | `≤ t` | `r t` |

Here `c = |N(a) ∩ N(S)| ≤ s` (`card_linesThrough_inter_lineNbhd_le`), and `ϵ_∅ ≤ √p r c`
(`emptyCoef_le`).

**Proofs.** The local norms come from the norm tools of `Cancellation` (orthogonal rows or columns)
and the isometries `Z_h`, `M_u`, `rowShift`. For the correction off `ℓ`, the positive point
projection factors as `Π⁺_u = M⁺ M⁺ᵀ` through a positive point lift `M⁺`, so
`Π⁺_u C − C Π⁻_u = M⁺ α + β M_uᵀ` for two explicit maps `α`, `β`, each of norm at most `√(2 p r)`;
both vanish on the blocks where adding `u` covers no new line through `a`. The counts are incidence
geometry: two distinct points lie on at most one common line, and two distinct lines meet in at
most one point.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Weighted counting for stacked blocks -/

/-- **The local block of point set `S`**: the rows of `M` whose point set is `S`. -/
def pointRows {e : IncEdge F} (S : Finset (F × F)) (M : Matrix (PosIdx e) (NegIdx F) ℝ) :
    Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => if j.1.1 = S then M j i else 0

/-- The isometric embedding of the block `e` into the stacked rows `Σ e, PosIdx e`. -/
private def qn_embed (e : IncEdge F) : Matrix (Σ e : IncEdge F, PosIdx e) (PosIdx e) ℝ :=
  Matrix.of fun y j => if y = ⟨e, j⟩ then 1 else 0

/-- The embedded block, on its own rows. -/
private lemma qn_embed_mul_apply_self (e : IncEdge F) (A : Matrix (PosIdx e) (NegIdx F) ℝ)
    (j : PosIdx e) (i : NegIdx F) : (qn_embed e * A) ⟨e, j⟩ i = A j i := by
  rw [mul_apply, Finset.sum_eq_single j]
  · simp [qn_embed]
  · intro b _ hb
    simp [qn_embed, Ne.symm hb]
  · simp

/-- The embedded block vanishes on the rows of the other blocks. -/
private lemma qn_embed_mul_apply_ne (e : IncEdge F) (A : Matrix (PosIdx e) (NegIdx F) ℝ)
    (y : Σ e : IncEdge F, PosIdx e) (hy : y.1 ≠ e) (i : NegIdx F) :
    (qn_embed e * A) y i = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hyj : y ≠ ⟨e, j⟩ := fun h => hy (by rw [h])
  simp [qn_embed, hyj]

/-- Embedding a block does not increase its norm. -/
private lemma qn_norm_embed_mul_le (e : IncEdge F) (A : Matrix (PosIdx e) (NegIdx F) ℝ) :
    ‖qn_embed e * A‖ ≤ ‖A‖ := by
  have h1 : (qn_embed e)ᵀ * qn_embed e = 1 := by
    ext j j'
    rw [mul_apply, one_apply]
    simp only [transpose_apply, qn_embed, of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' univ (⟨e, j'⟩ : Σ e : IncEdge F, PosIdx e)]
    simp [eq_comm]
  calc ‖qn_embed e * A‖ ≤ ‖qn_embed e‖ * ‖A‖ := l2_opNorm_mul _ _
    _ ≤ 1 * ‖A‖ := by gcongr; exact norm_le_one_of_transpose_mul h1
    _ = ‖A‖ := one_mul _

/-- **Weighted counting for stacked blocks** [CGKLPZ26, Lemma 6.7]: if each block `M e` reads only
sources `i` with `R e i` and `‖M e‖ ≤ w`, then
`‖(stack M) f‖² ≤ ∑_i w² · #{e : R e i} · |f_i|²`. Distinct blocks have orthogonal targets. -/
theorem sum_sq_stackRows_mulVec_le (M : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ)
    (R : IncEdge F → NegIdx F → Prop) [∀ e i, Decidable (R e i)] {w : ℝ}
    (hread : ∀ e j i, M e j i ≠ 0 → R e i) (hnorm : ∀ e, ‖M e‖ ≤ w) (f : NegIdx F → ℝ) :
    ∑ y, (stackRows M *ᵥ f) y ^ 2 ≤
      ∑ i, w ^ 2 * (univ.filter fun e => R e i).card * f i ^ 2 := by
  set D : IncEdge F → Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
    fun e => qn_embed e * M e
  have hD : ∀ e (y : Σ e : IncEdge F, PosIdx e) i,
      D e y i = if y.1 = e then M y.1 y.2 i else 0 := by
    rintro e ⟨e', j⟩ i
    by_cases h : e' = e
    · subst h
      simp [D, qn_embed_mul_apply_self]
    · simp [D, h, qn_embed_mul_apply_ne e (M e) ⟨e', j⟩ h]
  have hsum : ∑ e, D e = stackRows M := by
    ext y i
    rw [Matrix.sum_apply]
    simp_rw [hD]
    rw [Finset.sum_ite_eq]
    simp [stackRows]
  have horth : ∀ e e', e ≠ e' → (D e)ᴴ * D e' = 0 := by
    intro e e' hee'
    refine QuantumQueryComplexity.conjTranspose_mul_eq_zero_of_rows _ _ fun y => ?_
    by_cases h : y.1 = e
    · right
      intro i
      have h' : y.1 ≠ e' := by rw [h]; exact hee'
      simp [hD, h']
    · left
      intro i
      simp [hD, h]
  have hreadD : ∀ e y i, i ∉ (univ.filter fun i => R e i) → D e y i = 0 := by
    intro e y i hi
    rw [hD]
    split_ifs with h
    · by_contra hne
      subst h
      exact hi (by simpa using hread _ _ _ hne)
    · rfl
  have key := QuantumQueryComplexity.weighted_counting D (fun e => univ.filter fun i => R e i)
    (fun _ => w) horth hreadD (fun e => (qn_norm_embed_mul_le e (M e)).trans (hnorm e)) f
  rw [hsum] at key
  simp only [Real.norm_eq_abs, sq_abs] at key
  refine key.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  ring

/-- **Weighted counting for local blocks of fixed point set** [CGKLPZ26, Lemma 6.7]: if the rows
of `M e` with point set `S` read only sources `i` with `R e S i`, and that local block has norm at
most `w e S`, then `‖(stack M) f‖² ≤ ∑_i (∑_{(e, S) : R e S i} w(e, S)²) |f_i|²`. -/
theorem sum_sq_stackRows_mulVec_le_keyed (M : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ)
    (R : IncEdge F → Finset (F × F) → NegIdx F → Prop) [∀ e S i, Decidable (R e S i)]
    (w : IncEdge F → Finset (F × F) → ℝ) (hread : ∀ e j i, M e j i ≠ 0 → R e j.1.1 i)
    (hnorm : ∀ e S, ‖pointRows S (M e)‖ ≤ w e S) (f : NegIdx F → ℝ) :
    ∑ y, (stackRows M *ᵥ f) y ^ 2 ≤ ∑ i, (∑ e, ∑ S with R e S i, w e S ^ 2) * f i ^ 2 := by
  set D : IncEdge F × Finset (F × F) → Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
    fun k => qn_embed k.1 * pointRows k.2 (M k.1)
  have hD : ∀ k (y : Σ e : IncEdge F, PosIdx e) i,
      D k y i = if y.1 = k.1 ∧ y.2.1.1 = k.2 then M y.1 y.2 i else 0 := by
    rintro ⟨e, S⟩ ⟨e', j⟩ i
    by_cases h : e' = e
    · subst h
      simp [D, qn_embed_mul_apply_self, pointRows]
    · simp [D, h, qn_embed_mul_apply_ne e _ ⟨e', j⟩ h]
  have hsum : ∑ k, D k = stackRows M := by
    ext y i
    rw [Matrix.sum_apply, Finset.sum_eq_single (y.1, y.2.1.1)]
    · simp [hD, stackRows]
    · intro k _ hk
      have hc : ¬ (y.1 = k.1 ∧ y.2.1.1 = k.2) := fun h => hk (Prod.ext h.1.symm h.2.symm)
      simp [hD, hc]
    · simp
  have horth : ∀ k k', k ≠ k' → (D k)ᴴ * D k' = 0 := by
    intro k k' hkk'
    refine QuantumQueryComplexity.conjTranspose_mul_eq_zero_of_rows _ _ fun y => ?_
    by_cases h : y.1 = k.1 ∧ y.2.1.1 = k.2
    · right
      intro i
      have h' : ¬ (y.1 = k'.1 ∧ y.2.1.1 = k'.2) := fun h' =>
        hkk' (Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))
      simp [hD, h']
    · left
      intro i
      simp [hD, h]
  have hreadD : ∀ k y i, i ∉ (univ.filter fun i => R k.1 k.2 i) → D k y i = 0 := by
    rintro ⟨e, S⟩ y i hi
    rw [hD]
    split_ifs with h
    · by_contra hne
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      exact hi (by simpa using hread _ _ _ hne)
    · rfl
  have key := QuantumQueryComplexity.weighted_counting D
    (fun k => univ.filter fun i => R k.1 k.2 i) (fun k => w k.1 k.2) horth hreadD
    (fun k => (qn_norm_embed_mul_le k.1 _).trans (hnorm k.1 k.2)) f
  rw [hsum] at key
  simp only [Real.norm_eq_abs, sq_abs] at key
  refine key.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

/-- `‖I − Π⁻_v‖ ≤ 1`: `I − Π⁻_v` is an orthogonal projection. -/
theorem norm_one_sub_negProj_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (v : IncVertex F) :
    ‖1 - negProj F r p v‖ ≤ 1 := by
  have hU1 := Uneg_transpose_mul hr0 hr1 hp0 hp1 (F := F)
  have hU2 := Uneg_mul_transpose hr0 hr1 hp0 hp1 (F := F)
  set X := diagonal (fun x : NegSupp F => if x.1 v = true then (1 : ℝ) else 0)
  have hdecomp : 1 - negProj F r p v = (Uneg F r p)ᵀ * (1 - X) * Uneg F r p := by
    rw [negProj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]
  have hA : ‖(Uneg F r p)ᵀ‖ ≤ 1 :=
    norm_le_one_of_transpose_mul (by rw [transpose_transpose]; exact hU2)
  have hB : ‖Uneg F r p‖ ≤ 1 := norm_le_one_of_transpose_mul hU1
  rw [hdecomp]
  refine (norm_mul_mul_le hA hB).trans ?_
  have h1X : (1 : Matrix (NegSupp F) (NegSupp F) ℝ) - X =
      diagonal (fun x : NegSupp F => 1 - if x.1 v = true then (1 : ℝ) else 0) := by
    rw [← diagonal_one, diagonal_sub]
  rw [h1X, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
  split_ifs <;> simp

/-! ## Point query at the planted point -/

/-- **Planted point, the count** [CGKLPZ26, Lemma 6.9]: among the pairs with `a = u`, the
correction `C` reads each source from at most one target, since the unique line of the source
through `u` determines `ℓ` and the target. -/
theorem card_corrC_planted_point_le (u : F × F) (i : NegIdx F) :
    (univ.filter fun y : Σ e : IncEdge F, PosIdx e =>
      y.1.1.1 = u ∧ corrC y.1 y.2 i ≠ 0).card ≤ 1 := by
  refine Finset.card_le_one.2 fun y hy y' hy' => ?_
  obtain ⟨⟨⟨a, l⟩, hal⟩, ⟨⟨S, T⟩, hj⟩⟩ := y
  obtain ⟨⟨⟨a', l'⟩, hal'⟩, ⟨⟨S', T'⟩, hj'⟩⟩ := y'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, corrC, of_apply, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hy hy'
  obtain ⟨ha, hS, hT⟩ := hy
  obtain ⟨ha', hS', hT'⟩ := hy'
  have haa : a' = a := ha'.trans ha.symm
  subst haa
  have hl : l ∈ linesThrough a' := mem_linesThrough.2 hal
  have hl' : l' ∈ linesThrough a' := mem_linesThrough.2 hal'
  have hll : l' = l := by
    have hmem : l' ∈ insert l T := by rw [← hT, hT']; exact mem_insert_self _ _
    rcases mem_insert.1 hmem with hm | hm
    · exact hm
    · exact absurd (mem_union_left _ hl') (Finset.disjoint_left.1 hj.2 hm)
  subst hll
  have hTT : T = T' := by
    have h1 : l' ∉ T := fun hm => Finset.disjoint_left.1 hj.2 hm (mem_union_left _ hl)
    have h2 : l' ∉ T' := fun hm => Finset.disjoint_left.1 hj'.2 hm (mem_union_left _ hl)
    rw [← erase_insert h1, ← erase_insert h2, ← hT, ← hT']
  subst hTT
  have hSS : S = S' := hS.symm.trans hS'
  subst hSS
  rfl

/-- **A weighted partial matching**: if every row and every column of `M` has at most one nonzero
entry, and every entry has absolute value at most `c`, then `‖M‖ ≤ c`. -/
private lemma qn_norm_le_of_matching {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ a i, |M a i| ≤ c)
    (hrow : ∀ a i i', M a i ≠ 0 → M a i' ≠ 0 → i = i')
    (hcol : ∀ a a' i, M a i ≠ 0 → M a' i ≠ 0 → a = a') : ‖M‖ ≤ c := by
  refine norm_le_of_rows_orthogonal M hc (fun a b hab => ?_) (fun a => ?_)
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ha : M a i = 0
    · rw [ha, zero_mul]
    by_cases hb : M b i = 0
    · rw [hb, mul_zero]
    exact absurd (hcol a b i ha hb) hab
  · by_cases h : ∃ i, M a i ≠ 0
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i (fun i' _ hi' => by
        by_cases h' : M a i' = 0
        · rw [h']; ring
        · exact absurd (hrow a i' i h' hi) hi') (by simp)]
      exact sq_le_sq' (abs_le.1 (hbound a i)).1 (abs_le.1 (hbound a i)).2
    · push Not at h
      simpa [h] using sq_nonneg c

/-- **Planted point, the local norm** [CGKLPZ26, Lemma 6.9]: `C_u` is a partial matching, so
`‖C_u (I − Π⁻_u)‖ ≤ 1`. -/
theorem norm_errPtPlanted_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) :
    ‖errPtPlanted r p u‖ ≤ 1 := by
  set Cu : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
    stackRows fun e => if e.1.1 = u then corrC e else 0
  have hfac : errPtPlanted r p u = Cu * (1 - negProj F r p (Sum.inl u)) := by
    ext y i
    rw [Matrix.mul_apply]
    simp only [errPtPlanted, Cu, stackRows, of_apply]
    split_ifs
    · rw [Matrix.mul_apply]
    · simp
  have hCu_ne : ∀ y i, Cu y i ≠ 0 → y.1.1.1 = u ∧ corrC y.1 y.2 i ≠ 0 := by
    intro y i hyi
    simp only [Cu, stackRows, of_apply] at hyi
    split_ifs at hyi with hy
    · exact ⟨hy, hyi⟩
    · exact absurd (Matrix.zero_apply _ _) hyi
  have hCu : ‖Cu‖ ≤ 1 := by
    refine qn_norm_le_of_matching Cu zero_le_one (fun y i => ?_) (fun y i i' h1 h2 => ?_)
      (fun y y' i h1 h2 => ?_)
    · simp only [Cu, stackRows, of_apply]
      split_ifs
      · simp only [corrC, of_apply]
        split_ifs <;> simp
      · simp
    · have h1' := (hCu_ne y i h1).2
      have h2' := (hCu_ne y i' h2).2
      simp only [corrC, of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at h1' h2'
      exact Subtype.ext (Prod.ext (h1'.1.trans h2'.1.symm) (h1'.2.trans h2'.2.symm))
    · refine Finset.card_le_one.1 (card_corrC_planted_point_le u i) y ?_ y' ?_
      · simpa using hCu_ne y i h1
      · simpa using hCu_ne y' i h2
  rw [hfac]
  calc ‖Cu * (1 - negProj F r p (Sum.inl u))‖ ≤ ‖Cu‖ * ‖1 - negProj F r p (Sum.inl u)‖ :=
        l2_opNorm_mul _ _
    _ ≤ 1 * 1 := by
        gcongr
        exact norm_one_sub_negProj_le hr0 hr1 hp0 hp1 _
    _ = 1 := one_mul _

/-- `‖M f‖² ≤ ‖M‖² ‖f‖²`, with vectors measured by their sums of squared entries. -/
private lemma qw_sum_sq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (f : n → ℝ) :
    ∑ a, (M *ᵥ f) a ^ 2 ≤ ‖M‖ ^ 2 * ∑ i, f i ^ 2 := by
  have h := l2_opNorm_mulVec M ((EuclideanSpace.equiv n ℝ).symm f)
  have h1 : ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ f)‖ ^ 2 = ∑ a, (M *ᵥ f) a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have h2 : ‖(EuclideanSpace.equiv n ℝ).symm f‖ ^ 2 = ∑ i, f i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← h1, ← h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- A sum over a set whose only possible member is `S₀` is at most any `B ≥ 0` bounding the term
of `S₀` when `S₀` is a member. -/
private lemma qw_sum_le_of_forall_eq {α : Type*} {s : Finset α} {S₀ : α} {g : α → ℝ} {B : ℝ}
    (hs : ∀ S ∈ s, S = S₀) (hg : S₀ ∈ s → g S₀ ≤ B) (hB : 0 ≤ B) : ∑ S ∈ s, g S ≤ B := by
  by_cases h : S₀ ∈ s
  · rw [Finset.eq_singleton_iff_unique_mem.2 ⟨h, hs⟩, Finset.sum_singleton]
    exact hg h
  · rw [Finset.eq_empty_of_forall_notMem fun S hS => h (hs S hS ▸ hS), Finset.sum_empty]
    exact hB

/-- `pointRows` commutes with negation. -/
private lemma qw_pointRows_neg {e : IncEdge F} (S : Finset (F × F))
    (M : Matrix (PosIdx e) (NegIdx F) ℝ) : pointRows S (-M) = -pointRows S M := by
  ext j i
  by_cases h : j.1.1 = S <;> simp [pointRows, h]

/-- `pointRows` of the zero matrix. -/
private lemma qw_pointRows_zero {e : IncEdge F} (S : Finset (F × F)) :
    pointRows S (0 : Matrix (PosIdx e) (NegIdx F) ℝ) = 0 := by
  ext j i
  simp [pointRows]

/-- The planted point of `e` is not in a point set avoiding the planted line. -/
private lemma qw_not_mem_of_disjoint {e : IncEdge F} {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) : e.1.1 ∉ S :=
  Finset.disjoint_right.1 hS (mem_pointsOn.2 e.2)

/-- **Planted point, the weighted bound**: squared weight `1`. -/
theorem errPtPlanted_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtPlanted r p u *ᵥ f) y ^ 2 ≤ ∑ i, f i ^ 2 :=
  (qw_sum_sq_mulVec_le _ f).trans <| mul_le_of_le_one_left
    (Finset.sum_nonneg fun i _ => sq_nonneg (f i))
    (pow_le_one₀ (norm_nonneg _) (norm_errPtPlanted_le hr0 hr1 hp0 hp1 u))

/-! ## Point query on the planted line: point removal -/

/-- Over `ℝ`, transposing preserves the `L²` operator norm. -/
private lemma ql_norm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

/-- A nonzero entry of a product has a nonzero term. -/
private lemma ql_exists_of_mul_ne_zero {l m n : Type*} [Fintype m] (A : Matrix l m ℝ)
    (B : Matrix m n ℝ) {j : l} {i : n} (h : (A * B) j i ≠ 0) : ∃ k, A j k ≠ 0 ∧ B k i ≠ 0 := by
  rw [mul_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

/-- A nonzero `if` with zero `else` branch has a true condition. -/
private lemma ql_of_ite_ne_zero {P : Prop} [Decidable P] {x : ℝ}
    (h : (if P then x else 0) ≠ 0) : P := by
  by_contra hP
  simp [hP] at h

/-- A nonzero nested `if` with zero `else` branches has both conditions true. -/
private lemma ql_of_ite_ite_ne_zero {P Q : Prop} [Decidable P] [Decidable Q] {x : ℝ}
    (h : (if P then (if Q then x else 0) else 0) ≠ 0) : P ∧ Q := by
  by_cases hP : P
  · by_cases hQ : Q
    · exact ⟨hP, hQ⟩
    · simp [hP, hQ] at h
  · simp [hP] at h

/-- `‖A B C‖ ≤ ‖A‖ ‖B‖ ‖C‖`. -/
private lemma ql_norm_mul_mul_le {l m n o : Type*} [Fintype l] [Fintype m] [Fintype n]
    [Fintype o] [DecidableEq m] [DecidableEq n] [DecidableEq o] (A : Matrix l m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n o ℝ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (l2_opNorm_mul _ _).trans (by gcongr; exact l2_opNorm_mul _ _)

/-- `‖M_uᵀ‖ ≤ 1`. -/
private lemma ql_norm_pointLift_transpose_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (u : F × F) : ‖(pointLift r p u)ᵀ‖ ≤ 1 := by
  rw [ql_norm_transpose]
  exact norm_pointLift_le hr0 hr1 hp0 hp1 u

/-- `‖Z_hᵀ‖ ≤ 1`. -/
private lemma ql_norm_lineLift_transpose_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (h : F × F) :
    ‖(lineLift r h)ᵀ‖ ≤ 1 := by
  rw [ql_norm_transpose]
  exact norm_lineLift_le hr0 hr1 h

/-- Columns are orthogonal if no row has two nonzero entries. -/
private lemma ql_cols_orth {m n : Type*} [Fintype m] (M : Matrix m n ℝ)
    (h : ∀ a i j, M a i ≠ 0 → M a j ≠ 0 → i = j) : ∀ i j, i ≠ j → ∑ a, M a i * M a j = 0 :=
  fun i j hij => sum_eq_zero fun a _ => by
    by_cases hi : M a i = 0
    · rw [hi, zero_mul]
    · by_cases hj : M a j = 0
      · rw [hj, mul_zero]
      · exact absurd (h a i j hi hj) hij

/-- Rows are orthogonal if no column has two nonzero entries. -/
private lemma ql_rows_orth {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (h : ∀ a b i, M a i ≠ 0 → M b i ≠ 0 → a = b) : ∀ a b, a ≠ b → ∑ i, M a i * M b i = 0 :=
  fun a b hab => sum_eq_zero fun i _ => by
    by_cases ha : M a i = 0
    · rw [ha, zero_mul]
    · by_cases hb : M b i = 0
      · rw [hb, mul_zero]
      · exact absurd (h a b i ha hb) hab

/-- A sum over the indices of a family keyed injectively by subsets of `G` is at most the sum
over all subsets of `G`. -/
private lemma ql_sum_ite_le_powerset {ι α : Type*} [Fintype ι] [DecidableEq α] (c : ι → Prop)
    [DecidablePred c] (κ : ι → Finset α) (G : Finset α) (g : Finset α → ℝ)
    (hg : ∀ K, 0 ≤ g K) (hinj : ∀ x y, c x → c y → κ x = κ y → x = y)
    (hsub : ∀ x, c x → κ x ⊆ G) :
    ∑ x, (if c x then g (κ x) else 0) ≤ ∑ K ∈ G.powerset, g K := by
  rw [← Finset.sum_filter]
  have himg : ∑ K ∈ (univ.filter c).image κ, g K = ∑ x ∈ univ.filter c, g (κ x) := by
    refine sum_image ?_
    intro x hx y hy hxy
    exact hinj x y (mem_filter.1 hx).2 (mem_filter.1 hy).2 hxy
  rw [← himg]
  refine sum_le_sum_of_subset_of_nonneg (fun K hK => ?_) fun K _ _ => hg K
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hK
  exact mem_powerset.2 (hsub x (mem_filter.1 hx).2)

/-- The index `(S ∪ {a}, T)` that the row `(S, T)` of `B_pt` reads. -/
private def ql_pIdx (e : IncEdge F) (j : PosIdx e) : NegIdx F :=
  ⟨(insert e.1.1 j.1.1, j.1.2), by simpa only [lineNbhd, biUnion_insert] using j.2.2⟩

/-- The line set of `ql_pIdx`. -/
private lemma ql_pIdx_snd (e : IncEdge F) (j : PosIdx e) : (ql_pIdx e j).1.2 = j.1.2 := rfl

/-- The row `(S, T)` of `B_pt X` is `√p̄` times the row `(S ∪ {a}, T)` of `X`. -/
private lemma ql_plantPt_mul_apply {α : Type*} (p : ℝ) (e : IncEdge F)
    (X : Matrix (NegIdx F) α ℝ) (j : PosIdx e) (i : α) :
    (plantPt p e * X) j i = √(1 - p) * X (ql_pIdx e j) i := by
  rw [mul_apply, Finset.sum_eq_single (ql_pIdx e j)]
  · simp [plantPt, ql_pIdx]
  · intro k _ hk
    have hc : ¬ (k.1.1 = insert e.1.1 j.1.1 ∧ k.1.2 = j.1.2) := fun hc =>
      hk (Subtype.ext (Prod.ext hc.1 hc.2))
    simp [plantPt, hc]
  · intro h
    exact absurd (mem_univ _) h

/-- The point query vector off its point: `m = √p z_F(T ∩ N(u))` if `u ∉ S`. -/
private lemma ql_pointCoef_of_notMem {r p : ℝ} {A : Finset (F × F)} {u : F × F}
    {S : Finset (F × F)} (T : Finset (F × F)) (h : u ∉ S) :
    pointCoef r p A u S T = √p * zF r (linesThrough u \ (lineNbhd S ∪ A)) (T ∩ linesThrough u) := by
  simp [pointCoef, h]

/-- `‖B_pt M_u‖ ≤ √(p p̄)`: each row reads one column, and the column `(S', T')` collects the
entries `√p̄ √p z_G(K)`, `G = N(u) \ N(S')`, over distinct `K = T ∩ N(u) ⊆ G`. -/
private lemma ql_norm_plantPt_mul_pointLift_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : OnLine e u) :
    ‖plantPt p e * pointLift r p u‖ ≤ √(p * (1 - p)) := by
  have haS : ∀ j : PosIdx e, e.1.1 ∉ j.1.1 := fun j ha =>
    disjoint_left.1 j.2.1 ha (mem_pointsOn.2 e.2)
  have huS : ∀ j : PosIdx e, u ∉ insert e.1.1 j.1.1 := by
    intro j hu'
    rcases mem_insert.1 hu' with h | h
    · exact hu.2 h
    · exact disjoint_left.1 j.2.1 h hu.1
  refine norm_le_of_cols_orthogonal _ (Real.sqrt_nonneg _) (ql_cols_orth _ ?_) (fun i' => ?_)
  · intro j i i' h1 h2
    rw [ql_plantPt_mul_apply] at h1 h2
    simp only [pointLift, of_apply] at h1 h2
    have c1 := ql_of_ite_ne_zero (right_ne_zero_of_mul h1)
    have c2 := ql_of_ite_ne_zero (right_ne_zero_of_mul h2)
    exact Subtype.ext (Prod.ext (c1.2.2.1.symm.trans c2.2.2.1) (c1.2.2.2.symm.trans c2.2.2.2))
  · have hval : ∀ j : PosIdx e, (plantPt p e * pointLift r p u) j i' ^ 2 =
        if u ∉ i'.1.1 ∧ Disjoint i'.1.2 (linesThrough u) ∧
            (ql_pIdx e j).1.1.erase u = i'.1.1 ∧ (ql_pIdx e j).1.2 \ linesThrough u = i'.1.2 then
          (1 - p) * p * zF r (linesThrough u \ (lineNbhd i'.1.1 ∪ ∅)) (j.1.2 ∩ linesThrough u) ^ 2
        else 0 := by
      intro j
      rw [ql_plantPt_mul_apply]
      simp only [pointLift, of_apply]
      split_ifs with hc
      · have hS : (ql_pIdx e j).1.1 = i'.1.1 :=
          (erase_eq_of_notMem (huS j)).symm.trans hc.2.2.1
        rw [ql_pointCoef_of_notMem (S := (ql_pIdx e j).1.1) _ (huS j), hS, ql_pIdx_snd, mul_pow,
          mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hp0.le]
        ring
      · simp
    rw [sum_congr rfl fun j _ => hval j, Real.sq_sqrt (by nlinarith)]
    calc _ ≤ ∑ K ∈ (linesThrough u \ (lineNbhd i'.1.1 ∪ ∅)).powerset,
          (1 - p) * p * zF r (linesThrough u \ (lineNbhd i'.1.1 ∪ ∅)) K ^ 2 := by
          refine ql_sum_ite_le_powerset _ (fun j : PosIdx e => j.1.2 ∩ linesThrough u) _
            (fun K => (1 - p) * p * zF r (linesThrough u \ (lineNbhd i'.1.1 ∪ ∅)) K ^ 2)
            (fun K => by have := sub_pos.2 hp1; positivity) ?_ ?_
          · intro x y hx hy hxy
            have hSx : insert e.1.1 x.1.1 = i'.1.1 :=
              (erase_eq_of_notMem (huS x)).symm.trans hx.2.2.1
            have hSy : insert e.1.1 y.1.1 = i'.1.1 :=
              (erase_eq_of_notMem (huS y)).symm.trans hy.2.2.1
            have hTx : x.1.2 \ linesThrough u = i'.1.2 := hx.2.2.2
            have hTy : y.1.2 \ linesThrough u = i'.1.2 := hy.2.2.2
            refine Subtype.ext (Prod.ext ?_ ?_)
            · rw [← erase_insert (haS x), ← erase_insert (haS y), hSx, hSy]
            · rw [← sdiff_union_inter x.1.2 (linesThrough u),
                ← sdiff_union_inter y.1.2 (linesThrough u), hTx, hTy]
              exact congrArg _ hxy
          · intro x hx K hK
            have hSx : insert e.1.1 x.1.1 = i'.1.1 :=
              (erase_eq_of_notMem (huS x)).symm.trans hx.2.2.1
            refine mem_sdiff.2 ⟨(mem_inter.1 hK).2, ?_⟩
            rw [union_empty, ← hSx]
            exact disjoint_left.1 (ql_pIdx e x).2 (mem_inter.1 hK).1
      _ = p * (1 - p) := by rw [← mul_sum, sum_zF_sq hr0.le hr1.le, mul_one, mul_comm]

/-- `pointRows` commutes with right multiplication. -/
private lemma ql_pointRows_mul {e : IncEdge F} (S : Finset (F × F))
    (A : Matrix (PosIdx e) (NegIdx F) ℝ) (B : Matrix (NegIdx F) (NegIdx F) ℝ) :
    pointRows S (A * B) = pointRows S A * B := by
  ext j i
  simp only [pointRows, of_apply, mul_apply]
  split_ifs <;> simp

/-- `pointRows` commutes with scalars. -/
private lemma ql_pointRows_smul {e : IncEdge F} (S : Finset (F × F)) (c : ℝ)
    (A : Matrix (PosIdx e) (NegIdx F) ℝ) : pointRows S (c • A) = c • pointRows S A := by
  ext j i
  simp only [pointRows, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The grouping `rowShift` preserves point sets, so it commutes with `pointRows`. -/
private lemma ql_pointRows_rowShift_mul {r : ℝ} {e : IncEdge F} (u : F × F)
    (S : Finset (F × F)) (A : Matrix (PosIdx e) (NegIdx F) ℝ) :
    pointRows S (rowShift r e u * A) = rowShift r e u * pointRows S A := by
  ext j i
  simp only [pointRows, rowShift, of_apply, mul_apply]
  by_cases hS : j.1.1 = S
  · rw [ite_eq_left hS]
    refine sum_congr rfl fun j' _ => ?_
    by_cases h1 : j'.1.1 = j.1.1 ∧ j'.1.2 = j.1.2 \ linesThrough u
    · have : j'.1.1 = S := h1.1.trans hS
      simp [this]
    · simp [h1]
  · rw [ite_eq_right hS]
    symm
    refine sum_eq_zero fun j' _ => ?_
    by_cases h1 : j'.1.1 = j.1.1 ∧ j'.1.2 = j.1.2 \ linesThrough u
    · have : j'.1.1 ≠ S := fun h' => hS (h1.1.symm.trans h')
      simp [this]
    · simp [h1]

/-- The empty part on the rows of point set `S`: each row is `ϵ_∅(S)` at its own index, so
`‖·‖ ≤ √p r c`. -/
private lemma ql_norm_pointRows_contractEmpty_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp0 : 0 < p) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    (S : Finset (F × F)) :
    ‖pointRows S (contractEmpty r p e)‖ ≤ √p * r * (linesThrough e.1.1 ∩ lineNbhd S).card := by
  have hw : 0 ≤ √p * r * ((linesThrough e.1.1 ∩ lineNbhd S).card : ℝ) := by
    have := hr0.le
    positivity
  refine norm_le_of_rows_orthogonal _ hw (ql_rows_orth _ ?_) (fun a => ?_)
  · intro a b i ha hb
    simp only [pointRows, contractEmpty, of_apply] at ha hb
    exact Subtype.ext ((ql_of_ite_ite_ne_zero ha).2.symm.trans (ql_of_ite_ite_ne_zero hb).2)
  · by_cases haS : a.1.1 = S
    · have hdisj : Disjoint S (pointsOn e.1.2) := by
        rw [← haS]
        exact a.2.1
      have h0 := emptyCoef_nonneg hr0 hr1 hp0 hbal e hdisj
      have h1 := emptyCoef_le hr0 hr1 hp0 hbal e hdisj
      rw [sum_eq_single (⟨a.1, disjoint_of_subset_right subset_union_right a.2.2⟩ : NegIdx F)]
      · simp only [pointRows, contractEmpty, of_apply]
        rw [ite_eq_left haS, ite_eq_left trivial, haS]
        exact pow_le_pow_left₀ h0 h1 2
      · intro i _ hi
        have : i.1 ≠ a.1 := fun h' => hi (Subtype.ext h')
        simp [pointRows, contractEmpty, this]
      · intro h'
        exact absurd (mem_univ _) h'
    · refine (sum_eq_zero fun i _ => ?_).trans_le (sq_nonneg _)
      simp [pointRows, contractEmpty, haS]

/-- The index `(S, T ∪ {ℓ})` that the row `(S, T)` of `C` reads. -/
private def ql_cIdx (e : IncEdge F) (j : PosIdx e) : NegIdx F :=
  ⟨(j.1.1, insert e.1.2 j.1.2), by
    rw [disjoint_insert_left]
    refine ⟨fun hl => ?_, disjoint_of_subset_right subset_union_right j.2.2⟩
    obtain ⟨s, hs, hsl⟩ := mem_lineNbhd.1 hl
    exact disjoint_left.1 j.2.1 hs (mem_pointsOn.2 hsl)⟩

/-- The line set of `ql_cIdx`. -/
private lemma ql_cIdx_snd (e : IncEdge F) (j : PosIdx e) :
    (ql_cIdx e j).1.2 = insert e.1.2 j.1.2 := rfl

/-- The row `(S, T)` of `C X` is the row `(S, T ∪ {ℓ})` of `X`. -/
private lemma ql_corrC_mul_apply {α : Type*} (e : IncEdge F) (X : Matrix (NegIdx F) α ℝ)
    (j : PosIdx e) (i : α) : (corrC e * X) j i = X (ql_cIdx e j) i := by
  rw [mul_apply, Finset.sum_eq_single (ql_cIdx e j)]
  · simp [corrC, ql_cIdx]
  · intro k _ hk
    have hc : ¬ (k.1.1 = j.1.1 ∧ k.1.2 = insert e.1.2 j.1.2) := fun hc =>
      hk (Subtype.ext (Prod.ext hc.1 hc.2))
    simp [corrC, hc]
  · intro h
    exact absurd (mem_univ _) h

/-- `Π⁻_v` is symmetric. -/
private lemma ql_negProj_transpose (r p : ℝ) (v : IncVertex F) :
    (negProj F r p v)ᵀ = negProj F r p v := by
  simp only [negProj, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- `Π⁻_v` is idempotent. -/
private lemma ql_negProj_mul_self {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (v : IncVertex F) :
    negProj F r p v * negProj F r p v = negProj F r p v := by
  have hD : diagonal (fun x : NegSupp F => if x.1 v = true then (1 : ℝ) else 0) *
      diagonal (fun x : NegSupp F => if x.1 v = true then (1 : ℝ) else 0) =
      diagonal (fun x : NegSupp F => if x.1 v = true then (1 : ℝ) else 0) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> norm_num
  simp only [negProj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Uneg F r p) (Uneg F r p)ᵀ, Uneg_mul_transpose hr0 hr1 hp0 hp1,
    Matrix.one_mul, ← Matrix.mul_assoc (diagonal _) (diagonal _), hD]

/-- Inner products of rows of `Π⁻_v` are its entries: `∑_i Π a i Π b i = Π a b`. -/
private lemma ql_negProj_sum_mul {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (v : IncVertex F) (a b : NegIdx F) :
    ∑ i, negProj F r p v a i * negProj F r p v b i = negProj F r p v a b := by
  conv_rhs => rw [← ql_negProj_mul_self hr0 hr1 hp0 hp1 v]
  rw [mul_apply]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  exact congrFun (congrFun (ql_negProj_transpose r p v) i) b

theorem norm_plantPt_mul_negProj_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : OnLine e u) :
    ‖plantPt p e * negProj F r p (Sum.inl u)‖ ≤ √(p * (1 - p)) := by
  rw [negProj_point_eq hr0 hr1 hp0 hp1, ← Matrix.mul_assoc]
  calc ‖plantPt p e * pointLift r p u * (pointLift r p u)ᵀ‖
      ≤ ‖plantPt p e * pointLift r p u‖ * ‖(pointLift r p u)ᵀ‖ := l2_opNorm_mul _ _
    _ ≤ √(p * (1 - p)) * 1 := by
        gcongr
        · exact ql_norm_plantPt_mul_pointLift_le hr0 hr1 hp0 hp1 e hu
        · exact ql_norm_pointLift_transpose_le hr0 hr1 hp0 hp1 u
    _ = √(p * (1 - p)) := mul_one _

theorem plantPt_mul_negProj_support {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : OnLine e u) (j : PosIdx e) (i : NegIdx F)
    (hji : (plantPt p e * negProj F r p (Sum.inl u)) j i ≠ 0) :
    e.1.1 ∈ i.1.1 := by
  obtain ⟨k, h1, h2⟩ := ql_exists_of_mul_ne_zero _ _ hji
  simp only [plantPt, of_apply] at h1
  rw [negProj_point_apply hr0 hr1 hp0 hp1] at h2
  have c1 := ql_of_ite_ne_zero (right_ne_zero_of_mul h1)
  have c2 := ql_of_ite_ne_zero h2
  have ha : e.1.1 ∈ k.1.1.erase u :=
    mem_erase.2 ⟨hu.2.symm, by rw [c1.1]; exact mem_insert_self _ _⟩
  rw [c2.1] at ha
  exact mem_of_mem_erase ha

/-- Two distinct points lie on at most one common line. -/
private theorem qk_line_eq {P P' L L' : F × F} (hP : P ≠ P') (h1 : Incident F P L)
    (h2 : Incident F P' L) (h3 : Incident F P L') (h4 : Incident F P' L') : L = L' := by
  obtain ⟨a, b⟩ := P
  obtain ⟨a', b'⟩ := P'
  obtain ⟨s, t⟩ := L
  obtain ⟨s', t'⟩ := L'
  simp only [Incident] at h1 h2 h3 h4
  by_cases ha : a = a'
  · subst ha
    exact absurd (by rw [h1, h2]) hP
  have hs : s = s' := by
    have h0 : (s - s') * (a - a') = 0 := by linear_combination -h1 + h3 + h2 - h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 ha))
  subst hs
  have ht : t = t' := by linear_combination h3 - h1
  rw [ht]

/-- Two distinct lines meet in at most one point. -/
private theorem qk_point_eq {P P' L L' : F × F} (hL : L ≠ L') (h1 : Incident F P L)
    (h2 : Incident F P L') (h3 : Incident F P' L) (h4 : Incident F P' L') : P = P' := by
  obtain ⟨a, b⟩ := P
  obtain ⟨a', b'⟩ := P'
  obtain ⟨s, t⟩ := L
  obtain ⟨s', t'⟩ := L'
  simp only [Incident] at h1 h2 h3 h4
  by_cases hs : s = s'
  · subst hs
    have ht : t = t' := by linear_combination h2 - h1
    exact absurd (by rw [ht]) hL
  have ha : a = a' := by
    have h0 : (s - s') * (a - a') = 0 := by linear_combination -h1 + h2 + h3 - h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hs))
  subst ha
  have hb : b = b' := by linear_combination h1 - h3
  rw [hb]

/-- The incident pairs `(a, ℓ)` with a fixed line `ℓ` and `a ∈ s` correspond to the points of `ℓ`
in `s`. -/
private theorem qk_card_line_fiber (ℓ : F × F) (s : Finset (F × F)) :
    (univ.filter fun e : IncEdge F => e.1.2 = ℓ ∧ e.1.1 ∈ s).card = (pointsOn ℓ ∩ s).card := by
  refine card_nbij (fun e => e.1.1) (fun e he => ?_) (fun e he e' he' hee => ?_) (fun a ha => ?_)
  · obtain ⟨h1, h2⟩ := (mem_filter.1 (mem_coe.1 he)).2
    exact mem_inter.2 ⟨mem_pointsOn.2 (h1 ▸ e.2), h2⟩
  · obtain ⟨h1, -⟩ := (mem_filter.1 (mem_coe.1 he)).2
    obtain ⟨h1', -⟩ := (mem_filter.1 (mem_coe.1 he')).2
    exact Subtype.ext (Prod.ext hee (h1.trans h1'.symm))
  · obtain ⟨ha1, ha2⟩ := mem_inter.1 (mem_coe.1 ha)
    exact ⟨⟨(a, ℓ), mem_pointsOn.1 ha1⟩, by simp [ha2], rfl⟩

/-- The point removal count: `e ↦ a` is injective on the pairs with `u ∈ ℓ \ {a}`. -/
private theorem qk_card_removal (u : F × F) (S : Finset (F × F)) :
    (univ.filter fun e : IncEdge F => OnLine e u ∧ e.1.1 ∈ S).card ≤ S.card := by
  refine card_le_card_of_injOn (fun e => e.1.1) (fun e he => (mem_filter.1 (mem_coe.1 he)).2.2)
    (fun e he e' he' hee => ?_)
  obtain ⟨⟨hu, hua⟩, -⟩ := (mem_filter.1 (mem_coe.1 he)).2
  obtain ⟨⟨hu', -⟩, -⟩ := (mem_filter.1 (mem_coe.1 he')).2
  have hee' : e.1.1 = e'.1.1 := hee
  have h3 : Incident F e.1.1 e'.1.2 := by rw [hee']; exact e'.2
  have h2 : e.1.2 = e'.1.2 :=
    qk_line_eq (Ne.symm hua) e.2 (mem_pointsOn.1 hu) h3 (mem_pointsOn.1 hu')
  exact Subtype.ext (Prod.ext hee' h2)

/-- **Point removal, the count** [CGKLPZ26, Lemma 6.9]: choosing `a ∈ S` leaves at most one
planted line, the line through `a` and `u`. -/
theorem card_removal_le (u : F × F) (S : Finset (F × F)) :
    (univ.filter fun e : IncEdge F => OnLine e u ∧ e.1.1 ∈ S).card ≤ S.card :=
  qk_card_removal u S

/-- **Point removal, the weighted bound**: squared weight `p s`. -/
theorem errPtRemoval_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtRemoval r p u *ᵥ f) y ^ 2 ≤ ∑ i, p * i.1.1.card * f i ^ 2 := by
  unfold errPtRemoval
  refine (sum_sq_stackRows_mulVec_le _ (fun e i => OnLine e u ∧ e.1.1 ∈ i.1.1)
    (w := √(p * (1 - p))) ?_ ?_ f).trans ?_
  · intro e j i hji
    by_cases he : OnLine e u
    · simp only [he, ↓reduceIte, Matrix.neg_apply, ne_eq, neg_eq_zero] at hji
      exact ⟨he, plantPt_mul_negProj_support hr0 hr1 hp0 hp1 e he j i hji⟩
    · simp [he] at hji
  · intro e
    by_cases he : OnLine e u
    · simp only [he, ↓reduceIte, norm_neg]
      exact norm_plantPt_mul_negProj_le hr0 hr1 hp0 hp1 e he
    · simp only [he, ↓reduceIte, norm_zero]
      exact Real.sqrt_nonneg _
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hc : ((univ.filter fun e : IncEdge F => OnLine e u ∧ e.1.1 ∈ i.1.1).card : ℝ) ≤
        i.1.1.card := by
      exact_mod_cast card_removal_le u i.1.1
    have h0 : (0 : ℝ) ≤ (univ.filter fun e : IncEdge F => OnLine e u ∧ e.1.1 ∈ i.1.1).card :=
      Nat.cast_nonneg _
    rw [Real.sq_sqrt (mul_nonneg hp0.le (by linarith))]
    nlinarith [mul_nonneg (mul_nonneg hp0.le hp0.le) h0]

/-! ## Point query on the planted line: the empty part of (6.8) -/

theorem norm_pointRows_errPtEmpty_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {u : F × F}
    (hu : OnLine e u) (S : Finset (F × F)) :
    ‖pointRows S (√p • (rowShift r e u * contractEmpty r p e * (pointLift r p u)ᵀ))‖ ≤
      p * r * (linesThrough e.1.1 ∩ lineNbhd S).card := by
  have _ := hu
  rw [ql_pointRows_smul, ql_pointRows_mul, ql_pointRows_rowShift_mul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg p)]
  have h1 := norm_rowShift_le hr0 hr1 e u
  have h2 := ql_norm_pointRows_contractEmpty_le hr0 hr1 hp0 hbal e S
  have h3 := ql_norm_pointLift_transpose_le hr0 hr1 hp0 hp1 u
  have hw : 0 ≤ √p * r * ((linesThrough e.1.1 ∩ lineNbhd S).card : ℝ) := by
    have := hr0.le
    positivity
  calc √p * ‖rowShift r e u * pointRows S (contractEmpty r p e) * (pointLift r p u)ᵀ‖
      ≤ √p * (‖rowShift r e u‖ * ‖pointRows S (contractEmpty r p e)‖ *
          ‖(pointLift r p u)ᵀ‖) := by
        gcongr
        exact ql_norm_mul_mul_le _ _ _
    _ ≤ √p * (1 * (√p * r * (linesThrough e.1.1 ∩ lineNbhd S).card) * 1) := by gcongr
    _ = p * r * (linesThrough e.1.1 ∩ lineNbhd S).card := by
        rw [mul_one, one_mul, ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hp0.le]

theorem errPtEmpty_support {r p : ℝ} (e : IncEdge F) (u : F × F) (j : PosIdx e) (i : NegIdx F)
    (hji : (rowShift r e u * contractEmpty r p e * (pointLift r p u)ᵀ) j i ≠ 0) :
    i.1.1.erase u = j.1.1 := by
  obtain ⟨i', h1, h2⟩ := ql_exists_of_mul_ne_zero _ _ hji
  obtain ⟨j', h3, h4⟩ := ql_exists_of_mul_ne_zero _ _ h1
  rw [transpose_apply] at h2
  simp only [pointLift, of_apply] at h2
  simp only [contractEmpty, of_apply] at h4
  simp only [rowShift, of_apply] at h3
  have c2 := ql_of_ite_ne_zero h2
  have c3 := ql_of_ite_ne_zero h3
  have c4 := ql_of_ite_ne_zero h4
  exact c2.2.2.1.trans ((congrArg Prod.fst c4).trans c3.1)

/-- **Empty part under a point query, the count** [CGKLPZ26, Lemma 6.9]: `q` lines through `u`
and `q − 1` other points on each. -/
theorem card_onLine_edges (u : F × F) :
    (univ.filter fun e : IncEdge F => OnLine e u).card =
      Fintype.card F * (Fintype.card F - 1) := by
  rw [card_eq_sum_card_fiberwise (f := fun e : IncEdge F => e.1.2) (t := linesThrough u)
    (fun e he => mem_linesThrough.2 (mem_pointsOn.1 (mem_filter.1 (mem_coe.1 he)).2.1))]
  have hfib : ∀ ℓ ∈ linesThrough u, ((univ.filter fun e : IncEdge F => OnLine e u).filter
      fun e => e.1.2 = ℓ).card = Fintype.card F - 1 := by
    intro ℓ hℓ
    have huℓ : u ∈ pointsOn ℓ := mem_pointsOn.2 (mem_linesThrough.1 hℓ)
    have hc := qk_card_line_fiber ℓ (univ.erase u)
    rw [inter_erase, inter_univ, card_erase_of_mem huℓ, card_pointsOn] at hc
    rw [filter_filter, ← hc]
    congr 1
    refine filter_congr fun e _ => ?_
    simp only [OnLine, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨⟨-, hne⟩, h⟩
      exact ⟨h, Ne.symm hne⟩
    · rintro ⟨h, hne⟩
      exact ⟨⟨h ▸ huℓ, Ne.symm hne⟩, h⟩
  rw [sum_congr rfl hfib, sum_const, card_linesThrough, smul_eq_mul]

/-- **Empty part under a point query, the weighted bound**: squared weight `q² p² r² s²`. -/
theorem errPtEmpty_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtEmpty r p u *ᵥ f) y ^ 2 ≤
      ∑ i, (Fintype.card F : ℝ) ^ 2 * p ^ 2 * r ^ 2 * (i.1.1.card : ℝ) ^ 2 * f i ^ 2 := by
  unfold errPtEmpty
  refine (sum_sq_stackRows_mulVec_le_keyed _
    (fun e S i => OnLine e u ∧ Disjoint S (pointsOn e.1.2) ∧ i.1.1.erase u = S)
    (fun e S => p * r * (linesThrough e.1.1 ∩ lineNbhd S).card) ?_ ?_ f).trans ?_
  · intro e j i hji
    by_cases he : OnLine e u
    · simp only [he, ↓reduceIte, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ne_eq,
        neg_eq_zero, mul_eq_zero, not_or] at hji
      exact ⟨he, j.2.1, errPtEmpty_support e u j i hji.2⟩
    · simp [he] at hji
  · intro e S
    by_cases he : OnLine e u
    · simp only [he, ↓reduceIte, qw_pointRows_neg, norm_neg]
      exact norm_pointRows_errPtEmpty_le hr0 hr1 hp0 hp1 hbal e he S
    · simp only [he, ↓reduceIte, qw_pointRows_zero, norm_zero]
      positivity
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have key : ∀ e : IncEdge F,
        (∑ S with OnLine e u ∧ Disjoint S (pointsOn e.1.2) ∧ i.1.1.erase u = S,
          (p * r * ((linesThrough e.1.1 ∩ lineNbhd S).card : ℝ)) ^ 2) ≤
          if OnLine e u then (p * r * (i.1.1.card : ℝ)) ^ 2 else 0 := by
      intro e
      refine qw_sum_le_of_forall_eq (S₀ := i.1.1.erase u)
        (fun S hS => (Finset.mem_filter.1 hS).2.2.2.symm) (fun hS => ?_) (by positivity)
      obtain ⟨he, hdisj, -⟩ := (Finset.mem_filter.1 hS).2
      have hc := card_linesThrough_inter_lineNbhd_le (qw_not_mem_of_disjoint hdisj)
      have hs := Finset.card_erase_le (s := i.1.1) (a := u)
      have hcs : ((linesThrough e.1.1 ∩ lineNbhd (i.1.1.erase u)).card : ℝ) ≤ i.1.1.card := by
        exact_mod_cast hc.trans hs
      simp only [he, ↓reduceIte]
      gcongr
    refine (Finset.sum_le_sum fun e _ => key e).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((univ.filter fun e : IncEdge F => OnLine e u).card : ℝ) ≤
        (Fintype.card F : ℝ) ^ 2 := by
      exact_mod_cast (card_onLine_edges u).le.trans
        (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc ((univ.filter fun e : IncEdge F => OnLine e u).card : ℝ) * (p * r * i.1.1.card) ^ 2
        ≤ (Fintype.card F : ℝ) ^ 2 * (p * r * i.1.1.card) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = _ := by ring

/-! ## Point query on the planted line: the nonempty part of (6.8) -/

theorem norm_errPtNonempty_local_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) (u : F × F) :
    ‖√p • (rowShift r e u * contractNonempty r p e * (pointLift r p u)ᵀ)‖ ≤ p := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg p)]
  have h1 := norm_rowShift_le hr0 hr1 e u
  have h2 := norm_contractNonempty_le hr0 hr1 hp0 e
  have h3 := ql_norm_pointLift_transpose_le hr0 hr1 hp0 hp1 u
  calc √p * ‖rowShift r e u * contractNonempty r p e * (pointLift r p u)ᵀ‖
      ≤ √p * (‖rowShift r e u‖ * ‖contractNonempty r p e‖ * ‖(pointLift r p u)ᵀ‖) := by
        gcongr
        exact ql_norm_mul_mul_le _ _ _
    _ ≤ √p * (1 * √p * 1) := by gcongr
    _ = p := by rw [mul_one, one_mul, Real.mul_self_sqrt hp0.le]

theorem errPtNonempty_support {r p : ℝ} (e : IncEdge F) (u : F × F) (j : PosIdx e)
    (i : NegIdx F)
    (hji : (rowShift r e u * contractNonempty r p e * (pointLift r p u)ᵀ) j i ≠ 0) :
    (i.1.2 ∩ (linesThrough e.1.1).erase e.1.2).Nonempty := by
  obtain ⟨i', h1, h2⟩ := ql_exists_of_mul_ne_zero _ _ hji
  obtain ⟨j', h3, h4⟩ := ql_exists_of_mul_ne_zero _ _ h1
  rw [transpose_apply] at h2
  simp only [pointLift, of_apply] at h2
  simp only [contractNonempty, of_apply] at h4
  have c2 := ql_of_ite_ne_zero h2
  have c4 := ql_of_ite_ne_zero h4
  obtain ⟨x, hx⟩ := c4.2.2.1
  refine ⟨x, mem_inter.2 ⟨?_, ?_⟩⟩
  · have hxi' : x ∈ i'.1.2 := (mem_sdiff.1 hx).1
    rw [← c2.2.2.2] at hxi'
    exact (mem_sdiff.1 hxi').1
  · have := c4.2.2.2 hx
    rw [plantedRest] at this
    exact mem_erase.2 ⟨(mem_erase.1 this).1, (mem_sdiff.1 (mem_erase.1 this).2).1⟩

/-- **Nonempty part under a point query, the count** [CGKLPZ26, Lemma 6.9]: choose a line of `T`,
then `a` among its `q` points; `a` and `u` determine `ℓ`. -/
theorem card_onLine_through_le (u : F × F) (T : Finset (F × F)) :
    (univ.filter fun e : IncEdge F =>
      OnLine e u ∧ (T ∩ (linesThrough e.1.1).erase e.1.2).Nonempty).card ≤
      Fintype.card F * T.card := by
  calc _ ≤ (T.biUnion fun h' => univ.filter fun e : IncEdge F =>
          OnLine e u ∧ e.1.1 ∈ pointsOn h').card := by
        refine card_le_card fun e he => ?_
        obtain ⟨hon, h', hh'⟩ := (mem_filter.1 he).2
        obtain ⟨hT, hh'⟩ := mem_inter.1 hh'
        refine mem_biUnion.2 ⟨h', hT, mem_filter.2 ⟨mem_univ _, hon, ?_⟩⟩
        exact mem_pointsOn.2 (mem_linesThrough.1 (mem_of_mem_erase hh'))
    _ ≤ T.card * Fintype.card F := card_biUnion_le_card_mul _ _ _ fun h' _ => by
        simpa only [card_pointsOn] using qk_card_removal u (pointsOn h')
    _ = Fintype.card F * T.card := mul_comm _ _

/-- **Nonempty part under a point query, the weighted bound**: squared weight `q p² t`. -/
theorem errPtNonempty_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtNonempty r p u *ᵥ f) y ^ 2 ≤
      ∑ i, (Fintype.card F : ℝ) * p ^ 2 * i.1.2.card * f i ^ 2 := by
  unfold errPtNonempty
  refine (sum_sq_stackRows_mulVec_le _
    (fun e i => OnLine e u ∧ (i.1.2 ∩ (linesThrough e.1.1).erase e.1.2).Nonempty)
    (w := p) ?_ ?_ f).trans ?_
  · intro e j i hji
    by_cases he : OnLine e u
    · simp only [he, ↓reduceIte, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ne_eq,
        neg_eq_zero, mul_eq_zero, not_or] at hji
      exact ⟨he, errPtNonempty_support e u j i hji.2⟩
    · simp [he] at hji
  · intro e
    by_cases he : OnLine e u
    · simp only [he, ↓reduceIte, norm_neg]
      exact norm_errPtNonempty_local_le hr0 hr1 hp0 hp1 e u
    · simp only [he, ↓reduceIte, norm_zero]
      exact hp0.le
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hc : ((univ.filter fun e : IncEdge F =>
        OnLine e u ∧ (i.1.2 ∩ (linesThrough e.1.1).erase e.1.2).Nonempty).card : ℝ) ≤
        (Fintype.card F : ℝ) * i.1.2.card := by
      exact_mod_cast card_onLine_through_le u i.1.2
    calc p ^ 2 * ((univ.filter fun e : IncEdge F =>
          OnLine e u ∧ (i.1.2 ∩ (linesThrough e.1.1).erase e.1.2).Nonempty).card : ℝ)
        ≤ p ^ 2 * ((Fintype.card F : ℝ) * i.1.2.card) :=
          mul_le_mul_of_nonneg_left hc (sq_nonneg p)
      _ = _ := by ring

/-! ## Point query off the planted line -/

/-- `ℓ` is a line through `a`. -/
private theorem qoc_l_mem (e : IncEdge F) : e.1.2 ∈ linesThrough e.1.1 :=
  mem_linesThrough.2 e.2

/-- For `u ∉ ℓ`, the line `ℓ` does not pass through `u`. -/
private theorem qoc_l_notMem {e : IncEdge F} {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    e.1.2 ∉ linesThrough u :=
  fun h => hu (mem_pointsOn.2 (mem_linesThrough.1 h))

/-- A positive index contains no line through `a`, in particular not `ℓ`. -/
private theorem qoc_l_notMem_pos {e : IncEdge F} (j : PosIdx e) : e.1.2 ∉ j.1.2 :=
  fun h => disjoint_left.1 j.2.2 h (mem_union_left _ (qoc_l_mem e))

/-- A point set avoiding `ℓ` does not cover `ℓ`. -/
private theorem qoc_l_notMem_lineNbhd {e : IncEdge F} {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) : e.1.2 ∉ lineNbhd S := by
  rw [mem_lineNbhd]
  rintro ⟨v, hv, hvl⟩
  exact disjoint_left.1 hS hv (mem_pointsOn.2 hvl)

/-- `N(·)` is monotone. -/
private theorem qoc_lineNbhd_mono {S S' : Finset (F × F)} (h : S' ⊆ S) :
    lineNbhd S' ⊆ lineNbhd S :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- `N(u) ⊆ N(S)` for `u ∈ S`. -/
private theorem qoc_linesThrough_subset {S : Finset (F × F)} {u : F × F} (h : u ∈ S) :
    linesThrough u ⊆ lineNbhd S :=
  subset_biUnion_of_mem _ h

/-- The free lines through `u` of the positive block, `F⁺ = N(u) \ (N(S) ∪ N(a))`, lie in those
of the negative block, `F⁻ = N(u) \ N(S)`. -/
private theorem qoc_F_subset (e : IncEdge F) (u : F × F) (S : Finset (F × F)) :
    linesThrough u \ (lineNbhd S ∪ linesThrough e.1.1) ⊆ linesThrough u \ (lineNbhd S ∪ ∅) :=
  sdiff_subset_sdiff subset_rfl (union_subset_union_right (empty_subset _))

/-- `(X C)(b, i)` reads `X` at the positive index `(S_i, T_i \ {ℓ})`, if it exists. -/
private theorem qoc_mul_corrC_apply {m : Type*} (e : IncEdge F) (X : Matrix m (PosIdx e) ℝ)
    (Φ : m → Finset (F × F) → Finset (F × F) → ℝ) (hX : ∀ b j, X b j = Φ b j.1.1 j.1.2)
    (b : m) (i : NegIdx F) :
    (X * corrC e) b i =
      if e.1.2 ∈ i.1.2 ∧ Disjoint i.1.1 (pointsOn e.1.2) ∧
          Disjoint (i.1.2.erase e.1.2) (linesThrough e.1.1 ∪ lineNbhd i.1.1) then
        Φ b i.1.1 (i.1.2.erase e.1.2)
      else 0 := by
  rw [mul_apply]
  split_ifs with hc
  · rw [sum_eq_single ⟨(i.1.1, i.1.2.erase e.1.2), hc.2⟩]
    · simp only [corrC, of_apply, hX, insert_erase hc.1]
      simp
    · intro j _ hj
      simp only [corrC, of_apply]
      refine mul_eq_zero_of_right _
        (ite_eq_right fun h => hj (Subtype.ext (Prod.ext h.1.symm ?_)))
      change j.1.2 = i.1.2.erase e.1.2
      rw [h.2, erase_insert (qoc_l_notMem_pos j)]
    · simp
  · refine sum_eq_zero fun j _ => ?_
    simp only [corrC, of_apply]
    refine mul_eq_zero_of_right _ (ite_eq_right fun h => hc ?_)
    rw [h.1, h.2, erase_insert (qoc_l_notMem_pos j)]
    exact ⟨mem_insert_self _ _, j.2⟩

/-- A nested indicator vanishes if its two conditions are incompatible. -/
private theorem qoc_ite_ite_eq_zero {P Q : Prop} [Decidable P] [Decidable Q] {x : ℝ}
    (h : P → Q → False) : (if P then (if Q then x else 0) else 0) = 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_right (h hP)]
  · rw [ite_eq_right hP]

/-- `(T ∪ K) ∩ N(u) = K` if `T` avoids `N(u)` and `K ⊆ N(u)`. -/
private theorem qo_union_inter {T K N : Finset (F × F)} (hT : Disjoint T N) (hK : K ⊆ N) :
    (T ∪ K) ∩ N = K := by
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hT, empty_union,
    inter_eq_left.2 hK]

/-- `insert ℓ` is injective on sets without `ℓ`. -/
private theorem qo_insert_inj {X Y : Finset (F × F)} {l : F × F} (hX : l ∉ X) (hY : l ∉ Y) :
    insert l X = insert l Y ↔ X = Y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← erase_insert hX, ← erase_insert hY, h]

/-- Two distinct points share at most one line. -/
private theorem qo_card_inter_le_one {u a : F × F} (h : u ≠ a) :
    (linesThrough u ∩ linesThrough a).card ≤ 1 := by
  refine (card_le_card_of_injOn (fun h => (Sum.inr h : IncVertex F)) ?_ ?_).trans
    (card_commonNeighbors_inl_le_one h)
  · intro L hL
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_linesThrough] at hL
    simp only [mem_coe, mem_commonNeighbors_incGraph, incGraph_adj_inl_inr]
    exact hL
  · exact fun _ _ _ _ hLL => Sum.inr_injective hLL

/-- `F⁻ \ F⁺` is at most the line through `u` and `a`. -/
private theorem qo_card_F_le {e : IncEdge F} {u : F × F} (hu : u ∉ pointsOn e.1.2)
    (S : Finset (F × F)) :
    ((linesThrough u \ (lineNbhd S ∪ ∅)) \
      (linesThrough u \ (lineNbhd S ∪ linesThrough e.1.1))).card ≤ 1 := by
  have hua : u ≠ e.1.1 := by
    rintro rfl
    exact hu (mem_pointsOn.2 e.2)
  refine (card_le_card fun x hx => ?_).trans (qo_card_inter_le_one hua)
  simp only [mem_sdiff, mem_union, not_or, not_and, not_not, notMem_empty] at hx
  exact mem_inter.2 ⟨hx.1.1, hx.2 hx.1.1 hx.1.2.1⟩

/-- The members of a point-query block, as pairs: the base `(S', T')` with a set `K ⊆ F` of free
lines through `u` added, and `(S' ∪ {u}, T')`. -/
private theorem qo_filter_block (P A : Finset (F × F)) {u : F × F} {S' T' : Finset (F × F)}
    (hu : u ∉ S') (huP : u ∉ P) (hSP : Disjoint S' P) (hTu : Disjoint T' (linesThrough u))
    (hTS : Disjoint T' (A ∪ lineNbhd S')) :
    (univ.filter fun x : Finset (F × F) × Finset (F × F) =>
      (Disjoint x.1 P ∧ Disjoint x.2 (A ∪ lineNbhd x.1)) ∧
        (x.1.erase u = S' ∧ x.2 \ linesThrough u = T')) =
      insert (insert u S', T')
        ((linesThrough u \ (lineNbhd S' ∪ A)).powerset.image fun K => (S', T' ∪ K)) := by
  ext ⟨S, T⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_powerset, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨-, hTS'⟩, hS, hT⟩
    by_cases huS : u ∈ S
    · left
      refine ⟨by rw [← hS, insert_erase huS], ?_⟩
      rw [← hT]
      exact (sdiff_eq_self_of_disjoint (disjoint_of_subset_right
        ((qoc_linesThrough_subset huS).trans subset_union_right) hTS')).symm
    · right
      rw [erase_eq_of_notMem huS] at hS
      subst hS
      refine ⟨T ∩ linesThrough u, fun x hx => ?_, rfl, ?_⟩
      · rw [mem_inter] at hx
        rw [mem_sdiff, mem_union]
        refine ⟨hx.2, ?_⟩
        rintro (h | h)
        · exact disjoint_left.1 hTS' hx.1 (mem_union_right _ h)
        · exact disjoint_left.1 hTS' hx.1 (mem_union_left _ h)
      · rw [← hT, sdiff_union_inter]
  · rintro (⟨rfl, rfl⟩ | ⟨K, hK, rfl, rfl⟩)
    · refine ⟨⟨disjoint_insert_left.2 ⟨huP, hSP⟩, ?_⟩, erase_insert hu,
        sdiff_eq_self_of_disjoint hTu⟩
      rw [lineNbhd, biUnion_insert, ← lineNbhd, union_left_comm]
      exact disjoint_union_right.2 ⟨hTu, hTS⟩
    · refine ⟨⟨hSP, disjoint_union_left.2 ⟨hTS, ?_⟩⟩, erase_eq_of_notMem hu, ?_⟩
      · rw [union_comm]
        exact disjoint_of_subset_left hK sdiff_disjoint
      · rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hTu,
          sdiff_eq_empty_iff_subset.2 (hK.trans sdiff_subset), union_empty]

/-- **Summing over a point block**: the members are `(S', T' ∪ K)`, `K ⊆ F`, and
`(S' ∪ {u}, T')`. -/
private theorem qo_sum_block (P A : Finset (F × F)) {u : F × F} {S' T' : Finset (F × F)}
    (hu : u ∉ S') (huP : u ∉ P) (hSP : Disjoint S' P) (hTu : Disjoint T' (linesThrough u))
    (hTS : Disjoint T' (A ∪ lineNbhd S')) (G : Finset (F × F) → Finset (F × F) → ℝ) :
    ∑ x ∈ univ.filter (fun x : Finset (F × F) × Finset (F × F) =>
      (Disjoint x.1 P ∧ Disjoint x.2 (A ∪ lineNbhd x.1)) ∧
        (x.1.erase u = S' ∧ x.2 \ linesThrough u = T')), G x.1 x.2 =
      ∑ K ∈ (linesThrough u \ (lineNbhd S' ∪ A)).powerset, G S' (T' ∪ K) +
        G (insert u S') T' := by
  have hKu : ∀ K ∈ (linesThrough u \ (lineNbhd S' ∪ A)).powerset,
      (T' ∪ K) ∩ linesThrough u = K := fun K hK =>
    qo_union_inter hTu ((mem_powerset.1 hK).trans sdiff_subset)
  rw [qo_filter_block P A hu huP hSP hTu hTS, sum_insert, sum_image, add_comm]
  · intro K₁ hK₁ K₂ hK₂ h
    have h2 : T' ∪ K₁ = T' ∪ K₂ := congrArg Prod.snd h
    rw [← hKu K₁ hK₁, ← hKu K₂ hK₂, h2]
  · simp only [mem_image, Prod.mk.injEq, not_exists, not_and]
    intro K _ h
    exact (hu (h ▸ mem_insert_self u S')).elim

/-- **Summing over a negative point block** of base `(S', T')`. -/
private theorem qo_sum_negBlock {u : F × F} {S' T' : Finset (F × F)} (hu : u ∉ S')
    (hTu : Disjoint T' (linesThrough u)) (hTS : Disjoint T' (lineNbhd S'))
    (G : Finset (F × F) → Finset (F × F) → ℝ) :
    ∑ i : NegIdx F,
        (if i.1.1.erase u = S' ∧ i.1.2 \ linesThrough u = T' then G i.1.1 i.1.2 else 0) =
      ∑ K ∈ (linesThrough u \ (lineNbhd S' ∪ ∅)).powerset, G S' (T' ∪ K) +
        G (insert u S') T' := by
  rw [← qo_sum_block ∅ ∅ hu (notMem_empty u) (disjoint_empty_right _) hTu
    (by rwa [empty_union]) G]
  rw [← Finset.sum_subtype (univ.filter fun x : Finset (F × F) × Finset (F × F) =>
      Disjoint x.2 (lineNbhd x.1)) (by simp)
    (fun x => if x.1.erase u = S' ∧ x.2 \ linesThrough u = T' then G x.1 x.2 else 0)]
  rw [← sum_filter, filter_filter]
  exact sum_congr (filter_congr fun x _ => by simp) fun _ _ => rfl

/-- **Summing over a positive point block** of base `b` (`u ∉ ℓ`). -/
private theorem qo_sum_posBlock {e : IncEdge F} {u : F × F} (hu : u ∉ pointsOn e.1.2)
    (b : PosIdx e) (hub : u ∉ b.1.1) (hbu : Disjoint b.1.2 (linesThrough u))
    (G : Finset (F × F) → Finset (F × F) → ℝ) :
    ∑ j : PosIdx e,
        (if j.1.1.erase u = b.1.1 ∧ j.1.2 \ linesThrough u = b.1.2 then G j.1.1 j.1.2 else 0) =
      ∑ K ∈ (linesThrough u \ (lineNbhd b.1.1 ∪ linesThrough e.1.1)).powerset,
        G b.1.1 (b.1.2 ∪ K) + G (insert u b.1.1) b.1.2 := by
  rw [← qo_sum_block (pointsOn e.1.2) (linesThrough e.1.1) hub hu b.2.1 hbu b.2.2 G]
  rw [← Finset.sum_subtype (univ.filter fun x : Finset (F × F) × Finset (F × F) =>
      Disjoint x.1 (pointsOn e.1.2) ∧ Disjoint x.2 (linesThrough e.1.1 ∪ lineNbhd x.1))
      (by simp)
    (fun x => if x.1.erase u = b.1.1 ∧ x.2 \ linesThrough u = b.1.2 then G x.1 x.2 else 0)]
  rw [← sum_filter, filter_filter]

/-- `z_{L ∪ {h}}(K) = z_L(K) √r̄` for `K ⊆ L`, `h ∉ L`. -/
private theorem qo_zF_insert {r : ℝ} {L K : Finset (F × F)} {h : F × F} (hh : h ∉ L)
    (hK : K ⊆ L) : zF r (insert h L) K = zF r L K * √(1 - r) := by
  have hc := card_le_card hK
  rw [zF, zF, card_insert_of_notMem hh, mul_assoc, ← pow_succ,
    show L.card + 1 - K.card = L.card - K.card + 1 by omega]

/-- `z_{L ∪ {h}}(K ∪ {h}) = z_L(K) (−√r)` for `K ⊆ L`, `h ∉ L`. -/
private theorem qo_zF_insert_insert {r : ℝ} {L K : Finset (F × F)} {h : F × F} (hh : h ∉ L)
    (hK : K ⊆ L) : zF r (insert h L) (insert h K) = zF r L K * (-√r) := by
  have hhK : h ∉ K := fun h' => hh (hK h')
  rw [zF, zF, card_insert_of_notMem hh, card_insert_of_notMem hhK, pow_succ,
    show L.card + 1 - (K.card + 1) = L.card - K.card by omega]
  ring

/-- `L ⊆ L'` with `|L' \ L| ≤ 1`: `L' = L` or `L' = L ∪ {h}` with `h ∉ L`. -/
private theorem qo_eq_or_insert {L L' : Finset (F × F)} (hLL : L ⊆ L')
    (hcard : (L' \ L).card ≤ 1) : L' = L ∨ ∃ h ∉ L, L' = insert h L := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
  · left
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
    exact subset_antisymm h0 hLL
  · right
    obtain ⟨h, hh⟩ := card_eq_one.1 h1
    have hmem : h ∈ L' \ L := hh ▸ mem_singleton_self h
    refine ⟨h, (mem_sdiff.1 hmem).2, ?_⟩
    ext x
    rw [mem_insert]
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases hxL : x ∈ L
      · exact Or.inr hxL
      · have : x ∈ L' \ L := mem_sdiff.2 ⟨hx, hxL⟩
        rw [hh, mem_singleton] at this
        exact Or.inl this
    · rintro (rfl | hx)
      · exact (mem_sdiff.1 hmem).1
      · exact hLL hx

/-- **The first term** [CGKLPZ26, Lemma 6.9]: with `F⁺ ⊆ F⁻`, `|F⁻ \ F⁺| ≤ 1`,
`∑_{K ⊆ F⁻} ([K ⊆ F⁺] z_{F⁺}(K) − z_{F⁻}(K))² = 2 (1 − √r̄) ≤ 2 r` (or `0`). -/
private theorem qo_sum_alpha_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {L L' : Finset (F × F)}
    (hLL : L ⊆ L') (hcard : (L' \ L).card ≤ 1) :
    ∑ K ∈ L'.powerset, ((if K ⊆ L then zF r L K else 0) - zF r L' K) ^ 2 ≤ 2 * r := by
  rcases qo_eq_or_insert hLL hcard with rfl | ⟨h, hhL, rfl⟩
  · rw [sum_eq_zero fun K hK => by rw [ite_eq_left (mem_powerset.1 hK), sub_self]; ring]
    linarith
  · have hs0 : 0 ≤ √(1 - r) := Real.sqrt_nonneg _
    have hs2 : √(1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
    have hs1 : √(1 - r) ≤ 1 := by nlinarith
    have hr2 : √r ^ 2 = r := Real.sq_sqrt hr0.le
    have hz := sum_zF_sq hr0.le hr1.le L
    rw [powerset_insert, sum_union, sum_image]
    · have e1 : ∑ K ∈ L.powerset, ((if K ⊆ L then zF r L K else 0) - zF r (insert h L) K) ^ 2 =
          (1 - √(1 - r)) ^ 2 * ∑ K ∈ L.powerset, zF r L K ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun K hK => ?_
        have hKL := mem_powerset.1 hK
        rw [ite_eq_left hKL, qo_zF_insert hhL hKL]
        ring
      have e2 : ∑ K ∈ L.powerset, ((if insert h K ⊆ L then zF r L (insert h K) else 0) -
          zF r (insert h L) (insert h K)) ^ 2 = r * ∑ K ∈ L.powerset, zF r L K ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun K hK => ?_
        have hKL := mem_powerset.1 hK
        rw [ite_eq_right fun h' => hhL (h' (mem_insert_self _ _)), qo_zF_insert_insert hhL hKL]
        calc (0 - zF r L K * -√r) ^ 2 = zF r L K ^ 2 * √r ^ 2 := by ring
          _ = r * zF r L K ^ 2 := by rw [hr2]; ring
      rw [e1, e2, hz]
      nlinarith
    · intro K₁ hK₁ K₂ hK₂ h12
      have h1 : h ∉ K₁ := fun h' => hhL (mem_powerset.1 hK₁ h')
      have h2 : h ∉ K₂ := fun h' => hhL (mem_powerset.1 hK₂ h')
      exact (qo_insert_inj h1 h2).1 h12
    · refine disjoint_left.2 fun K hK hK' => ?_
      obtain ⟨K', -, rfl⟩ := mem_image.1 hK'
      exact hhL (mem_powerset.1 hK (mem_insert_self _ _))

/-- **The second term** [CGKLPZ26, Lemma 6.9]: with `F⁺ ⊆ F⁻`, `|F⁻ \ F⁺| ≤ 1`,
`∑_{K ⊆ F⁺} (z_{F⁺}(K) − z_{F⁻}(K))² = (1 − √r̄)² ≤ 2 r` (or `0`). -/
private theorem qo_sum_beta_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {L L' : Finset (F × F)}
    (hLL : L ⊆ L') (hcard : (L' \ L).card ≤ 1) :
    ∑ K ∈ L.powerset, (zF r L K - zF r L' K) ^ 2 ≤ 2 * r := by
  rcases qo_eq_or_insert hLL hcard with rfl | ⟨h, hhL, rfl⟩
  · rw [sum_eq_zero fun K _ => by rw [sub_self]; ring]
    linarith
  · have hs0 : 0 ≤ √(1 - r) := Real.sqrt_nonneg _
    have hs2 : √(1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
    have hs1 : √(1 - r) ≤ 1 := by nlinarith
    have e1 : ∑ K ∈ L.powerset, (zF r L K - zF r (insert h L) K) ^ 2 =
        (1 - √(1 - r)) ^ 2 * ∑ K ∈ L.powerset, zF r L K ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun K hK => ?_
      rw [qo_zF_insert hhL (mem_powerset.1 hK)]
      ring
    rw [e1, sum_zF_sq hr0.le hr1.le L]
    nlinarith

/-- The base `(S \ {u}, T \ N(u))` of the positive point block of `j`. -/
private def qo_base (u : F × F) {e : IncEdge F} (j : PosIdx e) : PosIdx e :=
  ⟨(j.1.1.erase u, j.1.2 \ linesThrough u),
    disjoint_of_subset_left (erase_subset _ _) j.2.1,
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right
      (union_subset_union_right (qoc_lineNbhd_mono (erase_subset _ _))) j.2.2)⟩

/-- **The positive point query isometry** `M⁺_u` for `u ∉ ℓ` [CGKLPZ26, Lemma 6.5]: the column of
a base `b` (`u ∉ S_b`, `T_b ∩ N(u) = ∅`) is the vector `m⁺ = √p z_{F⁺} ⊕ √p̄` on its block. -/
private def qo_posLift (r p : ℝ) (e : IncEdge F) (u : F × F) :
    Matrix (PosIdx e) (PosIdx e) ℝ :=
  Matrix.of fun j b =>
    if u ∉ b.1.1 ∧ Disjoint b.1.2 (linesThrough u) ∧ j.1.1.erase u = b.1.1 ∧
        j.1.2 \ linesThrough u = b.1.2 then
      pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2
    else 0

/-- `M⁺_u` vanishes outside the base column. -/
private theorem qo_posLift_of_ne {r p : ℝ} {e : IncEdge F} {u : F × F} {j b : PosIdx e}
    (h : b ≠ qo_base u j) : qo_posLift r p e u j b = 0 := by
  simp only [qo_posLift, of_apply]
  exact ite_eq_right fun hc => h (Subtype.ext (Prod.ext hc.2.2.1.symm hc.2.2.2.symm))

/-- `M⁺_u` at the base column is `m⁺`. -/
private theorem qo_posLift_base (r p : ℝ) (e : IncEdge F) (u : F × F) (j : PosIdx e) :
    qo_posLift r p e u j (qo_base u j) = pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2 := by
  simp only [qo_posLift, of_apply]
  exact ite_eq_left ⟨notMem_erase _ _, sdiff_disjoint, rfl, rfl⟩

/-- **(6.7) for the positive space** [CGKLPZ26, Lemma 6.5]: `Π⁺_u = M⁺_u M⁺_uᵀ` for `u ∉ ℓ`. -/
private theorem qo_posProjBlock_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    posProjBlock r p e (Sum.inl u) = qo_posLift r p e u * (qo_posLift r p e u)ᵀ := by
  ext j k
  rw [posProjBlock_point_apply hr0 hr1 hp0 hp1 e hu, mul_apply, sum_eq_single (qo_base u j)]
  · rw [transpose_apply, qo_posLift_base]
    simp only [qo_posLift, qo_base, of_apply]
    by_cases hc : j.1.1.erase u = k.1.1.erase u ∧
        j.1.2 \ linesThrough u = k.1.2 \ linesThrough u
    · rw [ite_eq_left hc, ite_eq_left ⟨notMem_erase _ _, sdiff_disjoint, hc.1.symm, hc.2.symm⟩]
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.2.2.1.symm, h.2.2.2.symm⟩, mul_zero]
  · intro b _ hb
    rw [qo_posLift_of_ne hb, zero_mul]
  · simp

/-- `‖M⁺_u‖ ≤ 1`: its nonzero columns are the unit vectors `m⁺`. -/
private theorem qo_norm_posLift_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    ‖qo_posLift r p e u‖ ≤ 1 := by
  refine norm_le_of_cols_orthogonal _ zero_le_one (fun b b' hbb' => ?_) fun b => ?_
  · refine sum_eq_zero fun j _ => ?_
    by_cases hb : b = qo_base u j
    · subst hb
      rw [qo_posLift_of_ne (Ne.symm hbb'), mul_zero]
    · rw [qo_posLift_of_ne hb, zero_mul]
  · by_cases hb : u ∉ b.1.1 ∧ Disjoint b.1.2 (linesThrough u)
    · have h : ∑ j, qo_posLift r p e u j b ^ 2 = ∑ j : PosIdx e,
          (if j.1.1.erase u = b.1.1 ∧ j.1.2 \ linesThrough u = b.1.2 then
            pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2 ^ 2 else 0) := by
        refine sum_congr rfl fun j _ => ?_
        simp only [qo_posLift, of_apply]
        by_cases hc : j.1.1.erase u = b.1.1 ∧ j.1.2 \ linesThrough u = b.1.2
        · rw [ite_eq_left ⟨hb.1, hb.2, hc⟩, ite_eq_left hc]
        · rw [ite_eq_right fun h => hc h.2.2, ite_eq_right hc]
          ring
      rw [h, qo_sum_posBlock hu b hb.1 hb.2 fun S T =>
        pointCoef r p (linesThrough e.1.1) u S T ^ 2]
      have hK : ∀ K ∈ (linesThrough u \ (lineNbhd b.1.1 ∪ linesThrough e.1.1)).powerset,
          pointCoef r p (linesThrough e.1.1) u b.1.1 (b.1.2 ∪ K) ^ 2 =
            p * zF r (linesThrough u \ (lineNbhd b.1.1 ∪ linesThrough e.1.1)) K ^ 2 := by
        intro K hK'
        rw [pointCoef, ite_eq_right hb.1,
          qo_union_inter hb.2 ((mem_powerset.1 hK').trans sdiff_subset), mul_pow,
          Real.sq_sqrt hp0.le]
      rw [sum_congr rfl hK, ← mul_sum, sum_zF_sq hr0.le hr1.le, pointCoef,
        ite_eq_left (mem_insert_self _ _), Real.sq_sqrt (by linarith)]
      linarith
    · rw [sum_eq_zero fun j _ => ?_]
      · norm_num
      · simp only [qo_posLift, of_apply]
        rw [ite_eq_right fun h => hb ⟨h.1, h.2.1⟩]
        ring

/-- The entry of the first error term `α` at the negative index `(S, T)`, `u ∉ S`:
`√p ([K ⊆ F⁺] z_{F⁺}(K) − z_{F⁻}(K))` with `K = T ∩ N(u)`. -/
private def qo_alphaVal (r p : ℝ) (e : IncEdge F) (u : F × F) (S T : Finset (F × F)) : ℝ :=
  if u ∈ S then 0 else
    √p * ((if T ∩ linesThrough u ⊆ linesThrough u \ (lineNbhd S ∪ linesThrough e.1.1) then
        zF r (linesThrough u \ (lineNbhd S ∪ linesThrough e.1.1)) (T ∩ linesThrough u)
      else 0) - zF r (linesThrough u \ (lineNbhd S ∪ ∅)) (T ∩ linesThrough u))

/-- **The first error term** `α = M⁺_uᵀ C − C M_uᵀ`: row `b` (a base) lives on the negative block
of base `(S_b, T_b ∪ {ℓ})`. -/
private def qo_alpha (r p : ℝ) (e : IncEdge F) (u : F × F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun b i =>
    if u ∉ b.1.1 ∧ Disjoint b.1.2 (linesThrough u) then
      (if i.1.1.erase u = b.1.1 ∧ i.1.2 \ linesThrough u = insert e.1.2 b.1.2 then
        qo_alphaVal r p e u i.1.1 i.1.2 else 0)
    else 0

/-- The entry of the second error term `β` at the positive index `(S, T)`, `u ∉ S`:
`√p (z_{F⁺}(K) − z_{F⁻}(K))` with `K = T ∩ N(u)`. -/
private def qo_betaVal (r p : ℝ) (e : IncEdge F) (u : F × F) (S T : Finset (F × F)) : ℝ :=
  if u ∈ S then 0 else
    √p * (zF r (linesThrough u \ (lineNbhd S ∪ linesThrough e.1.1)) (T ∩ linesThrough u) -
      zF r (linesThrough u \ (lineNbhd S ∪ ∅)) (T ∩ linesThrough u))

/-- **The second error term** `β = M⁺_u C − C M_u`: the row `j` lives on the column
`(S_j \ {u}, (T_j \ N(u)) ∪ {ℓ})`. -/
private def qo_beta (r p : ℝ) (e : IncEdge F) (u : F × F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i =>
    if i.1.1 = j.1.1.erase u ∧ i.1.2 = insert e.1.2 (j.1.2 \ linesThrough u) then
      qo_betaVal r p e u j.1.1 j.1.2
    else 0

/-- `M⁺_u C − C M_u = β`. -/
private theorem qo_beta_eq (r p : ℝ) (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    qo_posLift r p e u * corrC e - corrC e * pointLift r p u = qo_beta r p e u := by
  have hlu := qoc_l_notMem hu
  ext j i
  rw [Matrix.sub_apply, qoc_mul_corrC_apply e (qo_posLift r p e u) (fun j S T =>
      if u ∉ S ∧ Disjoint T (linesThrough u) ∧ j.1.1.erase u = S ∧
          j.1.2 \ linesThrough u = T then
        pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2
      else 0) (fun _ _ => rfl), ql_corrC_mul_apply]
  simp only [qo_beta, pointLift, ql_cIdx, of_apply]
  rw [insert_sdiff_of_notMem _ hlu]
  by_cases hc : i.1.1 = j.1.1.erase u ∧ i.1.2 = insert e.1.2 (j.1.2 \ linesThrough u)
  · have hlT : e.1.2 ∉ j.1.2 \ linesThrough u := fun h => qoc_l_notMem_pos j (mem_sdiff.1 h).1
    have hTe : i.1.2.erase e.1.2 = j.1.2 \ linesThrough u := by rw [hc.2, erase_insert hlT]
    have hD : Disjoint (i.1.2.erase e.1.2) (linesThrough e.1.1 ∪ lineNbhd i.1.1) := by
      rw [hTe, hc.1]
      exact (qo_base u j).2.2
    rw [ite_eq_left hc, ite_eq_left ⟨by rw [hc.2]; exact mem_insert_self _ _,
      by rw [hc.1]; exact disjoint_of_subset_left (erase_subset _ _) j.2.1, hD⟩, hTe,
      ite_eq_left ⟨by rw [hc.1]; exact notMem_erase _ _, sdiff_disjoint, hc.1.symm, rfl⟩,
      ite_eq_left ⟨by rw [hc.1]; exact notMem_erase _ _,
        by rw [hc.2]; exact disjoint_insert_left.2 ⟨hlu, sdiff_disjoint⟩, hc.1.symm, hc.2.symm⟩]
    simp only [qo_betaVal, pointCoef]
    split_ifs with huj
    · ring
    · rw [insert_inter_of_notMem hlu]
      ring
  · rw [ite_eq_right hc, qoc_ite_ite_eq_zero fun h1 h2 =>
      hc ⟨h2.2.2.1.symm, by rw [h2.2.2.2, insert_erase h1.1]⟩, zero_sub, neg_eq_zero]
    exact ite_eq_right fun h => hc ⟨h.2.2.1.symm, h.2.2.2.symm⟩

/-- `M⁺_uᵀ C − C M_uᵀ = α`. -/
private theorem qo_alpha_eq (r p : ℝ) (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    (qo_posLift r p e u)ᵀ * corrC e - corrC e * (pointLift r p u)ᵀ = qo_alpha r p e u := by
  have hlu := qoc_l_notMem hu
  ext b i
  rw [Matrix.sub_apply, qoc_mul_corrC_apply e (qo_posLift r p e u)ᵀ (fun b S T =>
      if u ∉ b.1.1 ∧ Disjoint b.1.2 (linesThrough u) ∧ S.erase u = b.1.1 ∧
          T \ linesThrough u = b.1.2 then
        pointCoef r p (linesThrough e.1.1) u S T
      else 0) (fun _ _ => rfl), ql_corrC_mul_apply]
  simp only [qo_alpha, pointLift, ql_cIdx, transpose_apply, of_apply]
  by_cases hb : u ∉ b.1.1 ∧ Disjoint b.1.2 (linesThrough u)
  · rw [ite_eq_left hb]
    by_cases hi : i.1.1.erase u = b.1.1 ∧ i.1.2 \ linesThrough u = insert e.1.2 b.1.2
    · have hc2 : u ∉ b.1.1 ∧ Disjoint (insert e.1.2 b.1.2) (linesThrough u) ∧
          i.1.1.erase u = b.1.1 ∧ i.1.2 \ linesThrough u = insert e.1.2 b.1.2 :=
        ⟨hb.1, disjoint_insert_left.2 ⟨hlu, hb.2⟩, hi⟩
      rw [ite_eq_left hi, ite_eq_left hc2]
      have hlTi : e.1.2 ∈ i.1.2 := (mem_sdiff.1 (hi.2 ▸ mem_insert_self _ _)).1
      have hTe : i.1.2.erase e.1.2 \ linesThrough u = b.1.2 := by
        rw [erase_sdiff_comm, hi.2, erase_insert (qoc_l_notMem_pos b)]
      have hc1 : u ∉ b.1.1 ∧ Disjoint b.1.2 (linesThrough u) ∧ i.1.1.erase u = b.1.1 ∧
          i.1.2.erase e.1.2 \ linesThrough u = b.1.2 := ⟨hb.1, hb.2, hi.1, hTe⟩
      rw [ite_eq_left hc1]
      by_cases huS : u ∈ i.1.1
      · have hSi : i.1.1 = insert u b.1.1 := by rw [← hi.1, insert_erase huS]
        have hTi : i.1.2 \ linesThrough u = i.1.2 :=
          sdiff_eq_self_of_disjoint (disjoint_of_subset_right (qoc_linesThrough_subset huS) i.2)
        have hTb : i.1.2.erase e.1.2 = b.1.2 := by
          rw [← hTi, hi.2, erase_insert (qoc_l_notMem_pos b)]
        have hD : Disjoint (i.1.2.erase e.1.2) (linesThrough e.1.1 ∪ lineNbhd i.1.1) := by
          rw [hTb, hSi, lineNbhd, biUnion_insert, ← lineNbhd, union_left_comm]
          exact disjoint_union_right.2 ⟨hb.2, b.2.2⟩
        have hc0 : e.1.2 ∈ i.1.2 ∧ Disjoint i.1.1 (pointsOn e.1.2) ∧
            Disjoint (i.1.2.erase e.1.2) (linesThrough e.1.1 ∪ lineNbhd i.1.1) :=
          ⟨hlTi, by rw [hSi]; exact disjoint_insert_left.2 ⟨hu, b.2.1⟩, hD⟩
        rw [ite_eq_left hc0, qo_alphaVal, pointCoef, pointCoef, ite_eq_left huS,
          ite_eq_left huS, ite_eq_left huS, sub_self]
      · have hSi : i.1.1 = b.1.1 := by rw [← hi.1, erase_eq_of_notMem huS]
        have hiff : (e.1.2 ∈ i.1.2 ∧ Disjoint i.1.1 (pointsOn e.1.2) ∧
            Disjoint (i.1.2.erase e.1.2) (linesThrough e.1.1 ∪ lineNbhd i.1.1)) ↔
            i.1.2 ∩ linesThrough u ⊆
              linesThrough u \ (lineNbhd i.1.1 ∪ linesThrough e.1.1) := by
          constructor
          · rintro ⟨-, -, hD⟩ x hx
            rw [mem_inter] at hx
            rw [mem_sdiff, mem_union, not_or]
            refine ⟨hx.2, disjoint_left.1 i.2 hx.1, fun hxa => disjoint_left.1 hD
              (mem_erase.2 ⟨fun h => hlu (h ▸ hx.2), hx.1⟩) (mem_union_left _ hxa)⟩
          · intro hK
            refine ⟨hlTi, hSi ▸ b.2.1, disjoint_left.2 fun x hx hxN => ?_⟩
            obtain ⟨hxl, hxT⟩ := mem_erase.1 hx
            rcases mem_union.1 hxN with hxa | hxS
            · by_cases hxu : x ∈ linesThrough u
              · exact (mem_sdiff.1 (hK (mem_inter.2 ⟨hxT, hxu⟩))).2 (mem_union_right _ hxa)
              · have hx' : x ∈ insert e.1.2 b.1.2 := hi.2 ▸ mem_sdiff.2 ⟨hxT, hxu⟩
                rcases mem_insert.1 hx' with h | h
                · exact hxl h
                · exact disjoint_left.1 b.2.2 h (mem_union_left _ hxa)
            · exact disjoint_left.1 i.2 hxT hxS
        have hKe : i.1.2.erase e.1.2 ∩ linesThrough u = i.1.2 ∩ linesThrough u := by
          rw [erase_inter, erase_eq_of_notMem fun h => hlu (mem_inter.1 h).2]
        rw [qo_alphaVal, pointCoef, pointCoef, ite_eq_right huS, ite_eq_right huS,
          ite_eq_right huS, hKe]
        by_cases hK : i.1.2 ∩ linesThrough u ⊆
            linesThrough u \ (lineNbhd i.1.1 ∪ linesThrough e.1.1)
        · rw [ite_eq_left (hiff.2 hK), ite_eq_left hK]
          ring
        · rw [ite_eq_right (mt hiff.1 hK), ite_eq_right hK]
          ring
    · have h0 : ∀ h1 : e.1.2 ∈ i.1.2, i.1.2.erase e.1.2 \ linesThrough u = b.1.2 →
          i.1.2 \ linesThrough u = insert e.1.2 b.1.2 := fun h1 h2 => by
        have hl : e.1.2 ∈ i.1.2 \ linesThrough u := mem_sdiff.2 ⟨h1, hlu⟩
        rw [← insert_erase hl, ← erase_sdiff_comm, h2]
      rw [ite_eq_right hi, qoc_ite_ite_eq_zero fun h1 h2 => hi ⟨h2.2.2.1, h0 h1.1 h2.2.2.2⟩,
        zero_sub, neg_eq_zero]
      exact ite_eq_right fun h => hi ⟨h.2.2.1, h.2.2.2⟩
  · rw [ite_eq_right hb, qoc_ite_ite_eq_zero fun _ h => hb ⟨h.1, h.2.1⟩, zero_sub, neg_eq_zero]
    exact ite_eq_right fun h => hb ⟨h.1, (disjoint_insert_left.1 h.2.1).2⟩

/-- Support of `α`: the row of a base `b` lives on the negative block of base
`(S_b, T_b ∪ {ℓ})`. -/
private theorem qo_alpha_support {r p : ℝ} {e : IncEdge F} {u : F × F} {b : PosIdx e}
    {i : NegIdx F} (h : qo_alpha r p e u b i ≠ 0) :
    (u ∉ b.1.1 ∧ Disjoint b.1.2 (linesThrough u)) ∧ i.1.1.erase u = b.1.1 ∧
      i.1.2 \ linesThrough u = insert e.1.2 b.1.2 := by
  simp only [qo_alpha, of_apply] at h
  by_contra hc
  apply h
  by_cases hb : u ∉ b.1.1 ∧ Disjoint b.1.2 (linesThrough u)
  · rw [ite_eq_left hb, ite_eq_right fun hi => hc ⟨hb, hi⟩]
  · rw [ite_eq_right hb]

/-- **The first error term** [CGKLPZ26, Lemma 6.9]: `‖α‖ ≤ √(2 p r)`. Its rows have disjoint
supports, and a row is `√p ([K ⊆ F⁺] z_{F⁺}(K) − z_{F⁻}(K))` on its block. -/
private theorem qo_norm_alpha_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    ‖qo_alpha r p e u‖ ≤ √(2 * p * r) := by
  have hlu := qoc_l_notMem hu
  refine norm_le_of_rows_orthogonal _ (Real.sqrt_nonneg _) (fun b b' hbb' => ?_) fun b => ?_
  · refine sum_eq_zero fun i _ => ?_
    by_contra hne
    obtain ⟨-, hS1, hT1⟩ := qo_alpha_support (left_ne_zero_of_mul hne)
    obtain ⟨-, hS2, hT2⟩ := qo_alpha_support (right_ne_zero_of_mul hne)
    exact hbb' (Subtype.ext (Prod.ext (hS1.symm.trans hS2)
      ((qo_insert_inj (qoc_l_notMem_pos b) (qoc_l_notMem_pos b')).1 (hT1.symm.trans hT2))))
  · rw [Real.sq_sqrt (by positivity)]
    by_cases hb : u ∉ b.1.1 ∧ Disjoint b.1.2 (linesThrough u)
    · have h : ∑ i, qo_alpha r p e u b i ^ 2 = ∑ i : NegIdx F,
          (if i.1.1.erase u = b.1.1 ∧ i.1.2 \ linesThrough u = insert e.1.2 b.1.2 then
            qo_alphaVal r p e u i.1.1 i.1.2 ^ 2 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [qo_alpha, of_apply]
        rw [ite_eq_left hb]
        split_ifs <;> ring
      have hTu : Disjoint (insert e.1.2 b.1.2) (linesThrough u) :=
        disjoint_insert_left.2 ⟨hlu, hb.2⟩
      have hT : Disjoint (insert e.1.2 b.1.2) (lineNbhd b.1.1) :=
        disjoint_insert_left.2 ⟨qoc_l_notMem_lineNbhd b.2.1,
          disjoint_of_subset_right subset_union_right b.2.2⟩
      rw [h, qo_sum_negBlock hb.1 hTu hT fun S T => qo_alphaVal r p e u S T ^ 2]
      have hK : ∀ K ∈ (linesThrough u \ (lineNbhd b.1.1 ∪ ∅)).powerset,
          qo_alphaVal r p e u b.1.1 (insert e.1.2 b.1.2 ∪ K) ^ 2 =
            p * ((if K ⊆ linesThrough u \ (lineNbhd b.1.1 ∪ linesThrough e.1.1) then
              zF r (linesThrough u \ (lineNbhd b.1.1 ∪ linesThrough e.1.1)) K else 0) -
              zF r (linesThrough u \ (lineNbhd b.1.1 ∪ ∅)) K) ^ 2 := by
        intro K hK'
        rw [qo_alphaVal, ite_eq_right hb.1,
          qo_union_inter hTu ((mem_powerset.1 hK').trans sdiff_subset), mul_pow,
          Real.sq_sqrt hp0.le]
      rw [sum_congr rfl hK, ← mul_sum, qo_alphaVal, ite_eq_left (mem_insert_self _ _)]
      have := qo_sum_alpha_le hr0 hr1 (qoc_F_subset e u b.1.1) (qo_card_F_le hu b.1.1)
      nlinarith
    · rw [sum_eq_zero fun i _ => ?_]
      · positivity
      · simp only [qo_alpha, of_apply]
        rw [ite_eq_right hb]
        ring

/-- Support of `β`: the row `j` lives on the column `(S_j \ {u}, (T_j \ N(u)) ∪ {ℓ})`. -/
private theorem qo_beta_support {r p : ℝ} {e : IncEdge F} {u : F × F} {j : PosIdx e}
    {i : NegIdx F} (h : qo_beta r p e u j i ≠ 0) :
    i.1.1 = j.1.1.erase u ∧ i.1.2 = insert e.1.2 (j.1.2 \ linesThrough u) := by
  simp only [qo_beta, of_apply] at h
  by_contra hc
  exact h (ite_eq_right hc)

/-- **The second error term** [CGKLPZ26, Lemma 6.9]: `‖β‖ ≤ √(2 p r)`. Its columns have
disjoint supports, and a column is `√p (z_{F⁺}(K) − z_{F⁻}(K))` on a positive block. -/
private theorem qo_norm_beta_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    ‖qo_beta r p e u‖ ≤ √(2 * p * r) := by
  refine norm_le_of_cols_orthogonal _ (Real.sqrt_nonneg _) (fun i i' hii' => ?_) fun i => ?_
  · refine sum_eq_zero fun j _ => ?_
    by_contra hne
    obtain ⟨hS1, hT1⟩ := qo_beta_support (left_ne_zero_of_mul hne)
    obtain ⟨hS2, hT2⟩ := qo_beta_support (right_ne_zero_of_mul hne)
    exact hii' (Subtype.ext (Prod.ext (hS1.trans hS2.symm) (hT1.trans hT2.symm)))
  · rw [Real.sq_sqrt (by positivity)]
    by_cases hex : ∃ j₀, qo_beta r p e u j₀ i ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      obtain ⟨hS0, hT0⟩ := qo_beta_support hj₀
      have hl0 : e.1.2 ∉ j₀.1.2 \ linesThrough u :=
        fun h => qoc_l_notMem_pos j₀ (mem_sdiff.1 h).1
      have h : ∑ j, qo_beta r p e u j i ^ 2 = ∑ j : PosIdx e,
          (if j.1.1.erase u = (qo_base u j₀).1.1 ∧
              j.1.2 \ linesThrough u = (qo_base u j₀).1.2 then
            qo_betaVal r p e u j.1.1 j.1.2 ^ 2 else 0) := by
        refine sum_congr rfl fun j _ => ?_
        have hl : e.1.2 ∉ j.1.2 \ linesThrough u := fun h => qoc_l_notMem_pos j (mem_sdiff.1 h).1
        have hiff : (i.1.1 = j.1.1.erase u ∧ i.1.2 = insert e.1.2 (j.1.2 \ linesThrough u)) ↔
            (j.1.1.erase u = (qo_base u j₀).1.1 ∧
              j.1.2 \ linesThrough u = (qo_base u j₀).1.2) := by
          rw [hS0, hT0, qo_insert_inj hl0 hl]
          exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
        simp only [qo_beta, of_apply]
        by_cases hc : j.1.1.erase u = (qo_base u j₀).1.1 ∧
            j.1.2 \ linesThrough u = (qo_base u j₀).1.2
        · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
        · rw [ite_eq_right (mt hiff.1 hc), ite_eq_right hc]
          ring
      rw [h, qo_sum_posBlock hu (qo_base u j₀) (notMem_erase _ _) sdiff_disjoint
        fun S T => qo_betaVal r p e u S T ^ 2]
      dsimp only [qo_base]
      have hK : ∀ K ∈ (linesThrough u \
          (lineNbhd (j₀.1.1.erase u) ∪ linesThrough e.1.1)).powerset,
          qo_betaVal r p e u (j₀.1.1.erase u) (j₀.1.2 \ linesThrough u ∪ K) ^ 2 =
            p * (zF r (linesThrough u \ (lineNbhd (j₀.1.1.erase u) ∪ linesThrough e.1.1)) K -
              zF r (linesThrough u \ (lineNbhd (j₀.1.1.erase u) ∪ ∅)) K) ^ 2 := by
        intro K hK'
        rw [qo_betaVal, ite_eq_right (notMem_erase u j₀.1.1),
          qo_union_inter sdiff_disjoint ((mem_powerset.1 hK').trans sdiff_subset), mul_pow,
          Real.sq_sqrt hp0.le]
      rw [sum_congr rfl hK, ← mul_sum, qo_betaVal, ite_eq_left (mem_insert_self _ _)]
      have := qo_sum_beta_le hr0 hr1 (qoc_F_subset e u (j₀.1.1.erase u))
        (qo_card_F_le hu (j₀.1.1.erase u))
      nlinarith
    · simp only [not_exists, not_not] at hex
      rw [sum_eq_zero fun j _ => by rw [hex j]; ring]
      positivity

/-- **The off-line block through the two error terms** [CGKLPZ26, Lemma 6.9]:
`Π⁺_u C − C Π⁻_u = M⁺ (M⁺ᵀ C − C Mᵀ) + (M⁺ C − C M) Mᵀ = M⁺ α + β Mᵀ`. -/
private theorem qo_D_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    posProjBlock r p e (Sum.inl u) * corrC e - corrC e * negProj F r p (Sum.inl u) =
      qo_posLift r p e u * qo_alpha r p e u + qo_beta r p e u * (pointLift r p u)ᵀ := by
  rw [← qo_alpha_eq r p e hu, ← qo_beta_eq r p e hu, qo_posProjBlock_eq hr0 hr1 hp0 hp1 e hu,
    negProj_point_eq hr0 hr1 hp0 hp1 u]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- **Correction under a point query off `ℓ`, the local norm** [CGKLPZ26, Lemma 6.9]: comparing `C`
with the map `(I ⊗ z_hᵀ) ⊕ 1`, which intertwines the two point projections, leaves two terms, each
of norm at most `√p · ‖⟨∅| − z_hᵀ‖ ≤ √p √(2 r)`. -/
theorem norm_errPtOff_local_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    ‖posProjBlock r p e (Sum.inl u) * corrC e - corrC e * negProj F r p (Sum.inl u)‖ ≤
      2 * √(2 * p * r) := by
  rw [qo_D_eq hr0 hr1 hp0 hp1 e hu]
  have hM : ‖(pointLift r p u)ᵀ‖ ≤ 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact norm_pointLift_le hr0 hr1 hp0 hp1 u
  have hP := qo_norm_posLift_le hr0 hr1 hp0 hp1 e hu
  have hα := qo_norm_alpha_le hr0 hr1 hp0 e hu
  have hβ := qo_norm_beta_le hr0 hr1 hp0 e hu
  calc _ ≤ ‖qo_posLift r p e u * qo_alpha r p e u‖ + ‖qo_beta r p e u * (pointLift r p u)ᵀ‖ :=
        norm_add_le _ _
    _ ≤ ‖qo_posLift r p e u‖ * ‖qo_alpha r p e u‖ +
        ‖qo_beta r p e u‖ * ‖(pointLift r p u)ᵀ‖ :=
        add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
    _ ≤ 1 * √(2 * p * r) + √(2 * p * r) * 1 :=
        add_le_add (mul_le_mul hP hα (norm_nonneg _) zero_le_one)
          (mul_le_mul hβ hM (norm_nonneg _) (Real.sqrt_nonneg _))
    _ = 2 * √(2 * p * r) := by ring

/-- **Correction under a point query off `ℓ`, the support**: every source read contains `ℓ`. -/
theorem errPtOff_support {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) {u : F × F} (hu : u ∉ pointsOn e.1.2) (j : PosIdx e) (i : NegIdx F)
    (hji : (posProjBlock r p e (Sum.inl u) * corrC e - corrC e * negProj F r p (Sum.inl u)) j i ≠
      0) :
    e.1.2 ∈ i.1.2 := by
  have hlu := qoc_l_notMem hu
  by_contra hl
  apply hji
  have h1 : (posProjBlock r p e (Sum.inl u) * corrC e) j i = 0 := by
    rw [mul_apply]
    refine sum_eq_zero fun j' _ => mul_eq_zero_of_right _ ?_
    simp only [corrC, of_apply]
    exact ite_eq_right fun h => hl (by rw [h.2]; exact mem_insert_self _ _)
  have h2 : (corrC e * negProj F r p (Sum.inl u)) j i = 0 := by
    rw [ql_corrC_mul_apply, negProj_point_apply hr0 hr1 hp0 hp1]
    refine ite_eq_right fun h => hl ?_
    have hm : e.1.2 ∈ (ql_cIdx e j).1.2 \ linesThrough u :=
      mem_sdiff.2 ⟨mem_insert_self _ _, hlu⟩
    rw [h.2] at hm
    exact (mem_sdiff.1 hm).1
  rw [Matrix.sub_apply, h1, h2, sub_zero]

/-- **Correction under a point query off `ℓ`, the count** [CGKLPZ26, Lemma 6.9]: `t` choices of
`ℓ ∈ T` and `q` choices of `a ∈ ℓ`. -/
theorem card_offLine_le (u : F × F) (T : Finset (F × F)) :
    (univ.filter fun e : IncEdge F => u ∉ pointsOn e.1.2 ∧ e.1.2 ∈ T).card ≤
      Fintype.card F * T.card := by
  refine card_le_mul_card_image_of_maps_to (f := fun e : IncEdge F => e.1.2)
    (fun e he => (mem_filter.1 he).2.2) _ fun ℓ _ => ?_
  calc _ ≤ (univ.filter fun e : IncEdge F => e.1.2 = ℓ ∧ e.1.1 ∈ univ).card := by
        refine card_le_card fun e he => ?_
        simp only [mem_filter, mem_univ, true_and, and_true] at he ⊢
        exact he.2
    _ = Fintype.card F := by rw [qk_card_line_fiber, inter_univ, card_pointsOn]

/-- **Correction under a point query off `ℓ`, the weighted bound**: squared weight `8 q p r t`. -/
theorem errPtOff_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errPtOff r p u *ᵥ f) y ^ 2 ≤
      ∑ i, 8 * (Fintype.card F : ℝ) * p * r * i.1.2.card * f i ^ 2 := by
  unfold errPtOff
  refine (sum_sq_stackRows_mulVec_le _ (fun e i => u ∉ pointsOn e.1.2 ∧ e.1.2 ∈ i.1.2)
    (w := 2 * √(2 * p * r)) ?_ ?_ f).trans ?_
  · intro e j i hji
    by_cases he : u ∉ pointsOn e.1.2
    · simp only [he, not_false_eq_true, ↓reduceIte] at hji
      exact ⟨he, errPtOff_support hr0 hr1 hp0 hp1 e he j i hji⟩
    · simp [he] at hji
  · intro e
    by_cases he : u ∉ pointsOn e.1.2
    · simp only [he, not_false_eq_true, ↓reduceIte]
      exact norm_errPtOff_local_le hr0 hr1 hp0 hp1 e he
    · simp only [he, ↓reduceIte, norm_zero]
      positivity
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hc : ((univ.filter fun e : IncEdge F => u ∉ pointsOn e.1.2 ∧ e.1.2 ∈ i.1.2).card : ℝ) ≤
        (Fintype.card F : ℝ) * i.1.2.card := by
      exact_mod_cast card_offLine_le u i.1.2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc 2 ^ 2 * (2 * p * r) *
          ((univ.filter fun e : IncEdge F => u ∉ pointsOn e.1.2 ∧ e.1.2 ∈ i.1.2).card : ℝ)
        ≤ 2 ^ 2 * (2 * p * r) * ((Fintype.card F : ℝ) * i.1.2.card) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring

/-! ## Line query at the planted line: point removal -/

/-- **Planted line, the count** [CGKLPZ26, Lemma 6.9]: among the pairs with `ℓ = h`, the point
removal map reads each source from at most one target, since the unique point of the source on
`h` determines `a` and the target. -/
theorem card_plantPt_planted_line_le (p : ℝ) (h : F × F) (i : NegIdx F) :
    (univ.filter fun y : Σ e : IncEdge F, PosIdx e =>
      y.1.1.2 = h ∧ plantPt p y.1 y.2 i ≠ 0).card ≤ 1 := by
  refine Finset.card_le_one.2 fun y hy y' hy' => ?_
  obtain ⟨⟨⟨a, l⟩, hal⟩, ⟨⟨S, T⟩, hj⟩⟩ := y
  obtain ⟨⟨⟨a', l'⟩, hal'⟩, ⟨⟨S', T'⟩, hj'⟩⟩ := y'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, plantPt, of_apply, ne_eq,
    mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at hy hy'
  obtain ⟨hl, -, hS, hT⟩ := hy
  obtain ⟨hl', -, hS', hT'⟩ := hy'
  have hll : l' = l := hl'.trans hl.symm
  subst hll
  have ha : a ∈ pointsOn l' := mem_pointsOn.2 hal
  have ha' : a' ∈ pointsOn l' := mem_pointsOn.2 hal'
  have haa : a' = a := by
    have hmem : a' ∈ insert a S := by rw [← hS, hS']; exact mem_insert_self _ _
    rcases mem_insert.1 hmem with hm | hm
    · exact hm
    · exact absurd ha' (Finset.disjoint_left.1 hj.1 hm)
  subst haa
  have hSS : S = S' := by
    have h1 : a' ∉ S := fun hm => Finset.disjoint_left.1 hj.1 hm ha
    have h2 : a' ∉ S' := fun hm => Finset.disjoint_left.1 hj'.1 hm ha
    rw [← erase_insert h1, ← erase_insert h2, ← hS, ← hS']
  subst hSS
  have hTT : T = T' := hT.symm.trans hT'
  subst hTT
  rfl

/-- **Planted line, the local norm** [CGKLPZ26, Lemma 6.9]: a partial matching multiplied by
`√p̄`. -/
theorem norm_errLnPlanted_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : F × F) :
    ‖errLnPlanted p h‖ ≤ 1 := by
  have hE_ne : ∀ y i, errLnPlanted p h y i ≠ 0 → y.1.1.2 = h ∧ plantPt p y.1 y.2 i ≠ 0 := by
    intro y i hyi
    simp only [errLnPlanted, stackRows, of_apply] at hyi
    split_ifs at hyi with hy
    · exact ⟨hy, hyi⟩
    · exact absurd (Matrix.zero_apply _ _) hyi
  have hsq : √(1 - p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  refine qn_norm_le_of_matching _ zero_le_one (fun y i => ?_) (fun y i i' h1 h2 => ?_)
    (fun y y' i h1 h2 => ?_)
  · simp only [errLnPlanted, stackRows, of_apply]
    split_ifs
    · simp only [plantPt, of_apply]
      split_ifs
      · rw [mul_one, abs_of_pos (Real.sqrt_pos.2 (sub_pos.2 hp1))]
        exact hsq
      · simp
    · simp
  · have h1' := (hE_ne y i h1).2
    have h2' := (hE_ne y i' h2).2
    simp only [plantPt, of_apply, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false,
      not_or, not_not] at h1' h2'
    exact Subtype.ext (Prod.ext (h1'.2.1.trans h2'.2.1.symm) (h1'.2.2.trans h2'.2.2.symm))
  · refine Finset.card_le_one.1 (card_plantPt_planted_line_le p h i) y ?_ y' ?_
    · simpa using hE_ne y i h1
    · simpa using hE_ne y' i h2

/-- **Planted line, the weighted bound**: squared weight `1`. -/
theorem errLnPlanted_weighted {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : F × F)
    (f : NegIdx F → ℝ) :
    ∑ y, (errLnPlanted p h *ᵥ f) y ^ 2 ≤ ∑ i, f i ^ 2 :=
  (qw_sum_sq_mulVec_le _ f).trans <| mul_le_of_le_one_left
    (Finset.sum_nonneg fun i _ => sq_nonneg (f i))
    (pow_le_one₀ (norm_nonneg _) (norm_errLnPlanted_le hp0 hp1 h))

/-! ## Line query at the planted line: the nonempty part of (6.8) -/

theorem norm_errLnNonempty_local_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) :
    ‖contractNonempty r p e * (lineLift r e.1.2)ᵀ‖ ≤ √p := by
  have _ := hp1
  calc ‖contractNonempty r p e * (lineLift r e.1.2)ᵀ‖
      ≤ ‖contractNonempty r p e‖ * ‖(lineLift r e.1.2)ᵀ‖ := l2_opNorm_mul _ _
    _ ≤ √p * 1 := by
        gcongr
        · exact norm_contractNonempty_le hr0 hr1 hp0 e
        · exact ql_norm_lineLift_transpose_le hr0 hr1 _
    _ = √p := mul_one _

theorem errLnNonempty_support {r p : ℝ} (e : IncEdge F) (j : PosIdx e) (i : NegIdx F)
    (hji : (contractNonempty r p e * (lineLift r e.1.2)ᵀ) j i ≠ 0) :
    (i.1.2 ∩ (linesThrough e.1.1).erase e.1.2).Nonempty := by
  obtain ⟨i', h1, h2⟩ := ql_exists_of_mul_ne_zero _ _ hji
  rw [transpose_apply] at h2
  simp only [lineLift, of_apply] at h2
  simp only [contractNonempty, of_apply] at h1
  have c2 := ql_of_ite_ne_zero h2
  have c1 := ql_of_ite_ne_zero h1
  obtain ⟨x, hx⟩ := c1.2.2.1
  refine ⟨x, mem_inter.2 ⟨?_, ?_⟩⟩
  · have hxi' : x ∈ i'.1.2 := (mem_sdiff.1 hx).1
    rw [← c2.2.2.2] at hxi'
    exact (mem_erase.1 hxi').2
  · have := c1.2.2.2 hx
    rw [plantedRest] at this
    exact mem_erase.2 ⟨(mem_erase.1 this).1, (mem_sdiff.1 (mem_erase.1 this).2).1⟩

/-- **Nonempty part under the line query, the count** [CGKLPZ26, Lemma 6.9]: each line of `T`
other than `h` meets `h` in at most one point, which fixes `a`. -/
theorem card_plantedLine_through_le (h : F × F) (T : Finset (F × F)) :
    (univ.filter fun e : IncEdge F =>
      e.1.2 = h ∧ (T ∩ (linesThrough e.1.1).erase h).Nonempty).card ≤ T.card := by
  calc _ ≤ (T.biUnion fun h' => univ.filter fun e : IncEdge F =>
          e.1.2 = h ∧ h' ≠ h ∧ e.1.1 ∈ pointsOn h').card := by
        refine card_le_card fun e he => ?_
        obtain ⟨heh, h', hh'⟩ := (mem_filter.1 he).2
        obtain ⟨hT, hh'⟩ := mem_inter.1 hh'
        obtain ⟨hne, hh'⟩ := mem_erase.1 hh'
        exact mem_biUnion.2 ⟨h', hT, mem_filter.2 ⟨mem_univ _, heh, hne,
          mem_pointsOn.2 (mem_linesThrough.1 hh')⟩⟩
    _ ≤ T.card * 1 := card_biUnion_le_card_mul _ _ _ fun h' _ => by
        refine card_le_one.2 fun e he e' he' => ?_
        obtain ⟨heh, hne, he1⟩ := (mem_filter.1 he).2
        obtain ⟨heh', -, he1'⟩ := (mem_filter.1 he').2
        have h2 : Incident F e.1.1 h := heh ▸ e.2
        have h4 : Incident F e'.1.1 h := heh' ▸ e'.2
        have h1 : e.1.1 = e'.1.1 :=
          qk_point_eq hne (mem_pointsOn.1 he1) h2 (mem_pointsOn.1 he1') h4
        exact Subtype.ext (Prod.ext h1 (heh.trans heh'.symm))
    _ = T.card := mul_one _

/-- **Nonempty part under the line query, the weighted bound**: squared weight `p t`. -/
theorem errLnNonempty_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (h : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errLnNonempty r p h *ᵥ f) y ^ 2 ≤ ∑ i, p * i.1.2.card * f i ^ 2 := by
  unfold errLnNonempty
  refine (sum_sq_stackRows_mulVec_le _
    (fun e i => e.1.2 = h ∧ (i.1.2 ∩ (linesThrough e.1.1).erase h).Nonempty)
    (w := √p) ?_ ?_ f).trans ?_
  · intro e j i hji
    by_cases he : e.1.2 = h
    · simp only [he, ↓reduceIte] at hji
      refine ⟨he, ?_⟩
      rw [← he] at hji ⊢
      exact errLnNonempty_support e j i hji
    · simp [he] at hji
  · intro e
    by_cases he : e.1.2 = h
    · simp only [he, ↓reduceIte]
      rw [← he]
      exact norm_errLnNonempty_local_le hr0 hr1 hp0 hp1 e
    · simp only [he, ↓reduceIte, norm_zero]
      exact Real.sqrt_nonneg _
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hc : ((univ.filter fun e : IncEdge F =>
        e.1.2 = h ∧ (i.1.2 ∩ (linesThrough e.1.1).erase h).Nonempty).card : ℝ) ≤ i.1.2.card := by
      exact_mod_cast card_plantedLine_through_le h i.1.2
    rw [Real.sq_sqrt hp0.le]
    exact mul_le_mul_of_nonneg_left hc hp0.le

/-! ## Line query at the planted line: the empty part of (6.8) -/

theorem norm_pointRows_errLnEmpty_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    (S : Finset (F × F)) :
    ‖pointRows S (contractEmpty r p e * (lineLift r e.1.2)ᵀ)‖ ≤
      √p * r * (linesThrough e.1.1 ∩ lineNbhd S).card := by
  have _ := hp1
  rw [ql_pointRows_mul]
  calc ‖pointRows S (contractEmpty r p e) * (lineLift r e.1.2)ᵀ‖
      ≤ ‖pointRows S (contractEmpty r p e)‖ * ‖(lineLift r e.1.2)ᵀ‖ := l2_opNorm_mul _ _
    _ ≤ (√p * r * (linesThrough e.1.1 ∩ lineNbhd S).card) * 1 := by
        gcongr
        · exact ql_norm_pointRows_contractEmpty_le hr0 hr1 hp0 hbal e S
        · exact ql_norm_lineLift_transpose_le hr0 hr1 _
    _ = √p * r * (linesThrough e.1.1 ∩ lineNbhd S).card := mul_one _

theorem errLnEmpty_support {r p : ℝ} (e : IncEdge F) (j : PosIdx e) (i : NegIdx F)
    (hji : (contractEmpty r p e * (lineLift r e.1.2)ᵀ) j i ≠ 0) :
    i.1.1 = j.1.1 := by
  obtain ⟨i', h1, h2⟩ := ql_exists_of_mul_ne_zero _ _ hji
  rw [transpose_apply] at h2
  simp only [lineLift, of_apply] at h2
  simp only [contractEmpty, of_apply] at h1
  have c2 := ql_of_ite_ne_zero h2
  have c1 := ql_of_ite_ne_zero h1
  exact c2.2.2.1.trans (congrArg Prod.fst c1)

/-- **Empty part under the line query, the count** [CGKLPZ26, Lemma 6.9]: the planted point is any
of the `q` points of `h`. -/
theorem card_plantedLine_edges (h : F × F) :
    (univ.filter fun e : IncEdge F => e.1.2 = h).card = Fintype.card F := by
  have hc := qk_card_line_fiber h univ
  simp only [mem_univ, and_true, inter_univ, card_pointsOn] at hc
  exact hc

/-- **Empty part under the line query, the weighted bound**: squared weight `q p r² s²`. -/
theorem errLnEmpty_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (h : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errLnEmpty r p h *ᵥ f) y ^ 2 ≤
      ∑ i, (Fintype.card F : ℝ) * p * r ^ 2 * (i.1.1.card : ℝ) ^ 2 * f i ^ 2 := by
  unfold errLnEmpty
  refine (sum_sq_stackRows_mulVec_le_keyed _
    (fun e S i => e.1.2 = h ∧ Disjoint S (pointsOn e.1.2) ∧ i.1.1 = S)
    (fun e S => √p * r * (linesThrough e.1.1 ∩ lineNbhd S).card) ?_ ?_ f).trans ?_
  · intro e j i hji
    by_cases he : e.1.2 = h
    · simp only [he, ↓reduceIte] at hji
      rw [← he] at hji
      exact ⟨he, j.2.1, errLnEmpty_support e j i hji⟩
    · simp [he] at hji
  · intro e S
    by_cases he : e.1.2 = h
    · simp only [he, ↓reduceIte]
      rw [← he]
      exact norm_pointRows_errLnEmpty_le hr0 hr1 hp0 hp1 hbal e S
    · simp only [he, ↓reduceIte, qw_pointRows_zero, norm_zero]
      positivity
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have key : ∀ e : IncEdge F,
        (∑ S with e.1.2 = h ∧ Disjoint S (pointsOn e.1.2) ∧ i.1.1 = S,
          (√p * r * ((linesThrough e.1.1 ∩ lineNbhd S).card : ℝ)) ^ 2) ≤
          if e.1.2 = h then (√p * r * (i.1.1.card : ℝ)) ^ 2 else 0 := by
      intro e
      refine qw_sum_le_of_forall_eq (S₀ := i.1.1)
        (fun S hS => (Finset.mem_filter.1 hS).2.2.2.symm) (fun hS => ?_) (by positivity)
      obtain ⟨he, hdisj, -⟩ := (Finset.mem_filter.1 hS).2
      have hcs : ((linesThrough e.1.1 ∩ lineNbhd i.1.1).card : ℝ) ≤ i.1.1.card := by
        exact_mod_cast card_linesThrough_inter_lineNbhd_le (qw_not_mem_of_disjoint hdisj)
      simp only [he, ↓reduceIte]
      gcongr
    refine (Finset.sum_le_sum fun e _ => key e).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_plantedLine_edges, mul_pow,
      mul_pow, Real.sq_sqrt hp0.le]
    exact le_of_eq (by ring)

/-! ## Line query to another line through the planted point -/

theorem norm_corrC_mul_negProj_line_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hh : h ∈ linesThrough e.1.1) (hhl : h ≠ e.1.2) :
    ‖corrC e * negProj F r p (Sum.inr h)‖ ≤ √r := by
  have hhT : ∀ j : PosIdx e, h ∉ (ql_cIdx e j).1.2 := by
    intro j hmem
    rw [ql_cIdx_snd] at hmem
    rcases mem_insert.1 hmem with h1 | h1
    · exact hhl h1
    · exact disjoint_left.1 j.2.2 h1 (mem_union_left _ hh)
  have hlT : ∀ j : PosIdx e, e.1.2 ∉ j.1.2 := fun j hl =>
    disjoint_left.1 j.2.2 hl (mem_union_left _ (mem_linesThrough.2 e.2))
  refine norm_le_of_rows_orthogonal _ (Real.sqrt_nonneg r) (fun a b hab => ?_) (fun a => ?_)
  · simp only [ql_corrC_mul_apply]
    rw [ql_negProj_sum_mul hr0 hr1 hp0 hp1, negProj_line_apply hr0 hr1 hp0 hp1,
      ite_eq_right_iff]
    intro hc
    exfalso
    apply hab
    have hT := hc.2.2
    rw [erase_eq_of_notMem (hhT a), erase_eq_of_notMem (hhT b), ql_cIdx_snd, ql_cIdx_snd] at hT
    refine Subtype.ext (Prod.ext hc.2.1 ?_)
    rw [← erase_insert (hlT a), ← erase_insert (hlT b), hT]
  · simp only [ql_corrC_mul_apply, sq]
    rw [ql_negProj_sum_mul hr0 hr1 hp0 hp1, negProj_line_apply hr0 hr1 hp0 hp1,
      Real.mul_self_sqrt hr0.le]
    split_ifs with hc hca
    · have h1 : lineCoef r (ql_cIdx e a).1.2 h = √(1 - r) := by simp [lineCoef, hhT a]
      rw [h1, Real.mul_self_sqrt (by linarith)]
      norm_num
    · exact absurd rfl hca
    · exact hr0.le

theorem corrC_mul_negProj_line_support {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hhl : h ≠ e.1.2) (j : PosIdx e) (i : NegIdx F)
    (hji : (corrC e * negProj F r p (Sum.inr h)) j i ≠ 0) :
    e.1.2 ∈ i.1.2 := by
  obtain ⟨k, h1, h2⟩ := ql_exists_of_mul_ne_zero _ _ hji
  simp only [corrC, of_apply] at h1
  rw [negProj_line_apply hr0 hr1 hp0 hp1] at h2
  have c1 := ql_of_ite_ne_zero h1
  have c2 := ql_of_ite_ne_zero h2
  have hl : e.1.2 ∈ k.1.2.erase h :=
    mem_erase.2 ⟨hhl.symm, by rw [c1.2]; exact mem_insert_self _ _⟩
  rw [c2.2.2] at hl
  exact mem_of_mem_erase hl

/-- **Line removal, the count** [CGKLPZ26, Lemma 6.9]: choosing `ℓ ∈ T` fixes `a` as the
intersection of `ℓ` and `h`, if it exists. -/
theorem card_lineThrough_le (h : F × F) (T : Finset (F × F)) :
    (univ.filter fun e : IncEdge F =>
      h ∈ linesThrough e.1.1 ∧ h ≠ e.1.2 ∧ e.1.2 ∈ T).card ≤ T.card := by
  have key := card_le_mul_card_image_of_maps_to (f := fun e : IncEdge F => e.1.2)
    (s := univ.filter fun e : IncEdge F => h ∈ linesThrough e.1.1 ∧ h ≠ e.1.2 ∧ e.1.2 ∈ T)
    (t := T) (fun e he => (mem_filter.1 he).2.2.2) 1 fun ℓ _ => by
      refine card_le_one.2 fun e he e' he' => ?_
      obtain ⟨he, hℓ⟩ := mem_filter.1 he
      obtain ⟨he', hℓ'⟩ := mem_filter.1 he'
      obtain ⟨hh, hne, -⟩ := (mem_filter.1 he).2
      obtain ⟨hh', -, -⟩ := (mem_filter.1 he').2
      have h4 : Incident F e'.1.1 e.1.2 := by rw [hℓ, ← hℓ']; exact e'.2
      have h1 : e.1.1 = e'.1.1 :=
        qk_point_eq hne (mem_linesThrough.1 hh) e.2 (mem_linesThrough.1 hh') h4
      exact Subtype.ext (Prod.ext h1 (hℓ.trans hℓ'.symm))
  simpa only [one_mul] using key

/-- **Line removal, the weighted bound**: squared weight `r t`. -/
theorem errLnThrough_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (h : F × F) (f : NegIdx F → ℝ) :
    ∑ y, (errLnThrough r p h *ᵥ f) y ^ 2 ≤ ∑ i, r * i.1.2.card * f i ^ 2 := by
  unfold errLnThrough
  refine (sum_sq_stackRows_mulVec_le _
    (fun e i => h ∈ linesThrough e.1.1 ∧ h ≠ e.1.2 ∧ e.1.2 ∈ i.1.2)
    (w := √r) ?_ ?_ f).trans ?_
  · intro e j i hji
    by_cases he : h ∈ linesThrough e.1.1 ∧ h ≠ e.1.2
    · rw [ite_eq_left he, Matrix.neg_apply, ne_eq, neg_eq_zero] at hji
      exact ⟨he.1, he.2, corrC_mul_negProj_line_support hr0 hr1 hp0 hp1 e he.2 j i hji⟩
    · simp [he] at hji
  · intro e
    by_cases he : h ∈ linesThrough e.1.1 ∧ h ≠ e.1.2
    · rw [ite_eq_left he, norm_neg]
      exact norm_corrC_mul_negProj_line_le hr0 hr1 hp0 hp1 e he.1 he.2
    · simp only [he, ↓reduceIte, norm_zero]
      exact Real.sqrt_nonneg _
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hc : ((univ.filter fun e : IncEdge F =>
        h ∈ linesThrough e.1.1 ∧ h ≠ e.1.2 ∧ e.1.2 ∈ i.1.2).card : ℝ) ≤ i.1.2.card := by
      exact_mod_cast card_lineThrough_le h i.1.2
    rw [Real.sq_sqrt hr0.le]
    exact mul_le_mul_of_nonneg_left hc hr0.le

end

end QuantumQueryProblems.GraphCollision.Lower
