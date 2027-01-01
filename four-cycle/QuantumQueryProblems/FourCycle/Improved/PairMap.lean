import QuantumQueryProblems.FourCycle.Improved.Pair

/-!
# The eleven-point comparison map (Milestone 3)

The improved lower bound replaces the affine five-point local comparison map of
`Lower/LocalComparison.lean` by the quadratic interpolation over the eleven occupation sets of a
rectangle `C` with at most two occupied edges. In difference form,

  `T_C f = f₀ + ∑_{i ∈ C} (fᵢ − f₀) + (1/2) ∑_{(i,j) ordered, i ≠ j ∈ C} (f_{ij} − fᵢ − fⱼ + f₀)`,

where `f_J` is the positive joint vector at the input with exterior `z` and occupation set `J`
(`fZero`, `fOne`, `fPair`). Each unordered pair `{i, j}` is carried by the two ordered pairs
`(i, j)` and `(j, i)` with weight `1/2` each, which makes every layer sum run over ordered
indices; in particular the mixed difference of each ordered pair is bounded by
`jNormSq_fPair_sub_le` in its own orientation, and no choice of orientation is needed. In layer
form the coefficients are `3` on `(z, ∅)`, `−2` on `(z, {i})` and `1` on each unordered pair
`(z, {i, j})`, so the absolute row sum is `3 + 8 + 6 = 17` and the row sum is
`3 − 8 + 6 = 1`.

## Main results

* `fMix` — the mixed difference `∂_{ij} f = f_{ij} − fᵢ − fⱼ + f₀`.
* `elevenMap` — the matrix of `T_C`, with the mass ratio `√μ_C(y)/√μ(x)` of `fiveMap`.
* `wvec_elevenMap_mul` — the workspace-vector identity for `T_C f`.
* `elevenMap_mul_eq` — the difference decomposition of `T_C f`.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle
open scoped Matrix

variable (n : ℕ) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-! ### Private `setC` helpers (reproved from `Lower/LocalComparison.lean`) -/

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

private lemma uniq {C : Rect (Fin n) (Fin n)} (y : (posDist n q C).Supp) :
    UniqueRect n C y.1 :=
  (mass_pos_posDist_iff n q C y.1).mp y.2

private lemma singleton_ssubset_edges (C : Rect (Fin n) (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ C.edges) : {i} ⊂ C.edges := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, fun h => ?_⟩
  have := Rect.card_edges C
  rw [← h, Finset.card_singleton] at this
  norm_num at this

private lemma empty_ssubset_edges (C : Rect (Fin n) (Fin n)) :
    (∅ : Finset (Fin n × Fin n)) ⊂ C.edges :=
  Finset.empty_ssubset.mpr (Finset.card_pos.mp (by rw [Rect.card_edges]; norm_num))

/-! ### Double counting over ordered pairs

The pair layer of the comparison map is indexed by the off-diagonal ordered pairs of the edge
set. Each edge of a finset `s` occurs in `|s| − 1` ordered pairs as the first component, and in
`|s| − 1` as the second. -/

section Counting

variable {M : Type*} [AddCommMonoid M] {α : Type*} [DecidableEq α]

/-- Zeroing the diagonal of a constant row: for `i ∈ s`, the sum over `j ∈ s` of the indicator
complement of `i = j` times `g i` is `|s| − 1` copies of `g i`. -/
private lemma sum_ite_ne_self {s : Finset α} {i : α} (hi : i ∈ s) (g : α → M) :
    ∑ j ∈ s, (if i = j then (0 : M) else g i) = ((s.card - 1 : ℕ) • g i) := by
  classical
  have hE : ∀ j ∈ s.erase i, (if i = j then (0 : M) else g i) = g i := fun j hj => by
    rw [ite_eq_right (fun h => Finset.ne_of_mem_erase hj h.symm)]
  calc ∑ j ∈ s, (if i = j then (0 : M) else g i)
      = ∑ j ∈ s.erase i, (if i = j then (0 : M) else g i) :=
        (Finset.sum_erase s (ite_eq_left rfl : (if i = i then (0 : M) else g i) = 0)).symm
    _ = ∑ j ∈ s.erase i, g i := Finset.sum_congr rfl hE
    _ = ((s.erase i).card : ℕ) • g i := Finset.sum_const _
    _ = ((s.card - 1 : ℕ) • g i) := by rw [Finset.card_erase_of_mem hi]

/-- Zeroing the diagonal of a constant column: for `i ∈ s`, the sum over `j ∈ s` of the
indicator complement of `j = i` times `g i` is `|s| − 1` copies of `g i`. -/
private lemma sum_ite_ne_self' {s : Finset α} {i : α} (hi : i ∈ s) (g : α → M) :
    ∑ j ∈ s, (if j = i then (0 : M) else g i) = ((s.card - 1 : ℕ) • g i) := by
  classical
  have hE : ∀ j ∈ s.erase i, (if j = i then (0 : M) else g i) = g i := fun j hj => by
    rw [ite_eq_right (fun h => Finset.ne_of_mem_erase hj h)]
  calc ∑ j ∈ s, (if j = i then (0 : M) else g i)
      = ∑ j ∈ s.erase i, (if j = i then (0 : M) else g i) :=
        (Finset.sum_erase s (ite_eq_left rfl : (if i = i then (0 : M) else g i) = 0)).symm
    _ = ∑ j ∈ s.erase i, g i := Finset.sum_congr rfl hE
    _ = ((s.erase i).card : ℕ) • g i := Finset.sum_const _
    _ = ((s.card - 1 : ℕ) • g i) := by rw [Finset.card_erase_of_mem hi]

/-- A sum over the off-diagonal ordered pairs equals the diagonal-zeroed sum over the square. -/
private lemma sum_offDiag_eq_sum_prod_ite (s : Finset α) (F : α × α → M) :
    ∑ p ∈ s.offDiag, F p = ∑ p ∈ s ×ˢ s, (if p.1 = p.2 then (0 : M) else F p) := by
  classical
  have hdiag : ∑ p ∈ s.diag, (if p.1 = p.2 then (0 : M) else F p) = 0 :=
    Finset.sum_eq_zero fun p hp => by
      rw [Finset.mem_diag] at hp
      rw [ite_eq_left hp.2]
  have hoff : ∑ p ∈ s.offDiag, (if p.1 = p.2 then (0 : M) else F p) = ∑ p ∈ s.offDiag, F p :=
    Finset.sum_congr rfl fun p hp => by
      rw [Finset.mem_offDiag] at hp
      rw [ite_eq_right hp.2.2]
  rw [← Finset.diag_union_offDiag s, Finset.sum_union (Finset.disjoint_diag_offDiag s), hdiag,
    hoff]
  simp

/-- **First-component counting.** Over the off-diagonal ordered pairs of `s`, a function of the
first component sums to `|s| − 1` times its sum over `s`. -/
private lemma sum_offDiag_fst (s : Finset α) (g : α → M) :
    ∑ p ∈ s.offDiag, g p.1 = (s.card - 1 : ℕ) • ∑ i ∈ s, g i := by
  classical
  rw [sum_offDiag_eq_sum_prod_ite, Finset.sum_product, ← Finset.sum_nsmul]
  exact Finset.sum_congr rfl fun i hi => sum_ite_ne_self hi g

/-- **Second-component counting.** Over the off-diagonal ordered pairs of `s`, a function of the
second component sums to `|s| − 1` times its sum over `s`. -/
private lemma sum_offDiag_snd (s : Finset α) (g : α → M) :
    ∑ p ∈ s.offDiag, g p.2 = (s.card - 1 : ℕ) • ∑ i ∈ s, g i := by
  classical
  rw [sum_offDiag_eq_sum_prod_ite, Finset.sum_product, Finset.sum_comm, ← Finset.sum_nsmul]
  exact Finset.sum_congr rfl fun j hj => sum_ite_ne_self' hj g

end Counting

/-! ### The mixed difference and the eleven-point map -/

/-- **The mixed difference** `∂_{ij} f = f_{ij} − fᵢ − fⱼ + f₀` of the workspace vectors at the
four inputs `(z, {i,j})`, `(z, {i})`, `(z, {j})` and `(z, ∅)`. Symmetric in `i` and `j`. -/
noncomputable def fMix (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) : JVec (posDist n q C).Supp A :=
  fPair n q C {i, j} f - fOne n q C i f - fOne n q C j f + fZero n q C f

/-- **Symmetry of the mixed difference.** -/
theorem fMix_symm (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) : fMix n q C i j f = fMix n q C j i f := by
  unfold fMix
  rw [fPair_symm]
  module

/-- The workspace vector of `fZero` at `y` is `f(z, ∅)`. -/
private theorem wvec_fZero (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A)
    (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (fZero n q C f) y
      = (negDist n q).wvecAt f (setC n C ∅ y.1) := by
  rw [fZero, FinDist.wvec_ofWvec]

/-- The workspace vector of `fOne` at `y` is `f(z, {i})`. -/
private theorem wvec_fOne (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (fOne n q C i f) y
      = (negDist n q).wvecAt f (setC n C {i} y.1) := by
  rw [fOne, FinDist.wvec_ofWvec]

/-- The workspace vector of `fMix` at `y` is the mixed difference of the workspace vectors of
`f`. -/
theorem wvec_fMix (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (fMix n q C i j f) y
      = (negDist n q).wvecAt f (setC n C {i, j} y.1)
        - (negDist n q).wvecAt f (setC n C {i} y.1)
        - (negDist n q).wvecAt f (setC n C {j} y.1)
        + (negDist n q).wvecAt f (setC n C ∅ y.1) := by
  rw [fMix, FinDist.wvec_add, FinDist.wvec_sub, FinDist.wvec_sub, wvec_fPair, wvec_fOne,
    wvec_fOne, wvec_fZero]

/-- **The eleven-point map** `T_C : X → Y_C`: the entry at `(y, x)` is `√μ_C(y)/√μ(x)` times
`3` on the empty input `(z, ∅)`, `−2` summed over the singleton inputs `(z, {i})`, and `1/2` on
each ordered pair `(i, j)` of distinct edges (so each unordered pair receives weight `1`). -/
noncomputable def elevenMap (C : Rect (Fin n) (Fin n)) :
    Matrix (posDist n q C).Supp (negDist n q).Supp ℂ :=
  fun y x =>
    ((Real.sqrt ((posDist n q C).mass y) / Real.sqrt ((negDist n q).mass x) : ℝ) : ℂ) *
      (3 * (if x.1 = setC n C ∅ y.1 then 1 else 0)
        - 2 * ∑ i ∈ C.edges, (if x.1 = setC n C {i} y.1 then 1 else 0)
        + (1 / 2) * ∑ p ∈ C.edges.offDiag,
            (if x.1 = setC n C {p.1, p.2} y.1 then 1 else 0))

/-- **The workspace-vector identity of the eleven-point map.** At `y = (z, C)`, the workspace
vector of `T_C f` is `3 f(z, ∅) − 2 ∑_{i∈C} f(z, {i}) + (1/2) ∑_{(i,j)} f(z, {i,j})`. -/
theorem wvec_elevenMap_mul (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A)
    (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (elevenMap n q C * f) y
      = (3 : ℂ) • (negDist n q).wvecAt f (setC n C ∅ y.1)
        - (2 : ℂ) • ∑ i ∈ C.edges, (negDist n q).wvecAt f (setC n C {i} y.1)
        + (1 / 2 : ℂ) • ∑ p ∈ C.edges.offDiag,
            (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1) := by
  have hν : (Real.sqrt ((posDist n q C).mass y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr y.2).ne'
  funext a
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    ← FinDist.sum_ite_mul_wvec]
  rw [Finset.mul_sum (s := (Finset.univ : Finset (negDist n q).Supp)),
    Finset.sum_comm (s := C.edges) (t := (Finset.univ : Finset (negDist n q).Supp)),
    Finset.mul_sum (s := (Finset.univ : Finset (negDist n q).Supp)),
    Finset.sum_comm (s := C.edges.offDiag) (t := (Finset.univ : Finset (negDist n q).Supp)),
    Finset.mul_sum (s := (Finset.univ : Finset (negDist n q).Supp)),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp only [FinDist.wvec, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
  rw [Finset.mul_sum (s := (Finset.univ : Finset (negDist n q).Supp))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hμ : (Real.sqrt ((negDist n q).mass x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
  simp only [elevenMap]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  push_cast
  field_simp

/-- The edge set of a rectangle has four elements, so each edge pairs with three others. -/
private lemma card_edges_sub_one (C : Rect (Fin n) (Fin n)) : C.edges.card - 1 = 3 := by
  rw [Rect.card_edges]

/-- Counting, first component, in the singleton-layer form used by `elevenMap_mul_eq`. -/
private lemma sum_offDiag_fst_wvecAt (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    ∑ p ∈ C.edges.offDiag, (negDist n q).wvecAt f (setC n C {p.1} y.1)
      = (3 : ℕ) • ∑ i ∈ C.edges, (negDist n q).wvecAt f (setC n C {i} y.1) := by
  have h := sum_offDiag_fst C.edges (fun i => (negDist n q).wvecAt f (setC n C {i} y.1))
  rw [card_edges_sub_one] at h
  exact h

/-- Counting, second component, in the singleton-layer form used by `elevenMap_mul_eq`. -/
private lemma sum_offDiag_snd_wvecAt (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    ∑ p ∈ C.edges.offDiag, (negDist n q).wvecAt f (setC n C {p.2} y.1)
      = (3 : ℕ) • ∑ i ∈ C.edges, (negDist n q).wvecAt f (setC n C {i} y.1) := by
  have h := sum_offDiag_snd C.edges (fun i => (negDist n q).wvecAt f (setC n C {i} y.1))
  rw [card_edges_sub_one] at h
  exact h

/-- Counting for a constant summand: the empty layer appears twelve times over the ordered
pairs. -/
private lemma sum_offDiag_const_wvecAt (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    ∑ _p ∈ C.edges.offDiag, (negDist n q).wvecAt f (setC n C ∅ y.1)
      = (3 : ℕ) • ∑ _i ∈ C.edges, (negDist n q).wvecAt f (setC n C ∅ y.1) := by
  have h := sum_offDiag_fst C.edges (fun _i => (negDist n q).wvecAt f (setC n C ∅ y.1))
  rw [card_edges_sub_one] at h
  exact h

/-- `T_C f = f₀ + ∑_{i∈C} (fᵢ − f₀) + (1/2) ∑_{ordered pairs} ∂_{ij} f`, the difference
decomposition of the eleven-point map. -/
theorem elevenMap_mul_eq (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    elevenMap n q C * f = fZero n q C f
      + ∑ i ∈ C.edges, (fOne n q C i f - fZero n q C f)
      + (1 / 2 : ℂ) • ∑ p ∈ C.edges.offDiag, fMix n q C p.1 p.2 f := by
  refine FinDist.eq_of_wvec (posDist n q C) fun y => ?_
  rw [wvec_elevenMap_mul, FinDist.wvec_add, FinDist.wvec_add, FinDist.wvec_sum,
    FinDist.wvec_smul, FinDist.wvec_sum]
  simp only [FinDist.wvec_sub, wvec_fZero, wvec_fOne, wvec_fMix]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sum_offDiag_fst_wvecAt n q C f y, sum_offDiag_snd_wvecAt n q C f y,
    sum_offDiag_const_wvecAt n q C f y, Finset.sum_const, Rect.card_edges]
  module

/-- A doubleton of two distinct edges of `C` is an unordered pair in `powersetCard 2`. -/
private lemma mem_powersetCard_doubleton {C : Rect (Fin n) (Fin n)} {i j : Fin n × Fin n}
    (hi : i ∈ C.edges) (hj : j ∈ C.edges) (hij : i ≠ j) :
    {i, j} ∈ C.edges.powersetCard 2 := by
  refine (mem_powersetCard_two_iff n).mpr ⟨?_, ?_⟩
  · exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  · rw [Finset.card_insert_of_notMem (fun h => hij (Finset.mem_singleton.mp h)),
      Finset.card_singleton]

/-- **Positivity for the pair inputs indexed by ordered pairs.** -/
private lemma mass_pos_negDist_setC_pair_offDiag {C : Rect (Fin n) (Fin n)}
    {y : Fin n × Fin n → Bool} (hy : UniqueRect n C y)
    {p : (Fin n × Fin n) × (Fin n × Fin n)} (hp : p ∈ C.edges.offDiag) :
    0 < (negDist n q).mass (setC n C {p.1, p.2} y) := by
  have h := Finset.mem_offDiag.mp hp
  exact mass_pos_negDist_setC_pair n q hy
    (mem_powersetCard_doubleton n h.1 h.2.1 h.2.2)

/-- Twelve ordered pairs of distinct edges: the constant summand over `C.edges.offDiag`. -/
private lemma sum_const_offDiag_edges (C : Rect (Fin n) (Fin n)) :
    ∑ _p ∈ C.edges.offDiag, (1 : ℂ) = 12 := by
  have h : ∑ _p ∈ C.edges.offDiag, (1 : ℂ)
      = (C.edges.card - 1 : ℕ) • ∑ _i ∈ C.edges, (1 : ℂ) :=
    sum_offDiag_fst C.edges (fun _i => (1 : ℂ))
  rw [h, card_edges_sub_one, Finset.sum_const, Rect.card_edges]
  norm_num

/-- **Constant preservation**: `T_C |μ⟩ = |μ_C⟩` (the row sums of `elevenMap` are
`3 − 2·4 + (1/2)·12 = 1`). -/
theorem elevenMap_mulVec_ket (C : Rect (Fin n) (Fin n)) :
    elevenMap n q C *ᵥ (negDist n q).ket = (posDist n q C).ket := by
  funext y
  have hy := uniq n q y
  have hcoef : ∀ x : (negDist n q).Supp,
      elevenMap n q C y x * (negDist n q).ket x
        = ((Real.sqrt ((posDist n q C).mass y) : ℝ) : ℂ) *
          (3 * (if x.1 = setC n C ∅ y.1 then 1 else 0)
            - 2 * ∑ i ∈ C.edges, (if x.1 = setC n C {i} y.1 then 1 else 0)
            + (1 / 2) * ∑ p ∈ C.edges.offDiag,
                (if x.1 = setC n C {p.1, p.2} y.1 then 1 else 0)) := by
    intro x
    have hμ : (Real.sqrt ((negDist n q).mass x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
    simp only [elevenMap, FinDist.ket]
    push_cast
    field_simp
  simp only [Matrix.mulVec, dotProduct, hcoef]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm (s := (Finset.univ : Finset (negDist n q).Supp)) (t := C.edges),
    Finset.sum_comm (s := (Finset.univ : Finset (negDist n q).Supp)) (t := C.edges.offDiag),
    Finset.sum_congr rfl fun i hi => FinDist.sum_ite_eq_one (negDist n q)
      (mass_pos_negDist_setC n q C hy (singleton_ssubset_edges n C hi)),
    FinDist.sum_ite_eq_one (negDist n q)
      (mass_pos_negDist_setC n q C hy (empty_ssubset_edges n C)),
    Finset.sum_congr rfl fun p hp => FinDist.sum_ite_eq_one (negDist n q)
      (mass_pos_negDist_setC_pair_offDiag n q hy hp),
    sum_const_offDiag_edges, Finset.sum_const, Rect.card_edges, FinDist.ket]
  norm_num

/-- **Phase discrepancy, `e ∉ C`**: all eleven inputs agree with `z` at `e`, so
`Q⁺ₑT_C = T_CQₑ` and the local query discrepancy vanishes. -/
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
  · have h1 : ∀ i ∈ C.edges, x.1 ≠ setC n C {i} y.1 := fun i _ hx =>
      h (by rw [hx, setC_of_not_mem n he])
    have h2 : x.1 ≠ setC n C ∅ y.1 := fun hx => h (by rw [hx, setC_of_not_mem n he])
    have h3 : ∀ p ∈ C.edges.offDiag, x.1 ≠ setC n C {p.1, p.2} y.1 := fun p _ hx =>
      h (by rw [hx, setC_of_not_mem n he])
    have h0 : elevenMap n q C y x = 0 := by
      simp only [elevenMap]
      rw [Finset.sum_eq_zero fun i hi => ite_eq_right (h1 i hi),
        Finset.sum_eq_zero fun p hp => ite_eq_right (h3 p hp), ite_eq_right h2]
      ring
    rw [h0]
    ring

/-- **The phase difference.** For an edge `e` of `C`, the query discrepancy of the eleven-point
map is minus the sum of the mixed differences over the ordered pairs of the remaining three
edges: `(Q⁺ₑT_C − T_CQₑ) f = −∑_{(i,j)} ∂_{ij} f`. On a pair avoiding `e` the two phase signs
agree, so the `f`-layer and the phase-layer summands add to `2 f_{ij}`; on a pair touching `e`
they cancel. -/
theorem phaseComm_elevenMap_mul_of_mem (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∈ C.edges) (f : JVec (negDist n q).Supp A) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C) e * f
      = (-1 : ℂ) • ∑ p ∈ (C.edges.erase e).offDiag, fMix n q C p.1 p.2 f := by
  have hcard : (C.edges.erase e).card = 3 := by
    rw [Finset.card_erase_of_mem he, Rect.card_edges]
  refine FinDist.eq_of_wvec (posDist n q C) fun y => ?_
  have hye : y.1 e = true := present_of_uniqueRect n (uniq n q y) e he
  rw [phaseComm, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, FinDist.wvec_sub,
    FinDist.wvec_readPhase_mul, wvec_elevenMap_mul, wvec_elevenMap_mul, FinDist.wvec_smul,
    FinDist.wvec_sum]
  simp only [FinDist.wvecAt_readPhase_mul, wvec_fMix, hye, setC_of_mem n he]
  rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _ _ he]
  -- the three remaining singletons all carry phase `+1`
  have hsingle : ∑ x ∈ C.edges.erase e,
      (if decide (e ∈ ({x} : Finset (Fin n × Fin n))) = true then (-1 : ℂ) else 1)
        • (negDist n q).wvecAt f (setC n C {x} y.1)
      = ∑ x ∈ C.edges.erase e, (negDist n q).wvecAt f (setC n C {x} y.1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ite_eq_right (by
      rw [decide_eq_true_eq, Finset.mem_singleton]
      exact fun h => Finset.ne_of_mem_erase hx h.symm), one_smul]
  -- on the pair layer, `f + phase-sign • f` is `2 f` on the pairs avoiding `e` and `0` else
  have hpairs : ∑ p ∈ C.edges.offDiag,
        ((if decide (e ∈ ({p.1, p.2} : Finset (Fin n × Fin n))) = true then (-1 : ℂ) else 1)
            • (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
          + (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1))
      = ∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
        + ∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1) := by
    have hfil : C.edges.offDiag.filter (fun p => p.1 ≠ e ∧ p.2 ≠ e)
        = (C.edges.erase e).offDiag := by
      ext p
      simp [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_erase, and_comm, and_assoc,
        and_left_comm]
    have hpp : ∀ p ∈ C.edges.offDiag,
        ((if decide (e ∈ ({p.1, p.2} : Finset (Fin n × Fin n))) = true then (-1 : ℂ) else 1)
            • (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
          + (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1))
        = if p.1 ≠ e ∧ p.2 ≠ e then
            ((negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
              + (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1))
          else 0 := by
      intro p _
      by_cases hc : p.1 ≠ e ∧ p.2 ≠ e
      · rw [ite_eq_left hc, ite_eq_right (by
          simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
          exact fun h => h.elim (fun h' => hc.1 h'.symm) (fun h' => hc.2 h'.symm))]
        module
      · rw [ite_eq_right hc]
        have hor : p.1 = e ∨ p.2 = e := by
          by_contra h
          exact hc ⟨fun hpe => h (Or.inl hpe), fun hpe => h (Or.inr hpe)⟩
        have hmem : decide (e ∈ ({p.1, p.2} : Finset (Fin n × Fin n))) = true := by
          simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
          rcases hor with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        rw [ite_eq_left hmem]
        module
    calc ∑ p ∈ C.edges.offDiag,
          ((if decide (e ∈ ({p.1, p.2} : Finset (Fin n × Fin n))) = true then (-1 : ℂ) else 1)
              • (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
            + (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1))
        = ∑ p ∈ C.edges.offDiag,
            if p.1 ≠ e ∧ p.2 ≠ e then
              ((negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
                + (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1))
            else 0 :=
          Finset.sum_congr rfl hpp
      _ = ∑ p ∈ C.edges.offDiag.filter (fun p => p.1 ≠ e ∧ p.2 ≠ e),
            ((negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
              + (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)) := by
          rw [Finset.sum_filter]
      _ = ∑ p ∈ (C.edges.erase e).offDiag,
            ((negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
              + (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)) := by rw [hfil]
      _ = ∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
          + ∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1) :=
          Finset.sum_add_distrib
  have hpairs' : (∑ p ∈ C.edges.offDiag,
        (if decide (e ∈ ({p.1, p.2} : Finset (Fin n × Fin n))) = true then (-1 : ℂ) else 1)
          • (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1))
      + ∑ p ∈ C.edges.offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
      = ∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
        + ∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1) := by
    rw [← Finset.sum_add_distrib]
    exact hpairs
  have h4 : ∑ p ∈ C.edges.offDiag,
      (if decide (e ∈ ({p.1, p.2} : Finset (Fin n × Fin n))) = true then (-1 : ℂ) else 1)
        • (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
      = (∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1)
          + ∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1))
        - ∑ p ∈ C.edges.offDiag, (negDist n q).wvecAt f (setC n C {p.1, p.2} y.1) :=
    eq_sub_of_add_eq hpairs'
  have hf1 : ∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.1} y.1)
      = (2 : ℕ) • ∑ i ∈ C.edges.erase e, (negDist n q).wvecAt f (setC n C {i} y.1) := by
    have h := sum_offDiag_fst (C.edges.erase e)
      (fun i => (negDist n q).wvecAt f (setC n C {i} y.1))
    rw [hcard] at h
    simp only [Nat.reduceSub] at h
    exact h
  have hf2 : ∑ p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C {p.2} y.1)
      = (2 : ℕ) • ∑ i ∈ C.edges.erase e, (negDist n q).wvecAt f (setC n C {i} y.1) := by
    have h := sum_offDiag_snd (C.edges.erase e)
      (fun i => (negDist n q).wvecAt f (setC n C {i} y.1))
    rw [hcard] at h
    simp only [Nat.reduceSub] at h
    exact h
  have hcardK : (C.edges.erase e).offDiag.card = 6 := by
    rw [Finset.offDiag_card, hcard]
  have hc6 : ∑ _p ∈ (C.edges.erase e).offDiag, (negDist n q).wvecAt f (setC n C ∅ y.1)
      = (6 : ℕ) • (negDist n q).wvecAt f (setC n C ∅ y.1) := by
    rw [Finset.sum_const, hcardK]
  rw [hsingle, h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hf1, hf2, hc6]
  simp only [Finset.mem_singleton_self, decide_true, Finset.notMem_empty, decide_false,
    Bool.false_eq_true, ↓reduceIte, one_smul]
  module

/-- **Lemma (c), conditional-variance form.** The eleven-point map satisfies
`‖T_C f‖² ≤ 13 (5 (r_C ‖f‖² + (r_C / p) ∑_{i ∈ C} ‖Dᵢ f‖²)`
`+ (1/4) (r_C / p²) ∑_{(i,j)} ‖Dⱼ (Dᵢ f)‖²)`.
The difference decomposition `elevenMap_mul_eq` splits `T_C f` into the affine part (one plus
four vectors, Cauchy–Schwarz factor `5`) and twelve half-weighted mixed differences
(Cauchy–Schwarz factor `12 + 1 = 13`), bounded by `jNormSq_fZero_le`,
`jNormSq_fOne_sub_fZero_le` and `jNormSq_fPair_sub_le` respectively. -/
theorem jNormSq_elevenMap_mul_le (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    jNormSq (elevenMap n q C * f)
      ≤ 13 * (5 * (rC n q C * jNormSq f
            + rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f))
          + 1 / 4 * (rC n q C / q.p ^ 2 * ∑ p ∈ C.edges.offDiag,
              jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * f)))) := by
  rw [elevenMap_mul_eq, Finset.smul_sum]
  have hcardOD : (C.edges.offDiag.card : ℝ) + 1 = 13 := by
    rw [Finset.offDiag_card, Rect.card_edges]
    norm_num
  have key := jNormSq_add_finsetSum_le (fZero n q C f
      + ∑ i ∈ C.edges, (fOne n q C i f - fZero n q C f)) C.edges.offDiag
    (fun p => (1 / 2 : ℂ) • fMix n q C p.1 p.2 f)
  rw [hcardOD] at key
  have hinner := jNormSq_add_finsetSum_le (fZero n q C f) C.edges
    (fun i => fOne n q C i f - fZero n q C f)
  rw [Rect.card_edges] at hinner
  have h0 := jNormSq_fZero_le n q C f
  have h1 : ∑ i ∈ C.edges, jNormSq (fOne n q C i f - fZero n q C f)
      ≤ rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => jNormSq_fOne_sub_fZero_le n q C hi f
  have hmix : ∑ p ∈ C.edges.offDiag, jNormSq ((1 / 2 : ℂ) • fMix n q C p.1 p.2 f)
      ≤ 1 / 4 * (rC n q C / q.p ^ 2 * ∑ p ∈ C.edges.offDiag,
          jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * f))) := by
    have hq : Complex.normSq ((1 / 2 : ℂ)) = 1 / 4 := by norm_num [Complex.normSq_apply]
    have hsmul : ∀ p ∈ C.edges.offDiag, jNormSq ((1 / 2 : ℂ) • fMix n q C p.1 p.2 f)
        = 1 / 4 * jNormSq (fMix n q C p.1 p.2 f) := by
      intro p _
      rw [jNormSq_smul, hq]
    rw [Finset.sum_congr rfl hsmul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have h := Finset.mem_offDiag.mp hp
    exact jNormSq_fPair_sub_le n q C h.1 h.2.1 h.2.2 f
  refine key.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [show (((4 : ℕ) : ℝ) + 1) = (5 : ℝ) by norm_num] at hinner
  have e1 : 5 * (jNormSq (fZero n q C f)
        + ∑ i ∈ C.edges, jNormSq (fOne n q C i f - fZero n q C f))
      ≤ 5 * (rC n q C * jNormSq f
        + rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f)) :=
    mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by norm_num)
  exact add_le_add (hinner.trans e1) hmix

/-- **Lemma (d), phase term.** The query-discrepancy part of the eleven-point map satisfies
`‖(Q⁺ₑT_C − T_CQₑ) f‖² ≤ 6 (r_C / p²) ∑_{(i,j)} ‖Dⱼ (Dᵢ f)‖²` over the ordered pairs of the
three edges other than `e`. After `phaseComm_elevenMap_mul_of_mem` the vector is a sum of six
mixed differences (`jNormSq_finsetSum_le`, Cauchy–Schwarz factor `6`), each bounded by
`jNormSq_fPair_sub_le`. -/
theorem jNormSq_phaseComm_elevenMap_mul_le (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∈ C.edges) (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C) e * f)
      ≤ 6 * (rC n q C / q.p ^ 2) * ∑ p ∈ (C.edges.erase e).offDiag,
          jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * f)) := by
  have hcard : (C.edges.erase e).card = 3 := by
    rw [Finset.card_erase_of_mem he, Rect.card_edges]
  have hcardOD : (C.edges.erase e).offDiag.card = 6 := by
    rw [Finset.offDiag_card, hcard]
  rw [phaseComm_elevenMap_mul_of_mem n q C he f, jNormSq_smul]
  have h1 := jNormSq_finsetSum_le (C.edges.erase e).offDiag
    fun p => fMix n q C p.1 p.2 f
  rw [hcardOD] at h1
  have h2 : ∑ p ∈ (C.edges.erase e).offDiag, jNormSq (fMix n q C p.1 p.2 f)
      ≤ rC n q C / q.p ^ 2 * ∑ p ∈ (C.edges.erase e).offDiag,
          jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * f)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have h := Finset.mem_offDiag.mp hp
    exact jNormSq_fPair_sub_le n q C (Finset.mem_of_mem_erase h.1)
      (Finset.mem_of_mem_erase h.2.1) h.2.2 f
  have h4 : Complex.normSq (-1 : ℂ) = 1 := by norm_num [Complex.normSq_apply]
  rw [h4]
  calc 1 * jNormSq (∑ p ∈ (C.edges.erase e).offDiag, fMix n q C p.1 p.2 f)
      ≤ 1 * (6 * (rC n q C / q.p ^ 2 * ∑ p ∈ (C.edges.erase e).offDiag,
          jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * f)))) := by
        push_cast at h1
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

end QuantumQueryProblems.FourCycle.Improved
