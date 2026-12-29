# Interface digest (supervisor-generated; signatures only)

## four-cycle/QuantumQueryProblems/FourCycle/Improved/PairMap.lean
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
private lemma empty_ssubset_edges (C : Rect (Fin n) (Fin n)) :
    (∅ : Finset (Fin n × Fin n)) ⊂ C.edges :=
  Finset.empty_ssubset.mpr (Finset.card_pos.mp (by rw [Rect.card_edges]; norm_num))

private lemma sum_ite_ne_self {s : Finset α} {i : α} (hi : i ∈ s) (g : α → M) :
    ∑ j ∈ s, (if i = j then (0 : M) else g i) = ((s.card - 1 : ℕ) • g i) := by
  classical
  have hE : ∀ j ∈ s.erase i, (if i = j then (0 : M) else g i) = g i := fun j hj => by
private lemma sum_ite_ne_self' {s : Finset α} {i : α} (hi : i ∈ s) (g : α → M) :
    ∑ j ∈ s, (if j = i then (0 : M) else g i) = ((s.card - 1 : ℕ) • g i) := by
  classical
  have hE : ∀ j ∈ s.erase i, (if j = i then (0 : M) else g i) = g i := fun j hj => by
private lemma sum_offDiag_eq_sum_prod_ite (s : Finset α) (F : α × α → M) :
    ∑ p ∈ s.offDiag, F p = ∑ p ∈ s ×ˢ s, (if p.1 = p.2 then (0 : M) else F p) := by
  classical
  have hdiag : ∑ p ∈ s.diag, (if p.1 = p.2 then (0 : M) else F p) = 0 :=
private lemma sum_offDiag_fst (s : Finset α) (g : α → M) :
    ∑ p ∈ s.offDiag, g p.1 = (s.card - 1 : ℕ) • ∑ i ∈ s, g i := by
  classical
  rw [sum_offDiag_eq_sum_prod_ite, Finset.sum_product, ← Finset.sum_nsmul]
private lemma sum_offDiag_snd (s : Finset α) (g : α → M) :
    ∑ p ∈ s.offDiag, g p.2 = (s.card - 1 : ℕ) • ∑ i ∈ s, g i := by
  classical
  rw [sum_offDiag_eq_sum_prod_ite, Finset.sum_product, Finset.sum_comm, ← Finset.sum_nsmul]
theorem fMix_symm (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) : fMix n q C i j f = fMix n q C j i f := by
  unfold fMix
  rw [fPair_symm]
private theorem wvec_fZero (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A)
    (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (fZero n q C f) y
      = (negDist n q).wvecAt f (setC n C ∅ y.1) := by
private theorem wvec_fOne (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (fOne n q C i f) y
      = (negDist n q).wvecAt f (setC n C {i} y.1) := by
theorem wvec_fMix (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (fMix n q C i j f) y
      = (negDist n q).wvecAt f (setC n C {i, j} y.1)
theorem wvec_elevenMap_mul (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A)
    (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (elevenMap n q C * f) y
      = (3 : ℂ) • (negDist n q).wvecAt f (setC n C ∅ y.1)
private lemma card_edges_sub_one (C : Rect (Fin n) (Fin n)) : C.edges.card - 1 = 3 := by
  rw [Rect.card_edges]

/-- Counting, first component, in the singleton-layer form used by `elevenMap_mul_eq`. -/
private lemma sum_offDiag_fst_wvecAt (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    ∑ p ∈ C.edges.offDiag, (negDist n q).wvecAt f (setC n C {p.1} y.1)
      = (3 : ℕ) • ∑ i ∈ C.edges, (negDist n q).wvecAt f (setC n C {i} y.1) := by
private lemma sum_offDiag_snd_wvecAt (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    ∑ p ∈ C.edges.offDiag, (negDist n q).wvecAt f (setC n C {p.2} y.1)
      = (3 : ℕ) • ∑ i ∈ C.edges, (negDist n q).wvecAt f (setC n C {i} y.1) := by
private lemma sum_offDiag_const_wvecAt (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) (y : (posDist n q C).Supp) :
    ∑ _p ∈ C.edges.offDiag, (negDist n q).wvecAt f (setC n C ∅ y.1)
      = (3 : ℕ) • ∑ _i ∈ C.edges, (negDist n q).wvecAt f (setC n C ∅ y.1) := by

## four-cycle/QuantumQueryProblems/FourCycle/Improved/TwoStar.lean
private lemma jInner_sub_right' (f g h : JVec ι A) :
    jInner f (g - h) = jInner f g - jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_sub, Matrix.trace_sub]

private lemma jInner_sub_left' (f g h : JVec ι A) :
    jInner (f - g) h = jInner f h - jInner g h := by
  simp only [jInner_eq_trace, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

private lemma jInner_conj_swap (f g : JVec ι A) : jInner g f = star (jInner f g) := by
  rw [jInner_eq_trace, jInner_eq_trace, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma re_star (z : ℂ) : (star z).re = z.re := by
  rw [Complex.star_def, Complex.conj_re]

/-- `jInner` reverses sign in the second argument. -/
private lemma jInner_neg_right' (f g : JVec ι A) :
    jInner f (-g) = -(jInner f g) := by
  simp only [jInner_eq_trace, Matrix.mul_neg, Matrix.trace_neg]

private lemma jNormSq_neg (f : JVec ι A) : jNormSq (-f) = jNormSq f := by
  have h : -f = (-1 : ℂ) • f := by simp
  rw [h, jNormSq_smul]
  simp
private lemma jNormSq_sub_eq (f g : JVec ι A) :
    jNormSq (f - g) = jNormSq f + jNormSq g - 2 * (jInner f g).re := by
  have e : jInner (f - g) (f - g)
      = jInner f f - jInner f g - jInner g f + jInner g g := by
private lemma jNormSq_add_eq (f g : JVec ι A) :
    jNormSq (f + g) = jNormSq f + jNormSq g + 2 * (jInner f g).re := by
  have h := jNormSq_sub_eq f (-g)
  rw [sub_neg_eq_add, jNormSq_neg, jInner_neg_right', Complex.neg_re] at h
private lemma re_jInner_le_half (f g : JVec ι A) :
    (jInner f g).re ≤ (jNormSq f + jNormSq g) / 2 := by
  have h := jNormSq_nonneg (f - g)
  rw [jNormSq_sub_eq] at h
private lemma jInner_smul_smul_inv (a : ℝ) (ha : a ≠ 0) (f g : JVec ι A) :
    jInner (((a : ℝ) : ℂ) • f) (((a⁻¹ : ℝ) : ℂ) • g) = jInner f g := by
  classical
  unfold jInner
private lemma re_jInner_le_sq {a : ℝ} (ha : 0 < a) (f g : JVec ι A) :
    (jInner f g).re ≤ a ^ 2 / 2 * jNormSq f + 1 / (2 * a ^ 2) * jNormSq g := by
  have h1 : jInner f g = jInner (((a : ℝ) : ℂ) • f) (((a⁻¹ : ℝ) : ℂ) • g) :=
    (jInner_smul_smul_inv a ha.ne' f g).symm
private lemma jNormSq_add_le_two (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h := re_jInner_le_half f g
  rw [jNormSq_add_eq]
private lemma jInner_neg_left' (f g : JVec ι A) :
    jInner (-f) g = -(jInner f g) := by
  simp only [jInner_eq_trace, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg]

private lemma jInner_smul_right'' (c : ℂ) (f g : JVec ι A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma re_ofReal_mul' (r : ℝ) (z : ℂ) : (((r : ℝ) : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Young's inequality with absolute value** for the joint inner product. -/
private lemma abs_re_jInner_le_sq {a : ℝ} (ha : 0 < a) (f g : JVec ι A) :
    |(jInner f g).re| ≤ a ^ 2 / 2 * jNormSq f + 1 / (2 * a ^ 2) * jNormSq g := by
  have h1 := re_jInner_le_sq (a := a) ha f g
  have h2 := re_jInner_le_sq (a := a) ha (-f) g
private lemma re_jInner_le_mul {m : ℝ} (hm : 0 < m) (f g : JVec ι A) :
    (jInner f g).re ≤ m / 2 * jNormSq f + 1 / (2 * m) * jNormSq g := by
  have h := re_jInner_le_sq (a := Real.sqrt m) (Real.sqrt_pos.mpr hm) f g
  rw [Real.sq_sqrt hm.le] at h
private lemma abs_re_jInner_le_mul {m : ℝ} (hm : 0 < m) (f g : JVec ι A) :
    |(jInner f g).re| ≤ m / 2 * jNormSq f + 1 / (2 * m) * jNormSq g := by
  have h1 := re_jInner_le_mul hm f g
  have h2 := re_jInner_le_mul hm (-f) g
private lemma jNormSq_sub_le_two (f g : JVec ι A) :
    jNormSq (f - g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h := jNormSq_add_le_two f (-g)
  rw [← sub_eq_add_neg, jNormSq_neg] at h
private lemma jNormSq_varOp_mul_resolvent_le (μ : CondBern ι) (lam lam' : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i) {lmax lmax' : ℝ}
    (hlmax : ∑ i, lam i ≤ lmax) (hlmax' : ∑ i, lam' i ≤ lmax')
    (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ} (hb0 : 0 ≤ b)

## four-cycle/QuantumQueryProblems/FourCycle/Improved/ResolventSums.lean
private lemma jInner_add_right' (f g h : JVec ι A) :
    jInner f (g + h) = jInner f g + jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_add, Matrix.trace_add]

private lemma jInner_sub_right' (f g h : JVec ι A) :
    jInner f (g - h) = jInner f g - jInner f h := by
  simp only [jInner_eq_trace, Matrix.mul_sub, Matrix.trace_sub]

private lemma jInner_smul_right' (c : ℂ) (f g : JVec ι A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma jInner_sum_right' {X κ : Type} [Fintype X] [DecidableEq X] [Fintype κ]
    (f : JVec X A) (h : κ → JVec X A) :
    jInner f (∑ i, h i) = ∑ i, jInner f (h i) := by
  simp only [jInner_eq_trace, Matrix.mul_sum, Matrix.trace_sum]
private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Left multiplication by `varOp w` expands into a weighted sum. -/
private lemma varOp_mul_vec (ρ : FinDist (ι → Bool)) (w : ι → ℝ) (f : JVec ρ.Supp A) :
    ρ.varOp w * f = ∑ i, ((w i : ℝ) : ℂ) • (ρ.condDiff i * f) := by
  unfold FinDist.varOp
  rw [Matrix.sum_mul]
private lemma re_jInner_varOp_mul (ρ : FinDist (ι → Bool)) (lam : ι → ℝ) (f g : JVec ρ.Supp A) :
    (jInner f (ρ.varOp lam * g)).re = ∑ i, lam i * (jInner f (ρ.condDiff i * g)).re := by
  rw [varOp_mul_vec, jInner_sum_right']
  simp only [jInner_smul_right']
private lemma jInner_sub_left' (f g h : JVec ι A) :
    jInner (f - g) h = jInner f h - jInner g h := by
  simp only [jInner_eq_trace, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

private lemma jInner_conj_swap (f g : JVec ι A) : jInner g f = star (jInner f g) := by
  rw [jInner_eq_trace, jInner_eq_trace, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma re_star (z : ℂ) : (star z).re = z.re := by
  rw [Complex.star_def, Complex.conj_re]

/-- `jInner` reverses sign in the second argument. -/
private lemma jInner_neg_right' (f g : JVec ι A) :
    jInner f (-g) = -(jInner f g) := by
  simp only [jInner_eq_trace, Matrix.mul_neg, Matrix.trace_neg]

private lemma jNormSq_neg (f : JVec ι A) : jNormSq (-f) = jNormSq f := by
  have h : -f = (-1 : ℂ) • f := by simp
  rw [h, jNormSq_smul]
  simp
private lemma jNormSq_sub_eq (f g : JVec ι A) :
    jNormSq (f - g) = jNormSq f + jNormSq g - 2 * (jInner f g).re := by
  have e : jInner (f - g) (f - g)
      = jInner f f - jInner f g - jInner g f + jInner g g := by
private lemma re_jInner_le_half (f g : JVec ι A) :
    (jInner f g).re ≤ (jNormSq f + jNormSq g) / 2 := by
  have h := jNormSq_nonneg (f - g)
  rw [jNormSq_sub_eq] at h
private lemma jNormSq_add_le_two (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h := re_jInner_le_half f g
  have e : jNormSq (f + g) = jNormSq f + jNormSq g + 2 * (jInner f g).re := by
private lemma resolvent_condDiff_add (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {R : ℝ} (hR : 0 < R) (i : ι) :
    resolvent R (μ.dist.varOp w) * μ.dist.condDiff i
      = μ.dist.condDiff i * resolvent R (μ.dist.varOp w)
private lemma resolvent_condDiff_mul_eq (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {R : ℝ} (hR : 0 < R) (i : ι) (g : JVec μ.dist.Supp A) :
    resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * g)
      = μ.dist.condDiff i * (resolvent R (μ.dist.varOp w) * g)
private lemma jInner_condDiff_mul' (ρ : FinDist (ι → Bool)) (i : ι) (g u : JVec ρ.Supp A) :
    jInner (ρ.condDiff i * g) (ρ.condDiff i * u) = jInner g (ρ.condDiff i * u) := by
  rw [jInner_eq_trace, jInner_eq_trace, Matrix.conjTranspose_mul,
    (ρ.condDiff_isHermitian i).eq, Matrix.mul_assoc,
theorem sum_jNormSq_resolvent_condDiff_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {wmax : ℝ} (hW : ∑ j, w j ≤ wmax) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 → ∀ i,
theorem sum_re_jInner_condDiff_resolvent_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {wmax : ℝ} (hW : ∑ j, w j ≤ wmax) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 → ∀ i,

## four-cycle/QuantumQueryProblems/FourCycle/Improved/FamilySums.lean
private lemma probOf_mono' {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    {s t : Ω → Prop} [DecidablePred s] [DecidablePred t] (h : ∀ ω, s ω → t ω) :
    ρ.probOf s ≤ ρ.probOf t := by
  unfold FinDist.probOf
private lemma prob_filter_maxDegIn_le {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) :
    (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b := by
private lemma sum_weighted_interact_le {x : Fin n × Fin n → Bool} {D : ℕ}
    (hx : maxDegIn x ≤ D) {w : Fin n × Fin n → ℝ} (hw2 : ∀ j, w j ≤ 2)
    (i : Fin n × Fin n) :
    ∑ j ∈ univ.erase i, w j * (if (negCB n q).Interact i j x then 1 else 0)
private lemma sum_indicator_star (u : Vert n) :
    ∑ j, (if j ∈ star u then (1 : ℝ) else 0) = (n : ℝ) := by
  rw [sum_boole, filter_mem_eq_inter, univ_inter, card_star]

private lemma starOp_eq_varOp (w : Vert n) :
    starOp n q w
      = (negDist n q).varOp (fun k => if k ∈ star w then (1 : ℝ) else 0) := by
  have h : starOp n q w
private lemma indicator_star_le_hC {C : Rect (Fin n) (Fin n)} {u : Vert n}
    (hu : u ∈ rectVerts C) (j : Fin n × Fin n) :
    (if j ∈ star u then (1 : ℝ) else 0) ≤ hC C j := by
  rw [hC_eq]
private lemma lamTwo_nonneg_le_one (u v : Vert n) (k : Fin n × Fin n) :
    0 ≤ lamTwo u v k ∧ lamTwo u v k ≤ 1 := by
  unfold lamTwo
  split_ifs <;> simp
private lemma sum_lamTwo_le (u v : Vert n) :
    ∑ k, lamTwo u v k ≤ 2 * (n : ℝ) := by
  have hpt : ∀ k, lamTwo u v k
      ≤ (if k ∈ star u then (1 : ℝ) else 0) + (if k ∈ star v then (1 : ℝ) else 0) := by
private lemma lamTwo_le_hC {C : Rect (Fin n) (Fin n)} {u v : Vert n}
    (hu : u ∈ rectVerts C) (hv : v ∈ rectVerts C) (k : Fin n × Fin n) :
    lamTwo u v k ≤ hC C k := by
  obtain ⟨h0, h1⟩ := lamTwo_nonneg_le_one u v k
private lemma indicator_star_le_lamTwo (u v : Vert n) (k : Fin n × Fin n) :
    (if k ∈ star u then (1 : ℝ) else 0) ≤ lamTwo u v k := by
  unfold lamTwo
  by_cases huk : k ∈ star u
private lemma sum_weight_le_one_interact_le {x : Fin n × Fin n → Bool} {D : ℕ}
    (hx : maxDegIn x ≤ D) {w : Fin n × Fin n → ℝ} (hw1 : ∀ j, w j ≤ 1)
    (i : Fin n × Fin n) :
    ∑ j ∈ univ.erase i, w j * (if (negCB n q).Interact i j x then 1 else 0)
private lemma starOp_le_varOp_lamTwo (u v : Vert n) :
    starOp n q u ≤ (negDist n q).varOp (lamTwo u v) := by
  have hrest : ∀ k, 0 ≤ (if k ∈ star u then (0 : ℝ) else if k ∈ star v then 1 else 0) := by
    intro k
private lemma error_prefix_nonneg {b R : ℝ} (hb0 : 0 ≤ b) (hR : 1 ≤ R) :
    0 ≤ 2 * q.p * (2 * (n : ℝ)) * (4 * (n : ℝ)) * b * (R⁻¹) ^ 2 := by
  have hp : 0 ≤ q.p := q.pos.le
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
private lemma jNormSq_resolvent_split_le {ι A : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (μ : CondBern ι) (lam lam' wfull : ι → ℝ)
    (hsum : ∀ k, lam k + lam' k = wfull k)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i) {lmax lmax' : ℝ}
private lemma twoStar_rect_family {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
private lemma lamTwo_of_mem_star {u v : Vert n} {j : Fin n × Fin n} (hj : j ∈ star v) :
    lamTwo u v j = 1 := by
  unfold lamTwo
  rw [ite_eq_left (Or.inr hj)]
private lemma family_group_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
lemma sum_family_energy_le {b : ℝ}
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
private lemma sum_family_err_le {b R : ℝ} (hb0 : 0 ≤ b) (hR : 1 ≤ R)
    {B : Finset (Fin n × Fin n)} (hBcard : (B.card : ℝ) ≤ (n : ℝ))
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, (672 * q.p ^ 2 * (18 * ((dThr n q : ℝ) ^ 2) + 2 * (n : ℝ)) * (n : ℝ) ^ 2 * b
theorem sum_jNormSq_rectAvg_secondDiff_family_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)

## four-cycle/QuantumQueryProblems/FourCycle/Improved/QueryArray.lean
theorem queryErr_eq {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n)) (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    queryErr n q R C e f
      = ((hC C e / R : ℝ) : ℂ)
theorem queryErr_resolvent_eq {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    queryErr n q R C e f
      = rectAvg n q R C * (((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f) := by
theorem one_add_smul_rectOp_mul_queryErr {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (1 + ((R⁻¹ : ℝ) : ℂ) • rectOp n q C) * queryErr n q R C e f
      = ((R⁻¹ : ℝ) : ℂ) • querySource n q R C e f := by
theorem queryErr_eq_zero_of_hC_eq_zero {R : ℝ} (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) (h0 : hC C e = 0) :
    queryErr n q R C e f = 0 := by
  rw [queryErr_eq hR C e f, h0]
private lemma qNormSq_add_le_two'' (u v : A → ℂ) :
    qNormSq (u + v) ≤ 2 * qNormSq u + 2 * qNormSq v := by
  classical
  have h := sqrt_qNormSq_add_le u v
private lemma jNormSq_add_le_two'' (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
private lemma jNormSq_add_four_le {X : Type} [Fintype X] (a b c d : JVec X A) :
    jNormSq (a + b + c + d) ≤ 4 * jNormSq a + 4 * jNormSq b + 4 * jNormSq c
      + 4 * jNormSq d := by
  have h1 := jNormSq_add_le_two'' (a + b) (c + d)
private lemma condDiff_mul_eq {X : Type} [Fintype X] [DecidableEq X]
    (D M : Matrix X X ℂ) (g : JVec X A) :
    D * (M * g) = M * (D * g) + (D * M - M * D) * g := by
  have h : D * M = M * D + (D * M - M * D) := by noncomm_ring
theorem condDiff_condDiff_recordComm_eq (i j e : Fin n × Fin n)
    (g : JVec (negDist n q).Supp A) :
    (negDist n q).condDiff j * ((negDist n q).condDiff i
        * ((negDist n q).recordComm e * g))
theorem jNormSq_smul_recordComm_le {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (e : Fin n × Fin n)
    (g : JVec (negDist n q).Supp A) :
    jNormSq (((c : ℝ) : ℂ) • ((negDist n q).recordComm e * g))
      ≤ 16 * q.p * jNormSq g := by
theorem jNormSq_condDiff_smul_recordComm_le {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    {k e : Fin n × Fin n} (hke : k ≠ e) (g : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff k * (((c : ℝ) : ℂ) • ((negDist n q).recordComm e * g)))
      ≤ 32 * q.p * jNormSq ((negDist n q).condDiff k * g)
theorem jNormSq_condDiff_condDiff_smul_recordComm_le {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    {i j e : Fin n × Fin n} (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e)
    (g : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
theorem sum_jNormSq_querySource_family_le (e : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq (querySource n q R (C i j) e f)
      ≤ 16 * q.p * ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectSmooth n q R (C i j) f) := by
theorem sum_jNormSq_condDiff_querySource_first_family_le {e : Fin n × Fin n}
    (hie : ∀ i ∈ B, i ≠ e) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i,
        jNormSq ((negDist n q).condDiff i * querySource n q R (C i j) e f)
theorem sum_jNormSq_condDiff_querySource_second_family_le {e : Fin n × Fin n}
    (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i,
        jNormSq ((negDist n q).condDiff j * querySource n q R (C i j) e f)
theorem sum_jNormSq_condDiff_condDiff_querySource_family_le {e : Fin n × Fin n}
    (hij : ∀ i ∈ B, ∀ j ∈ S i, j ≠ i) (hie : ∀ i ∈ B, i ≠ e)
    (hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e) (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j

## four-cycle/QuantumQueryProblems/FourCycle/Improved/CommTwo.lean
private lemma isHermitian_diagonal_real {X : Type} [Fintype X] [DecidableEq X] (r : X → ℝ) :
    (Matrix.diagonal (fun x => (r x : ℂ)) : Matrix X X ℂ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext x y
theorem bitMul_isHermitian (μ : CondBern ι) (i : ι) : (bitMul μ i).IsHermitian :=
  isHermitian_diagonal_real (fun x : μ.dist.Supp => if x.1 i then (1 : ℝ) else 0)

/-- `Pᵢ` is hermitian. -/
theorem freeProj_isHermitian (μ : CondBern ι) (i : ι) : (freeProj μ i).IsHermitian :=
  isHermitian_diagonal_real (fun x : μ.dist.Supp => if μ.Free i x.1 then (1 : ℝ) else 0)

/-- `Zᵢ` is hermitian. -/
theorem zOp_isHermitian (μ : CondBern ι) (i : ι) : (zOp μ i).IsHermitian :=
  (μ.dist.condDiff_isHermitian i).sub (bitMul_isHermitian μ i)

/-! ### Fibre helpers (library privates reproved) -/
private lemma agreeOff_update' (i : ι) (x : ι → Bool) (b : Bool) :
    AgreeOff i x (Function.update x i b) := fun _ hk =>
  (Function.update_of_ne hk _ _).symm

private lemma eq_update_of_agreeOff' {i : ι} {x y : ι → Bool} (h : AgreeOff i x y) :
    y = Function.update x i (y i) := by
  funext k
  by_cases hk : k = i
private lemma update_eq_update_of_agreeOff' {i : ι} {x y : ι → Bool} (h : AgreeOff i x y)
    (b : Bool) : Function.update x i b = Function.update y i b := by
  funext k
  by_cases hk : k = i
private lemma zOp_apply (μ : CondBern ι) (i : ι) (x y : μ.dist.Supp) :
    zOp μ i x y = (if x = y then (1 : ℂ) - (if x.1 i then (1 : ℂ) else 0) else 0)
      - μ.dist.condExp i x y := by
  simp only [zOp, FinDist.condDiff, Matrix.sub_apply, Matrix.one_apply, bitMul,
theorem zOp_apply_of_not_free {μ : CondBern ι} {i : ι} {x : μ.dist.Supp}
    (hx : ¬ μ.Free i x.1) (z : μ.dist.Supp) : zOp μ i x z = 0 := by
  have hxi : x.1 i = false := by
    by_contra h
private lemma zOp_apply_free (μ : CondBern ι) (i : ι) {x z : μ.dist.Supp}
    (hx : μ.Free i x.1) (h : AgreeOff i x.1 z.1) :
    zOp μ i x z = (if x = z then (1 : ℂ) - (if x.1 i then (1 : ℂ) else 0) else 0)
      - ((Real.sqrt (μ.bitWeight (x.1 i) * μ.bitWeight (z.1 i)) : ℝ) : ℂ) := by
theorem zOp_mul_zOp (μ : CondBern ι) (i : ι) :
    zOp μ i * zOp μ i = ((μ.p : ℝ) : ℂ) • freeProj μ i := by
  ext x y
  rw [Matrix.mul_apply]
theorem one_sub_freeProj_posSemidef (μ : CondBern ι) (i : ι) :
    (1 - freeProj μ i).PosSemidef := by
  rw [freeProj, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro x
theorem freeProj_le_one (μ : CondBern ι) (i : ι) : freeProj μ i ≤ 1 :=
  Matrix.le_iff.mpr (one_sub_freeProj_posSemidef μ i)

/-- **Operator bound for the corrected difference**: `Zᵢ† Zᵢ ≤ p · I`. -/
theorem zOp_sq_le (μ : CondBern ι) (i : ι) :
    (zOp μ i)ᴴ * zOp μ i ≤ ((μ.p : ℝ) : ℂ) • 1 := by
  rw [Matrix.le_iff, (zOp_isHermitian μ i).eq, zOp_mul_zOp, ← smul_sub]
  exact (one_sub_freeProj_posSemidef μ i).smul (Complex.zero_le_real.mpr μ.p_pos.le)
theorem jNormSq_zOp_mul_le (μ : CondBern ι) (i : ι) (g : JVec μ.dist.Supp A) :
    jNormSq (zOp μ i * g) ≤ μ.p * jNormSq g :=
  jNormSq_mul_le_smul (zOp_sq_le μ i) g

private lemma jInner_smul_right' (c : ℂ) {X : Type} [Fintype X] [DecidableEq X]
    (f g : JVec X A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The quadratic form of the interaction projection: `⟨g, Λ_{ij} g⟩.re = ‖Λ_{ij} g‖²`. -/
private lemma re_jInner_interactOp_mul (μ : CondBern ι) (i j : ι) (g : JVec μ.dist.Supp A) :
    (jInner g (μ.interactOp i j * g)).re = jNormSq (μ.interactOp i j * g) := by
  have hL : (μ.interactOp i j)ᴴ = μ.interactOp i j := (μ.interactOp_isHermitian i j).eq
  have e1 : jInner g (μ.interactOp i j * g) = jInner (μ.interactOp i j * g) g := by
private lemma qNormSq_add_le_two' (u v : A → ℂ) :
    qNormSq (u + v) ≤ 2 * qNormSq u + 2 * qNormSq v := by
  classical
  have h := sqrt_qNormSq_add_le u v
private lemma jNormSq_add_le_two' {X : Type} [Fintype X] (f g : JVec X A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

## four-cycle/QuantumQueryProblems/FourCycle/Improved/SecondComm.lean
private lemma qNormSq_add_le_two'' (u v : A → ℂ) :
    qNormSq (u + v) ≤ 2 * qNormSq u + 2 * qNormSq v := by
  classical
  have h := sqrt_qNormSq_add_le u v
private lemma jNormSq_add_le_two'' (f g : JVec ι A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
private lemma jNormSq_neg_eq' (f : JVec ι A) : jNormSq (-f) = jNormSq f := by
  unfold jNormSq
  exact Finset.sum_congr rfl fun x _ => by
    simp [qNormSq, Complex.normSq_neg]
private lemma jNormSq_sub_le_two'' (f g : JVec ι A) :
    jNormSq (f - g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h1 := jNormSq_add_le_two'' f (-g)
  rw [jNormSq_neg_eq'] at h1
private lemma jNormSq_add_three_le (f g h : JVec ι A) :
    jNormSq (f + g + h) ≤ 4 * (jNormSq f + jNormSq g + jNormSq h) := by
  have hrg : jNormSq (f + g + h) = jNormSq (f + (g + h)) := by rw [← add_assoc]
  rw [hrg]
private lemma jNormSq_add_four_le (f g h k : JVec ι A) :
    jNormSq (f + g + h + k) ≤ 4 * (jNormSq f + jNormSq g + jNormSq h + jNormSq k) := by
  have hrg : jNormSq (f + g + h + k) = jNormSq ((f + g) + (h + k)) := by
    rw [add_assoc]
private lemma jInner_smul_right'' (c : ℂ) (f g : JVec ι A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma re_ofReal_mul' (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ## The interaction projection as a contraction -/
theorem jNormSq_interactOp_mul_le (μ : CondBern ι) (i j : ι) (h : JVec μ.dist.Supp A) :
    jNormSq (μ.interactOp i j * h) ≤ jNormSq h := by
  have hsm : (μ.interactOp i j)ᴴ * μ.interactOp i j ≤ ((1 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
    rw [(μ.interactOp_isHermitian i j).eq, μ.interactOp_mul_self i j, Complex.ofReal_one,
private lemma qNormSq_row_eq' {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (f : JVec ρ.Supp A) (x : ρ.Supp) : qNormSq (f x) = ρ.mass x * qNormSq (ρ.wvec f x) := by
  classical
  conv_lhs => rw [← ρ.ofWvec_wvec f]
private lemma sqrt_qNormSq_sum_le'' {β : Type*} (s : Finset β) (v : β → A → ℂ) :
    √(qNormSq (∑ j ∈ s, v j)) ≤ ∑ j ∈ s, √(qNormSq (v j)) := by
  classical
  induction s using Finset.induction_on with
private lemma qNormSq_sum_smul_le' {β : Type*} (s : Finset β) (c : β → ℝ)
    (hc : ∀ j ∈ s, 0 ≤ c j) (u : β → A → ℂ) :
    qNormSq (∑ j ∈ s, ((c j : ℝ) : ℂ) • u j)
      ≤ (∑ j ∈ s, c j) * ∑ j ∈ s, c j * qNormSq (u j) := by
private lemma condDiff_comm_varOp'' (w : ι → ℝ) (i : ι) :
    μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i
      = ∑ j ∈ Finset.univ.erase i, ((w j : ℝ) : ℂ) • μ.diffComm i j := by
  rw [Finset.sum_erase _ (by simp [CondBern.diffComm])]
private lemma condDiff_comm_varOp_mul_apply'' (w : ι → ℝ) (i : ι) (g : JVec μ.dist.Supp A)
    (x : μ.dist.Supp) :
    ((μ.dist.condDiff i * μ.dist.varOp w - μ.dist.varOp w * μ.dist.condDiff i) * g) x
      = ∑ j ∈ Finset.univ.erase i, ((w j : ℝ) : ℂ) • (μ.diffComm i j * g) x := by
private lemma jNormSq_diffComm_le'' {i j : ι} (hij : i ≠ j) (g : JVec μ.dist.Supp A) :
    jNormSq (μ.diffComm i j * g) ≤ μ.p ^ 2 * (1 + μ.p) *
      (jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g))
        + jNormSq (μ.interactOp i j * (μ.dist.condDiff j * g))) := by
private lemma qNormSq_comm_row_le'' (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ}
    (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G] {d : ℝ}
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
private lemma jNormSq_comm_le_sum'' (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ}
    (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
private lemma inner_comm_local_le' (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (i : ι) (h : JVec μ.dist.Supp A) :
    ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.diffComm i j * h)
      ≤ μ.p ^ 2 * (1 + μ.p) * ∑ j ∈ Finset.univ.erase i, w j
private lemma sum_interact_first_per_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {wmax : ℝ} (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G]
    {b d : ℝ} (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
private lemma sum_interact_second_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (i : ι) (h : JVec μ.dist.Supp A) :
    ∑ j ∈ Finset.univ.erase i, w j
        * jNormSq (μ.interactOp i j * (μ.dist.condDiff j * h))

## four-cycle/QuantumQueryProblems/FourCycle/Lower/StarAverages.lean
theorem rectOp_eq_sum_starOp (C : Rect (Fin n) (Fin n)) :
    rectOp n q C = ∑ w ∈ rectVerts C, starOp n q w := by
  have h : ∀ w, starOp n q w = ∑ j, if j ∈ star w then (negDist n q).condDiff j else 0 :=
    fun w => by
private lemma starOp_nonneg (w : Vert n) : 0 ≤ starOp n q w :=
  (negCB n q).blockOp_nonneg (star w)

/-- `F_C ⪯ F_w` for every vertex `w` of `C`. -/
theorem rectAvg_le_starAvg (hR : 0 < R) (C : Rect (Fin n) (Fin n)) {w : Vert n}
    (hw : w ∈ rectVerts C) : rectAvg n q R C ≤ starAvg n q R w := by
  unfold rectAvg starAvg
  refine resolvent_le_resolvent hR (Matrix.nonneg_iff_posSemidef.mp (starOp_nonneg w)) ?_
theorem rectAvg_sq_le_rectAvg (hR : 0 < R) (C : Rect (Fin n) (Fin n)) :
    rectAvg n q R C * rectAvg n q R C ≤ rectAvg n q R C :=
  resolvent_sq_le hR (FinDist.varOp_posSemidef (hC_nonneg C))

theorem jInner_starAvg_nonneg (hR : 0 < R) (w : Vert n) (g : JVec (negDist n q).Supp A) :
    0 ≤ (jInner g (starAvg n q R w * g)).re :=
  jInner_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr
    (resolvent_posDef hR (Matrix.nonneg_iff_posSemidef.mp (starOp_nonneg w))).posSemidef) g
theorem jNormSq_rectAvg_condDiff_le (hR : 0 < R) (C : Rect (Fin n) (Fin n)) {w : Vert n}
    (hw : w ∈ rectVerts C) (i : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f))
      ≤ (jInner ((negDist n q).condDiff i * f)
theorem rectAvg_mulVec_ket (hR : 0 < R) (C : Rect (Fin n) (Fin n)) :
    rectAvg n q R C *ᵥ (negDist n q).ket = (negDist n q).ket :=
  (FinDist.lemma_4_2 (ρ := negDist n q) hR (hC_nonneg C)).2.2.2.2.1

theorem infNormSq_rectAvg_mul_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) :
    (negDist n q).infNormSq (rectAvg n q R C * f) ≤ (negDist n q).infNormSq f :=
  (FinDist.lemma_4_2 (ρ := negDist n q) hR (hC_nonneg C)).2.2.2.2.2.1 A f
theorem jNormSq_rectAvg_mul_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (f : JVec (negDist n q).Supp A) :
    jNormSq (rectAvg n q R C * f) ≤ jNormSq f :=
  FinDist.jNormSq_resolvent_mul_le hR (hC_nonneg C) f
theorem dThr_le (h1 : 1 ≤ (n : ℝ) * q.p) : (dThr n q : ℝ) ≤ 5 * n * q.p := by
  have h0 : 0 ≤ 4 * (n : ℝ) * q.p := by
    have := q.pos
    positivity
private lemma dThr_sq_le (h1 : 1 ≤ (n : ℝ) * q.p) :
    (dThr n q : ℝ) ^ 2 ≤ 25 * (n : ℝ) ^ 2 * q.p ^ 2 := by
  have hD := dThr_le h1
  have hD0 : (0 : ℝ) ≤ dThr n q := Nat.cast_nonneg _
theorem p_mul_dThr_sq_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) :
    q.p * (dThr n q : ℝ) ^ 2 ≤ 1 / 10 := by
  have := mul_le_mul_of_nonneg_left (dThr_sq_le h1) q.pos.le
  nlinarith
theorem six_mul_dThr_sq_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) :
    6 * (dThr n q : ℝ) ^ 2 ≤ 4 * n := by
  have hp := q.pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
theorem six_mul_p_mul_dThr_sq_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) : 6 * q.p * (dThr n q : ℝ) ^ 2 ≤ 2 / 5 := by
  have := mul_le_mul_of_nonneg_left (dThr_sq_le h1) q.pos.le
  nlinarith
private lemma probOf_mono {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    {s t : Ω → Prop} [DecidablePred s] [DecidablePred t] (h : ∀ ω, s ω → t ω) :
    ρ.probOf s ≤ ρ.probOf t := by
  unfold FinDist.probOf
theorem starAvg_block (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (w : Vert n) (hR : 0 < R)
    (f : JVec (negDist n q).Supp A) :
    ∑ j ∈ star w, (jInner ((negDist n q).condDiff j * f)
theorem rectAvg_move (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b)
    (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n) (hR : 1 ≤ R)
    (f : JVec (negDist n q).Supp A) :

## four-cycle/QuantumQueryProblems/FourCycle/Lower/Interactions.lean
theorem card_star (w : Vert n) : #(star w) = n := by
  rcases w with u | v
  · have h : star (.inl u : Vert n) = {u} ×ˢ univ := by
      ext ⟨a, b⟩
theorem degIn_le_maxDegIn (x : Fin n × Fin n → Bool) (w : Vert n) : degIn x w ≤ maxDegIn x :=
  le_sup (f := degIn x) (mem_univ w)

/-- The columns adjacent to the row `u` in `x`. -/
private lemma card_rowNbrs (x : Fin n × Fin n → Bool) (u : Fin n) :
    #(rowNbrs x u) = degIn x (.inl u) := by
  refine card_nbij' (fun v => (u, v)) Prod.snd ?_ ?_ ?_ ?_
  · intro v hv
private lemma card_colNbrs (x : Fin n × Fin n → Bool) (v : Fin n) :
    #(colNbrs x v) = degIn x (.inr v) := by
  refine card_nbij' (fun u => (u, v)) Prod.fst ?_ ?_ ?_ ?_
  · intro u hu
theorem one_le_cTail : 1 ≤ cTail := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
private lemma prior_mass_eq (x : Fin n × Fin n → Bool) : (prior n q).mass x = bernMass q.p x :=
  rfl

/-- `4^{deg_x(w)}` as a product over the coordinates. -/
private lemma four_pow_degIn (x : Fin n × Fin n → Bool) (w : Vert n) :
    (4 : ℝ) ^ degIn x w = ∏ i, if i ∈ star w ∧ x i = true then 4 else 1 := by
  rw [← prod_filter, prod_const, degIn]
  congr 2
private lemma sum_bernMass_mul_four_pow (w : Vert n) :
    ∑ x : Fin n × Fin n → Bool, bernMass q.p x * (4 : ℝ) ^ degIn x w = (1 + 3 * q.p) ^ n := by
  have h : ∀ x : Fin n × Fin n → Bool, bernMass q.p x * (4 : ℝ) ^ degIn x w
      = ∏ i, (if x i then q.p else 1 - q.p) * (if i ∈ star w ∧ x i = true then 4 else 1) := by
private lemma probOf_le_sum {Ω J : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (N : Finset J) (E : J → Ω → Prop) [∀ j, DecidablePred (E j)] {s : Ω → Prop}
    [DecidablePred s] (hs : ∀ ω, s ω → ∃ j ∈ N, E j ω) :
    ρ.probOf s ≤ ∑ j ∈ N, ρ.probOf (E j) := by
theorem prior_probOf_degIn_ge (w : Vert n) :
    (prior n q).probOf (fun x => 4 * (n : ℝ) * q.p ≤ degIn x w)
      ≤ Real.exp (-(cTail * n * q.p)) := by
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 4)
theorem negDist_probOf_maxDegIn_gt :
    (negDist n q).probOf (fun x => dThr n q < maxDegIn x)
      ≤ 2 * n * Real.exp (-(cTail * n * q.p)) := by
  have hs : ∀ x, dThr n q < maxDegIn x →
private lemma interact_row {i j : Fin n × Fin n} {x : Fin n × Fin n → Bool}
    (h : (negCB n q).Interact i j x) (h1 : j.1 = i.1) :
    ∃ a, a ≠ i.1 ∧ x (a, i.2) = true ∧ x (a, j.2) = true := by
  obtain ⟨C, hi, hj, hall⟩ := (interact_negCB_iff n q i j x).mp h
private lemma interact_col {i j : Fin n × Fin n} {x : Fin n × Fin n → Bool}
    (h : (negCB n q).Interact i j x) (h2 : j.2 = i.2) :
    ∃ c, c ≠ i.2 ∧ x (i.1, c) = true ∧ x (j.1, c) = true := by
  obtain ⟨C, hi, hj, hall⟩ := (interact_negCB_iff n q i j x).mp h
private lemma interact_opp {i j : Fin n × Fin n} {x : Fin n × Fin n → Bool}
    (h : (negCB n q).Interact i j x) (h1 : j.1 ≠ i.1) (h2 : j.2 ≠ i.2) :
    x (j.1, i.2) = true ∧ x (i.1, j.2) = true := by
  obtain ⟨C, hi, hj, hall⟩ := (interact_negCB_iff n q i j x).mp h
private lemma degIn_le {y : Fin n × Fin n → Bool} {D : ℕ} (hD : maxDegIn y ≤ D) (w : Vert n) :
    degIn y w ≤ D :=
  (degIn_le_maxDegIn y w).trans hD

private lemma card_interact_row_le {i : Fin n × Fin n} {x y : Fin n × Fin n → Bool} {D : ℕ}
    (hy : ∀ k, x k = true → k.1 ≠ i.1 → y k = true) (hD : maxDegIn y ≤ D)
    (S : Finset (Fin n × Fin n)) (hS : ∀ j ∈ S, j.1 = i.1 ∧ (negCB n q).Interact i j x) :
    #S ≤ D ^ 2 := by
private lemma card_interact_col_le {i : Fin n × Fin n} {x y : Fin n × Fin n → Bool} {D : ℕ}
    (hy : ∀ k, x k = true → k.2 ≠ i.2 → y k = true) (hD : maxDegIn y ≤ D)
    (S : Finset (Fin n × Fin n)) (hS : ∀ j ∈ S, j.2 = i.2 ∧ (negCB n q).Interact i j x) :
    #S ≤ D ^ 2 := by
private lemma card_interact_opp_le {i : Fin n × Fin n} {x : Fin n × Fin n → Bool} {D : ℕ}
    (hD : maxDegIn x ≤ D) (S : Finset (Fin n × Fin n))
    (hS : ∀ j ∈ S, j.1 ≠ i.1 ∧ j.2 ≠ i.2 ∧ (negCB n q).Interact i j x) :
    #S ≤ D ^ 2 := by
theorem card_interact_le {x : Fin n × Fin n → Bool} {D : ℕ} (hx : maxDegIn x ≤ D)
    (i : Fin n × Fin n) :
    #((univ.erase i).filter fun j => (negCB n q).Interact i j x) ≤ 3 * D ^ 2 := by
  set S := (univ.erase i).filter fun j => (negCB n q).Interact i j x
theorem outStar_congr {w : Vert n} {x y : Fin n × Fin n → Bool} (h : ∀ k ∉ star w, x k = y k) :
    outStar w x = outStar w y := by
  funext k
  unfold outStar
