import QuantumQueryProblems.FourCycle.Improved.PairMap

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Chosen-orientation bounds for the eleven-point map (manuscript §8)

The per-block estimates of `PairMap.lean` bound the phase discrepancy and the image of the
eleven-point map by sums over ALL ordered pairs of edges (`offDiag`, twelve terms for a
rectangle). The partition of the query bound (manuscript §8, `lem:partition`) orients each
UNORDERED pair of edges once, so the section-8 sums are taken over chosen orientations only.
This file provides the corresponding weakened forms: if `P` is any set of ordered pairs that
contains at least one orientation of every ordered pair of distinct edges, then

* **Local discrepancy** (`jNormSq_phaseComm_elevenMap_mul_cover_le`, from Lemma (d)):
  `‖(Q⁺ₑT_C − T_CQₑ) g‖² ≤ 12 (r_C / p²) ∑_{(i,j) ∈ P, i,j ≠ e} ‖Dⱼ (Dᵢ g)‖²`;
* **Image** (`jNormSq_elevenMap_mul_cover_le`, from Lemma (c)):
  `‖T_C g‖² ≤ 65 (r_C ‖g‖² + (r_C / p) ∑_{i ∈ C} ‖Dᵢ g‖²)`
  `+ (13/2)(r_C / p²) ∑_{p ∈ P} ‖D_{p.2} (D_{p.1} g)‖²`.

Both statements assume `P` consists of ordered pairs of distinct edges of `C`
(`P ⊆ C.edges.offDiag`) and covers at least one orientation of every unordered
pair of the relevant edges.

The factor `2` lost against `PairMap.lean` is the orientation halving: the mixed difference
`∂_{ij} g` is symmetric in `i, j` (`fMix_symm`), so each unordered pair contributes twice to
the `offDiag` sum and once to the chosen orientations.

For the query error at the queried slot `e` itself, the conditional difference is a
contraction (`FinDist.jNormSq_condDiff_mul_le`): `‖D_e w‖ ≤ ‖w‖` for every joint vector `w`.
Applied twice this bounds the second differences at pairs touching `e` by first differences
(`jNormSq_condDiff_condDiff_readPhaseQueryErr...` style bounds are NOT needed; the contraction
is used directly in the partition file).
-/

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle
open scoped Matrix MatrixOrder ComplexOrder

variable (n : ℕ) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-! ## Orientation halving -/

/-- The mixed difference is symmetric, so its squared norm is symmetric in the pair. -/
private lemma jNormSq_fMix_symm (C : Rect (Fin n) (Fin n)) (i j : Fin n × Fin n)
    (g : JVec (negDist n q).Supp A) :
    jNormSq (fMix n q C i j g) = jNormSq (fMix n q C j i g) :=
  congrArg jNormSq (fMix_symm n q C i j g)

/-- **Orientation halving.** If every ordered pair of distinct elements of `s` has at least one
of its two orientations in `P`, then the sum of the squared mixed differences over `s.offDiag`
is at most twice the sum over `P`, by the symmetry of the mixed difference. -/
private lemma sum_jNormSq_fMix_offDiag_le_of_cover (s : Finset (Fin n × Fin n))
    (C : Rect (Fin n) (Fin n)) (g : JVec (negDist n q).Supp A)
    (P : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
    (hcover : ∀ p ∈ s.offDiag, p ∈ P ∨ (p.2, p.1) ∈ P) :
    ∑ p ∈ s.offDiag, jNormSq (fMix n q C p.1 p.2 g)
      ≤ 2 * ∑ p ∈ P, jNormSq (fMix n q C p.1 p.2 g) := by
  classical
  set F : ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ :=
    fun p => jNormSq (fMix n q C p.1 p.2 g) with hF
  have hFrev : ∀ p : (Fin n × Fin n) × (Fin n × Fin n), F (p.2, p.1) = F p :=
    fun p => jNormSq_fMix_symm n q C p.2 p.1 g
  have hnn : ∀ p : (Fin n × Fin n) × (Fin n × Fin n), 0 ≤ F p :=
    fun p => jNormSq_nonneg _
  have hsub1 : s.offDiag ⊆ P ∪ P.image fun p => (p.2, p.1) := by
    intro p hp
    rcases hcover p hp with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p.2, p.1), h, rfl⟩)
  have hsumR : ∑ p ∈ P.image fun p => (p.2, p.1), F p = ∑ p ∈ P, F p := by
    rw [Finset.sum_image (fun x _ y _ hxy =>
      Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy))]
    exact Finset.sum_congr rfl fun p _ => hFrev p
  have hus : P ∪ ((P.image fun p => (p.2, p.1)) \ P)
      = P ∪ P.image fun p => (p.2, p.1) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  calc ∑ p ∈ s.offDiag, F p ≤ ∑ p ∈ P ∪ P.image fun p => (p.2, p.1), F p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun p _ _ => hnn p
    _ = ∑ p ∈ P ∪ ((P.image fun p => (p.2, p.1)) \ P), F p := by rw [hus]
    _ = ∑ p ∈ P, F p + ∑ p ∈ (P.image fun p => (p.2, p.1)) \ P, F p :=
        Finset.sum_union Finset.disjoint_sdiff
    _ ≤ ∑ p ∈ P, F p + ∑ p ∈ P.image fun p => (p.2, p.1), F p := by
        refine add_le_add le_rfl
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ => hnn p)
    _ = 2 * ∑ p ∈ P, F p := by rw [hsumR, two_mul]

/-! ## The chosen-orientation bounds -/

/-- **Lemma (d), chosen-orientation form.** For an edge `e` of `C`, any set `P` of ordered
pairs of distinct edges of `C` that orients every unordered pair of the remaining edges at
least once, the query discrepancy of the eleven-point map obeys
`‖(Q⁺ₑT_C − T_CQₑ) g‖² ≤ 12 (r_C / p²) ∑_{p ∈ P} ‖D_{p.2} (D_{p.1} g)‖²`. -/
theorem jNormSq_phaseComm_elevenMap_mul_cover_le (C : Rect (Fin n) (Fin n))
    {e : Fin n × Fin n} (he : e ∈ C.edges) (g : JVec (negDist n q).Supp A)
    {P : Finset ((Fin n × Fin n) × (Fin n × Fin n))}
    (hPsub : P ⊆ C.edges.offDiag)
    (hcover : ∀ p ∈ (C.edges.erase e).offDiag, p ∈ P ∨ (p.2, p.1) ∈ P) :
    jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C) e * g)
      ≤ 12 * (rC n q C / q.p ^ 2) * ∑ p ∈ P,
          jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g)) := by
  have hcard : (C.edges.erase e).card = 3 := by
    rw [Finset.card_erase_of_mem he, Rect.card_edges]
  have hcardOD : (C.edges.erase e).offDiag.card = 6 := by
    rw [Finset.offDiag_card, hcard]
  rw [phaseComm_elevenMap_mul_of_mem n q C he g, jNormSq_smul]
  have h4 : Complex.normSq (-1 : ℂ) = 1 := by norm_num [Complex.normSq_apply]
  rw [h4]
  -- Cauchy–Schwarz over the six ordered pairs
  have h1 := jNormSq_finsetSum_le (C.edges.erase e).offDiag
    fun p => fMix n q C p.1 p.2 g
  rw [hcardOD] at h1
  -- orientation halving
  have h2 := sum_jNormSq_fMix_offDiag_le_of_cover n q (C.edges.erase e) C g P hcover
  -- each mixed difference by the second difference at the recorded orientation
  have h3 : ∑ p ∈ P, jNormSq (fMix n q C p.1 p.2 g)
      ≤ rC n q C / q.p ^ 2 * ∑ p ∈ P,
          jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hm := Finset.mem_offDiag.mp (hPsub hp)
    exact jNormSq_fPair_sub_le n q C hm.1 hm.2.1 hm.2.2 g
  calc (1 : ℝ) * jNormSq (∑ p ∈ (C.edges.erase e).offDiag, fMix n q C p.1 p.2 g)
      ≤ 1 * (6 * ∑ p ∈ (C.edges.erase e).offDiag, jNormSq (fMix n q C p.1 p.2 g)) := by
        gcongr
        exact h1
    _ ≤ 1 * (6 * (2 * ∑ p ∈ P, jNormSq (fMix n q C p.1 p.2 g))) := by
        have h6 : (0 : ℝ) ≤ 6 := by norm_num
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h6) (by norm_num)
    _ ≤ 12 * (rC n q C / q.p ^ 2) * ∑ p ∈ P,
          jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g)) := by
        have hstep : (6 : ℝ) * (2 * ∑ p ∈ P, jNormSq (fMix n q C p.1 p.2 g))
            ≤ 12 * (rC n q C / q.p ^ 2)
                * ∑ p ∈ P, jNormSq ((negDist n q).condDiff p.2
                  * ((negDist n q).condDiff p.1 * g)) := by
          calc (6 : ℝ) * (2 * ∑ p ∈ P, jNormSq (fMix n q C p.1 p.2 g))
              = 12 * ∑ p ∈ P, jNormSq (fMix n q C p.1 p.2 g) := by ring
            _ ≤ 12 * (rC n q C / q.p ^ 2 * ∑ p ∈ P,
                jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g))) :=
                  mul_le_mul_of_nonneg_left h3 (by norm_num)
            _ = 12 * (rC n q C / q.p ^ 2) * ∑ p ∈ P,
                jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g)) := by
                  ring
        rw [one_mul]
        exact hstep

/-- **Lemma (c), chosen-orientation form.** For any set `P` of ordered pairs of distinct edges
of `C` that orients every unordered pair of edges at least once, the image of the eleven-point
map obeys `‖T_C g‖² ≤ 65 (r_C ‖g‖² + (r_C / p) ∑_{i ∈ C} ‖Dᵢ g‖²)`
`+ (13/2)(r_C / p²) ∑_{p ∈ P} ‖D_{p.2} (D_{p.1} g)‖²`. -/
theorem jNormSq_elevenMap_mul_cover_le (C : Rect (Fin n) (Fin n))
    (g : JVec (negDist n q).Supp A)
    {P : Finset ((Fin n × Fin n) × (Fin n × Fin n))}
    (hPsub : P ⊆ C.edges.offDiag)
    (hcover : ∀ p ∈ C.edges.offDiag, p ∈ P ∨ (p.2, p.1) ∈ P) :
    jNormSq (elevenMap n q C * g)
      ≤ 65 * (rC n q C * jNormSq g
          + rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * g))
        + 13 / 2 * (rC n q C / q.p ^ 2) * ∑ p ∈ P,
            jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g)) := by
  rw [elevenMap_mul_eq, Finset.smul_sum]
  have hcardOD : (C.edges.offDiag.card : ℝ) + 1 = 13 := by
    rw [Finset.offDiag_card, Rect.card_edges]
    norm_num
  have key := jNormSq_add_finsetSum_le (fZero n q C g
      + ∑ i ∈ C.edges, (fOne n q C i g - fZero n q C g)) C.edges.offDiag
    (fun p => (1 / 2 : ℂ) • fMix n q C p.1 p.2 g)
  rw [hcardOD] at key
  have hinner := jNormSq_add_finsetSum_le (fZero n q C g) C.edges
    (fun i => fOne n q C i g - fZero n q C g)
  rw [Rect.card_edges] at hinner
  have h0 := jNormSq_fZero_le n q C g
  have h1 : ∑ i ∈ C.edges, jNormSq (fOne n q C i g - fZero n q C g)
      ≤ rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * g) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => jNormSq_fOne_sub_fZero_le n q C hi g
  -- the affine part, with the Cauchy–Schwarz factor five
  have haff : jNormSq (fZero n q C g + ∑ i ∈ C.edges, (fOne n q C i g - fZero n q C g))
      ≤ 5 * (rC n q C * jNormSq g
        + rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * g)) := by
    have h5 : (((4 : ℕ) : ℝ) + 1) = (5 : ℝ) := by norm_num
    rw [h5] at hinner
    calc jNormSq (fZero n q C g + ∑ i ∈ C.edges, (fOne n q C i g - fZero n q C g))
        ≤ 5 * (jNormSq (fZero n q C g)
            + ∑ i ∈ C.edges, jNormSq (fOne n q C i g - fZero n q C g)) := hinner
      _ ≤ 5 * (rC n q C * jNormSq g
          + rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * g)) :=
            mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by norm_num)
  -- the pair layer, halved and reoriented
  have hmixhalf : ∑ p ∈ C.edges.offDiag, jNormSq ((1 / 2 : ℂ) • fMix n q C p.1 p.2 g)
      ≤ 1 / 2 * (rC n q C / q.p ^ 2) * ∑ p ∈ P,
          jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g)) := by
    have hq : Complex.normSq ((1 / 2 : ℂ)) = 1 / 4 := by norm_num [Complex.normSq_apply]
    have hsmul : ∀ p ∈ C.edges.offDiag, jNormSq ((1 / 2 : ℂ) • fMix n q C p.1 p.2 g)
        = 1 / 4 * jNormSq (fMix n q C p.1 p.2 g) := by
      intro p _
      rw [jNormSq_smul, hq]
    have h2 := sum_jNormSq_fMix_offDiag_le_of_cover n q C.edges C g P hcover
    have h3 : ∑ p ∈ P, jNormSq (fMix n q C p.1 p.2 g)
        ≤ rC n q C / q.p ^ 2 * ∑ p ∈ P,
            jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hm := Finset.mem_offDiag.mp (hPsub hp)
      exact jNormSq_fPair_sub_le n q C hm.1 hm.2.1 hm.2.2 g
    have hnn : (0 : ℝ) ≤ 1 / 2 := by norm_num
    rw [Finset.sum_congr rfl hsmul, ← Finset.mul_sum]
    calc (1 / 4 : ℝ) * ∑ p ∈ C.edges.offDiag, jNormSq (fMix n q C p.1 p.2 g)
        ≤ (1 / 4 : ℝ) * (2 * ∑ p ∈ P, jNormSq (fMix n q C p.1 p.2 g)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (1 / 2 : ℝ) * ∑ p ∈ P, jNormSq (fMix n q C p.1 p.2 g) := by ring
      _ ≤ (1 / 2 : ℝ) * (rC n q C / q.p ^ 2 * ∑ p ∈ P,
              jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g))) :=
            mul_le_mul_of_nonneg_left h3 hnn
      _ = 1 / 2 * (rC n q C / q.p ^ 2) * ∑ p ∈ P,
          jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g)) := by
            ring
  -- combine
  refine key.trans ?_
  calc (13 : ℝ) * (jNormSq (fZero n q C g
          + ∑ i ∈ C.edges, (fOne n q C i g - fZero n q C g))
          + ∑ p ∈ C.edges.offDiag, jNormSq ((1 / 2 : ℂ) • fMix n q C p.1 p.2 g))
      ≤ 13 * (5 * (rC n q C * jNormSq g
            + rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * g))
          + 1 / 2 * (rC n q C / q.p ^ 2) * ∑ p ∈ P,
              jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g))) :=
            mul_le_mul_of_nonneg_left (add_le_add haff hmixhalf) (by norm_num)
    _ = 65 * (rC n q C * jNormSq g
          + rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * g))
        + 13 / 2 * (rC n q C / q.p ^ 2) * ∑ p ∈ P,
            jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * g)) := by
            ring

end QuantumQueryProblems.FourCycle.Improved
