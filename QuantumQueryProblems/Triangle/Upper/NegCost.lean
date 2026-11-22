import QuantumQueryProblems.Triangle.Upper.Construction
import QuantumQueryProblems.Triangle.Upper.Sampling
import QuantumQueryProblems.Triangle.Upper.SubsetStages

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The negative cost of the triangle certificate

CLM, Appendix A. For every input `y` (in particular every input without a triangle),

  `∑_b |load b| c_b(y) ≤ 9 s n² + 16 [(as)² + (n/a)² (a s² + 16 n (b² + (a/b)² (b + b²/s)))]`

(`negCost_le`). The averaging over the samples `X` makes the cost a mean over `X`.

* The triangle blocks of a sample: at most `s n²` triples, each loading at most three pairs at
  conductance `3/K`, so at most `9 s n²` after the mean.
* For a fixed `X`, the outer stage is a subset stage (`subsetStage_le`) on the `n` vertices with
  `k = a`, setup length at most `as` and update length at most `s`. Its continuation cost at `A`
  is the sum over `w` of the inner stage, a subset stage on `A` with `k = b`, setup length at most
  `b` and update length at most `1`, whose continuation at `B` is the number of residual
  candidates `|Δ_y(X, B, w)|` (read off the record by `candPairs_fillRec`).
* The means over `X`, over `A` and over `B ⊆ A` are finite sums, so they commute; for each fixed
  `B` the sampling bound `sum_card_candPairs_le` gives `E_X ∑_w |Δ_y(X, B, w)| ≤ n b²/s`.
-/

namespace QuantumQueryProblems.Triangle.Upper

open QuantumQueryComplexity Finset Lower

variable {n : ℕ}

/-- The cost of the inner stage for the sample `X`, the outer subset `A` and the vertex `w`. -/
private noncomputable def innerC (a b : ℕ) (y : Sym2 (Fin n) → Bool) (X A : Finset (Fin n))
    (w : Fin n) : ℝ :=
  4 / pI a b *
    (∑ B₀ ∈ A.powersetCard (b - 2), (#(crossEdges {w} B₀) : ℝ) * b
      + ∑ B₀ ∈ A.powersetCard (b - 2), ∑ u ∈ A \ B₀, (#(crossEdges {w} {u}) : ℝ)
      + ∑ B₁ ∈ A.powersetCard (b - 1), ∑ v ∈ A \ B₁, (#(crossEdges {w} {v}) : ℝ)
      + ∑ B ∈ A.powersetCard b, (#(candPairs (graphOf y) X B w) : ℝ))

/-- The cost of the outer stage for the sample `X`. -/
private noncomputable def outerC (s a b : ℕ) (y : Sym2 (Fin n) → Bool) (X : Finset (Fin n)) : ℝ :=
  4 / pO n a *
    (∑ A₀ ∈ (univ : Finset (Fin n)).powersetCard (a - 2), (#(crossEdges X A₀) : ℝ) * (a * s)
      + ∑ A₀ ∈ (univ : Finset (Fin n)).powersetCard (a - 2), ∑ v ∈ univ \ A₀,
          (#(crossEdges X {v}) : ℝ) * s
      + ∑ A₁ ∈ (univ : Finset (Fin n)).powersetCard (a - 1), ∑ v ∈ univ \ A₁,
          (#(crossEdges X {v}) : ℝ) * s
      + ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w, innerC a b y X A w)

private lemma innerC_nonneg (a b : ℕ) (y : Sym2 (Fin n) → Bool) (X A : Finset (Fin n))
    (w : Fin n) : 0 ≤ innerC a b y X A w := by
  unfold innerC pI
  positivity

/-- **The inner stage**, by `subsetStage_le` on `A` with `k = b`, `S = b` and `T = 1`. -/
private lemma innerC_le {s a b : ℕ} (h : Sizes n s a b) (y : Sym2 (Fin n) → Bool)
    (X A : Finset (Fin n)) (hA : #A = a) (w : Fin n) :
    innerC a b y X A w ≤ 16 * ((b : ℝ) ^ 2 + ((a : ℝ) / b) ^ 2 * ((b : ℝ) +
      (∑ B ∈ A.powersetCard b, (#(candPairs (graphOf y) X B w) : ℝ)) / (a.choose b : ℝ))) := by
  have key := subsetStage_le A (k := b) h.two_le_b (by rw [hA]; exact h.two_b_le_a)
    (S := (b : ℝ)) (T := 1) (fun B₀ => (#(crossEdges {w} B₀) : ℝ) * b)
    (fun _ u => (#(crossEdges {w} {u}) : ℝ)) (fun _ v => (#(crossEdges {w} {v}) : ℝ))
    (fun B => (#(candPairs (graphOf y) X B w) : ℝ)) ?_ ?_ ?_ ?_
  · rw [hA] at key
    unfold innerC pI
    refine key.trans (le_of_eq ?_)
    ring
  · intro B₀ hB₀
    have hc : #(crossEdges {w} B₀) ≤ b := by
      refine (card_crossEdges_le _ _).trans ?_
      rw [(mem_powersetCard.1 hB₀).2, card_singleton]
      omega
    have hc' : (#(crossEdges {w} B₀) : ℝ) ≤ b := by exact_mod_cast hc
    rw [sq]
    exact mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)
  · intro B₀ _ u _
    have hc : #(crossEdges {w} {u}) ≤ 1 := by
      simpa using card_crossEdges_le {w} {u}
    simpa using (show (#(crossEdges {w} {u}) : ℝ) ≤ 1 by exact_mod_cast hc)
  · intro B₀ _ u _
    have hc : #(crossEdges {w} {u}) ≤ 1 := by
      simpa using card_crossEdges_le {w} {u}
    simpa using (show (#(crossEdges {w} {u}) : ℝ) ≤ 1 by exact_mod_cast hc)
  · intro B _
    positivity

/-- **The outer stage** for a fixed sample, by `subsetStage_le` on the vertices with `k = a`,
`S = as` and `T = s`. -/
private lemma outerC_le {s a b : ℕ} (h : Sizes n s a b) (y : Sym2 (Fin n) → Bool)
    (X : Finset (Fin n)) (hX : #X = s) :
    outerC s a b y X ≤ 16 * (((a : ℝ) * s) ^ 2 + ((n : ℝ) / a) ^ 2 * ((a : ℝ) * (s : ℝ) ^ 2 +
      (∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w, innerC a b y X A w)
        / (n.choose a : ℝ))) := by
  have hU : #(univ : Finset (Fin n)) = n := card_fin n
  have key := subsetStage_le (univ : Finset (Fin n)) (k := a)
    (le_trans h.two_le_b (by have := h.two_b_le_a; omega)) (by rw [hU]; exact h.two_a_le_n)
    (S := (a : ℝ) * s) (T := s) (fun A₀ => (#(crossEdges X A₀) : ℝ) * (a * s))
    (fun _ v => (#(crossEdges X {v}) : ℝ) * s) (fun _ v => (#(crossEdges X {v}) : ℝ) * s)
    (fun A => ∑ w, innerC a b y X A w) ?_ ?_ ?_ ?_
  · rw [hU] at key
    unfold outerC pO
    refine key.trans (le_of_eq ?_)
    ring
  · intro A₀ hA₀
    have hc : #(crossEdges X A₀) ≤ a * s := by
      refine (card_crossEdges_le _ _).trans ?_
      rw [(mem_powersetCard.1 hA₀).2, hX, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hc' : (#(crossEdges X A₀) : ℝ) ≤ a * s := by exact_mod_cast hc
    rw [sq]
    exact mul_le_mul_of_nonneg_right hc' (by positivity)
  · intro A₀ _ v _
    have hc : #(crossEdges X {v}) ≤ s := by
      simpa [hX] using card_crossEdges_le X {v}
    have hc' : (#(crossEdges X {v}) : ℝ) ≤ s := by exact_mod_cast hc
    rw [sq]
    exact mul_le_mul_of_nonneg_right hc' (by positivity)
  · intro A₀ _ v _
    have hc : #(crossEdges X {v}) ≤ s := by
      simpa [hX] using card_crossEdges_le X {v}
    have hc' : (#(crossEdges X {v}) : ℝ) ≤ s := by exact_mod_cast hc
    rw [sq]
    exact mul_le_mul_of_nonneg_right hc' (by positivity)
  · intro A _
    exact sum_nonneg fun w _ => innerC_nonneg a b y X A w

/-- A sum over the whole type of a function vanishing off `t` is a sum over `t`. -/
private lemma sum_eq_sum_mem {α : Type*} [Fintype α] (t : Finset α) (F G : α → ℝ)
    (hin : ∀ x ∈ t, F x = G x) (hout : ∀ x ∉ t, F x = 0) :
    ∑ x, F x = ∑ x ∈ t, G x := by
  rw [← sum_subset (subset_univ t) (fun x _ hx => hout x hx)]
  exact sum_congr rfl hin

/-! Each kind of residual block, as a sum over the sizes its conductance requires. -/

private lemma sum_oSetup (s a b : ℕ) (y : Sym2 (Fin n) → Bool) :
    ∑ X : Finset (Fin n), ∑ A₀ : Finset (Fin n),
        (#((triSys n s a b).load (Blk.oSetup X A₀)) : ℝ) *
          (triSys n s a b).condOf (Blk.oSetup X A₀) y =
      ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s * (4 / pO n a *
        ∑ A₀ ∈ (univ : Finset (Fin n)).powersetCard (a - 2),
          (#(crossEdges X A₀) : ℝ) * (a * s)) := by
  simp only [mul_sum]
  refine sum_eq_sum_mem _ _ _ (fun X hX => ?_) (fun X hX => ?_)
  · rw [mem_powersetCard_univ] at hX
    refine sum_eq_sum_mem _ _ _ (fun A₀ hA₀ => ?_) (fun A₀ hA₀ => ?_)
    · rw [mem_powersetCard_univ] at hA₀
      simp only [triSys, BlockSys.condOf, Blk.load, Blk.cond, hX, hA₀, and_self, ↓reduceIte]
      ring
    · rw [mem_powersetCard_univ] at hA₀
      simp [triSys, BlockSys.condOf, Blk.cond, hA₀]
  · rw [mem_powersetCard_univ] at hX
    simp [triSys, BlockSys.condOf, Blk.cond, hX]

private lemma sum_oAdd1 (s a b : ℕ) (y : Sym2 (Fin n) → Bool) :
    ∑ X : Finset (Fin n), ∑ A₀ : Finset (Fin n), ∑ v,
        (#((triSys n s a b).load (Blk.oAdd1 X A₀ v)) : ℝ) *
          (triSys n s a b).condOf (Blk.oAdd1 X A₀ v) y =
      ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s * (4 / pO n a *
        ∑ A₀ ∈ (univ : Finset (Fin n)).powersetCard (a - 2), ∑ v ∈ univ \ A₀,
          (#(crossEdges X {v}) : ℝ) * s) := by
  simp only [mul_sum]
  refine sum_eq_sum_mem _ _ _ (fun X hX => ?_) (fun X hX => ?_)
  · rw [mem_powersetCard_univ] at hX
    refine sum_eq_sum_mem _ _ _ (fun A₀ hA₀ => ?_) (fun A₀ hA₀ => ?_)
    · rw [mem_powersetCard_univ] at hA₀
      refine sum_eq_sum_mem _ _ _ (fun v hv => ?_) (fun v hv => ?_)
      · rw [mem_sdiff] at hv
        simp only [triSys, BlockSys.condOf, Blk.load, Blk.cond, hX, hA₀, hv.2, not_false_eq_true,
          and_self, ↓reduceIte]
        ring
      · have hv' : v ∈ A₀ := by simpa using hv
        simp [triSys, BlockSys.condOf, Blk.cond, hv']
    · rw [mem_powersetCard_univ] at hA₀
      simp [triSys, BlockSys.condOf, Blk.cond, hA₀]
  · rw [mem_powersetCard_univ] at hX
    simp [triSys, BlockSys.condOf, Blk.cond, hX]

private lemma sum_oAdd2 (s a b : ℕ) (y : Sym2 (Fin n) → Bool) :
    ∑ X : Finset (Fin n), ∑ A₁ : Finset (Fin n), ∑ v,
        (#((triSys n s a b).load (Blk.oAdd2 X A₁ v)) : ℝ) *
          (triSys n s a b).condOf (Blk.oAdd2 X A₁ v) y =
      ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s * (4 / pO n a *
        ∑ A₁ ∈ (univ : Finset (Fin n)).powersetCard (a - 1), ∑ v ∈ univ \ A₁,
          (#(crossEdges X {v}) : ℝ) * s) := by
  simp only [mul_sum]
  refine sum_eq_sum_mem _ _ _ (fun X hX => ?_) (fun X hX => ?_)
  · rw [mem_powersetCard_univ] at hX
    refine sum_eq_sum_mem _ _ _ (fun A₁ hA₁ => ?_) (fun A₁ hA₁ => ?_)
    · rw [mem_powersetCard_univ] at hA₁
      refine sum_eq_sum_mem _ _ _ (fun v hv => ?_) (fun v hv => ?_)
      · rw [mem_sdiff] at hv
        simp only [triSys, BlockSys.condOf, Blk.load, Blk.cond, hX, hA₁, hv.2, not_false_eq_true,
          and_self, ↓reduceIte]
        ring
      · have hv' : v ∈ A₁ := by simpa using hv
        simp [triSys, BlockSys.condOf, Blk.cond, hv']
    · rw [mem_powersetCard_univ] at hA₁
      simp [triSys, BlockSys.condOf, Blk.cond, hA₁]
  · rw [mem_powersetCard_univ] at hX
    simp [triSys, BlockSys.condOf, Blk.cond, hX]

private lemma sum_iSetup (s a b : ℕ) (y : Sym2 (Fin n) → Bool) :
    ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B₀ : Finset (Fin n),
        (#((triSys n s a b).load (Blk.iSetup X A w B₀)) : ℝ) *
          (triSys n s a b).condOf (Blk.iSetup X A w B₀) y =
      ∑ _X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s * (4 / pO n a *
        ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w, 4 / pI a b *
          ∑ B₀ ∈ A.powersetCard (b - 2), (#(crossEdges {w} B₀) : ℝ) * b) := by
  simp only [mul_sum]
  refine sum_eq_sum_mem _ _ _ (fun X hX => ?_) (fun X hX => ?_)
  · rw [mem_powersetCard_univ] at hX
    refine sum_eq_sum_mem _ _ _ (fun A hA => ?_) (fun A hA => ?_)
    · rw [mem_powersetCard_univ] at hA
      refine sum_congr rfl fun w _ => ?_
      refine sum_eq_sum_mem _ _ _ (fun B₀ hB₀ => ?_) (fun B₀ hB₀ => ?_)
      · rw [mem_powersetCard] at hB₀
        simp only [triSys, BlockSys.condOf, Blk.load, Blk.cond, hX, hA, hB₀, and_self, ↓reduceIte]
        ring
      · rw [mem_powersetCard] at hB₀
        simp only [triSys, BlockSys.condOf, Blk.cond, hX, hA, true_and]
        simp only [hB₀, ↓reduceIte, mul_zero]
    · rw [mem_powersetCard_univ] at hA
      simp [triSys, BlockSys.condOf, Blk.cond, hA]
  · rw [mem_powersetCard_univ] at hX
    simp [triSys, BlockSys.condOf, Blk.cond, hX]


private lemma sum_iAdd1 (s a b : ℕ) (y : Sym2 (Fin n) → Bool) :
    ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B₀ : Finset (Fin n), ∑ u,
        (#((triSys n s a b).load (Blk.iAdd1 X A w B₀ u)) : ℝ) *
          (triSys n s a b).condOf (Blk.iAdd1 X A w B₀ u) y =
      ∑ _X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s * (4 / pO n a *
        ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w, 4 / pI a b *
          ∑ B₀ ∈ A.powersetCard (b - 2), ∑ u ∈ A \ B₀, (#(crossEdges {w} {u}) : ℝ)) := by
  simp only [mul_sum]
  refine sum_eq_sum_mem _ _ _ (fun X hX => ?_) (fun X hX => ?_)
  · rw [mem_powersetCard_univ] at hX
    refine sum_eq_sum_mem _ _ _ (fun A hA => ?_) (fun A hA => ?_)
    · rw [mem_powersetCard_univ] at hA
      refine sum_congr rfl fun w _ => ?_
      refine sum_eq_sum_mem _ _ _ (fun B₀ hB₀ => ?_) (fun B₀ hB₀ => ?_)
      · rw [mem_powersetCard] at hB₀
        refine sum_eq_sum_mem _ _ _ (fun u hu => ?_) (fun u hu => ?_)
        · simp only [triSys, BlockSys.condOf, Blk.load, Blk.cond, hX, hA, hB₀, hu, and_self,
            ↓reduceIte]
          ring
        · simp only [triSys, BlockSys.condOf, Blk.cond, hX, hA, hB₀, hu, and_false,
            ↓reduceIte, mul_zero]
      · rw [mem_powersetCard] at hB₀
        refine sum_eq_zero fun u _ => ?_
        simp only [triSys, BlockSys.condOf, Blk.cond, hX, hA, true_and]
        rw [ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hB₀, mul_zero]
    · rw [mem_powersetCard_univ] at hA
      simp [triSys, BlockSys.condOf, Blk.cond, hA]
  · rw [mem_powersetCard_univ] at hX
    simp [triSys, BlockSys.condOf, Blk.cond, hX]

private lemma sum_iAdd2 (s a b : ℕ) (y : Sym2 (Fin n) → Bool) :
    ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B₁ : Finset (Fin n), ∑ v,
        (#((triSys n s a b).load (Blk.iAdd2 X A w B₁ v)) : ℝ) *
          (triSys n s a b).condOf (Blk.iAdd2 X A w B₁ v) y =
      ∑ _X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s * (4 / pO n a *
        ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w, 4 / pI a b *
          ∑ B₁ ∈ A.powersetCard (b - 1), ∑ v ∈ A \ B₁, (#(crossEdges {w} {v}) : ℝ)) := by
  simp only [mul_sum]
  refine sum_eq_sum_mem _ _ _ (fun X hX => ?_) (fun X hX => ?_)
  · rw [mem_powersetCard_univ] at hX
    refine sum_eq_sum_mem _ _ _ (fun A hA => ?_) (fun A hA => ?_)
    · rw [mem_powersetCard_univ] at hA
      refine sum_congr rfl fun w _ => ?_
      refine sum_eq_sum_mem _ _ _ (fun B₁ hB₁ => ?_) (fun B₁ hB₁ => ?_)
      · rw [mem_powersetCard] at hB₁
        refine sum_eq_sum_mem _ _ _ (fun v hv => ?_) (fun v hv => ?_)
        · simp only [triSys, BlockSys.condOf, Blk.load, Blk.cond, hX, hA, hB₁, hv, and_self,
            ↓reduceIte]
          ring
        · simp only [triSys, BlockSys.condOf, Blk.cond, hX, hA, hB₁, hv, and_false,
            ↓reduceIte, mul_zero]
      · rw [mem_powersetCard] at hB₁
        refine sum_eq_zero fun v _ => ?_
        simp only [triSys, BlockSys.condOf, Blk.cond, hX, hA, true_and]
        rw [ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hB₁, mul_zero]
    · rw [mem_powersetCard_univ] at hA
      simp [triSys, BlockSys.condOf, Blk.cond, hA]
  · rw [mem_powersetCard_univ] at hX
    simp [triSys, BlockSys.condOf, Blk.cond, hX]

/-- A residual candidate is a pair of distinct vertices. -/
private lemma not_isDiag_of_mem_candPairs {G : SimpleGraph (Fin n)} {X B : Finset (Fin n)}
    {w : Fin n} {e : Sym2 (Fin n)} (he : e ∈ candPairs G X B w) : ¬ e.IsDiag := by
  classical
  unfold candPairs at he
  rw [Finset.mem_filter] at he
  exact he.2.1

/-- A final block loads its pair exactly when it is off the diagonal, which every active one is. -/
private lemma card_filter_singleton_mul_ite {e : Sym2 (Fin n)} {C : Finset (Sym2 (Fin n))}
    (hC : ∀ e ∈ C, ¬ e.IsDiag) (c : ℝ) :
    (#(({e} : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag) : ℝ) * (if e ∈ C then c else 0)
      = if e ∈ C then c else 0 := by
  by_cases he : e ∈ C
  · simp [Finset.filter_singleton, he, hC e he]
  · simp [he]

private lemma sum_fin (s a b : ℕ) (y : Sym2 (Fin n) → Bool) :
    ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B : Finset (Fin n), ∑ e,
        (#((triSys n s a b).load (Blk.fin X A w B e)) : ℝ) *
          (triSys n s a b).condOf (Blk.fin X A w B e) y =
      ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s * (4 / pO n a *
        ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w, 4 / pI a b *
          ∑ B ∈ A.powersetCard b, (#(candPairs (graphOf y) X B w) : ℝ)) := by
  simp only [mul_sum]
  refine sum_eq_sum_mem _ _ _ (fun X hX => ?_) (fun X hX => ?_)
  · rw [mem_powersetCard_univ] at hX
    refine sum_eq_sum_mem _ _ _ (fun A hA => ?_) (fun A hA => ?_)
    · rw [mem_powersetCard_univ] at hA
      refine sum_congr rfl fun w _ => ?_
      refine sum_eq_sum_mem _ _ _ (fun B hB => ?_) (fun B hB => ?_)
      · rw [mem_powersetCard] at hB
        have hD : crossEdges X B ∪ crossEdges {w} B ⊆ crossEdges X A ∪ crossEdges {w} B :=
          union_subset_union (crossEdges_mono hB.1) subset_rfl
        simp only [triSys, BlockSys.condOf, Blk.load, Blk.cond, Blk.inn, hX, hA, hB, true_and,
          candPairs_fillRec y hD,
          card_filter_singleton_mul_ite (fun _ he => not_isDiag_of_mem_candPairs he)]
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        ring
      · rw [mem_powersetCard] at hB
        refine sum_eq_zero fun e _ => ?_
        simp only [triSys, BlockSys.condOf, Blk.cond, hX, hA, true_and]
        rw [ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hB, mul_zero]
    · rw [mem_powersetCard_univ] at hA
      simp [triSys, BlockSys.condOf, Blk.cond, hA]
  · rw [mem_powersetCard_univ] at hX
    simp [triSys, BlockSys.condOf, Blk.cond, hX]


/-- **The triangle blocks** cost at most `9 s n²`. -/
private lemma sum_tri_le {s a b : ℕ} (h : Sizes n s a b) (y : Sym2 (Fin n) → Bool) :
    ∑ X : Finset (Fin n), ∑ z, ∑ u, ∑ v, (#((triSys n s a b).load (Blk.tri X z u v)) : ℝ) *
      (triSys n s a b).condOf (Blk.tri X z u v) y ≤ 9 * (s : ℝ) * (n : ℝ) ^ 2 := by
  have hK := kS_pos h.s_le_n
  calc _ ≤ ∑ X : Finset (Fin n), ∑ z, ∑ _u : Fin n, ∑ _v : Fin n,
        (if #X = s ∧ z ∈ X then 9 / kS n s else 0) := by
        refine sum_le_sum fun X _ => sum_le_sum fun z _ => sum_le_sum fun u _ =>
          sum_le_sum fun v _ => ?_
        simp only [triSys, BlockSys.condOf, Blk.load, Blk.cond]
        split_ifs
        · have h3 : (#(({s(z, u), s(z, v), s(u, v)} : Finset (Sym2 (Fin n))).filter
              fun e => ¬ e.IsDiag) : ℝ) ≤ 3 := by
            exact_mod_cast (card_filter_le _ _).trans card_le_three
          calc _ ≤ 3 * (3 / kS n s) :=
                mul_le_mul_of_nonneg_right h3 (div_nonneg (by norm_num) hK.le)
            _ = 9 / kS n s := by ring
        · simp
    _ = ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, ∑ _z ∈ X, (n : ℝ) ^ 2 * (9 / kS n s) := by
        refine sum_eq_sum_mem _ _ _ (fun X hX => ?_) (fun X hX => ?_)
        · rw [mem_powersetCard_univ] at hX
          refine sum_eq_sum_mem _ _ _ (fun z hz => ?_) (fun z hz => ?_)
          · simp [hX, hz]
            ring
          · simp [hz]
        · rw [mem_powersetCard_univ] at hX
          simp [hX]
    _ = 9 * s * n ^ 2 := by
        rw [sum_congr rfl fun X hX => by rw [sum_const, (mem_powersetCard_univ.1 hX)], sum_const,
          card_powersetCard, card_fin]
        unfold kS at hK ⊢
        simp only [nsmul_eq_mul]
        field_simp

/-- **The residual blocks** of a sample `X` cost `outerC X / K`. -/
private lemma sum_nonTri (s a b : ℕ) (y : Sym2 (Fin n) → Bool) :
    ∑ X : Finset (Fin n), ∑ A₀ : Finset (Fin n),
        (#((triSys n s a b).load (Blk.oSetup X A₀)) : ℝ) *
          (triSys n s a b).condOf (Blk.oSetup X A₀) y
      + ∑ X : Finset (Fin n), ∑ A₀ : Finset (Fin n), ∑ v,
        (#((triSys n s a b).load (Blk.oAdd1 X A₀ v)) : ℝ) *
          (triSys n s a b).condOf (Blk.oAdd1 X A₀ v) y
      + ∑ X : Finset (Fin n), ∑ A₁ : Finset (Fin n), ∑ v,
        (#((triSys n s a b).load (Blk.oAdd2 X A₁ v)) : ℝ) *
          (triSys n s a b).condOf (Blk.oAdd2 X A₁ v) y
      + ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B₀ : Finset (Fin n),
        (#((triSys n s a b).load (Blk.iSetup X A w B₀)) : ℝ) *
          (triSys n s a b).condOf (Blk.iSetup X A w B₀) y
      + ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B₀ : Finset (Fin n), ∑ u,
        (#((triSys n s a b).load (Blk.iAdd1 X A w B₀ u)) : ℝ) *
          (triSys n s a b).condOf (Blk.iAdd1 X A w B₀ u) y
      + ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B₁ : Finset (Fin n), ∑ v,
        (#((triSys n s a b).load (Blk.iAdd2 X A w B₁ v)) : ℝ) *
          (triSys n s a b).condOf (Blk.iAdd2 X A w B₁ v) y
      + ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B : Finset (Fin n), ∑ e,
        (#((triSys n s a b).load (Blk.fin X A w B e)) : ℝ) *
          (triSys n s a b).condOf (Blk.fin X A w B e) y
      = ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s * outerC s a b y X := by
  rw [sum_oSetup, sum_oAdd1, sum_oAdd2, sum_iSetup, sum_iAdd1, sum_iAdd2, sum_fin,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  unfold outerC innerC
  simp only [mul_add, sum_add_distrib]
  ring

/-- **The averaging and sampling step**: summed over the samples, the outer continuation costs
at most `K C(n, a) · 16 n (b² + (a/b)² (b + b²/s))`. -/
private lemma sum_sum_innerC_le {s a b : ℕ} (h : Sizes n s a b) (y : Sym2 (Fin n) → Bool) :
    ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, ∑ A ∈ (univ : Finset (Fin n)).powersetCard a,
        ∑ w, innerC a b y X A w
      ≤ kS n s * (n.choose a : ℝ) * (16 * (n : ℝ) *
          ((b : ℝ) ^ 2 + ((a : ℝ) / b) ^ 2 * ((b : ℝ) + (b : ℝ) ^ 2 / s))) := by
  have hCab : (0 : ℝ) < (a.choose b : ℝ) := by
    have := h.two_b_le_a
    exact_mod_cast Nat.choose_pos (by omega)
  have hs : (0 : ℝ) < s := by exact_mod_cast h.one_le_s
  have hb : (0 : ℝ) < b := by
    have := h.two_le_b
    exact_mod_cast (by omega : 0 < b)
  set c₁ : ℝ := 16 * ((b : ℝ) ^ 2 + ((a : ℝ) / b) ^ 2 * b) with hc₁
  set c₂ : ℝ := 16 * ((a : ℝ) / b) ^ 2 / (a.choose b : ℝ) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hswap : ∑ X ∈ (univ : Finset (Fin n)).powersetCard s,
        ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w,
          ∑ B ∈ A.powersetCard b, (#(candPairs (graphOf y) X B w) : ℝ)
      = ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ B ∈ A.powersetCard b,
          ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, ∑ w,
            (#(candPairs (graphOf y) X B w) : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_congr rfl fun X _ => sum_comm]
    exact sum_comm
  have hsamp : ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ B ∈ A.powersetCard b,
        ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, ∑ w, (#(candPairs (graphOf y) X B w) : ℝ)
      ≤ ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ _B ∈ A.powersetCard b,
          (n.choose s : ℝ) * n * (b : ℝ) ^ 2 / s := by
    refine sum_le_sum fun A _ => sum_le_sum fun B hB => ?_
    have := sum_card_candPairs_le (graphOf y) B h.one_le_s
    rwa [(mem_powersetCard.1 hB).2] at this
  calc _ ≤ ∑ X ∈ (univ : Finset (Fin n)).powersetCard s,
        ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w,
          (c₁ + c₂ * ∑ B ∈ A.powersetCard b, (#(candPairs (graphOf y) X B w) : ℝ)) := by
        refine sum_le_sum fun X _ => sum_le_sum fun A hA => sum_le_sum fun w _ => ?_
        refine (innerC_le h y X A (mem_powersetCard_univ.1 hA) w).trans (le_of_eq ?_)
        rw [hc₁, hc₂]
        ring
    _ = (n.choose s : ℝ) * (n.choose a) * n * c₁ + c₂ *
          ∑ X ∈ (univ : Finset (Fin n)).powersetCard s,
            ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w,
              ∑ B ∈ A.powersetCard b, (#(candPairs (graphOf y) X B w) : ℝ) := by
        simp only [sum_add_distrib, sum_const, card_powersetCard, card_fin, nsmul_eq_mul,
          ← mul_sum]
        ring
    _ ≤ (n.choose s : ℝ) * (n.choose a) * n * c₁ + c₂ *
          ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ _B ∈ A.powersetCard b,
            (n.choose s : ℝ) * n * (b : ℝ) ^ 2 / s := by
        rw [hswap]
        gcongr
    _ = _ := by
        rw [sum_congr rfl fun A hA => by rw [sum_const, card_powersetCard,
          (mem_powersetCard_univ.1 hA)], sum_const, card_powersetCard, card_fin]
        unfold kS
        simp only [nsmul_eq_mul, hc₁, hc₂]
        field_simp
        ring

/-- **The negative cost.** -/
theorem negCost_le {s a b : ℕ} (h : Sizes n s a b) (y : Sym2 (Fin n) → Bool) :
    ∑ blk, (#((triSys n s a b).load blk) : ℝ) * (triSys n s a b).condOf blk y
      ≤ 9 * (s : ℝ) * (n : ℝ) ^ 2 + 16 * (((a : ℝ) * s) ^ 2 + ((n : ℝ) / a) ^ 2 *
          ((a : ℝ) * (s : ℝ) ^ 2 + 16 * (n : ℝ) *
            ((b : ℝ) ^ 2 + ((a : ℝ) / b) ^ 2 * ((b : ℝ) + (b : ℝ) ^ 2 / s)))) := by
  have hK := kS_pos h.s_le_n
  have hCna : (0 : ℝ) < (n.choose a : ℝ) := by
    have := h.two_a_le_n
    exact_mod_cast Nat.choose_pos (by omega)
  set R : ℝ := 16 * (n : ℝ) * ((b : ℝ) ^ 2 + ((a : ℝ) / b) ^ 2 * ((b : ℝ) + (b : ℝ) ^ 2 / s))
    with hR
  have hbound : ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s * outerC s a b y X
      ≤ 16 * (((a : ℝ) * s) ^ 2 + ((n : ℝ) / a) ^ 2 * ((a : ℝ) * (s : ℝ) ^ 2 + R)) := by
    calc _ ≤ ∑ X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s *
          (16 * (((a : ℝ) * s) ^ 2 + ((n : ℝ) / a) ^ 2 * ((a : ℝ) * (s : ℝ) ^ 2 +
            (∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w, innerC a b y X A w)
              / (n.choose a : ℝ)))) := by
          refine sum_le_sum fun X hX => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact outerC_le h y X (mem_powersetCard_univ.1 hX)
      _ = 16 * (((a : ℝ) * s) ^ 2 + ((n : ℝ) / a) ^ 2 * ((a : ℝ) * (s : ℝ) ^ 2)) +
          16 * ((n : ℝ) / a) ^ 2 / (kS n s * (n.choose a : ℝ)) *
            ∑ X ∈ (univ : Finset (Fin n)).powersetCard s,
              ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, ∑ w, innerC a b y X A w := by
          have hc : ∑ _X ∈ (univ : Finset (Fin n)).powersetCard s, 1 / kS n s *
              (16 * (((a : ℝ) * s) ^ 2 + ((n : ℝ) / a) ^ 2 * ((a : ℝ) * (s : ℝ) ^ 2)))
              = 16 * (((a : ℝ) * s) ^ 2 + ((n : ℝ) / a) ^ 2 * ((a : ℝ) * (s : ℝ) ^ 2)) := by
            rw [sum_const, card_powersetCard, card_fin, nsmul_eq_mul]
            unfold kS at hK ⊢
            field_simp
          rw [mul_sum, ← hc, ← sum_add_distrib]
          refine sum_congr rfl fun X _ => ?_
          ring
      _ ≤ 16 * (((a : ℝ) * s) ^ 2 + ((n : ℝ) / a) ^ 2 * ((a : ℝ) * (s : ℝ) ^ 2)) +
          16 * ((n : ℝ) / a) ^ 2 / (kS n s * (n.choose a : ℝ)) *
            (kS n s * (n.choose a : ℝ) * R) := by
          gcongr
          exact sum_sum_innerC_le h y
      _ = _ := by
          field_simp
          ring
  rw [sum_blk]
  linarith [sum_tri_le h y, sum_nonTri s a b y]

end QuantumQueryProblems.Triangle.Upper
