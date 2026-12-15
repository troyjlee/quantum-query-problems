import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.PreviewBudget

set_option linter.style.header false

/-!
# What survives the first row deletion

The estimator uses a fixed set of eligible row pairs chosen before the
first cut. Both its marked energy and its omitted mass remain bounded
under arbitrary subsequent edge deletions.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B Y : Finset V} {P s m q t e h θ u w M ε : ℝ} {k L l : ℕ}
variable {x : V → Bool}

open Classical in
omit [DecidableEq V] in
theorem Context.mono (c : Context G A B k P m s q t) (sub : H ≤ G) :
    Context H A B k P m s q t :=
  ⟨c.sides.mono sub,c.degrees.mono sub,c.scale,c.size,c.cols,c.one,c.high,c.cap,c.sample⟩

omit [DecidableEq V] in
theorem Context.one_scale (c : Context G A B k P m s q t) : 1 ≤ m / t ^ 2 := by
  have h := c.scale
  have ht := h.ht
  exact (one_le_div (by positivity)).mpr
    (h.rows.trans (mul_le_of_le_one_left h.hm.le (h.order.trans h.hq1)))

theorem Variance.Tail.restrict_graph (sub : H ≤ G) {L Q U W : ℝ}
    (h : Tail B (rowCodegree G) L Q U W) : Tail B (rowCodegree H) L Q U W := by
  intro i hi
  refine le_trans (sum_le_sum fun j _ => ?_) (h i hi)
  unfold large
  have hle := Model.codegree_mono sub i j
  split_ifs with h₁ h₂
  · exact hle
  · exact (h₂ (h₁.trans hle)).elim
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem energy_after (sub : H ≤ isolate G Y) (hM : 0 < M)
    (hd : ∀ i ∈ A, i ∉ Y → smallEnergy G A x u i ≤ 4 * M)
    (hb : ∀ i ∈ A, ∑ j ∈ A, band (rowCodegree G i j) u w ≤ M)
    {i : V} (hi : i ∈ A) :
    ∑ j ∈ (A ∩ marked x) ∩ partners G A w i, rowCodegree H i j ^ 2 ≤ 5 * M := by
  by_cases hy : i ∈ Y
  · have he : H.neighborFinset i = ∅ := eq_empty_of_forall_notMem fun j hj =>
      (sub ((H.mem_neighborFinset _ _).mp hj)).2.1 hy
    simp only [rowCodegree,commonNeighbors,he,empty_inter,card_empty,Nat.cast_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero]
    positivity
  have sub' : H ≤ G := fun _ _ e => (sub e).1
  have h0 (j : V) : 0 ≤ band (rowCodegree G i j) u w := by
    unfold band
    split_ifs <;> positivity
  have h1 : ∑ j ∈ (A ∩ marked x), band (rowCodegree G i j) u w ≤ M :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun j _ _ => h0 j)).trans (hb i hi)
  calc
    _ ≤ ∑ j ∈ (A ∩ marked x) ∩ partners G A w i,
        (clipped G u i j + band (rowCodegree G i j) u w) := by
      refine sum_le_sum fun j hj => ?_
      refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Model.codegree_mono sub' i j) 2) ?_
      have hw := (mem_filter.mp (mem_inter.mp hj).2).2
      rw [clipped,band,ite_eq_left hw]
      rcases lt_or_ge (rowCodegree G i j) u with hu | hu
      · simp [hu,hu.not_ge]
      · simp [hu,hu.not_gt]
    _ ≤ ∑ j ∈ A ∩ marked x, (clipped G u i j + band (rowCodegree G i j) u w) :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun j _ _ =>
        add_nonneg (clipped_nonneg _ _ _ _) (h0 j)
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h2 := add_le_add (hd i hi hy) h1
      unfold smallEnergy at h2
      linarith only [h2]

def frozenSet (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (m t s e : ℝ) :=
  partners G A (e ^ 2 / (A.card * s / t) / (m / A.card * (m / t ^ 2)))

theorem Context.count_cap (c : Context G A B k P m s q t) (hp : 1 ≤ P)
    (hx : LocalInput G A B k P m s q t x) (hn : ¬HasCollision G x)
    (sub : H ≤ G) (u : V) : prediction H (A ∩ marked x) u ≤ A.card * s / t := by
  have hs := c.scale.hs
  have ht := c.scale.ht
  refine (count_mono sub (Subset.refl _) u).trans ((hx.2.2 hn u).trans ?_)
  exact div_le_div_of_nonneg_left (by positivity) ht (sampleTime_le k hp ht)

theorem Context.frozen (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l)
    (pre : Preliminary (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e)
    (hc : Cubic (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e
      (cubicTolerance A.card B.card m s t))
    (pr : Pruned G A P (m / A.card) (m / t ^ 2) s (A.card * s / t) e)
    (hx : LocalInput G A B k P m s q t x) (hn : ¬HasCollision G x)
    {S : Finset V} (hy : PreviewGood G A B m s t P e x (Y, S)) (sub : H ≤ isolate G Y)
    (z : V → ℝ) :
    (estimator A.card B.card m s t P e z (frozenSet G A m t s e)).Frozen H A x := by
  have sub' : H ≤ G := fun _ _ h => (sub h).1
  have hp := o.pos
  have he := pre.pos
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := c.scale
  have hθ : 0 < A.card * s / t := by positivity
  have hd : 0 < m / A.card := by positivity
  have hl : (L : ℝ) ≤ P := by linarith [o.levels]
  refine ⟨?_,c.count_cap o.one hx hn sub',?_,?_⟩
  · exact hx.2.1.trans_eq (by simp only [estimator,rowCap]; ring)
  · exact fun _ hi => energy_after sub (by positivity) hy.2.2.1
      (fun _ hj => pr.middle pre hd c.one_scale hθ o.large hl o.level hj) hi
  · intro i hi
    have h := pr.omitted pre hc hd c.one_scale hθ o.large hi
    simp only [estimator,frozenSet]
    refine le_trans ?_ h
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    refine le_trans (sum_le_sum fun j _ => Model.codegree_mono sub' i j) ?_
    exact sum_le_sum_of_subset_of_nonneg
      (sdiff_subset_sdiff inter_subset_left (Subset.refl _)) (fun _ _ _ => Nat.cast_nonneg _)

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
