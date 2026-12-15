import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.DegreeBucketsBasic

set_option linter.style.header false

/-!
# Passing the local promises to an active bucket

A positive input may satisfy the promises only on the bucket containing its
active witness. On a negative input, the checked count and the current volume
give the two separate bounds for the minimum in the active count.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {m s q P t ε U v : ℝ} {k L l : ℕ}

namespace DegreeBuckets

variable (D : DegreeBuckets G A B P m s t)

variable {F : Bucket.Filter V} {x : V → Bool}

theorem active_valid (hf : Bucket.Valid F B U) (i : ℕ) : Bucket.Valid (D.active F i) B U := by
  obtain ⟨⟨h⟩,hsub,hB⟩ := hf
  refine ⟨⟨h.support, h.small, ?_⟩, fun y u hy => hsub y u (D.active_sub F i y u hy), ?_⟩
  · intro u y z hEq
    unfold active
    rw [h.apply_eq _ y z hEq]
  · intro y u hu
    rw [D.active_col F i hu y]
    exact hB y u hu

theorem restricted_degree {T : Finset V} {d : ℝ} (hd : 0 ≤ d)
    (bound : ∀ u ∈ T, (G.degree u : ℝ) ≤ d) (u : V) (hu : u ∈ A) :
    ((isolate G (A \ T)).degree u : ℝ) ≤ d := by
  by_cases h : u ∈ T
  · have le : isolate G (A \ T) ≤ G := fun _ _ e => e.1
    exact (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le le)).trans (bound u h)
  have hzero : (isolate G (A \ T)).neighborFinset u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    exact (((isolate G _).mem_neighborFinset _ _).mp hw).2.1 (mem_sdiff.mpr ⟨hu,h⟩)
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hzero,card_empty,Nat.cast_zero]
  exact hd

theorem frame (c : Context G A B k P m s q t)
    (dense : ActiveVolume.Scale A.card B.card m s t)
    (hf : Bucket.Valid F B U) (hu : 1 ≤ U) (hs : U ≤ P ^ 520 * ActiveVolume.cost A.card B.card t)
    (hv : 1 ≤ v) (i : ℕ) (hi : i ∈ D.idx) :
    Bucket.Frame (D.graph i) A B (D.active F i) k P m s t (D.group i) v U := by
  have cap := c.degrees.mono (D.graph_le i)
  have hp : 0 < P := by linarith [D.two]
  have hg := zero_lt_one.trans_le (D.group_one i hi)
  have hm := dense.hm
  exact ⟨c.sides.mono (D.graph_le i), ⟨cap.nbrs,restricted_degree (by positivity) (D.upper i hi),
    cap.col⟩, dense,c.one,D.group_one i hi,D.kept i hi,hv,D.active_valid hf i,hu,hs,c.sample⟩

theorem active_rows (F : Bucket.Filter V) (i : ℕ) (x : V → Bool) :
    A ∩ marked (D.active F i x) ⊆ D.rows i := by
  intro u hu
  obtain ⟨ha,hx⟩ := mem_inter.mp hu
  have hx' := (mem_filter.mp hx).2
  have hb := disjoint_left.mp D.orig.disj ha
  by_contra h
  simp [active,h,hb] at hx'

theorem active_count (dense : ActiveVolume.Scale A.card B.card m s t)
    (hf : Bucket.Valid F B U) (hcap : ((A ∩ marked x).card : ℝ) ≤ A.card * (P * s ^ 2))
    (hvol : s ^ 2 * m / t ^ 2 ≤ v ∨ volume G A (F x) ≤ v * t ^ 2)
    (i : ℕ) (hi : i ∈ D.idx) :
    ((A ∩ marked (D.active F i x)).card : ℝ) ≤
      P * ActiveVolume.count A.card m s t (D.group i) v := by
  let T := A ∩ marked (D.active F i x)
  have ha := dense.ha
  have hs := dense.hs
  have hm := dense.hm
  have ht := dense.ht
  have hp : 0 < P := by linarith [D.two]
  have hg := zero_lt_one.trans_le (D.group_one i hi)
  have hF : T ⊆ A ∩ marked (F x) := by
    intro u hu
    obtain ⟨hA,hx⟩ := mem_inter.mp hu
    exact mem_inter.mpr ⟨hA,mem_filter.mpr ⟨mem_univ _,D.active_sub F i x u (mem_filter.mp hx).2⟩⟩
  have hT : T ⊆ A ∩ marked x := by
    intro u hu
    obtain ⟨hA,hx⟩ := mem_inter.mp (hF hu)
    exact mem_inter.mpr ⟨hA,mem_filter.mpr ⟨mem_univ _,hf.2.1 x u (mem_filter.mp hx).2⟩⟩
  have h1 : (T.card : ℝ) ≤ P * (A.card * s ^ 2) :=
    (Nat.cast_le.mpr (card_le_card hT)).trans (hcap.trans (by ring_nf; exact le_rfl))
  unfold ActiveVolume.count
  rw [mul_min_of_nonneg _ _ hp.le]
  refine le_min h1 ?_
  rcases hvol with h | h
  · have hv : ActiveVolume.scale m s t (D.group i) ≤ v := by
      unfold ActiveVolume.scale
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right (sq_nonneg _) (D.group_one i hi))).trans h
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    rw [le_div_iff₀ (zero_lt_one.trans_le (D.kept i hi))]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have h2 : (T.card : ℝ) ≤
      2 * (A.card * s ^ 2 * v / ActiveVolume.scale m s t (D.group i)) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < m / (2 * (A.card * D.group i)))
    calc
      _ = ∑ _ ∈ T, m / (2 * (A.card * D.group i)) := by simp
      _ ≤ ∑ u ∈ T, (G.degree u : ℝ) :=
        sum_le_sum fun u hu => D.lower i hi u (D.active_rows F i x hu)
      _ ≤ volume G A (F x) := by
        rw [volume_eq,markedVol,Nat.cast_sum]
        exact sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ v * t ^ 2 := h
      _ = _ := by unfold ActiveVolume.scale; field_simp
  exact h2.trans (mul_le_mul_of_nonneg_right D.two (by linarith [Nat.cast_nonneg (α := ℝ) T.card]))

theorem input (c : Context G A B k P m s q t)
    (dense : ActiveVolume.Scale A.card B.card m s t)
    (hf : Bucket.Valid F B U) (hx : LocalInput G A B k P m s q t x)
    (hvol : ¬HasCollision G x → s ^ 2 * m / t ^ 2 ≤ v ∨ volume G A (F x) ≤ v * t ^ 2)
    (i : ℕ) (hi : i ∈ D.idx) (hgood : ¬HasCollision G x ∨ HasCollision (D.graph i) (F x)) :
    Bucket.Input (D.graph i) A B (D.active F i) P m s t (D.group i) v x := by
  refine ⟨hx.1.1.mono (D.graph_le i) (Subset.refl _) (Subset.refl _),hx.2.1,fun hn => ?_⟩
  have hg : ¬HasCollision G x := by
    rcases hgood with h | ⟨u,w,e,hu,hw⟩
    · exact h
    · exact (hn ⟨u,w,e,hf.2.1 x u hu,hf.2.1 x w hw⟩).elim
  refine ⟨fun u => ?_, D.active_count dense hf hx.2.1 (hvol hg) i hi⟩
  have hs := c.scale.hs
  exact (Nat.cast_le.mpr (nbr_mono (D.graph_le i) A x u)).trans ((hx.2.2 hg u).trans
    (div_le_div_of_nonneg_left (by positivity) dense.ht
      (sampleTime_le k (by linarith [D.two]) dense.ht)))

end DegreeBuckets

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
