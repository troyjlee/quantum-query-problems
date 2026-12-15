import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.AfterFirst

set_option linter.style.header false

/-!
# Deferring columns with large preliminary predictions

The fitted support pays for all deferred columns by its degree sum.
On undeferred columns clipping the prediction at the neighbor cap cannot
increase squared error.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S T : Finset V}
variable {P s m q t e h θ Z D : ℝ} {k : ℕ} {x : V → Bool}

def deferred (G : SimpleGraph V) [DecidableRel G.Adj] (B S : Finset V) (Z : ℝ) :=
  B.filter fun u => Z < prediction G S u

def centerAt (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (θ : ℝ) (u : V) :=
  if u ∈ T then 0 else min θ (prediction G S u)

theorem centerAt_bound (G : SimpleGraph V) [DecidableRel G.Adj] (B S : Finset V)
    (hZ : 0 ≤ Z) (hθ : 0 ≤ θ) {u : V} (hu : u ∈ B) :
    0 ≤ centerAt G S (deferred G B S Z) θ u ∧
    centerAt G S (deferred G B S Z) θ u ≤ Z ∧
    centerAt G S (deferred G B S Z) θ u ≤ θ := by
  unfold centerAt
  split
  · exact ⟨le_rfl,hZ,hθ⟩
  next hn =>
    exact ⟨le_min hθ (prediction_nonneg _ _ _), (min_le_right _ _).trans
      (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hu,h⟩)),min_le_left _ _⟩

theorem center_error (bip : Sides G A B) (ht : T ⊆ B)
    (hθ : ∀ u, prediction G (A ∩ marked x) u ≤ θ) (S : Finset V) :
    ∑ u ∈ B, (prediction (isolate G T) (A ∩ marked x) u - centerAt G S T θ u) ^ 2 ≤
      ∑ u ∈ B, (prediction G (A ∩ marked x) u - prediction G S u) ^ 2 := by
  refine sum_le_sum fun u hu => ?_
  unfold centerAt
  split
  next hm =>
    have he : (isolate G T).neighborFinset u = ∅ := eq_empty_of_forall_notMem
      fun _ hv => (((isolate G T).mem_neighborFinset _ _).mp hv).2.1 hm
    simp [prediction,nbrCount,he,sq_nonneg]
  next hm =>
    have hg : (isolate G T).neighborFinset u = G.neighborFinset u := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.1,fun h => ⟨h,hm,fun hv =>
        disjoint_left.mp bip.disj (bip.col hu h) (ht hv)⟩⟩
    have hc : prediction (isolate G T) (A ∩ marked x) u = prediction G (A ∩ marked x) u := by
      simp only [prediction,nbrCount,hg]
    rw [hc]
    rcases le_total θ (prediction G S u) with h | h
    · rw [min_eq_left h,sub_sq_comm,sub_sq_comm _ (prediction G S u)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (hθ u)) (by gcongr) 2
    · rw [min_eq_right h]

theorem predicted_sum (bip : Sides G A B) (hd : ∀ i ∈ A, (G.degree i : ℝ) ≤ D)
    (S : Finset V) :
    ∑ u ∈ B, prediction G S u ≤ (S ∩ A).card * D := by
  rw [inter_comm S]
  rw [sum_congr rfl (fun u hu => (restrict_count bip S hu).symm)]
  simp only [count_eq_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => le_trans ?_ (hd i (mem_inter.mp hi).1)
  unfold entry
  rw [sum_boole,← G.card_neighborFinset_eq_degree]
  exact Nat.cast_le.mpr (card_le_card fun u hu =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp hu).2.symm)

theorem Context.count_deferred (c : Context G A B k P m s q t) (hp : 128 ≤ P)
    (hS : ((S ∩ A).card : ℝ) ≤ A.card * (P * s ^ 2)) :
    ((deferred G B S (P ^ 405 * (s ^ 2 * (m / B.card)))).card : ℝ) ≤ B.card / P ^ 403 := by
  let Z := P ^ 405 * (s ^ 2 * (m / B.card))
  let T := deferred G B S Z
  obtain ⟨ha,hb,hm,hs,_,_,_⟩ := c.scale
  have hp' : 0 < P := by linarith
  have hZ : 0 < Z := by unfold Z; positivity
  apply le_of_mul_le_mul_right _ hZ
  calc
    _ = ∑ _ ∈ T, Z := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ u ∈ T, prediction G S u := sum_le_sum fun _ hu => (mem_filter.mp hu).2.le
    _ ≤ ∑ u ∈ B, prediction G S u :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => prediction_nonneg _ _ u)
    _ ≤ (S ∩ A).card * (P * (m / A.card)) := predicted_sum c.sides c.degrees.row S
    _ ≤ A.card * (P * s ^ 2) * (P * (m / A.card)) := by gcongr
    _ = _ := by unfold Z; field_simp

theorem preview_error (a : ℕ) (hp : 128 ≤ P) (he : 0 < e) (s : ℝ) :
    errorCap a (P * s ^ 2) (e / P ^ 2000) ≤ rowCap a s P * e / (P ^ 815) ^ 2 := by
  have hp' : 1 ≤ P := by linarith
  have h : 104 ≤ P ^ 370 := (by linarith : (104 : ℝ) ≤ P).trans (le_self_pow₀ hp' (by decide))
  calc
    _ = 104 * (rowCap a s P * e) / P ^ 2000 := by unfold rowCap errorCap; ring
    _ ≤ P ^ 370 * (rowCap a s P * e) / P ^ 2000 := by unfold rowCap; gcongr
    _ = _ := by field_simp

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
