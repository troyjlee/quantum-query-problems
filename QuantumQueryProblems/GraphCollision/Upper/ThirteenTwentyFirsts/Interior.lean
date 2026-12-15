import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.LargeColumns

set_option linter.style.header false

/-!
# Combining the two cuts and the low-volume child

A preliminary row exception, a deferred column and a final row exception
are tested only once each after taking unions. The resulting sets leave
room for the exceptional sets produced by rectangle pruning.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {A B S Y T : Finset V}
variable {P m s q t ε : ℝ} {x : V → Bool}

def Narrow (G : SimpleGraph V) (A B : Finset V) (P u w : ℝ) (x : V → Bool) :
    SplitOutput V → Prop
  | none => HasCollision G x
  | some (S,T,F,K) =>
    S ⊆ A ∧ (S.card : ℝ) ≤ A.card / P ^ 402 ∧
    T ⊆ B ∧ (T.card : ℝ) ≤ B.card / P ^ 402 ∧ F ≤ G ∧ K ≤ G ∧
    (¬HasCollision G x → volume F A x ≤ u / P ^ 10 ∧ volume F B x ≤ w ∧
      volume K A x ≤ u ∧ volume K B x ≤ w / P ^ 10) ∧
    (HasCollision G x → Incident G S x ∨ Incident G T x ∨
      HasCollision F x ∨ HasCollision K x)

omit [Fintype V] in
theorem merge_card {r : ℕ} (hp : 128 ≤ P)
    (hS : (S.card : ℝ) ≤ A.card / P ^ (r + 1))
    (hY : (Y.card : ℝ) ≤ A.card / P ^ (r + 1)) :
    ((S ∪ Y).card : ℝ) ≤ A.card / P ^ r := by
  have hp' : 0 < P := by linarith
  have h := (Nat.cast_le (α := ℝ) |>.mpr (card_union_le S Y))
  rw [Nat.cast_add] at h
  refine (h.trans (add_le_add hS hY)).trans ?_
  rw [← add_div,pow_succ]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) A.card]

open Classical in
def joinFinish (H : SimpleGraph V) (A Y T : Finset V) (P : ℝ) : FinishOutput V → SplitOutput V
  | none => none
  | some (S,F) =>
    if S ⊆ A ∧ (S.card : ℝ) ≤ A.card / P ^ 815 ∧ F ≤ H then
      some (Y ∪ S,T,F,⊥)
    else none

open Classical in
theorem join_correct (hp : 128 ≤ P) (hm : 0 < m) (hq : 0 < q)
    (hY : Y ⊆ A) (hy : (Y.card : ℝ) ≤ A.card / P ^ 500)
    (hT : T ⊆ B) (ht : (T.card : ℝ) ≤ B.card / P ^ 403)
    (hv : ¬ HasCollision G x → volume G B x ≤ q * m)
    {o : FinishOutput V}
    (ok : ¬HasCollision G x ∨ HasCollision (isolate (isolate G Y) T) x →
      Finish (isolate (isolate G Y) T) A (P ^ 815) (s ^ 2 * m / P ^ 10) x o) :
    Narrow G A B P (s ^ 2 * m) (q * m) x (joinFinish (isolate (isolate G Y) T) A Y T P o) := by
  have sub : isolate (isolate G Y) T ≤ G := fun _ _ e => e.1.1
  have hp' : 1 ≤ P := by linarith
  rcases o with _ | ⟨S,F⟩
  · change HasCollision G x
    by_contra hn
    exact hn (HasCollision.mono sub (ok (.inl hn)))
  rw [joinFinish]
  split
  next good =>
    obtain ⟨hs,hsmall,hF⟩ := good
    have low := hF.trans sub
    refine ⟨union_subset hY hs,merge_card hp (hy.trans ?_) (hsmall.trans ?_),
      hT,ht.trans ?_,low,bot_le,?_,?_⟩
    · gcongr; norm_num
    · gcongr; norm_num
    · gcongr; norm_num
    · intro hn
      simp only [bottom_volume]
      exact ⟨(ok (.inl hn)).2.2.2.1 (noCollision_mono sub hn),
        (volume_mono low B x).trans (hv hn),by positivity,by positivity⟩
    · intro hc
      rcases incident_or_survive Y hc with hi | hy'
      · exact .inl (hi.mono le_rfl subset_union_left)
      rcases incident_or_survive T hy' with hi | ht'
      · exact .inr (.inl (hi.mono (fun _ _ e => e.1) (Subset.refl _)))
      rcases (ok (.inr ht')).2.2.2.2 ht' with hi | hf
      · exact .inl (hi.mono sub subset_union_right)
      · exact .inr (.inr (.inl hf))
  next bad =>
    change HasCollision G x
    by_contra hn
    exact bad ⟨(ok (.inl hn)).1,(ok (.inl hn)).2.1,(ok (.inl hn)).2.2.1⟩

def interiorQuota (P t : ℝ) := previewQuota P t + estimatorQuota P t

theorem interior_budget (hp : 128 ≤ P) (ht : 1 ≤ t) :
    (interiorQuota P t : ℝ) ≤ 4 * P ^ 4200 * t := by
  have hp' : 1 ≤ P := by linarith
  have h : 1 ≤ P ^ 4200 * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp') ht
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ P ^ 4200 * t)
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ P ^ 2500 * t)
  have h3 := pow_le_pow_right₀ hp' (by decide : 2500 ≤ 4200)
  unfold interiorQuota previewQuota estimatorQuota
  rw [Nat.cast_add]
  linarith only [h,h1,h2,mul_le_mul_of_nonneg_right h3 (zero_le_one.trans ht)]

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
