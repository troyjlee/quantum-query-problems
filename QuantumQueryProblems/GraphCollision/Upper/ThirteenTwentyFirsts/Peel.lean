import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.PeelCost

set_option linter.style.header false

/-!
# Both orientations of the peeling test

The second test uses the sampled columns as centers. In either orientation,
the only mark promise required by the quantum test is the original row
count, which has already been checked on both signs of the input.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} [DecidableRel G.Adj]
variable {A B X Y : Finset V}
variable {m s q t P ε : ℝ} {k L l : ℕ}

structure Removal (G H K : SimpleGraph V) [DecidableRel G.Adj]
    (A B X Y : Finset V) (k : ℕ) (P m s q t ε : ℝ) : Prop where
  sub : H ≤ G
  sub' : K ≤ H
  rows : X ⊆ A
  row_size : (X.card : ℝ) ≤ A.card / P ^ 402
  cols : Y ⊆ B
  col_size : (Y.card : ℝ) ≤ B.card / P ^ 402
  row_test : Procedure (peelQuota P t) (P ^ 2 * ε) (LocalInput G A B k P m s q t)
    (rectanglePost G H X)
  col_test : Procedure (peelQuota P t) (P ^ 2 * ε) (LocalInput G A B k P m s q t)
    (rectanglePost H K Y)
  row_cap : ∀ [DecidableRel K.Adj], Peeled K A (m / A.card) (m / B.card) (m / t ^ 2) s P
  col_cap : ∀ [DecidableRel K.Adj], Peeled K B (m / B.card) (m / A.card) (m / t ^ 2) s P

theorem Context.peel (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l)
    (hc : 1 ≤ reducedScale P (m / t ^ 2)) :
    ∃ H K X Y, Removal G H K A B X Y k P m s q t ε := by
  classical
  obtain ⟨p,p'⟩ := c.rectangles o hc
  have ev := p'.events
  rw [mul_comm (B.card : ℝ) (A.card : ℝ)] at ev
  obtain ⟨H,X,le,hx,hX,row_cap,row_test⟩ := Transpose.procedure p ev c.degrees o.amp
  have f := c.reverse_frame.mono le
  obtain ⟨K,Y,sub,hy,hY,col_cap,col_test⟩ := exists_rectangleProcedure p' f o.amp
  have herr : (L : ℝ) ^ 2 * (1 / 2) ^ l ≤ P ^ 2 * ε :=
    mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [o.levels]) 2)
      o.amp_small (by positivity) (sq_nonneg _)
  have count : ∀ x, LocalInput G A B k P m s q t x → ((A ∩ marked x).card : ℝ) ≤
      P * A.card * s ^ 2 := fun _ hx => hx.2.1.trans_eq (by ring)
  have hr := peel_budget o p c.scale.ha c.scale.hm c.one
  have hd := peel_budget o p' c.scale.hb c.scale.hm c.one
  refine ⟨H,K,X,Y,le,sub,hx,hX,hy,hY,?_,?_,?_,?_⟩
  · exact row_test.weaken (fun x hx _ => count x hx) (fun _ _ _ => id) hr herr
  · exact col_test.weaken (fun x hx _ => count x hx) (fun _ _ _ => id) hd herr
  · intro inst
    exact (peeled_of_caps p (c.degrees.mono le) row_cap).mono sub
  · intro inst
    exact peeled_of_caps p' (f.mono sub) col_cap

theorem LocalInput.guarded [DecidableRel K.Adj] {x : V → Bool}
    (hx : LocalInput G A B k P m s q t x) (le : K ≤ G)
    (guard : ¬HasCollision G x ∨ HasCollision K x) :
    LocalInput K A B k P m s q t x := by
  refine ⟨⟨hx.1.1.mono le (Subset.refl _) (Subset.refl _),?_⟩, hx.2.1,?_⟩
  · intro hn
    obtain ⟨ha,hb,hv,hw⟩ := hx.1.2 (guard.resolve_right hn)
    exact ⟨ha,hb,(volume_mono le A x).trans hv,(volume_mono le B x).trans hw⟩
  · intro hn u
    exact (Nat.cast_le.mpr (nbr_mono le A x u)).trans (hx.2.2 (guard.resolve_right hn) u)

theorem Removal.survives (r : Removal G H K A B X Y k P m s q t ε) {x : V → Bool}
    (a : rectanglePost G H X x false) (b : rectanglePost H K Y x false)
    (hc : HasCollision G x) : Incident G X x ∨ Incident G Y x ∨ HasCollision K x := by
  rcases a hc with h | hi
  · rcases b h with h' | hi'
    · exact .inr (.inr h')
    · exact .inr (.inl (Incident.mono hi' r.sub (Subset.refl _)))
  · exact .inl hi

open Classical in
def includeExceptions (K : SimpleGraph V) (A B X Y : Finset V) (P : ℝ) :
    SplitOutput V → SplitOutput V
  | none => none
  | some (S,T,F,J) =>
    if Small P A (X ∪ S) ∧ Small P B (Y ∪ T) ∧ F ≤ K ∧ J ≤ K then
      some (X ∪ S,Y ∪ T,F,J)
    else none

omit [Fintype V] in
theorem small_merge (hp : 128 ≤ P) (hx : X ⊆ A) (hy : Y ⊆ A)
    (hX : (X.card : ℝ) ≤ A.card / P ^ 402) (hY : (Y.card : ℝ) ≤ A.card / P ^ 402) :
    Small P A (X ∪ Y) := by
  have hp' : 1 ≤ P := by linarith
  exact ⟨union_subset hx hy,merge_card hp (hX.trans (by gcongr; norm_num))
    (hY.trans (by gcongr; norm_num))⟩

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
