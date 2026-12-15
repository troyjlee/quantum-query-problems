import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketFilter

set_option linter.style.header false

/-!
# The signed step for a filtered graph

The input retains its original count bound even when the active count
bound is known only for collision-free inputs. On a positive input the
signed procedure is needed only if a filtered edge survives.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset

namespace Bucket

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B X Y : Finset V} {F F' : Filter V}
variable {P m s t g v U ε η θ a b Z : ℝ} {k L l : ℕ}

def SignedResult (G H : SimpleGraph V) (A : Finset V) (F' : Filter V)
    (P t v : ℝ) (x : V → Bool) : Option (SimpleGraph V) → Prop
  | none => HasCollision G x
  | some K => K ≤ H ∧
    (¬HasCollision G x → volume K A (F' x) ≤ 2 * (v * t ^ 2 / P ^ 6)) ∧
    (HasCollision H (F' x) → 1 < v ∧ HasCollision K (F' x))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem lift_collision (sub : H ≤ G) (val : Valid F' B U) {x : V → Bool}
    (hc : HasCollision H (F' x)) : HasCollision G x := by
  obtain ⟨u,i,e,hu,hi⟩ := hc
  exact ⟨u,i,sub e,val.2.1 x u hu,val.2.1 x i hi⟩

theorem lift_bound (sub : H ≤ G) (val : Valid F' B U) {x : V → Bool}
    (h : NbrBounded G A x θ) : NbrBounded H A (F' x) θ := by
  intro i
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h i)
  intro j hj
  simp only [markedNbrs,mem_inter,SimpleGraph.mem_neighborFinset,marked,mem_filter] at hj ⊢
  exact ⟨sub hj.1,hj.2.1,hj.2.2.1,val.2.1 x j hj.2.2.2⟩

open Classical in
theorem Frame.fit (c : Frame G A B F k P m s t g v U)
    (o : Overhead (Fintype.card V) P ε 400 L l)
    (sub : H ≤ G) (val : Valid F' B (carried U P (ActiveVolume.cost A.card B.card t)))
    (w : V → ℝ) :
    Procedure (smallQuota P t) ε
      (fun x => Input G A B F P m s t g v x ∧
        (∀ y i, F' y i = true → F y i = true) ∧
        ActiveVolume.Accurate H A (accuracy (ActiveVolume.tolerance A.card B.card m s t g) P)
          w (F' x)) (SignedResult G H A F' P t v) := by
  let r := P * ActiveVolume.count A.card m s t g v
  let R := marks A.card s P
  have hp := o.pos
  have hrR : r ≤ R := calc
    _ ≤ P * (A.card * s ^ 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le
    _ = _ := by unfold R marks; ring
  have hR : R ≤ P ^ 600 * (A.card * s ^ 2) := calc
    _ = P * (A.card * s ^ 2) := by unfold R marks; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ o.one (by decide)) (by positivity)
  obtain ⟨d⟩ := val.1
  have run := Active.wide_round (c.round o.large) (c.sides.mono sub) d val.2.2 w
    c.one hrR hR (c.degrees.mono sub).col o.amp
  let K := ActiveVolume.remainder H A B r (cutoff v t B.card P) w (last v)
  let child := if last v then ⊥ else K
  have le : child ≤ H := by
    unfold child
    split
    · exact bot_le
    · exact fun _ _ e => e.1
  let pre := fun x => Input G A B F P m s t g v x ∧
    (∀ y i, F' y i = true → F y i = true) ∧
    ActiveVolume.Accurate H A (accuracy (ActiveVolume.tolerance A.card B.card m s t g) P)
      w (F' x)
  have guarded := run.guard (by positivity) pre
    (fun x => ¬ HasCollision G x ∨ HasCollision H (F' x)) (by
      rintro x ⟨⟨ht,hc,hn⟩,hF,hw⟩ htst
      have thin : Thin H A B (F' x) := fun u hu hxu i hi e hxi j hj f hxj =>
        ht u hu (val.2.1 x u hxu) i hi (sub e) (val.2.1 x i hxi) j hj (sub f) (val.2.1 x j hxj)
      refine ⟨?_,thin,?_⟩
      · rw [markedIn_eq]
        refine le_trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter
          (Subset.refl _) ?_))) hc
        exact fun i hi => mem_filter.mpr ⟨mem_univ _,val.2.1 x i (mem_filter.mp hi).2⟩
      · intro ha
        obtain ⟨hb,hcount⟩ := hn (htst.resolve_right ha)
        refine ⟨?_,thin,fun _ => ⟨hw,fun i _ => lift_bound sub val hb i⟩⟩
        rw [markedIn_eq]
        exact le_trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter
          (Subset.refl _) (subset_marks hF x)))) hcount)
  refine (guarded.weaken (fun _ => id) (fun _ _ _ => id) (signed_budget o c.one)
    o.amp_small).map (fun hit => if hit then none else some child) ?_
  rintro x _ (_ | _) ok
  · refine ⟨le,?_,?_⟩
    · intro hn
      have h := ((ok (.inl hn)).1 (fun hc => hn (lift_collision sub val hc))).2
      by_cases hv : last v = true
      · have hv' := c.volume
        rw [show child = ⊥ from ite_eq_left hv,bottom_volume]
        positivity
      · have hl := Bool.eq_false_iff.mpr hv
        rw [show child = K from ite_eq_right hv,volume_eq]
        exact h hl
    · intro hc
      obtain hh | ⟨hl,hc'⟩ := (ok (.inr hc)).2 hc
      · exact (Bool.false_ne_true hh).elim
      have hf : ¬ last v = true := Bool.eq_false_iff.mp hl
      rw [show child = K from ite_eq_right hf]
      exact ⟨lt_of_not_ge (fun h => hf (decide_eq_true h)),hc'⟩
  · exact by_contra fun hn => (Ne.symm Bool.false_ne_true)
      (((ok (.inl hn)).1 (fun hc => hn (lift_collision sub val hc))).1)

end Bucket

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
