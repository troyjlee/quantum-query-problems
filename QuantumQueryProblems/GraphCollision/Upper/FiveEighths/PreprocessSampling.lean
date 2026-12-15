import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Procedure
import QuantumQueryComplexity.Quantum.IndexCopy

/-!
# Sampling on a subset of the vertex labels

The neighborhood sampler charges for the size of its vertex type. Here
we run it on a known support U containing all endpoints and reindex the
queries back into the original vertex type. The square-root term then
depends on |U| even in recursive calls with many isolated labels.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U S : Finset V}
variable {R θ ε : ℝ}

private def pushSet (D : Finset ↥U) : Finset V := D.image Subtype.val

private def localSet (U S : Finset V) : Finset ↥U :=
  univ.filter fun u => u.val ∈ S

private theorem push_localSet (hS : S ⊆ U) :
    pushSet (localSet U S) = S := by
  ext v
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hu).2
  · intro h
    exact mem_image.mpr ⟨⟨v,hS h⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

private theorem localSet_card (hS : S ⊆ U) : (localSet U S).card = S.card := by
  have h := congrArg Finset.card (push_localSet hS)
  rwa [pushSet, card_image_of_injective _ Subtype.val_injective] at h

private theorem localSet_marked_le (U S : Finset V) (x : V → Bool) :
    (localSet U S ∩ marked (x ∘ Subtype.val)).card ≤ (S ∩ marked x).card := by
  apply card_le_card_of_injOn Subtype.val _ Set.injOn_subtype_val
  intro u hu
  simp only [mem_coe, mem_inter, localSet, mem_filter, marked] at hu ⊢
  exact ⟨hu.1.2, mem_univ _, hu.2.2⟩

private theorem lift_neighbor_cap (D : Finset ↥U)
    (support : ∀ v w, G.Adj v w → v ∈ U ∧ w ∈ U) {x : V → Bool} (hθ : 0 ≤ θ)
    (cap : NbrBounded (isolate (G.induce (U : Set V)) D)
      (localSet U S) (x ∘ Subtype.val) θ) :
    NbrBounded (isolate G (pushSet D)) S x θ := by
  intro v
  by_cases hv : v ∈ U
  · let u : ↥U := ⟨v, hv⟩
    apply le_trans _ (cap u)
    apply Nat.cast_le.mpr
    rw [← card_image_of_injective _ Subtype.val_injective]
    apply card_le_card
    intro w hw
    obtain ⟨hw', hwSx⟩ := mem_inter.mp hw
    have e := ((isolate G (pushSet D)).mem_neighborFinset _ _).mp hw'
    let z : ↥U := ⟨w, (support _ _ e.1).2⟩
    refine mem_image.mpr ⟨z, mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
    · apply ((isolate (G.induce (U : Set V)) D).mem_neighborFinset _ _).mpr
      exact ⟨e.1, fun h => e.2.1 (mem_image_of_mem Subtype.val h),
        fun h => e.2.2 (mem_image_of_mem Subtype.val h)⟩
    · obtain ⟨hwS, hwx⟩ := mem_inter.mp hwSx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwS⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hwx).2⟩⟩
  · have h0 : markedNbrs (isolate G (pushSet D)) S x v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      have he := ((isolate G (pushSet D)).mem_neighborFinset _ w).mp (mem_inter.mp hw).1
      exact hv (support _ _ he.1).1
    simpa [h0] using hθ

private theorem local_collision_iff
    (support : ∀ v w, G.Adj v w → v ∈ U ∧ w ∈ U) (x : V → Bool) :
    HasCollision (G.induce (U : Set V)) (x ∘ Subtype.val) ↔ HasCollision G x := by
  constructor
  · rintro ⟨v,w,e,hv,hw⟩
    exact ⟨v.val,w.val,e,hv,hw⟩
  · rintro ⟨v,w,e,hv,hw⟩
    exact ⟨⟨v,(support _ _ e).1⟩, ⟨w,(support _ _ e).2⟩, e,hv,hw⟩

private theorem lift_surviving_collision (D : Finset ↥U) (x : V → Bool)
    (h : HasCollision (isolate (G.induce (U : Set V)) D) (x ∘ Subtype.val)) :
    HasCollision (isolate G (pushSet D)) x := by
  obtain ⟨v,w,e,hv,hw⟩ := h
  refine ⟨v.val,w.val,⟨e.1,?_,?_⟩,hv,hw⟩
  · intro h
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    exact e.2.1 ((Subtype.ext he : u = v) ▸ hu)
  · intro h
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    exact e.2.2 ((Subtype.ext he : u = w) ▸ hu)

/-- The neighborhood sampler with its ambient-size cost reduced to the
size of a known support. Positive inputs need no count promise. -/
theorem exists_localSample (hS : S ⊆ U)
    (support : ∀ v w, G.Adj v w → v ∈ U ∧ w ∈ U)
    (hθ : 0 < θ) (hε : 0 < ε) (R : ℝ) :
    Procedure (sampleNbrBudget U.card S.card R θ ε) ε
      (fun x => ¬HasCollision G x → ((S ∩ marked x).card : ℝ) ≤ R)
      (fun x (o : Option (Finset V)) => match o with
        | none => HasCollision G x
        | some D => (HasCollision G x → HasCollision (isolate G D) x) ∧
            (¬HasCollision G x → NbrBounded (isolate G D) S x θ)) := by
  classical
  let H := G.induce (U : Set V)
  let T := localSet U S
  obtain ⟨P, hP, hn, hy, hb⟩ := exists_sampleNbr H T R hθ hε
  rw [show Fintype.card ↑(U : Set V) = U.card from Fintype.card_coe U,
    show T.card = S.card from localSet_card hS] at hP
  let good (x : V → Bool) (o : Option (Finset ↥U)) : Prop :=
    match o with
    | none => HasCollision G x
    | some D => if HasCollision G x then HasCollision (isolate H D) (x ∘ Subtype.val)
      else NbrBounded (isolate H D) T (x ∘ Subtype.val) θ
  refine Procedure.of_success_if (hP.reindex (fun u : ↥U => u.val)) (Option.map pushSet)
    good ?_ ?_
  · intro x hx
    rw [Fintype.sum_option]
    let y : ↑(U : Set V) → Bool := x ∘ Subtype.val
    by_cases h : HasCollision G x
    · have h' : HasCollision H y := (local_collision_iff support x).mpr h
      refine (hy y h').trans (add_le_add ?_ (sum_le_sum fun i _ => ?_))
      · rw [ite_eq_left (show good x none from h)]
        exact le_rfl
      · simp only [good, h, ite_true]
        split_ifs <;> exact le_rfl
    · have h' : ¬ HasCollision H y := mt (local_collision_iff support x).mp h
      have hcount : ((T ∩ marked y).card : ℝ) ≤ R :=
        le_trans (Nat.cast_le.mpr (localSet_marked_le U S x)) (hx h)
      refine (hb y hcount).trans (add_le_add ?_ (sum_le_sum fun i _ => ?_))
      · rw [hn y h', ite_eq_right (show ¬good x none from h)]
      · simp only [good, h, ite_false]
        split_ifs <;> exact le_rfl
  · intro x _ o ho
    cases o with
    | none => exact ho
    | some D =>
      change (if HasCollision G x then HasCollision (isolate H D) (x ∘ Subtype.val)
        else NbrBounded (isolate H D) T (x ∘ Subtype.val) θ) at ho
      constructor
      · intro h
        rw [ite_eq_left h] at ho
        exact lift_surviving_collision D x ho
      · intro h
        rw [ite_eq_right h] at ho
        exact lift_neighbor_cap D support hθ.le ho

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
