import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.DegreeBucketsBasic
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Batch

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A fixed schedule on disjoint degree buckets

An unrelated bucket may violate its promise on a positive input. Enforce
all public size and support bounds on its answer before combining answers.
A violation accepts, and can occur on a good transcript only on a positive.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B R T : Finset V}
variable {P m s t v U q ε : ℝ} {k L l : ℕ} {F F' : Bucket.Filter V} {x : V → Bool}


namespace DegreeBuckets

variable [DecidableRel G.Adj] (D : DegreeBuckets G A B P m s t)
  {pre : (V → Bool) → Prop} {b : ℕ}

open Classical in
def check (i : ℕ) (U : ℝ) : Bucket.Output V → Bucket.Output V
  | none => none
  | some (S,H,f) =>
    if S ⊆ A ∧ (S.card : ℝ) ≤ A.card / P ^ 410 ∧ H ≤ D.graph i ∧ Bucket.Valid f B U
    then some (S,H,f) else none

open Classical in
lemma guarded (i : ℕ) (hi : i ∈ D.idx) (o : Bucket.Output V)
    (ho : ¬HasCollision G x ∨ HasCollision (D.graph i) (F x) →
      Bucket.Good (D.graph i) A B (D.active F i) P t v U x o) :
    Bucket.Batch G (D.graph i) A B F P t v (U + P ^ 500 * ActiveVolume.cost A.card B.card t)
      1 x (D.check i (U + P ^ 500 * ActiveVolume.cost A.card B.card t) o) := by
  rcases o with _|⟨S,H,f⟩
  · change HasCollision G x
    by_contra hn
    exact hn (HasCollision.mono (D.graph_le i) (ho (.inl hn)))
  rw [check]
  split
  next ok =>
    obtain ⟨hs,hsz,hl,hf⟩ := ok
    refine ⟨hs,by simpa only [one_mul] using hsz,hl,hf,?_,?_⟩
    · intro hn
      rw [one_mul]
      exact (ho (.inl hn)).2.2.2.2.2.1 (noCollision_mono (D.graph_le i) hn)
    intro hc
    exact ((ho (.inr hc)).2.2.2.2.2.2 ((D.active_collision_iff F i hi).mpr hc)).imp
      (fun j => j.mono (D.graph_le i) (Subset.refl _)) id
  next bad =>
    change HasCollision G x
    by_contra hn
    obtain ⟨hs,hsz,hl,hf,_⟩ := ho (.inl hn)
    exact bad ⟨hs,hsz,hl,hf⟩

lemma sup_sides {I : Finset ℕ} (hI : I ⊆ D.idx) :
    Sides (I.sup D.graph) (I.biUnion D.rows) B := by
  refine ⟨D.orig.disj.mono_left (biUnion_subset.mpr fun i hi => D.rows_sub i (hI hi)),?_⟩
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have he : (insert i I).biUnion D.rows = D.rows i ∪ I.biUnion D.rows := by
      ext u
      simp
    rw [sup_insert,he]
    intro u w e
    rcases e with e|e
    · rcases (D.sides i (hI (mem_insert_self _ _))).bip u w e with h|h
      · exact .inl ⟨mem_union_left _ h.1,h.2⟩
      exact .inr ⟨h.1,mem_union_left _ h.2⟩
    rcases ih (fun _ hh => hI (mem_insert_of_mem hh)) u w e with h|h
    · exact .inl ⟨mem_union_right _ h.1,h.2⟩
    exact .inr ⟨h.1,mem_union_right _ h.2⟩

lemma rows_disjoint {I : Finset ℕ} {i : ℕ} (hI : I ⊆ D.idx) (hi : i ∈ D.idx) (hne : i ∉ I) :
    Disjoint (D.rows i) (I.biUnion D.rows) := by
  refine disjoint_left.mpr fun u hu hh => ?_
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hh
  exact disjoint_left.mp (D.disj hi (hI hj) (by rintro rfl; exact hne hj)) hu h

open Classical in
theorem all_buckets (he : 0 ≤ ε) (hu : 1 ≤ U)
    (piece : ∀ i ∈ D.idx, Procedure b ε pre (Bucket.Batch G (D.graph i) A B F P t v U 1))
    (I : Finset ℕ) (hI : I ⊆ D.idx) :
    Procedure (I.card * b) (I.card * ε) pre
      (Bucket.Batch G (I.sup D.graph) A B F P t v U I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [sup_empty,card_empty,Nat.cast_zero]
    refine Procedure.ret (some (∅,⊥,id)) ?_ (by simp)
    intro y _
    exact ⟨empty_subset _,by simp,le_rfl,Bucket.valid_id _ hu,
      fun _ => by simp [bottom_volume],fun h => by obtain ⟨_,_,e,_⟩ := h; exact e.elim⟩
  | @insert i I hi ih =>
    have hI' : I ⊆ D.idx := fun _ h => hI (mem_insert_of_mem h)
    have hmem := hI (mem_insert_self i I)
    have head := piece i hmem
    have tail := ih hI'
    rw [card_insert_of_notMem hi,sup_insert,Nat.add_mul,Nat.one_mul,Nat.add_comm (I.card * b),
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (I.card * ε),add_comm (I.card : ℝ)]
    refine head.bind (post := Bucket.Batch G (D.graph i ⊔ I.sup D.graph) A B F P t v U
      (1 + I.card)) (by positivity) fun o => ?_
    refine Procedure.map (f := Bucket.merge (D.rows i) o)
      (tail.weaken (fun _ h => h.1) (fun _ _ _ => id) le_rfl le_rfl) ?_
    exact fun _ hx _ ho => hx.2.merge ho D.orig.disj (D.sides i hmem)
      (D.sup_sides hI') (D.rows_disjoint hI' hmem hi)

lemma survive (hf : Bucket.Valid F B U) (hl : ¬HasCollision D.lowGraph x)
    (hc : HasCollision G (F x)) : HasCollision (D.idx.sup D.graph) (F x) := by
  classical
  obtain ⟨u,hu,w,hw,e,hm,hn⟩ := D.orig.collision hc
  rcases D.cover w hw with hlo|⟨i,hi,hrow⟩
  · exact (hl (hf.collision ⟨u,w,D.low_edge hlo hu e,hm,hn⟩)).elim
  exact HasCollision.mono (Finset.le_sup hi) ⟨u,w,D.edge i hrow hu e,hm,hn⟩

end DegreeBuckets

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
