import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Bucket
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RoundPartitionMerge

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Merging the results of disjoint row buckets

Only the predicate belonging to a row's own bucket needs to be evaluated.
The support bound therefore stays fixed during a round, even as the
exceptional sets and volumes accumulate.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B R T : Finset V}
variable {P m s t v U q ε : ℝ} {k L l : ℕ} {F F' : Bucket.Filter V} {x : V → Bool}


namespace Bucket

def splice (R : Finset V) (f g : Filter V) : Filter V :=
  fun x i => if i ∈ R then f x i else g x i

lemma Valid.splice (a : Valid F B U) (b : Valid F' B U) (R : Finset V) :
    Valid (Bucket.splice R F F') B U := by
  obtain ⟨⟨d⟩,hd,he⟩ := a
  obtain ⟨⟨e⟩,hf,hg⟩ := b
  refine ⟨⟨⟨fun i => if i ∈ R then d.support i else e.support i,?_,?_⟩⟩,?_,?_⟩
  · intro i
    split
    · exact d.small _
    exact e.small _
  · intro i x y hi
    by_cases h : i ∈ R
    · simp only [Bucket.splice, ite_eq_left h] at hi ⊢
      exact d.apply_eq _ _ _ hi
    simp only [Bucket.splice, ite_eq_right h] at hi ⊢
    exact e.apply_eq _ _ _ hi
  · intro x i
    unfold Bucket.splice
    split
    · exact hd _ _
    exact hf _ _
  intro x i hi
  unfold Bucket.splice
  split
  · exact he x i hi
  exact hg x i hi

lemma Valid.collision (a : Valid F B U) (hc : HasCollision H (F x)) : HasCollision H x := by
  obtain ⟨i,j,e,hi,hj⟩ := hc
  exact ⟨i,j,e,a.2.1 x i hi,a.2.1 x j hj⟩

lemma valid_id (B : Finset V) {U : ℝ} (hu : 1 ≤ U) : Valid id B U := by
  refine ⟨⟨⟨fun i => {i},fun i => by simpa using hu,fun i _ _ h => h _ (mem_singleton_self i)⟩⟩,
    fun _ _ => id,fun _ _ _ => rfl⟩

lemma collision_agree (h : Sides H R B) {f g : V → Bool}
    (hr : ∀ u ∈ R, f u = g u) (hb : ∀ u ∈ B, f u = g u) (hc : HasCollision H f) :
    HasCollision H g := by
  obtain ⟨u,hu,w,hw,e,hm,hn⟩ := h.collision hc
  exact ⟨u,w,e,(hb u hu).symm.trans hm,(hr w hw).symm.trans hn⟩

lemma volume_agree (h : Sides H R B) (hd : Disjoint A B) {f g : V → Bool}
    (hr : ∀ u ∈ R, f u = g u) : volume H A f = volume H A g := by
  classical
  rw [volume_eq,volume_eq]
  unfold markedVol
  have he (x : V → Bool) :
      ∑ u ∈ A ∩ marked x, H.degree u = ∑ u ∈ (A ∩ marked x) ∩ R, H.degree u := by
    symm
    refine sum_subset (inter_subset_left) ?_
    intro u hu hn
    by_contra hx
    obtain ⟨w,hw⟩ := (H.degree_pos_iff_exists_adj u).mp (Nat.pos_of_ne_zero hx)
    exact hn (mem_inter.mpr ⟨hu,((h.bip u w hw).resolve_right
      (fun h' => disjoint_left.mp hd (mem_inter.mp hu).1 h'.1)).1⟩)
  rw [he f,he g]
  have hi : (A ∩ marked f) ∩ R = (A ∩ marked g) ∩ R := by
    ext u
    by_cases hu : u ∈ R
    · simp [marked,hu,hr _ hu]
    simp [hu]
  rw [hi]

def Batch (G H : SimpleGraph V) (A B : Finset V) (F : Filter V)
    (P t v U c : ℝ) (x : V → Bool) : Output V → Prop
  | none => HasCollision G x
  | some (S,K,F') =>
      S ⊆ A ∧ (S.card : ℝ) ≤ c * (A.card / P ^ 410) ∧ K ≤ H ∧ Valid F' B U ∧
      (¬HasCollision G x → volume K A (F' x) ≤ c * (2 * (v * t ^ 2 / P ^ 6))) ∧
      (HasCollision H (F x) → Incident G S x ∨ (1 < v ∧ HasCollision K (F' x)))

def merge (R : Finset V) : Output V → Output V → Output V
  | some (S,H,f), some (S',K,g) => some (S ∪ S', H ⊔ K, splice R f g)
  | _, _ => none

lemma Batch.merge {c d : ℝ} {a b : Output V}
    (ha : Batch G H A B F P t v U c x a) (hb : Batch G K A B F P t v U d x b)
    (hd : Disjoint A B) (h : Sides H R B) (h' : Sides K T B) (hr : Disjoint R T) :
    Batch G (H ⊔ K) A B F P t v U (c + d) x (Bucket.merge R a b) := by
  classical
  rcases a with _ | ⟨S,I,f⟩
  · exact ha
  rcases b with _ | ⟨S',J,g⟩
  · exact hb
  obtain ⟨hs,hsz,hi,hf,hv,hc⟩ := ha
  obtain ⟨hs',hsz',hj,hg,hv',hc'⟩ := hb
  have ha (u : V) (hu : u ∈ R) : splice R f g x u = f x u := ite_eq_left hu
  have hb (u : V) (hu : u ∈ T) : splice R f g x u = g x u :=
    ite_eq_right (fun hn => disjoint_left.mp hr hn hu)
  have hm := hf.splice hg R
  refine ⟨union_subset hs hs',?_,sup_le_sup hi hj,hm,?_,?_⟩
  · rw [add_mul]
    exact (show ((S ∪ S').card : ℝ) ≤ S.card + (S'.card : ℝ) by
      exact_mod_cast card_union_le S S').trans (add_le_add hsz hsz')
  · intro hn
    rw [add_mul]
    refine (volume_sup_le _ _ _ _).trans ?_
    rw [volume_agree (h.mono hi) hd ha,volume_agree (h'.mono hj) hd hb]
    exact add_le_add (hv hn) (hv' hn)
  intro hcol
  rcases (hasCollision_sup _).mp hcol with hcol|hcol
  · refine (hc hcol).imp (fun a => a.mono le_rfl subset_union_left) (fun a => ⟨a.1,?_⟩)
    exact HasCollision.mono le_sup_left (collision_agree (h.mono hi)
      (fun i h => (ha i h).symm) (fun i h => (hf.2.2 x i h).symm.trans (hm.2.2 x i h)) a.2)
  refine (hc' hcol).imp (fun b => b.mono le_rfl subset_union_right) (fun a => ⟨a.1,?_⟩)
  exact HasCollision.mono le_sup_right (collision_agree (h'.mono hj)
    (fun i h => (hb i h).symm) (fun i h => (hg.2.2 x i h).symm.trans (hm.2.2 x i h)) a.2)

end Bucket

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
