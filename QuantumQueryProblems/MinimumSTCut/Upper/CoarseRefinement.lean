import QuantumQueryProblems.MinimumSTCut.Upper.BoundaryCover
import QuantumQueryProblems.MinimumCut.Upper.NearCuts

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

/-!
# One-pass coarse refinement
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut
open MinimumCut.Upper.AL (pairSplit mem_pairSplit)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Both sides of a cut inside a part must meet the threshold to refine it. -/
def LargeSplit (t : ℕ) (B S : Finset V) : Prop :=
  t ≤ (B ∩ S).card ∧ t ≤ (B \ S).card

instance (t : ℕ) (B S : Finset V) : Decidable (LargeSplit t B S) := by
  unfold LargeSplit
  infer_instance

def splitChildren {t : ℕ} (ht : 0 < t) (P : Partition V) (S : Finset V)
    (B : Finset V) (hB : B ∈ P.parts) : Finpartition B :=
  if h : LargeSplit t B S then
    pairSplit (card_pos.mp (ht.trans_le h.1)) (card_pos.mp (ht.trans_le h.2))
  else Finpartition.indiscrete (nonempty_iff_ne_empty.mp (P.nonempty_of_mem_parts hB))

def splitLarge {t : ℕ} (ht : 0 < t) (P : Partition V) (S : Finset V) : Partition V :=
  P.bind (splitChildren ht P S)

theorem mem_splitLarge {t : ℕ} (ht : 0 < t) (P : Partition V) (S B : Finset V) :
    B ∈ (splitLarge ht P S).parts ↔ ∃ A ∈ P.parts,
      if LargeSplit t A S then B = A ∩ S ∨ B = A \ S else B = A := by
  rw [splitLarge, Finpartition.mem_bind]
  refine exists_congr fun A => ?_
  have he (hA : A ∈ P.parts) : B ∈ (splitChildren ht P S A hA).parts ↔
      if LargeSplit t A S then B = A ∩ S ∨ B = A \ S else B = A := by
    by_cases h : LargeSplit t A S
    · rw [splitChildren, dite_eq_left h, ite_eq_left h, mem_pairSplit]
    · rw [splitChildren, dite_eq_right h, ite_eq_right h]
      simp [Finpartition.indiscrete]
  exact ⟨fun ⟨hA, h⟩ => ⟨hA, (he hA).mp h⟩, fun ⟨hA, h⟩ => ⟨hA, (he hA).mpr h⟩⟩

theorem coarsens_splitLarge {t : ℕ} (ht : 0 < t) (P : Partition V) (S : Finset V) :
    Coarsens P (splitLarge ht P S) := by
  intro B hB
  obtain ⟨A, hA, hs⟩ := (mem_splitLarge ht P S B).mp hB
  refine ⟨A, hA, ?_⟩
  split_ifs at hs with hh
  · rcases hs with rfl | rfl
    · exact inter_subset_left
    · exact sdiff_subset
  · exact hs.le

theorem not_largeSplit_of_subset {t : ℕ} {A B S : Finset V} (hBA : B ⊆ A)
    (hA : ¬ LargeSplit t A S) : ¬ LargeSplit t B S := by
  intro h
  exact hA ⟨h.1.trans (card_le_card (inter_subset_inter hBA le_rfl)),
    h.2.trans (card_le_card (sdiff_subset_sdiff hBA le_rfl))⟩

theorem splitLarge_stable {t : ℕ} (ht : 0 < t) (P : Partition V) (S : Finset V)
    (B : Finset V) (hB : B ∈ (splitLarge ht P S).parts) : ¬ LargeSplit t B S := by
  obtain ⟨A, _, hs⟩ := (mem_splitLarge ht P S B).mp hB
  split_ifs at hs with h
  · rcases hs with rfl | rfl
    · intro h'
      have hz : (A ∩ S) \ S = ∅ := by ext v; simp
      unfold LargeSplit at h'
      rw [hz, card_empty] at h'
      exact (Nat.not_le_of_lt ht) h'.2
    · intro h'
      have hz : (A \ S) ∩ S = ∅ := by ext v; simp
      unfold LargeSplit at h'
      rw [hz, card_empty] at h'
      exact (Nat.not_le_of_lt ht) h'.1
  · simpa [hs] using h

theorem splitLarge_inherits {t : ℕ} (ht : 0 < t) (P : Partition V) (S T : Finset V)
    (hT : ∀ B ∈ P.parts, ¬ LargeSplit t B T) :
    ∀ B ∈ (splitLarge ht P S).parts, ¬ LargeSplit t B T := by
  intro B hB
  obtain ⟨A, hA, hs⟩ := coarsens_splitLarge ht P S B hB
  exact not_largeSplit_of_subset hs (hT A hA)

theorem splitLarge_preserves {t : ℕ} (ht : 0 < t) {old P : Partition V} {S : Finset V}
    (hP : ∀ B ∈ P.parts, Respects old B) (hS : Respects old S) :
    ∀ B ∈ (splitLarge ht P S).parts, Respects old B := by
  intro B hB
  obtain ⟨A, hA, hs⟩ := (mem_splitLarge ht P S B).mp hB
  split_ifs at hs with hh
  · rcases hs with rfl | rfl
    · exact respects_inter (hP A hA) hS
    · exact respects_sdiff (hP A hA) hS
  · simpa [hs] using hP A hA

/-- Exactly one pass over the supplied shores; no search or repeated fixed-point loop. -/
def coarseFold {t : ℕ} (ht : 0 < t) (P : Partition V) (shores : List (Finset V)) : Partition V :=
  shores.foldl (splitLarge ht) P

theorem coarseFold_stable {t : ℕ} (ht : 0 < t) (P : Partition V) (shores : List (Finset V))
    (S : Finset V) (hS : S ∈ shores) :
    ∀ B ∈ (coarseFold ht P shores).parts, ¬ LargeSplit t B S := by
  have carry (Q : Partition V) (l : List (Finset V))
      (h : ∀ B ∈ Q.parts, ¬ LargeSplit t B S) :
      ∀ B ∈ (coarseFold ht Q l).parts, ¬ LargeSplit t B S := by
    induction l generalizing Q with
    | nil => exact h
    | cons T l ih => exact ih _ (splitLarge_inherits ht _ T S h)
  induction shores generalizing P with
  | nil => simp at hS
  | cons T l ih =>
    rcases List.mem_cons.mp hS with rfl | hS
    · exact carry (splitLarge ht P S) l (splitLarge_stable ht P S)
    · exact ih _ hS


theorem coarseFold_preserves {t : ℕ} (ht : 0 < t) {old P : Partition V}
    (shores : List (Finset V))
    (hP : ∀ B ∈ P.parts, Respects old B) (hS : ∀ S ∈ shores, Respects old S) :
    ∀ B ∈ (coarseFold ht P shores).parts, Respects old B := by
  induction shores generalizing P with
  | nil => exact hP
  | cons S l ih =>
    exact ih (P := splitLarge ht P S)
      (splitLarge_preserves ht hP (hS _ (List.mem_cons_self ..)))
      (fun T hT => hS _ (List.mem_cons_of_mem _ hT))

private theorem sum_splitLarge {t : ℕ} (ht : 0 < t) (P : Partition V) (S : Finset V)
    {M : Type} [AddCommMonoid M] (f : Finset V → M) :
    ∑ B ∈ (splitLarge ht P S).parts, f B =
      ∑ A ∈ P.parts.attach, ∑ B ∈ (splitChildren ht P S A.val A.prop).parts, f B := by
  unfold splitLarge Finpartition.bind
  change (∑ B ∈ (Finpartition.combine
    (fun A : P.parts => splitChildren ht P S A.val A.prop) P.supIndep.attach).parts, f B) = _
  exact Finpartition.sum_combine _ _ _

private theorem child_potential {t : ℕ} (ht : 0 < t) (P : Partition V)
    (S A : Finset V) (hA : A ∈ P.parts) :
    ∑ B ∈ (splitChildren ht P S A hA).parts, min t B.card =
      min t A.card + if LargeSplit t A S then t else 0 := by
  by_cases h : LargeSplit t A S
  · rw [splitChildren, dite_eq_left h, ite_eq_left h]
    have hn : A ∩ S ≠ A \ S := by
      intro he
      obtain ⟨v, hv⟩ := card_pos.mp (ht.trans_le h.1)
      exact (mem_sdiff.mp (he ▸ hv)).2 (mem_inter.mp hv).2
    have ha : t ≤ A.card := h.1.trans (card_le_card inter_subset_left)
    simp [pairSplit, hn, min_eq_left h.1, min_eq_left h.2, min_eq_left ha]
  · rw [splitChildren, dite_eq_right h, ite_eq_right h]
    simp [Finpartition.indiscrete]

/-- Every refined part contributes exactly one threshold unit of potential. -/
theorem splitLarge_potential {t : ℕ} (ht : 0 < t) (P : Partition V) (S : Finset V) :
    splitPotential t (splitLarge ht P S).parts =
      splitPotential t P.parts + t * (P.parts.filter fun A => LargeSplit t A S).card := by
  unfold splitPotential
  rw [sum_splitLarge]
  calc
    _ = ∑ A ∈ P.parts.attach, (min t A.val.card + if LargeSplit t A.val S then t else 0) :=
      sum_congr rfl fun A _ => child_potential ht P S A.val A.prop
    _ = _ := by
      rw [sum_attach (f := fun A => min t A.card + if LargeSplit t A S then t else 0),
        sum_add_distrib, ← sum_filter]
      simp [Nat.mul_comm]

/-- Same old part and same shore side imply the two labels stay together. -/
theorem splitLarge_part_eq_of_side {t : ℕ} (ht : 0 < t) (P : Partition V) (S : Finset V)
    {x y : V} (hP : P.part x = P.part y) (hS : x ∈ S ↔ y ∈ S) :
    (splitLarge ht P S).part x = (splitLarge ht P S).part y := by
  let Q := splitLarge ht P S
  have hx : x ∈ Q.part x := Q.mem_part (mem_univ _)
  have hp : Q.part x ∈ Q.parts := Q.part_mem.mpr (mem_univ _)
  obtain ⟨A, hA, hs⟩ := (mem_splitLarge ht P S _).mp hp
  have hxA : x ∈ A := by
    split_ifs at hs
    · rcases hs with h | h
      · exact (mem_inter.mp (h ▸ hx)).1
      · exact (mem_sdiff.mp (h ▸ hx)).1
    · exact hs ▸ hx
  have hyA : y ∈ A := (P.part_eq_iff_mem hA).mp (hP.symm.trans (P.part_eq_of_mem hA hxA))
  apply (Q.part_eq_of_mem hp ?_).symm
  split_ifs at hs
  · rcases hs with h | h
    · rw [h]
      exact mem_inter.mpr ⟨hyA, hS.mp (mem_inter.mp (h ▸ hx)).2⟩
    · rw [h]
      exact mem_sdiff.mpr ⟨hyA, fun hy => (mem_sdiff.mp (h ▸ hx)).2 (hS.mpr hy)⟩
  · rwa [hs]

private theorem splitLarge_eq_of_empty {t : ℕ} (ht : 0 < t) (P : Partition V) (S : Finset V)
    (h : (P.parts.filter fun A => LargeSplit t A S) = ∅) : splitLarge ht P S = P := by
  have hnot A (hA : A ∈ P.parts) : ¬ LargeSplit t A S := by
    intro hh
    have hm : A ∈ P.parts.filter fun B => LargeSplit t B S := mem_filter.mpr ⟨hA, hh⟩
    simp [h] at hm
  apply Finpartition.ext
  ext B
  rw [mem_splitLarge ht P S B]
  constructor
  · rintro ⟨A, hA, hh⟩
    rw [ite_eq_right (hnot A hA)] at hh
    exact hh ▸ hA
  · intro hB
    exact ⟨B, hB, by simp [hnot B hB]⟩

variable {E : Type}

/-- Weight of records separated by the shore (each unordered record is counted once). -/
def shoreRecordWeight (all : Finset E) (w : E → ℚ) (u v : E → V) (S : Finset V) : ℚ :=
  ∑ e ∈ all, if (u e ∈ S ↔ v e ∈ S) then 0 else w e

theorem coarseRecordWeight_splitLarge_le {t : ℕ} (ht : 0 < t)
    (all : Finset E) (w : E → ℚ) (u v : E → V) (hw : ∀ e ∈ all, 0 ≤ w e)
    (P : Partition V) (S : Finset V) :
    coarseRecordWeight all w u v (splitLarge ht P S) ≤
      coarseRecordWeight all w u v P + shoreRecordWeight all w u v S := by
  classical
  unfold coarseRecordWeight shoreRecordWeight
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e he
  by_cases hP : P.part (u e) = P.part (v e)
  · by_cases hS : u e ∈ S ↔ v e ∈ S
    · simp [hP, hS, splitLarge_part_eq_of_side ht P S hP hS]
    · simp only [hP, hS, ite_true, ite_false, zero_add]
      split_ifs
      · exact hw e he
      · rfl
  · simp only [hP, ite_false]
    split_ifs <;> linarith [hw e he]

/-- Count iterations that refine at least one part, not the number of input shores. -/
def coarseFoldSteps {t : ℕ} (ht : 0 < t) (P : Partition V) : List (Finset V) → ℕ
  | [] => 0
  | S :: l =>
    (if (P.parts.filter fun A => LargeSplit t A S).Nonempty then 1 else 0) +
      coarseFoldSteps ht (splitLarge ht P S) l

theorem coarseFoldSteps_potential {t : ℕ} (ht : 0 < t) (P : Partition V)
    (shores : List (Finset V)) :
    splitPotential t P.parts + t * coarseFoldSteps ht P shores ≤
      splitPotential t (coarseFold ht P shores).parts := by
  induction shores generalizing P with
  | nil => simp [coarseFoldSteps, coarseFold]
  | cons S l ih =>
    rw [coarseFoldSteps, mul_add]
    change _ ≤ splitPotential t (coarseFold ht (splitLarge ht P S) l).parts
    refine le_trans ?_ (ih (splitLarge ht P S))
    have hc : (if (P.parts.filter fun A => LargeSplit t A S).Nonempty then 1 else 0) ≤
        (P.parts.filter fun A => LargeSplit t A S).card := by
      split_ifs with h
      · exact card_pos.mpr h
      · exact Nat.zero_le _
    rw [splitLarge_potential ht P S]
    have hm := Nat.mul_le_mul_left t hc
    omega

theorem coarseFold_weight_le {t : ℕ} (ht : 0 < t) (P : Partition V)
    (shores : List (Finset V)) (all : Finset E) (w : E → ℚ) (u v : E → V)
    (hw : ∀ e ∈ all, 0 ≤ w e) {K : ℚ}
    (hshores : ∀ S ∈ shores, shoreRecordWeight all w u v S ≤ 2 * K) :
    coarseRecordWeight all w u v (coarseFold ht P shores) ≤
      coarseRecordWeight all w u v P + 2 * K * coarseFoldSteps ht P shores := by
  induction shores generalizing P with
  | nil => simp [coarseFoldSteps, coarseFold]
  | cons S l ih =>
    change coarseRecordWeight all w u v (coarseFold ht (splitLarge ht P S) l) ≤ _
    rw [coarseFoldSteps]
    have htail := ih (splitLarge ht P S) (fun T hT => hshores _ (List.mem_cons_of_mem _ hT))
    split_ifs with hh
    · have hstep := coarseRecordWeight_splitLarge_le ht all w u v hw P S
      have hs := hshores _ (List.mem_cons_self ..)
      push_cast
      linarith [mul_add (2 * K) (1 : ℚ) (coarseFoldSteps ht (splitLarge ht P S) l)]
    · have he := splitLarge_eq_of_empty ht P S (not_nonempty_iff_eq_empty.mp hh)
      simp only [he, zero_add] at htail ⊢
      exact htail

/-- The full numeric coarse cap, conditional only on the initial boundary charge
and the retained-shore cost bounds. -/
theorem coarseFold_weight_cap {r K : ℚ} (hr : 0 < r) (hrn : r ≤ Fintype.card V)
    (hK : 0 ≤ K) (P : Partition V) (shores : List (Finset V))
    (all : Finset E) (w : E → ℚ) (u v : E → V) (hw : ∀ e ∈ all, 0 ≤ w e)
    (hinit : coarseRecordWeight all w u v P ≤ 2 * K)
    (hshores : ∀ S ∈ shores, shoreRecordWeight all w u v S ≤ 2 * K) :
    let t := ⌈r / 64⌉₊
    let ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
    coarseRecordWeight all w u v (coarseFold ht P shores) ≤
      130 * Fintype.card V * K / r := by
  dsimp
  let ht : 0 < ⌈r / 64⌉₊ := Nat.ceil_pos.mpr (by positivity)
  let k := coarseFoldSteps ht P shores
  have hct : k * ⌈r / 64⌉₊ ≤ Fintype.card V := by
    rw [Nat.mul_comm]
    exact ((Nat.le_add_left _ _).trans (coarseFoldSteps_potential ht P shores)).trans
      (splitPotential_le_card _ _)
  have hp := coarseFold_weight_le ht P shores all w u v hw hshores
  exact coarse_weight_cap hr hrn hK (splitCount_le hr hct) (by linarith)


/-- Initial partition: terminal singletons and, if nonempty, the set of other labels. -/
noncomputable def terminalCoarse (s t : V) : Partition V := nextAtoms ∅ s t

theorem terminalCoarse_respects_source (s t : V) : Respects (terminalCoarse s t) {s} := by
  apply MinimumCut.Upper.AL.atomise_respects
  exact mem_insert_self _ _

theorem terminalCoarse_respects_sink (s t : V) : Respects (terminalCoarse s t) {t} := by
  apply MinimumCut.Upper.AL.atomise_respects
  exact mem_insert_of_mem (mem_insert_self _ _)

theorem respects_earlier_shore {t : ℕ} (ht : 0 < t) (P : Partition V) (shores : List (Finset V))
    {U : Finset V} (hU : Respects P U) : Respects (coarseFold ht P shores) U := by
  induction shores generalizing P with
  | nil => exact hU
  | cons S l ih =>
    apply ih
    intro B hB
    obtain ⟨A, hA, hBA⟩ := coarsens_splitLarge ht P S B hB
    rcases hU A hA with hi | he
    · exact Or.inl (hBA.trans hi)
    · exact Or.inr (hBA.trans he)

theorem terminalCoarse_weight_le (all : Finset E) (w : E → ℚ) (u v : E → V)
    (hw : ∀ e ∈ all, 0 ≤ w e) (s t : V) :
    coarseRecordWeight all w u v (terminalCoarse s t) ≤
      shoreRecordWeight all w u v {s} + shoreRecordWeight all w u v {t} := by
  classical
  unfold coarseRecordWeight shoreRecordWeight
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e he
  by_cases hs : u e ∈ ({s} : Finset V) ↔ v e ∈ ({s} : Finset V)
  · by_cases ht : u e ∈ ({t} : Finset V) ↔ v e ∈ ({t} : Finset V)
    · obtain ⟨A, hA, hu, hv⟩ := MinimumCut.Upper.AL.atomise_exists_common_part
        (F := insert {s} (insert {t} (∅ : Finset (Finset V)))) (u := u e) (v := v e) (by
          intro S hS
          simp only [mem_insert, notMem_empty, or_false] at hS
          rcases hS with rfl | rfl
          · exact hs
          · exact ht)
      have heq : (terminalCoarse s t).part (u e) = (terminalCoarse s t).part (v e) :=
        ((terminalCoarse s t).part_eq_of_mem hA hu).trans
          ((terminalCoarse s t).part_eq_of_mem hA hv).symm
      simp [heq, hs, ht]
    · simp only [hs, ht, ite_true, ite_false, zero_add]
      split_ifs <;> linarith [hw e he]
  · simp only [hs, ite_false]
    split_ifs <;> linarith [hw e he]

end QuantumQueryProblems.MinimumSTCut.Upper
