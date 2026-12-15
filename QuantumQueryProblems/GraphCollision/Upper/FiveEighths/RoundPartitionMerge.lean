import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RoundPartitionVolume

/-!
# Accumulating two children over one round of the partition

On a positive input a piece without a collision may be outside the
promise of its test. We intersect returned graphs with their piece.
This ensures the containment conclusions even on such branches.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
variable {G H K : SimpleGraph V} {A B : Finset V} {x : V → Bool}
variable {P U W c c' ε : ℝ} {q : ℕ}

/-- During accumulation, G is the whole graph and H is the union of the
pieces processed so far. -/
def PartialRound (G H : SimpleGraph V) (A B : Finset V) (P U W c : ℝ)
    (x : V → Bool) : StepOutput V → Prop
  | none => HasCollision G x
  | some (F, K) => F ≤ H ∧ K ≤ H ∧
    (¬HasCollision G x → volume F A x ≤ c * U / P ^ 10 ∧ volume F B x ≤ c * W ∧
      volume K A x ≤ c * U ∧ volume K B x ≤ c * W / P ^ 10) ∧
    (HasCollision H x → HasCollision F x ∨ HasCollision K x)

theorem partialRound_self (o : StepOutput V) :
    PartialRound G G A B P U W c x o ↔ StepGood G A B P U W c x o := by
  rcases o with _ | ⟨F, K⟩ <;> rfl

def clipRound (H : SimpleGraph V) : StepOutput V → StepOutput V
  | none => none
  | some (F, K) => some (F ⊓ H, K ⊓ H)

theorem partialRound_clip [DecidableRel H.Adj] (le : H ≤ G) (o : StepOutput V)
    (ho : ¬HasCollision G x ∨ HasCollision H x →
      StepGood H (pieceSide H A) (pieceSide H B) P U W c x o) :
    PartialRound G H A B P U W c x (clipRound H o) := by
  classical
  rcases o with _ | ⟨F, K⟩
  · by_cases h : HasCollision G x
    · exact h
    · exact HasCollision.mono le (ho (.inl h))
  · refine ⟨inf_le_right, inf_le_right, ?_, ?_⟩
    · intro hg
      obtain ⟨hf, hk, hv, _⟩ := ho (.inl hg)
      have hh := hv (fun h => hg (HasCollision.mono le h))
      rw [volume_pieceSide_eq hf, volume_pieceSide_eq hf,
        volume_pieceSide_eq hk, volume_pieceSide_eq hk] at hh
      simpa only [inf_eq_left.mpr hf, inf_eq_left.mpr hk] using hh
    · intro hh
      obtain ⟨hf, hk, _, hp⟩ := ho (.inr hh)
      simpa only [inf_eq_left.mpr hf, inf_eq_left.mpr hk] using hp hh

/-- Acceptance propagates. Otherwise take the two unions separately. -/
def joinRound : StepOutput V → StepOutput V → StepOutput V
  | some (F, H), some (F', H') => some (F ⊔ F', H ⊔ H')
  | _, _ => none

private theorem mergedVolume {F F' : SimpleGraph V} {a b : ℝ}
    (h : volume F A x ≤ a) (h' : volume F' A x ≤ b) :
    volume (F ⊔ F') A x ≤ a + b :=
  (volume_sup_le F F' A x).trans (add_le_add h h')

theorem PartialRound.join {o o' : StepOutput V} (h : PartialRound G H A B P U W c x o)
    (h' : PartialRound G K A B P U W c' x o') :
    PartialRound G (H ⊔ K) A B P U W (c + c') x (joinRound o o') := by
  classical
  rcases o with _ | ⟨F, I⟩
  · exact h
  rcases o' with _ | ⟨F', I'⟩
  · exact h'
  obtain ⟨hf, hi, hv, hp⟩ := h
  obtain ⟨hf', hi', hv', hp'⟩ := h'
  refine ⟨sup_le_sup hf hf', sup_le_sup hi hi', ?_, ?_⟩
  · intro hn
    obtain ⟨fA, fB, iA, iB⟩ := hv hn
    obtain ⟨fA', fB', iA', iB'⟩ := hv' hn
    rw [add_mul, add_mul, add_div, add_div]
    exact ⟨mergedVolume fA fA', mergedVolume fB fB',
      mergedVolume iA iA', mergedVolume iB iB'⟩
  · intro hc
    rcases (hasCollision_sup x).mp hc with hc | hc
    · exact (hp hc).imp (HasCollision.mono le_sup_left) (HasCollision.mono le_sup_left)
    · exact (hp' hc).imp (HasCollision.mono le_sup_right) (HasCollision.mono le_sup_right)

open Classical in
theorem procedure_partialRound [DecidableRel H.Adj] (le : H ≤ G) (he : 0 ≤ ε)
    (piece : Procedure q ε (StepInput H (pieceSide H A) (pieceSide H B) U W)
      (StepGood H (pieceSide H A) (pieceSide H B) P U W 1)) :
    Procedure q ε (StepInput G A B U W) (PartialRound G H A B P U W 1) := by
  have hp := piece.guard he (StepInput G A B U W)
    (fun x => ¬HasCollision G x ∨ HasCollision H x) (fun _ hx => hx.on_piece le)
  exact hp.map (clipRound H) (fun _ _ => partialRound_clip le)

open Classical in
/-- Accumulate over an arbitrary finite set of pieces. -/
theorem procedure_roundSup (I : Finset ι) (F : ι → SimpleGraph V) (he : 0 ≤ ε)
    (piece : ∀ i ∈ I, Procedure q ε (StepInput G A B U W)
      (PartialRound G (F i) A B P U W 1)) :
    Procedure (I.card * q) (I.card * ε) (StepInput G A B U W)
      (PartialRound G (I.sup F) A B P U W I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    refine Procedure.ret (some (⊥, ⊥)) ?_ (by simp)
    intro x _
    rw [sup_empty, card_empty, Nat.cast_zero]
    exact ⟨le_rfl, le_rfl, fun _ => by simp [bottom_volume],
      fun hc => Or.inl hc⟩
  | @insert i I hi ih =>
    have first := piece i (mem_insert_self _ _)
    have rest := ih (fun j hj => piece j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi, sup_insert, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (I.card * q) q, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (I.card * ε) ε, add_comm (I.card : ℝ) 1]
    refine first.bind (post := PartialRound G (F i ⊔ I.sup F) A B P U W (1 + I.card))
      (by positivity) fun o => ?_
    refine Procedure.map (f := joinRound o)
      (rest.weaken (post' := _) (fun _ hx => hx.1) (fun _ _ _ => id) le_rfl le_rfl) ?_
    exact fun _ hx _ ho => hx.2.join ho

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
