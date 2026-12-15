import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.TwoSide

set_option linter.style.header false

/-!
# Changing orientation inside the two-volume recurrence

The partition, caps and deterministic merging rules are the same as for
one-sided isolation. This version passes the second hereditary promise
through the guarded calls, including calls on arbitrary adaptive subgraphs.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
variable {P t m U W ε : ℝ} {q r L : ℕ}

open Classical in
/-- Accumulate the children of a finite family of pieces under a common promise. -/
theorem merge_pieces {ι : Type} {pre : (V → Bool) → Prop}
    (I : Finset ι) (F : ι → SimpleGraph V) (he : 0 ≤ ε)
    (piece : ∀ i ∈ I, Procedure q ε pre (PartialRound G (F i) A B P U W 1)) :
    Procedure (I.card * q) (I.card * ε) pre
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

open Classical in
theorem both_partition (s : Sides G A B)
    (hp : (partCount (Fintype.card V) : ℝ) ≤ P)
    (hu : 0 ≤ U) (hw : 0 ≤ W) (he : 0 ≤ ε)
    (piece : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G →
      0 < H.edgeFinset.card → ∀ dA dB,
      IsPiece H A B (partGamma (Fintype.card V)) dA dB →
      Procedure q ε (BothInput H (pieceSide H A) (pieceSide H B) U W)
        (StepGood H (pieceSide H A) (pieceSide H B) P U W 1)) :
    Procedure (partCount (Fintype.card V) * q) (P * ε)
      (BothInput G A B U W) (StepGood G A B P U W P) := by
  obtain ⟨j, E, dA, dB, hj, hn, _, hE, hpieces⟩ :=
    exists_partition G A B s.disj s.bip
  let F := fun i => edgeGraph (E i)
  have htest (i : Fin j) (_ : i ∈ univ) :
      Procedure q ε (BothInput G A B U W) (PartialRound G (F i) A B P U W 1) := by
    have hsub := partition_piece_le hE i
    have hne : 0 < (edgeGraph (E i)).edgeFinset.card := by
      rw [partition_piece_edges hE i]
      exact card_pos.mpr (hn i)
    have p := piece _ hsub hne (dA i) (dB i) (hpieces i)
    have p' := p.guard he (BothInput G A B U W)
      (fun x => ¬HasCollision G x ∨ HasCollision (F i) x)
      (fun _ hx h => ⟨hx.1.on_piece hsub h,
        hx.2.mono hsub (filter_subset _ _) (filter_subset _ _)⟩)
    exact p'.map (clipRound (F i)) (fun _ _ => partialRound_clip hsub)
  have hall := merge_pieces univ F he htest
  have hg : univ.sup F = G := partition_sup_eq hE
  rw [hg, card_univ, Fintype.card_fin] at hall
  have hj' : (j : ℝ) ≤ P := (Nat.cast_le.mpr hj).trans hp
  refine hall.weaken (fun _ => id) ?_ (Nat.mul_le_mul_right _ hj)
    (mul_le_mul_of_nonneg_right hj' he)
  exact fun _ _ o ho => ((partialRound_self o).mp ho).weaken hu hw hj'

namespace Rounds

open Steps

open Classical in
/-- One step is needed only when both volume bounds exceed the cover threshold. -/
structure Setup (G : SimpleGraph V) (A B : Finset V) (P t ε : ℝ) (q : ℕ) : Prop where
  sides : Sides G A B
  hp : 128 ≤ P
  ht : 1 ≤ t
  ha : (A.card : ℝ) ≤ t ^ 2
  hb : (B.card : ℝ) ≤ t ^ 2
  he : 0 < ε
  hn : 1 + Real.log (Fintype.card V + 1) ≤ P
  hl : 1 + Real.log (1 / ε) ≤ P
  hq : elementaryBudget P t ≤ q
  step : ∀ H ≤ G, ∀ U W : ℝ, t ^ 2 < U → t ^ 2 < W →
    Procedure q ε (BothInput H A B U W) (StepGood H A B P U W P)

open Classical in
theorem Setup.cover (s : Setup G A B P t ε q) {H : SimpleGraph V} (le : H ≤ G)
    (small : U ≤ t ^ 2 ∨ W ≤ t ^ 2) :
    Procedure q ε (BothInput H A B U W) (fun x out => out = true ↔ HasCollision H x) := by
  classical
  rcases small with hu | hw
  · exact ((s.sides.mono le).exists_cover s.hp s.ht s.ha s.he s.hn s.hl).weaken
      (fun _ hx hn => (hx.1.2 hn).1.trans hu) (fun _ _ _ => id) s.hq le_rfl
  · exact ((s.sides.mono le).flip.exists_cover s.hp s.ht s.hb s.he s.hn s.hl).weaken
      (fun _ hx hn => (hx.1.2 hn).2.trans hw) (fun _ _ _ => id) s.hq le_rfl

open Classical in
/-- A small group can be decided immediately. If the answer is negative, use
empty children in place of the group in all subsequent rounds. -/
theorem Setup.one (s : Setup G A B P t ε q) {H : SimpleGraph V} (le : H ≤ G)
    (hu : 0 ≤ U) (hw : 0 ≤ W) :
    Procedure q ε (BothInput H A B U W) (StepGood H A B P U W P) := by
  by_cases small : U ≤ t ^ 2 ∨ W ≤ t ^ 2
  · refine (s.cover le small).map (fun o => if o then none else some (⊥,⊥)) ?_
    intro x _ o ho
    cases o
    · have hp := s.hp
      refine ⟨bot_le,bot_le,?_,fun h => (Bool.false_ne_true (ho.mpr h)).elim⟩
      intro _
      simp only [bottom_volume]
      exact ⟨by positivity, by positivity, by positivity, by positivity⟩
    · exact ho.mp rfl
  push Not at small
  exact s.step H le U W small.1 small.2

variable {H : Groups V r}

def Pre (G : SimpleGraph V) (A B : Finset V) (P m : ℝ) {r : ℕ} (H : Groups V r)
    (x : V → Bool) := Valid G A B P m H x ∧ Thin G B A x

open Classical in
theorem Setup.run (s : Setup G A B P t ε q) (hm : 0 ≤ m) (sub : ∀ i, H i ≤ G) :
    Procedure ((r + 1) * q) (((r + 1 : ℕ) : ℝ) * ε) (Pre G A B P m H)
      (Correct G A B P m H) := by
  classical
  refine Procedure.allFin (post := fun i x o => (¬HasCollision G x ∨ HasCollision (H i) x) →
    StepGood (H i) A B P (cap P m r i) (cap P m r (r - i.val)) P x o) s.he.le ?_
  intro i
  exact (s.one (sub i) (cap_nonneg s.hp hm _ _) (cap_nonneg s.hp hm _ _)).guard
    s.he.le _ _ (fun _ h hg => ⟨h.1.local_input sub i hg,
      h.2.mono (sub i) (Subset.refl _) (Subset.refl _)⟩)

/-- Finish by testing the smaller of the two caps in each group, accepting
if any of the cover tests accepts. -/
theorem Setup.finish (s : Setup G A B P t ε q) (hm : m ≤ 2 ^ L)
    {H : Groups V L} (sub : ∀ i, H i ≤ G) :
    Procedure ((L + 1) * q) (((L + 1 : ℕ) : ℝ) * ε) (Pre G A B P m H)
      (fun x out => out = true ↔ HasCollision G x) := by
  classical
  have ht : 1 ≤ t ^ 2 := one_le_pow₀ s.ht
  have small : ∀ i : Fin (L + 1), cap P m L i ≤ t ^ 2 ∨
      cap P m L (L - i.val) ≤ t ^ 2 := by
    intro i
    by_cases hi : L ≤ 2 * i.val
    · exact Or.inl ((cap_finish s.hp hm hi).trans ht)
    · exact Or.inr ((cap_finish s.hp hm (by omega : L ≤ 2 * (L - i.val))).trans ht)
  have tests := Procedure.allFin
    (post := fun i x o => (¬HasCollision G x ∨ HasCollision (H i) x) →
      (o = true ↔ HasCollision (H i) x)) s.he.le
    (fun i => (s.cover (sub i) (small i)).guard s.he.le (Pre G A B P m H) _
      (fun _ h hg => ⟨h.1.local_input sub i hg,
        h.2.mono (sub i) (Subset.refl _) (Subset.refl _)⟩))
  refine tests.map (fun f => decide (∃ i, f i = true)) ?_
  intro x hx f hf
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi⟩
    by_contra hn
    exact hn (HasCollision.mono (sub i) ((hf i (Or.inl hn)).mp hi))
  · intro hc
    obtain ⟨i,hi⟩ := hx.1.2.2 hc
    exact ⟨i,(hf i (Or.inr hi)).mpr hi⟩

/-- Run the remaining `k` rounds, then finish. Every branch has a fixed
worst-case cost, even for a transcript outside all local promises. -/
theorem Setup.rounds (s : Setup G A B P t ε q) (hm0 : 0 ≤ m) (hm : m ≤ 2 ^ L)
    (k r : ℕ) (hr : r + k = L) {H : Groups V r} (sub : ∀ i, H i ≤ G) :
    Procedure ((k + 1) * ((L + 1) * q)) (((k + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) * ε))
      (Pre G A B P m H) (fun x out => out = true ↔ HasCollision G x) := by
  classical
  induction k generalizing r with
  | zero =>
    simp only [Nat.add_zero] at hr
    subst r
    simpa using s.finish hm sub
  | succ k ih =>
    have he := s.he
    have hr' : r + 1 ≤ L + 1 := by omega
    have run := (s.run hm0 sub).weaken (fun _ => id) (fun _ _ _ => id)
      (Nat.mul_le_mul_right q hr')
      (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr') he.le)
    rw [Nat.succ_mul, Nat.add_comm _ ((L + 1) * q), Nat.cast_succ (k + 1),
      add_mul _ (1 : ℝ), one_mul, add_comm _ (((L + 1 : ℕ) : ℝ) * ε)]
    refine run.bind (by positivity) ?_
    intro o
    by_cases good : ∃ D, Continue G o D
    · obtain ⟨D,hD⟩ := good
      exact (ih (r + 1) (by omega) hD.sub).weaken
        (fun _ h => ⟨h.2.next sub s.hp hm0 h.1.1 hD,h.1.2⟩) (fun _ _ _ => id) le_rfl le_rfl
    · refine Procedure.ret true ?_ (by positivity)
      intro x hx
      exact ⟨fun _ => by
        by_contra hn
        exact good (hx.2.continue_of_neg sub hn), fun _ => rfl⟩
end Rounds

open Classical in
theorem matching_steps (s : Sides G A B) (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (A.card : ℝ) ≤ t ^ 2) (hb : (B.card : ℝ) ≤ t ^ 2)
    (hε : 0 < ε) (hn : 1 + Real.log (Fintype.card V + 1) ≤ P)
    (hl : 1 + Real.log (1 / ε) ≤ P) (hL : (A.card : ℝ) * B.card ≤ 2 ^ L)
    (hq : elementaryBudget P t ≤ q)
    (round : ∀ H ≤ G, ∀ U W : ℝ, t ^ 2 < U → t ^ 2 < W →
      Procedure q ε (BothInput H A B U W) (StepGood H A B P U W P)) :
    Test G A B ((L + 1) ^ 2 * q) ((L + 1 : ℝ) ^ 2 * ε) := by
  unfold Test
  have setup : Rounds.Setup G A B P t ε q := ⟨s,hp,ht,ha,hb,hε,hn,hl,hq,round⟩
  have run := setup.rounds (by positivity) hL L 0 (Nat.zero_add L) (H := fun _ => G)
    (fun _ => le_rfl)
  rw [pow_two, mul_assoc, pow_two, mul_assoc]
  refine run.weaken ?_ (fun _ _ _ => id) le_rfl (by simp)
  intro x hx
  refine ⟨⟨hx.1,?_,fun h => ⟨0,h⟩⟩,hx.2⟩
  intro _ i
  have hi : i.val = 0 := by omega
  simpa [Steps.cap, hi, mul_comm] using And.intro (s.volume_le_product x)
    (s.flip.volume_le_product x)

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
