import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.StepsCaps

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Executing one round on a family of subgraphs

Run one procedure per graph and ask for its guarantee on a global negative
or a local positive. The remaining calls may return arbitrary outputs on
global positives. Check that every returned pair consists of subgraphs of
the original graph before passing it into the next round.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {ε : ℝ} {q r : ℕ}

/-- Sequentially execute a finite family and retain its entire transcript. -/
theorem Procedure.allFin {O : Type} [Fintype O] [DecidableEq O]
    {pre : (V → Bool) → Prop} {post : Fin r → (V → Bool) → O → Prop}
    (he : 0 ≤ ε) (h : ∀ i, Procedure q ε pre (post i)) :
    Procedure (r * q) (r * ε) pre (fun x (f : Fin r → O) => ∀ i, post i x (f i)) := by
  classical
  induction r with
  | zero =>
    exact Procedure.ret (fun i => Fin.elim0 i) (fun _ _ i => Fin.elim0 i) (by simp)
  | succ r ih =>
    have tail := ih (post := fun i => post i.succ) (fun i => h i.succ)
    rw [Nat.succ_mul, Nat.add_comm _ q, Nat.cast_succ, add_mul, one_mul, add_comm _ ε]
    refine (h 0).bind (by positivity) ?_
    intro a
    have aux := tail.weaken (pre' := fun x => pre x ∧ post 0 x a)
      (fun _ h => h.1) (fun _ _ _ => id) le_rfl le_rfl
    refine aux.map (fun f => Fin.cons a f) ?_
    intro x hx f hf i
    induction i using Fin.cases with
    | zero => simpa using hx.2
    | succ i => simpa using hf i

namespace Steps

variable {G : SimpleGraph V} {A B : Finset V} {P t m U W : ℝ} {x : V → Bool}

open Classical in
/-- A round procedure is required only for groups with two large caps. -/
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
    Procedure q ε (StepInput H A B U W) (StepGood H A B P U W P)

theorem Setup.cover (s : Setup G A B P t ε q) {H : SimpleGraph V} (le : H ≤ G)
    (small : U ≤ t ^ 2 ∨ W ≤ t ^ 2) :
    Procedure q ε (StepInput H A B U W) (fun x out => out = true ↔ HasCollision H x) := by
  classical
  rcases small with hu | hw
  · exact ((s.sides.mono le).exists_cover s.hp s.ht s.ha s.he s.hn s.hl).weaken
      (fun _ hx hn => (hx.2 hn).1.trans hu) (fun _ _ _ => id) s.hq le_rfl
  · exact ((s.sides.mono le).flip.exists_cover s.hp s.ht s.hb s.he s.hn s.hl).weaken
      (fun _ hx hn => (hx.2 hn).2.trans hw) (fun _ _ _ => id) s.hq le_rfl

open Classical in
/-- A small group can be decided immediately. If the answer is negative, use
empty children in place of the group in all subsequent rounds. -/
theorem Setup.one (s : Setup G A B P t ε q) {H : SimpleGraph V} (le : H ≤ G)
    (hu : 0 ≤ U) (hw : 0 ≤ W) :
    Procedure q ε (StepInput H A B U W) (StepGood H A B P U W P) := by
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

variable {H : Groups V r} {o : Fin (r + 1) → StepOutput V}

theorem Valid.local_input (h : Valid G A B P m H x) (sub : ∀ i, H i ≤ G)
    (i : Fin (r + 1)) (guard : ¬HasCollision G x ∨ HasCollision (H i) x) :
    StepInput (H i) A B (cap P m r i) (cap P m r (r - i.val)) x :=
  ⟨h.1.mono (sub i) (Subset.refl _) (Subset.refl _),
    fun hn => h.2.1 (guard.resolve_right hn) i⟩

/-- Correctness is required for a group on global negatives and for groups
retaining a collision on global positives. -/
def Correct (G : SimpleGraph V) (A B : Finset V) (P m : ℝ) {r : ℕ} (H : Groups V r)
    (x : V → Bool) (o : Fin (r + 1) → StepOutput V) : Prop :=
  ∀ i, (¬HasCollision G x ∨ HasCollision (H i) x) →
    StepGood (H i) A B P (cap P m r i) (cap P m r (r - i.val)) P x (o i)

open Classical in
theorem Setup.run (s : Setup G A B P t ε q) (hm : 0 ≤ m) (sub : ∀ i, H i ≤ G) :
    Procedure ((r + 1) * q) (((r + 1 : ℕ) : ℝ) * ε) (Valid G A B P m H)
      (Correct G A B P m H) := by
  classical
  refine Procedure.allFin (post := fun i x o => (¬HasCollision G x ∨ HasCollision (H i) x) →
    StepGood (H i) A B P (cap P m r i) (cap P m r (r - i.val)) P x o) s.he.le ?_
  intro i
  exact (s.one (sub i) (cap_nonneg s.hp hm _ _) (cap_nonneg s.hp hm _ _)).guard
    s.he.le _ _ (fun _ h => h.local_input sub i)

/-- Every surviving group must give a pair of subgraphs. -/
def Continue (G : SimpleGraph V) {r : ℕ} (o : Fin (r + 1) → StepOutput V)
    (D : Pairs V r) : Prop :=
  ∀ i, o i = some (D i) ∧ (D i).1 ≤ G ∧ (D i).2 ≤ G

theorem Correct.continue_of_neg (h : Correct G A B P m H x o) (sub : ∀ i, H i ≤ G)
    (hn : ¬HasCollision G x) : ∃ D, Continue G o D := by
  classical
  unfold Continue
  refine (Classical.skolem (α := Fin (r + 1)) (b := fun _ => SimpleGraph V × SimpleGraph V)
    (p := fun i D => o i = some D ∧ D.1 ≤ G ∧ D.2 ≤ G)).mp ?_
  intro i
  have hi := h i (Or.inl hn)
  cases eq : o i with
  | none =>
    rw [eq] at hi
    exact (hn (HasCollision.mono (sub i) hi)).elim
  | some p =>
    rcases p with ⟨F,K⟩
    rw [eq] at hi
    exact ⟨(F,K),rfl,hi.1.trans (sub i),hi.2.1.trans (sub i)⟩

theorem Continue.sub {D : Pairs V r} (d : Continue G o D) :
    ∀ i, merge D i ≤ G := merge_le (fun i => (d i).2)

theorem Correct.next (h : Correct G A B P m H x o) (sub : ∀ i, H i ≤ G)
    (hp : 128 ≤ P) (hm : 0 ≤ m) (v : Valid G A B P m H x)
    {D : Pairs V r} (d : Continue G o D) : Valid G A B P m (merge D) x := by
  classical
  refine ⟨v.1,?_,?_⟩
  · intro hn
    refine merge_volume hp hm ?_
    intro i
    have hi := h i (Or.inl hn)
    rw [(d i).1] at hi
    exact hi.2.2.1 (fun hc => hn (HasCollision.mono (sub i) hc))
  · intro hc
    obtain ⟨i,hi⟩ := v.2.2 hc
    have good := h i (Or.inr hi)
    rw [(d i).1] at good
    exact merge_collision (i := i) (good.2.2.2 hi)

end Steps

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
