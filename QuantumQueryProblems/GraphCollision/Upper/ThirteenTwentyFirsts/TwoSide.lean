import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Matching

set_option linter.style.header false

/-!
# Testing exceptional sets from either side

A piece may return a small set on each side. Two recursive calls on the
original oracle suffice, and their output is used only if the size bounds
have been checked.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {A B S T : Finset V} {x : V → Bool}
variable {P U W u w δ : ℝ} {b : ℕ}

/-- Input promise to a round. The orientation can change between rounds. -/
def BothInput (G : SimpleGraph V) (A B : Finset V) (U W : ℝ) (x : V → Bool) :=
  StepInput G A B U W x ∧ Thin G B A x

theorem BothInput.matching (h : BothInput G A B U W x) : Matching G A B x := ⟨h.1.1,h.2⟩

theorem BothInput.flip (h : BothInput G A B U W x) : BothInput G B A W U x :=
  ⟨⟨h.2,fun hn => (h.1.2 hn).symm⟩,h.1.1⟩

open Classical in
theorem flip_step {c ε : ℝ}
    (p : Procedure b ε (BothInput G B A W U) (StepGood G B A P W U c)) :
    Procedure b ε (BothInput G A B U W) (StepGood G A B P U W c) := by
  refine (p.weaken (fun _ hx => hx.flip) (fun _ _ _ => id) le_rfl le_rfl).map
    (Option.map Prod.swap) ?_
  rintro x _ (_ | ⟨F,K⟩) h
  · exact h
  · exact ⟨h.2.1,h.1,fun hn => by
      obtain ⟨a,b,c,d⟩ := h.2.2.1 hn
      exact ⟨d,c,b,a⟩,fun hc => (h.2.2.2 hc).symm⟩

abbrev SplitOutput (V : Type) := Option (Finset V × Finset V × SimpleGraph V × SimpleGraph V)

def Small (P : ℝ) (A S : Finset V) := S ⊆ A ∧ (S.card : ℝ) ≤ A.card / P ^ 400

def SplitGood (G : SimpleGraph V) (A B : Finset V) (P u w : ℝ) (x : V → Bool) :
    SplitOutput V → Prop
  | none => HasCollision G x
  | some (S,T,F,K) =>
    Small P A S ∧ Small P B T ∧ F ≤ G ∧ K ≤ G ∧
    (¬HasCollision G x → volume F A x ≤ u / P ^ 10 ∧ volume F B x ≤ w ∧
      volume K A x ≤ u ∧ volume K B x ≤ w / P ^ 10) ∧
    (HasCollision G x → Incident G S x ∨ Incident G T x ∨
      HasCollision F x ∨ HasCollision K x)

open Classical in
theorem SplitGood.lift {o : SplitOutput V} (le : H ≤ G)
    (survive : HasCollision G x → HasCollision H x)
    (h : SplitGood H A B P u w x o) : SplitGood G A B P u w x o := by
  rcases o with _ | ⟨S,T,F,K⟩
  · exact HasCollision.mono le h
  obtain ⟨hs,ht,hf,hk,hn,hc⟩ := h
  exact ⟨hs,ht,hf.trans le,hk.trans le,fun h => hn (noCollision_mono le h),fun h =>
    (hc (survive h)).imp (fun i => i.mono le (Subset.refl _))
      (fun j => j.imp (fun i => i.mono le (Subset.refl _)) id)⟩

/-- An invocation may call any smaller graph with the given product decrease. -/
def Calls (A B : Finset V) (P : ℝ) (b : ℕ) (δ : ℝ) :=
  ∀ S ⊆ A, ∀ T ⊆ B, (S.card : ℝ) * T.card ≤ A.card * (B.card : ℝ) / P ^ 400 →
    ∀ H : SimpleGraph V, Sides H S T → Test H S T b δ

theorem Calls.flip (c : Calls A B P b δ) : Calls B A P b δ := by
  intro T ht S hs h H hH
  rw [mul_comm (T.card : ℝ),mul_comm (B.card : ℝ)] at h
  exact Procedure.weaken (c _ hs _ ht h _ hH.flip) (fun _ hx => hx.flip)
    (fun _ _ _ => id) le_rfl le_rfl

theorem Calls.mono (c : Calls A B P b δ) (hs : S ⊆ A) (ht : T ⊆ B) :
    Calls S T P b δ := by
  intro C hc D hd h
  exact c C (hc.trans hs) D (hd.trans ht) (h.trans (by gcongr))

open Classical in
theorem Calls.rows (c : Calls A B P b δ) (h : Sides G A B) (hs : Small P A S) :
    Procedure b δ (Matching G A B) (fun x out => out = true ↔ Incident G S x) := by
  have sub : isolate G (A \ S) ≤ G := fun _ _ e => e.1
  have size : (S.card : ℝ) * B.card ≤ A.card * (B.card : ℝ) / P ^ 400 := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hs.2 (by positivity)
  refine Procedure.weaken (c S hs.1 B (Subset.refl _) size _ (h.restrict_rows hs.1).flip)
    (fun _ hx => hx.mono sub hs.1 (Subset.refl _)) ?_ le_rfl le_rfl
  intro x _ out ok
  refine ok.trans ⟨?_,?_⟩
  · intro hc
    obtain ⟨u,hu,v,_,e,hm,hn⟩ := (h.restrict_rows hs.1).collision hc
    exact ⟨u,hu,v,e.1,hm,hn⟩
  · rintro ⟨u,hu,v,e,hm,hn⟩
    exact ⟨u,v,⟨e,fun k => (mem_sdiff.mp k).2 hu,
      fun k => disjoint_left.mp h.disj (mem_sdiff.mp k).1 (h.row (hs.1 hu) e)⟩,hm,hn⟩

open Classical in
theorem discharge_both (h : Sides G A B) (c : Calls A B P b δ)
    (he : 0 ≤ δ) (hu : u ≤ U) (hw : w ≤ W) (o : SplitOutput V) :
    Procedure (b + b) (δ + δ)
      (fun x => BothInput G A B U W x ∧ SplitGood G A B P u w x o)
      (StepGood G A B P U W 1) := by
  rcases o with _ | ⟨S,T,F,K⟩
  · exact Procedure.ret none (fun _ hx => hx.2) (by positivity)
  by_cases good : Small P A S ∧ Small P B T
  · have p := c.rows h good.1
    have p' := c.flip.rows h.flip good.2
    refine Procedure.bind (p.weaken (fun _ hx => hx.1.matching)
      (fun _ _ _ => id) le_rfl le_rfl) he fun yes => ?_
    refine Procedure.map (p'.weaken (fun _ hx => hx.1.1.matching.flip)
      (fun _ _ _ => id) le_rfl le_rfl)
      (fun z => if yes || z then none else some (F,K)) ?_
    intro x hx z hz
    obtain ⟨_,_,lf,lk,neg,pos⟩ := hx.1.2
    split
    next hy =>
      rw [Bool.or_eq_true,hx.2,hz] at hy
      rcases hy with ⟨u,_,v,e,hm,hn⟩ | ⟨u,_,v,e,hm,hn⟩ <;> exact ⟨u,v,e,hm,hn⟩
    next hy =>
      rw [Bool.or_eq_true,hx.2,hz] at hy
      refine ⟨lf,lk,fun hn => ?_,fun hc => ?_⟩
      · obtain ⟨h₁,h₂,h₃,h₄⟩ := neg hn
        simp only [one_mul]
        exact ⟨h₁.trans (by gcongr),h₂.trans hw,h₃.trans hu,h₄.trans (by gcongr)⟩
      · exact ((pos hc).resolve_left (fun hi => hy (.inl hi))).resolve_left
          (fun hi => hy (.inr hi))
  · exact Procedure.ret none (fun _ hx => (good ⟨hx.2.1,hx.2.2.1⟩).elim) (by positivity)

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
