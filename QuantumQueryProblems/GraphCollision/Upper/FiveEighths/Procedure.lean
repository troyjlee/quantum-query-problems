import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Split

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Composing experiments under one-sided promises

A procedure has a fixed worst-case query bound. Its guarantee is required
only on inputs satisfying the precondition. The postcondition is usable
as a precondition after observing the transcript.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


open QuantumQueryComplexity

variable {V I O : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

open Classical in
/-- A relation implemented by a quantum program on the original mark oracle. -/
def Procedure (q : ℕ) (ε : ℝ) (pre : (V → Bool) → Prop) (post : (V → Bool) → O → Prop) : Prop :=
  ∃ p : Prog V Bool O, p.budget ≤ q ∧
    ∀ x, pre x → (∑ o, if post x o then 0 else p.law x o) ≤ ε

namespace Procedure

variable {q q' b : ℕ} {ε δ : ℝ}
  {pre : (V → Bool) → Prop} {post : (V → Bool) → O → Prop}
  {ok : (V → Bool) → I → Prop}

theorem ret (o : O) (hp : ∀ x, pre x → post x o) (he : 0 ≤ ε) :
    Procedure q ε pre post := by
  classical
  refine ⟨.ret o, Nat.zero_le _,fun x hx => ?_⟩
  refine le_trans (le_of_eq (sum_eq_zero fun i _ => ?_)) he
  by_cases hi : i = o
  · subst i
    simp [hp x hx]
  · simp [Prog.law,hi]

theorem weaken (p : Procedure q ε pre post) {pre' : (V → Bool) → Prop}
    {post' : (V → Bool) → O → Prop} (hpre : ∀ x, pre' x → pre x)
    (hpost : ∀ x, pre' x → ∀ o, post x o → post' x o)
    (hb : q ≤ q') (he : ε ≤ δ) : Procedure q' δ pre' post' := by
  classical
  obtain ⟨a,ha,hs⟩ := p
  refine ⟨a,ha.trans hb,fun x hx => le_trans ?_ ((hs x (hpre x hx)).trans he)⟩
  refine sum_le_sum fun o _ => ?_
  split_ifs with h h' h'
  · exact le_rfl
  · exact Prog.law_nonneg x a o
  · exact (h (hpost x hx o h')).elim
  · exact le_rfl

open Classical in
theorem call {P : (V → Bool) → I → ℝ} (hP : Realizes (id : (V → Bool) → V → Bool) q P)
    (ok : (V → Bool) → I → Prop) (he : 0 ≤ δ)
    (hs : ∀ x, pre x → (∑ i, if ok x i then 0 else P x i) ≤ ε)
    (hk : ∀ i, Procedure b δ (fun x => pre x ∧ ok x i) post) :
    Procedure (q + b) (ε + δ) pre post := by
  unfold Procedure at hk
  choose k hk hgood using hk
  refine ⟨.call I q P hP k,?_,fun x hx => ?_⟩
  · rw [Prog.budget_call]
    exact Nat.add_le_add_left (Finset.sup_le fun i _ => hk i) q
  · exact Prog.bad_call_le x (ok x) _ he (hs x hx) fun i hi => hgood i x ⟨hx,hi⟩

theorem bind (p : Procedure q ε pre ok) (he : 0 ≤ δ)
    (hk : ∀ i, Procedure b δ (fun x => pre x ∧ ok x i) post) :
    Procedure (q + b) (ε + δ) pre post := by
  obtain ⟨a,ha,hs⟩ := p
  exact (call a.realizes ok he hs hk).weaken (fun _ => id) (fun _ _ _ => id)
    (Nat.add_le_add_right ha _) le_rfl

open Classical in
theorem of_success {P : (V → Bool) → I → ℝ}
    (hP : Realizes (id : (V → Bool) → V → Bool) q P) (f : I → O)
    (hs : ∀ x, pre x → 1 - ε ≤ ∑ i, if post x (f i) then P x i else 0) :
    Procedure q ε pre post := by
  rw [← Nat.add_zero q, ← add_zero ε]
  refine call hP (fun x i => post x (f i)) le_rfl (fun x hx => ?_)
    fun i => ret (f i) (fun _ h => h.2) le_rfl
  have h1 : ∑ i, P x i = 1 := by
    obtain ⟨W,_,_,a,ha⟩ := hP
    simp only [← ha x]
    exact a.sum_prob _ _
  have he : (∑ i, if post x (f i) then 0 else P x i) +
      (∑ i, if post x (f i) then P x i else 0) = 1 := by
    rw [← sum_add_distrib, ← h1]
    exact sum_congr rfl fun _ _ => by split <;> simp
  linarith [hs x hx]

open Classical in
theorem of_bit {P : (V → Bool) → Bool → ℝ}
    (hP : Realizes (id : (V → Bool) → V → Bool) q P) (f : Bool → O)
    (hs : ∀ x, pre x → ∃ i, post x (f i) ∧ 1 - ε ≤ P x i) :
    Procedure q ε pre post := by
  refine of_success hP f fun x hx => ?_
  obtain ⟨i,hi,h⟩ := hs x hx
  refine h.trans ?_
  have he := single_le_sum (f := fun i => if post x (f i) then P x i else 0)
    (fun i _ => by split <;> first | exact le_rfl | exact hP.nonneg _ _) (mem_univ i)
  simpa only [hi,ite_true] using he



open Classical in
theorem of_success_if {P : (V → Bool) → I → ℝ}
    (hP : Realizes (id : (V → Bool) → V → Bool) q P) (f : I → O)
    (ok : (V → Bool) → I → Prop)
    (hs : ∀ x, pre x → 1 - ε ≤ ∑ i, if ok x i then P x i else 0)
    (h : ∀ x, pre x → ∀ i, ok x i → post x (f i)) :
    Procedure q ε pre post := by
  refine of_success hP f fun x hx => (hs x hx).trans (sum_le_sum fun i _ => ?_)
  split_ifs with hi hi' hi'
  · exact le_rfl
  · exact (hi' (h x hx i hi)).elim
  · exact hP.nonneg x i
  · exact le_rfl

theorem test {P : (V → Bool) → Bool → ℝ}
    (hP : Realizes (id : (V → Bool) → V → Bool) q P) (f : Bool → O)
    (he : 0 ≤ ε) (hs : ∀ x, pre x → ∀ i, ¬post x (f i) → post x (f (!i)) ∧
      1 - ε ≤ P x (!i)) : Procedure q ε pre post := by
  classical
  refine of_success hP f fun x hx => ?_
  rw [Fintype.sum_bool]
  by_cases ht : post x (f true)
  · rw [ite_eq_left ht]
    by_cases hf : post x (f false)
    · have h1 : P x true + P x false = 1 := by
        rw [← Fintype.sum_bool]
        obtain ⟨W,_,_,a,ha⟩ := hP
        simp only [← ha x]
        exact a.sum_prob _ _
      rw [ite_eq_left hf,h1]
      linarith
    · simpa [hf] using (hs x hx false hf).2
  · obtain ⟨hf,h⟩ := hs x hx true ht
    simp only [Bool.not_true] at hf h
    simpa [ht,hf] using h

/-- Run the same physical procedure on inputs outside its promise. -/
theorem guard (p : Procedure q ε pre post) (he : 0 ≤ ε)
    (guardPre : (V → Bool) → Prop) (g : (V → Bool) → Prop)
    (hg : ∀ x, guardPre x → g x → pre x) :
    Procedure q ε guardPre (fun x o => g x → post x o) := by
  classical
  obtain ⟨a,ha,hs⟩ := p
  refine ⟨a,ha,fun x hx => ?_⟩
  by_cases h : g x
  · simpa [h] using hs x (hg x hx h)
  · simpa [h] using he

theorem map (p : Procedure q ε pre ok) (f : I → O)
    (hf : ∀ x, pre x → ∀ i, ok x i → post x (f i)) : Procedure q ε pre post := by
  have h := p.bind (post := post) (b := 0) (δ := 0) le_rfl
    (fun i => ret (f i) (fun x hx => hf x hx.1 i hx.2) le_rfl)
  simpa using h

end Procedure

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
