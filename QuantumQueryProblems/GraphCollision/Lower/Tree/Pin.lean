import QuantumQueryProblems.GraphCollision.Lower.Tree.Span

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Enforcing a local set of hidden conditions

A change of the point assignment is allowed to add or remove demands among
the pinned bits. All the other free basis indices can be kept unchanged.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {A H T : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    [Fintype T] [DecidableEq T]

namespace Rule

variable (R : Rule A T H) [DecidableEq R.Index]
variable {p : ℝ} {q : H → ℝ} {M : Submodule ℝ ((A ⊕ H → Bool) → ℝ)}

def Fits (C : H → Bool → Prop) (x : A ⊕ H → Bool) : Prop :=
  ∀ h b, C h b → x (.inr h) = b

open Classical in
def pinned (C : H → Bool → Prop) (p : ℝ) (s : A → Option T) (f : H → Bool → ℝ)
    (x : A ⊕ H → Bool) : ℝ := if Fits C x then word p s f x else 0

lemma hidden_support {s : A → Option T} {x : A ⊕ H → Bool} (j : R.Index)
    (hx : word p s (R.hidden q j) x ≠ 0) : Fits (R.forced j.1.1) x := by
  intro h b hf
  by_contra he
  apply hx
  unfold word
  rw [prod_eq_zero (mem_univ h) (by rw [R.hidden_forced _ hf, ite_eq_right he]), mul_zero]

/-- Expand a pinned product in the new assignment. -/
theorem pinned_mem (hq : ∀ h, 0 ≤ q h) (hq' : ∀ h, q h ≤ 1)
    {C : H → Bool → Prop} (j : R.Index) (s : A → Option T)
    (ha : ∀ a t, s a = some t → R.allow a t)
    (plus : ∀ h b, R.forced s h b → R.forced j.1.1 h b ∨ C h b)
    (minus : ∀ h b, R.forced j.1.1 h b → R.forced s h b ∨ C h b)
    (inside : ∀ i : R.Index, i.1.1 = s → (∀ h, (¬∃ b, C h b) → i.1.2 h = j.1.2 h) →
      (fun x => R.basis p q x i) ∈ M) :
    pinned C p s (R.hidden q j) ∈ M := by
  classical
  by_cases hz : pinned C p s (R.hidden q j) = 0
  · rw [hz]
    exact M.zero_mem
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
  have hy : Fits C x := by by_contra hh; exact hx (by simp [pinned, hh])
  have hn : word p s (R.hidden q j) x ≠ 0 := by simpa only [pinned, ite_eq_left hy,
    Pi.zero_apply] using hx
  have old := R.hidden_support j hn
  have forcedX : Fits (R.forced s) x := by
    intro h b hf
    exact (plus h b hf).elim (old h b) (hy h b)
  let S := univ.filter fun h => ∃ b, C h b
  have hS (h : H) : h ∈ S ↔ ∃ b, C h b := by simp [S]
  let i : R.Index := ⟨(s, fun h => if h ∈ S then false else j.1.2 h), ha, by
    intro h b hf hg
    have := (forcedX h b hf).symm.trans (forcedX h (!b) hg)
    cases b <;> contradiction, by
    intro h b hf
    dsimp only
    split
    · rfl
    next hh => exact j.2.2.2 _ _ ((plus h b hf).resolve_right
      (fun e => hh ((hS h).mpr ⟨b, e⟩)))⟩
  let f (h : H) (b : Bool) :=
    if h ∈ S then (if x (.inr h) = b then (1 : ℝ) else 0) else R.hidden q j h b
  have hsame (h : H) (hh : h ∉ S) : f h = R.hidden q i h := by
    have he : R.forced s h = R.forced j.1.1 h := by
      ext b
      have hne : ¬C h b := fun e => hh ((hS h).mpr ⟨b, e⟩)
      exact ⟨fun e => (plus h b e).resolve_right hne, fun e => (minus h b e).resolve_right hne⟩
    funext b
    simp only [f, ite_eq_right hh, hidden, i, he]
  have hmem : word p s f ∈ M := by
    refine R.expand hq hq' S i ?_ hsame ?_
    · intro h b hf
      by_cases hh : h ∈ S
      · funext d
        rw [R.hidden_forced q hf]
        simp [f, hh, forcedX h b hf, eq_comm]
      exact hsame h hh
    · intro t ht he
      refine inside t ht fun h hh => ?_
      have hnS := mt (hS h).mp hh
      exact (he h hnS).trans (ite_eq_right hnS)
  have he : pinned C p s (R.hidden q j) =
      (∏ h ∈ S, R.hidden q j h (x (.inr h))) • word p s f := by
    funext y
    rw [pinned, Pi.smul_apply, smul_eq_mul]
    by_cases hv : Fits C y
    · rw [ite_eq_left hv, word, word, mul_left_comm]
      congr 1
      rw [← prod_ite_mem_eq S, ← prod_mul_distrib]
      refine prod_congr rfl fun h _ => ?_
      by_cases hh : h ∈ S
      · obtain ⟨b, hb⟩ := (hS h).mp hh
        simp [f, hh, hy h b hb, hv h b hb]
      simp [f, hh]
    rw [ite_eq_right hv, word]
    unfold Fits at hv
    push Not at hv
    obtain ⟨h, b, hb, hne⟩ := hv
    have hf : f h (y (.inr h)) = 0 := by
      simp [f, (hS h).mpr ⟨b, hb⟩, hy h b hb, Ne.symm hne]
    rw [prod_eq_zero (mem_univ h) hf, mul_zero, mul_zero]
  rw [he]
  exact M.smul_mem _ hmem



/-- The two possible point sectors after imposing a single orientation. -/
theorem branch_mem (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ h, 0 ≤ q h) (hq' : ∀ h, q h ≤ 1)
    (j : R.Index) (a : A) (t : T) (ht : R.allow a t)
    (inside : ∀ i : R.Index, (∀ u, u ≠ a → i.1.1 u = j.1.1 u) →
      (∀ h, (¬∃ b, R.demand a t h b) → i.1.2 h = j.1.2 h) →
      (fun x => R.basis p q x i) ∈ M) :
    (fun x => if x (.inl a) then pinned (R.demand a t) p j.1.1 (R.hidden q j) x else 0) ∈ M := by
  classical
  let C := R.demand a t
  let v := pinned C p j.1.1 (R.hidden q j)
  by_cases hz : v = 0
  · change (fun x => if x (.inl a) then v x else 0) ∈ M
    simpa [hz] using (show (fun _ : A ⊕ H → Bool => (0 : ℝ)) ∈ M from M.zero_mem)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
  have hy : Fits C x := by by_contra hh; exact hx (by simp [v, pinned, hh])
  have hn : word p j.1.1 (R.hidden q j) x ≠ 0 := by
    simpa only [v, pinned, ite_eq_left hy, Pi.zero_apply] using hx
  have old (u : T) (hu : j.1.1 a = some u) : u = t := by
    by_contra ne
    obtain ⟨h, b, h₁, h₂⟩ := R.clash a u t (j.2.1 _ _ hu) ht ne
    have he := (R.hidden_support j hn h b (.inr ⟨a, u, hu, h₁⟩)).symm.trans (hy h (!b) h₂)
    cases b <;> contradiction
  let s (c : Bool) := Function.update j.1.1 a (if c then some t else none)
  have so (c : Bool) (u : A) (hu : u ≠ a) : s c u = j.1.1 u := Function.update_of_ne hu _ _
  have hh (c : Bool) : pinned C p (s c) (R.hidden q j) ∈ M := by
    refine R.pinned_mem hq hq' j _ ?_ ?_ ?_ ?_
    · intro u w hw
      by_cases hu : u = a
      · subst u
        cases c with
        | false => simp [s] at hw
        | true =>
          have he : t = w := by simpa [s] using hw
          exact he ▸ ht
      exact j.2.1 _ _ ((so _ u hu).symm.trans hw)
    · rintro h b (hf | ⟨u, w, hw, he⟩)
      · exact .inl (.inl hf)
      by_cases hu : u = a
      · subst u
        cases c <;> simp [s] at hw
        exact .inr (show R.demand a t h b from hw.symm ▸ he)
      exact .inl (.inr ⟨u, w, (so _ u hu).symm.trans hw, he⟩)
    · rintro h b (hf | ⟨u, w, hw, he⟩)
      · exact .inl (.inl hf)
      by_cases hu : u = a
      · subst u
        exact .inr (show R.demand a t h b from old w hw ▸ he)
      exact .inl (.inr ⟨u, w, (so _ u hu).trans hw, he⟩)
    · exact fun i h e => inside i (fun u hu => h.symm ▸ so c u hu) e
  let g (b : Bool) := if b then rot p (j.1.1 a).isSome b else 0
  let w (b : Bool) := ∑ d, g d * rot p b d
  have he : (fun x => if x (.inl a) then v x else 0) =
      w false • pinned C p (s false) (R.hidden q j) +
      w true • pinned C p (s true) (R.hidden q j) := by
    funext y
    have hprod (c : Bool) :
        ∏ u, rot p ((s c) u).isSome (y (.inl u)) =
          rot p c (y (.inl a)) * ∏ u ∈ univ.erase a, rot p (j.1.1 u).isSome (y (.inl u)) := by
      rw [← mul_prod_erase _ _ (mem_univ a)]
      congr 1
      · cases c <;> simp [s]
      exact prod_congr rfl fun u hu => by rw [so c u (mem_erase.mp hu).1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, pinned]
    by_cases hy : Fits C y
    · simp only [ite_eq_left hy, word, hprod]
      rw [← mul_prod_erase _ (fun u => rot p (j.1.1 u).isSome (y (.inl u))) (mem_univ a)]
      have hc : g (y (.inl a)) =
          w false * rot p false (y (.inl a)) + w true * rot p true (y (.inl a)) :=
        rot_complete hp hp' g _
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, ← hc]
      cases hbit : y (.inl a) <;> simp [g]
    simp [hy]
  change (fun x => if x (.inl a) then v x else 0) ∈ M
  rw [he]
  exact M.add_mem (M.smul_mem _ (hh false)) (M.smul_mem _ (hh true))

end Rule

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
