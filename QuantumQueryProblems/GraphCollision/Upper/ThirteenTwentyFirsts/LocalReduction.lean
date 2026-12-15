import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Local

set_option linter.style.header false

/-!
# Reduction of a regular piece to the local methods

Enforce a common row cap and sample the neighborhoods. A small-side or
small-volume piece is finished directly. When the sampled cap already
shrinks the row volume, the entire remaining graph can form a child.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {m s q P t ε : ℝ} {k L l : ℕ}

def accepted (V : Type) (yes : Bool) : SplitOutput V :=
  if yes then none else some (∅,∅,⊥,⊥)

omit [Fintype V] [DecidableEq V] in
theorem small_empty (P : ℝ) (A : Finset V) : Small P A ∅ :=
  ⟨empty_subset _,by simp only [card_empty,Nat.cast_zero]; positivity⟩

omit [DecidableRel G.Adj] in
theorem accepted_good {x : V → Bool} {yes : Bool} {u w : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (h : yes = true ↔ HasCollision G x) :
    SplitGood G A B P u w x (accepted V yes) := by
  cases yes
  · refine ⟨small_empty _ _,small_empty _ _,bot_le,bot_le,?_,fun hc =>
      (Bool.false_ne_true (h.mpr hc)).elim⟩
    intro _
    simp only [bottom_volume]
    exact ⟨by positivity,hw,hu,by positivity⟩
  · exact h.mp rfl

def Capped (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (k : ℕ) (P m s q t : ℝ) (x : V → Bool) :=
  RegularInput G A B P m s q x ∧
  ((A ∩ marked x).card : ℝ) ≤ A.card * (P * s ^ 2) ∧
  (¬HasCollision G x → NbrBounded G A x (sampleCap P (A.card * s / sampleTime k P t)))

open Classical in
theorem after_sample (methods : LocalMethods V k)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hg : Sides G A B)
    (fr : RectangleFrame G A B P (m / A.card) (m / B.card))
    (h : Scale A.card B.card m s q t) (ht : 1 ≤ t) (hb : (B.card : ℝ) ≤ t ^ 2)
    (hmul : m ≤ A.card * (B.card : ℝ)) :
    Procedure (coreBudget k P t + elementaryBudget P t) (P ^ 3 * ε)
      (Capped G A B k P m s q t) (SplitGood G A B P (s ^ 2 * m) (q * m)) := by
  have hp := o.pos
  have he := o.error
  have hm := h.hm
  have hq := h.hq
  have herr : ε ≤ P ^ 3 * ε := le_mul_of_one_le_left he.le (one_le_pow₀ o.one)
  by_cases hd : t ^ 3 ≤ A.card * (B.card : ℝ) * s
  · by_cases hθ : 4 * P ^ 120 ≤ A.card * s / sampleTime k P t
    · rcases le_total (s * m * t) (A.card * (B.card : ℝ)) with hcap | hcap
      · have p := methods.apply o ⟨hg,fr,h,hmul,hb,ht,hd,hcap,hθ⟩
        refine Procedure.weaken p ?_ (fun _ _ _ => id) (Nat.le_add_right _ _) le_rfl
        intro x hx
        exact ⟨hx.1,hx.2.1,by simpa [sampleCap,hθ] using hx.2.2⟩
      · refine Procedure.ret (some (∅,∅,G,⊥)) ?_ (by positivity)
        intro x hx
        refine ⟨small_empty _ _,small_empty _ _,le_rfl,bot_le,?_,fun hc =>
          .inr (.inr (.inl hc))⟩
        intro hn
        simp only [bottom_volume]
        have h₁ := hx.2.2 hn
        rw [sampleCap,ite_eq_left hθ] at h₁
        refine ⟨?_,(hx.1.2 hn).2.2.2,by positivity,by positivity⟩
        rw [volume_eq]
        exact (hg.volume_le_B (Subset.refl _) h₁).trans (sample_shrink h o.one k hcap)
    · have p := hg.exists_cover o.large ht h.size he o.log o.log_error
      refine Procedure.map (p.weaken ?_ (fun _ _ _ => id) (Nat.le_add_left _ _) herr)
        (accepted V) (fun _ _ _ ho => accepted_good (by positivity) (by positivity) ho)
      intro x hx hn
      have hcap := hx.2.2 hn
      rw [sampleCap,ite_eq_right hθ] at hcap
      rw [volume_eq]
      exact (hg.volume_le_B (Subset.refl _) hcap).trans (by linarith)
  · have hr : (B.card : ℝ) ^ 2 * A.card * (A.card * (P * s ^ 2)) ≤ P * t ^ 6 := by
      have hs := h.hs
      calc
        _ = P * (A.card * (B.card : ℝ) * s) ^ 2 := by ring
        _ ≤ P * (t ^ 3) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have pr := hg.exists_direct o.large ht h.size hb (by positivity) hr he o.log o.log_error
    refine Procedure.map (pr.weaken (fun _ hx _ => hx.2.1) (fun _ _ _ => id)
      (Nat.le_add_left _ _) herr) (accepted V) ?_
    exact fun _ _ _ ho => accepted_good (by positivity) (by positivity) ho

open Classical in
theorem regular (methods : LocalMethods V k)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hg : Sides G A B)
    (fr : RectangleFrame G A B P (m / A.card) (m / B.card))
    (h : Scale A.card B.card m s q t) (ht : 1 ≤ t) (hb : (B.card : ℝ) ≤ t ^ 2)
    (hmul : m ≤ A.card * (B.card : ℝ)) :
    Procedure (pieceQuota k P t) (P ^ 4 * ε) (RegularInput G A B P m s q)
      (SplitGood G A B P (s ^ 2 * m) (q * m)) := by
  have hp := o.pos
  have he := o.error
  have h1 : ε + (ε + P ^ 3 * ε) ≤ P ^ 4 * ε := by
    have h2 := o.large
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ P ^ 3 by positivity)
    have h4 := one_le_pow₀ o.one (n := 3)
    have h5 : 2 + P ^ 3 ≤ P ^ 4 := by linarith
    linarith [mul_le_mul_of_nonneg_right h5 he.le]
  refine Procedure.weaken ?_ (fun _ => id) (fun _ _ _ => id)
    (core_budget_le o h ht hb k) h1
  refine Procedure.bind ((count_check A (A.card * (P * s ^ 2)) he).weaken
    (fun _ _ => trivial) (fun _ _ _ => id) le_rfl le_rfl) (by positivity) fun overflow => ?_
  cases overflow
  case true =>
    exact Procedure.ret none (fun x hx => by
      change HasCollision G x
      by_contra hn
      exact (not_lt_of_ge (hx.1.2 hn).1) (hx.2.1 rfl)) (by positivity)
  case false =>
    have sam := hg.sample hp he s (sampleTime k P t)
    refine Procedure.bind (sam.weaken (fun x hx _ => hx.2.2 rfl)
      (fun _ _ _ => id) le_rfl le_rfl) (by positivity) fun D => ?_
    cases D
    case none => exact Procedure.ret none (fun _ hx => hx.2) (by positivity)
    case some D =>
      have le : isolate G D ≤ G := fun _ _ e => e.1
      refine (after_sample methods o (hg.mono le) (fr.mono le) h ht hb hmul).weaken
        ?_ ?_ le_rfl le_rfl
      · intro x hx
        obtain ⟨⟨⟨hthin,hneg⟩,hc⟩,hx',hn⟩ := hx
        refine ⟨⟨hthin.mono le (Subset.refl _) (Subset.refl _),fun hno => ?_⟩,
          hc.2 rfl,fun hno => hn (mt hx' hno)⟩
        obtain ⟨hra,hrb,hva,hvb⟩ := hneg (mt hx' hno)
        exact ⟨hra,hrb,(volume_mono le A x).trans hva,(volume_mono le B x).trans hvb⟩
      · exact fun _ hx _ ho => ho.lift le hx.2.1

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
