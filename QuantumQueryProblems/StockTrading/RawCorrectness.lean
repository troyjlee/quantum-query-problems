import QuantumQueryProblems.StockTrading.Dyadic
import QuantumQueryProblems.StockTrading.WitnessFold

/-!
# The dyadic raw initializer returns an actual maximizing pair
-/

namespace QuantumQueryProblems.StockTrading

private theorem sup_absent_or_attained {A B : Type*} [LinearOrder B] [OrderBot B]
    (s : Finset A) (f : A → B) :
    s.sup f = ⊥ ∨ ∃ a ∈ s, f a = s.sup f := by
  apply Finset.sup_mem {v | v = ⊥ ∨ ∃ a ∈ s, f a = v}
  · exact Or.inl rfl
  · intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rwa [sup_eq_right.mpr hxy]
    · rwa [sup_eq_left.mpr hyx]
  · intro a ha
    exact Or.inr ⟨a, ha, rfl⟩

variable {ι σ : Type} [LinearOrder ι]

theorem maskedExtremum_attained (s : Finset ι) (allowed : σ → Bool)
    (score : σ → ℤ) (x : ι → σ) {key : ℤ ×ₗ ι}
    (he : maskedExtremum s allowed score x = ↑key) :
    (ofLex key).2 ∈ s ∧ allowed (x (ofLex key).2) = true ∧
      (ofLex key).1 = score (x (ofLex key).2) := by
  unfold maskedExtremum at he
  obtain hb | ⟨i, hi, hei⟩ := sup_absent_or_attained s
    (fun i => if allowed (x i) then (↑(toLex (score (x i), i)) : Endpoint ι) else ⊥)
  · rw [he] at hb
    simp at hb
  · rw [he] at hei
    cases hq : allowed (x i) with
    | false => simp [hq] at hei
    | true =>
      simp only [hq, Bool.true_eq, ite_true, WithBot.coe_inj] at hei
      rw [← hei]
      exact ⟨hi, hq, rfl⟩

theorem maskedExtremum_ge (s : Finset ι) (allowed : σ → Bool) (score : σ → ℤ)
    (x : ι → σ) {i : ι} (hi : i ∈ s) (ha : allowed (x i) = true) :
    (↑(score (x i)) : Weight) ≤ keyValue (maskedExtremum s allowed score x) := by
  have hle := Finset.le_sup
    (f := fun j => if allowed (x j) then (↑(toLex (score (x j), j)) : Endpoint ι) else ⊥) hi
  simp only [ha, ite_true] at hle
  exact keyValue_mono hle

theorem crossingBest_attained (l r : Finset ι) (ol cl : σ → Bool) (ov cv : σ → ℤ)
    (x : ι → σ) {key : ℤ ×ₗ (ι ×ₗ ι)}
    (he : crossingBest l r ol cl ov cv x = ↑key) :
    ∃ i ∈ l, ∃ j ∈ r, ol (x i) = true ∧ cl (x j) = true ∧
      key = toLex (ov (x i) + cv (x j), toLex (i, j)) := by
  unfold crossingBest at he
  cases hl : maskedExtremum l ol ov x with
  | none => simp [hl, addEndpoints] at he
  | some a =>
    cases hr : maskedExtremum r cl cv x with
    | none => simp [hl, hr, addEndpoints] at he
    | some b =>
      obtain ⟨hai, ha, hav⟩ := maskedExtremum_attained l ol ov x hl
      obtain ⟨hbj, hb, hbv⟩ := maskedExtremum_attained r cl cv x hr
      refine ⟨_, hai, _, hbj, ha, hb, ?_⟩
      simp only [hl, hr, addEndpoints, WithBot.coe_inj] at he
      rw [← he, hav, hbv]

theorem crossingBest_ge (l r : Finset ι) (ol cl : σ → Bool) (ov cv : σ → ℤ)
    (x : ι → σ) {i j : ι} (hi : i ∈ l) (hj : j ∈ r)
    (ha : ol (x i) = true) (hb : cl (x j) = true) :
    (↑(ov (x i) + cv (x j)) : Weight) ≤ keyValue (crossingBest l r ol cl ov cv x) := by
  unfold crossingBest
  rw [keyValue_addEndpoints, WithBot.coe_add]
  exact add_le_add (maskedExtremum_ge l ol ov x hi ha) (maskedExtremum_ge r cl cv x hj hb)

theorem dyadicBest_ge (H : ℕ) (ol cl : σ → Bool) (ov cv : σ → ℤ)
    (x : Fin (2 ^ H) → σ) {i j : Fin (2 ^ H)} (hij : i < j)
    (ha : ol (x i) = true) (hb : cl (x j) = true) :
    (↑(ov (x i) + cv (x j)) : Weight) ≤ keyValue (dyadicBest H ol cl ov cv x) := by
  obtain ⟨d, r, hr, hi, hj⟩ := dyadic_rectangle_cover hij
  refine (crossingBest_ge _ _ ol cl ov cv x hi hj ha hb).trans (keyValue_mono ?_)
  unfold dyadicBest layeredCrossingBest
  let f := fun d : Fin H => (rectanglesAt H d).sup fun r =>
    crossingBest (dyadicHalf H d.val (2 * r)) (dyadicHalf H d.val (2 * r + 1)) ol cl ov cv x
  have h₁ : crossingBest (dyadicHalf H d.val (2 * r))
      (dyadicHalf H d.val (2 * r + 1)) ol cl ov cv x ≤ f d :=
    Finset.le_sup (f := fun r => crossingBest (dyadicHalf H d.val (2 * r))
      (dyadicHalf H d.val (2 * r + 1)) ol cl ov cv x) hr
  exact h₁.trans (Finset.le_sup (f := f) (Finset.mem_univ d))

theorem dyadicBest_attained (H : ℕ) (ol cl : σ → Bool) (ov cv : σ → ℤ)
    (x : Fin (2 ^ H) → σ) {key : ℤ ×ₗ (Fin (2 ^ H) ×ₗ Fin (2 ^ H))}
    (he : dyadicBest H ol cl ov cv x = ↑key) :
    ∃ i j : Fin (2 ^ H), i < j ∧ ol (x i) = true ∧ cl (x j) = true ∧
      key = toLex (ov (x i) + cv (x j), toLex (i, j)) := by
  unfold dyadicBest layeredCrossingBest at he
  obtain hb | ⟨d, _, hd⟩ := sup_absent_or_attained (Finset.univ : Finset (Fin H))
    (fun d => (rectanglesAt H d).sup fun r => crossingBest (dyadicHalf H d.val (2 * r))
        (dyadicHalf H d.val (2 * r + 1)) ol cl ov cv x)
  · rw [he] at hb
    simp at hb
  · rw [he] at hd
    obtain hb' | ⟨r, _, hr⟩ := sup_absent_or_attained (rectanglesAt H d)
      (fun r => crossingBest (dyadicHalf H d.val (2 * r))
        (dyadicHalf H d.val (2 * r + 1)) ol cl ov cv x)
    · rw [hd] at hb'
      simp at hb'
    · rw [hd] at hr
      obtain ⟨i, hi, j, hj, hai, hbj, hkey⟩ := crossingBest_attained _ _ ol cl ov cv x hr
      exact ⟨i, j, dyadic_rectangle_order hi hj, hai, hbj, hkey⟩

/-- A dyadic winner dominates every eligible pair even with the fixed
lexicographic tie rule, not merely after projection to its numerical score. -/
theorem dyadicBest_ge_key {σ : Type} (H : ℕ) (ol cl : σ → Bool) (ov cv : σ → ℤ)
    (x : Fin (2 ^ H) → σ) {i j : Fin (2 ^ H)} (hij : i < j)
    (ha : ol (x i) = true) (hb : cl (x j) = true) :
    (↑(toLex (ov (x i) + cv (x j), toLex (i,j))) : PairKey (Fin (2 ^ H))) ≤
      dyadicBest H ol cl ov cv x := by
  obtain ⟨d, r, hr, hi, hj⟩ := dyadic_rectangle_cover hij
  let l := dyadicHalf H d.val (2 * r)
  let s := dyadicHalf H d.val (2 * r + 1)
  have h₁ : (↑(toLex (ov (x i), i)) : Endpoint (Fin (2 ^ H))) ≤
      maskedExtremum l ol ov x := by
    have ht := Finset.le_sup (f := fun a => if ol (x a) then (↑(toLex (ov (x a), a)) : Endpoint (Fin (2 ^ H))) else ⊥) hi
    simpa only [maskedExtremum, ha, ite_true] using ht
  have h₂ : (↑(toLex (cv (x j), j)) : Endpoint (Fin (2 ^ H))) ≤
      maskedExtremum s cl cv x := by
    have ht := Finset.le_sup (f := fun a => if cl (x a) then (↑(toLex (cv (x a), a)) : Endpoint (Fin (2 ^ H))) else ⊥) hj
    simpa only [maskedExtremum, hb, ite_true] using ht
  have hcross : (↑(toLex (ov (x i) + cv (x j), toLex (i,j))) : PairKey (Fin (2 ^ H))) ≤
      crossingBest l s ol cl ov cv x :=
    (addEndpoints_mono_left _ h₁).trans (addEndpoints_mono_right _ h₂)
  refine hcross.trans ?_
  let f := fun d : Fin H => (rectanglesAt H d).sup fun r =>
    crossingBest (dyadicHalf H d.val (2 * r)) (dyadicHalf H d.val (2 * r + 1)) ol cl ov cv x
  have ht : crossingBest l s ol cl ov cv x ≤ f d :=
    Finset.le_sup (f := fun r => crossingBest (dyadicHalf H d.val (2 * r))
      (dyadicHalf H d.val (2 * r + 1)) ol cl ov cv x) hr
  exact ht.trans (Finset.le_sup (f := f) (Finset.mem_univ d))

end QuantumQueryProblems.StockTrading
