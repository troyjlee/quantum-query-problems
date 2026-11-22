import QuantumQueryProblems.KDistinctness.Upper.Lemma9

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the contribution of one consistent vertex

Formalization plan, (F4) and (F5). Fix a positive `KBounded k` input `x` (certificate value `v`,
certificate sequence `a 1, …, a k`), a negative input `y`, and `R ∈ V_1` consistent with `x`.
The arcs taken by `x` from `R` contribute `q · (stageI x y R + stageII x y a R)`
(`Feasibility.lean`), where

* `stageI x y R` counts, over the loaded `j` with `x_j ≠ y_j` on whose preceding part the inputs
  agree, those where `j` shows for `x` or for `y` (the stage-I products are `q` or `0`);
* `stageII x y a R` sums, over the stages `s ∈ [1, k]` and the `D`-tuples for stage `s` with
  `x_{a_s} ≠ y_{a_s}` on whose vertex `R[D_1←a_1, …, D_{s−1}←a_{s−1}]` the inputs agree, the sign
  `(−1)^{s+1+Σ_i|D_i|}`.

`stageI_add_stageII`: the sum is `1`.
* If `x` and `y` disagree on `R` (`stage_disagree`): at the first disagreement `j₀` in the order,
  the raw values differ and one of them shows, so `j₀` counts; an earlier `j` agrees, so if it shows
  its raw values are equal; a later `j` has a disagreement before it. Every stage-II vertex extends
  `R`, so the inputs disagree there (monotonicity).
* If they agree on `R` (`stage_agree`): no stage-I term counts (a shown element has equal values).
  Let `s` be least with `x_{a_s} ≠ y_{a_s}`; it exists because `y` has fewer than `k` copies of
  `v`. Stages `s′ < s` have `x_{a_{s′}} = y_{a_{s′}}`; at stages `s′ > s`, `a_s` is loaded and shows
  for `x`, so the inputs disagree; stage `s` gives `1` by Lemma 9 (`stageII_block`).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-- The stage-I terms of `R`, divided by `q`. -/
noncomputable def stageI (x y : Fin n → σ) (R : LSet n k) : ℝ :=
  ∑ j, if R j = none then 0 else if x j = y j then 0 else
    if assign x (R.before j) = assign y (R.before j) then
      (if j ∈ shown x R ∨ j ∈ shown y R then 1 else 0) else 0

/-- The stage-II terms of `R`, divided by `q`. -/
noncomputable def stageII (x y : Fin n → σ) (a : ℕ → Fin n) (R : LSet n k) : ℝ :=
  ∑ s : Fin (k + 1), if 1 ≤ s.val then ∑ Dt ∈ univ.filter (IsDTuple k s.val),
    (if x (a s.val) = y (a s.val) then 0 else
      if assign x (insertCert k x Dt (s.val - 1) R) = assign y (insertCert k x Dt (s.val - 1) R)
      then (-1 : ℝ) ^ (s.val + 1 + ∑ i, (Dt i).card) else 0) else 0

theorem LSet.precedes_total (S : LSet n k) {t j : Fin n} (h : t ≠ j) :
    S.Precedes t j ∨ S.Precedes j t := by
  unfold LSet.Precedes
  rcases lt_trichotomy (S.levelOf t) (S.levelOf j) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_gt_of_ne h with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

theorem LSet.not_precedes_self (S : LSet n k) (t : Fin n) : ¬ S.Precedes t t := by
  unfold LSet.Precedes; omega

section Stages

variable {x y : Fin n → σ} {v : σ} {a : ℕ → Fin n}
  (ha : ∀ i t, certElem k x i = some t ↔ 1 ≤ i ∧ i ≤ k ∧ a i = t)
  (hinj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → a i = a j → i = j)
  (hxv : ∀ t, x t = v ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = t)
  (hyneg : ∀ w, (univ.filter fun t => y t = w).card < k)
  {R : LSet n k} (hR : ∀ i, 1 ≤ i → i ≤ k → R (a i) = none)

/-- Stage I when `x` and `y` disagree on `R`: only the first disagreement counts. -/
theorem stageI_disagree (h : assign x R ≠ assign y R) : stageI x y R = 1 := by
  obtain ⟨j₀, hne, hb⟩ := exists_first_disagreement h
  obtain ⟨⟨ℓ₀, hℓ₀⟩, hxy₀, hsh₀⟩ :=
    lowest_disagreement hne fun t' ht' => hb t' (LSet.precedes_of_levelOf_lt ht')
  unfold stageI
  rw [Fintype.sum_eq_single j₀]
  · rw [hℓ₀, ite_eq_right (by simp), ite_eq_right hxy₀,
      ite_eq_left ((assign_before_eq_iff x y R j₀).mpr hb), ite_eq_left hsh₀]
  · intro j hj
    cases hRj : R j with
    | none => simp
    | some ℓ =>
      rw [ite_eq_right (by simp)]
      by_cases hxy : x j = y j
      · rw [ite_eq_left hxy]
      rw [ite_eq_right hxy]
      by_cases hag : assign x (R.before j) = assign y (R.before j)
      · rw [ite_eq_left hag]
        have hpre : R.Precedes j j₀ := by
          rcases R.precedes_total hj with h1 | h1
          · exact h1
          · exact absurd ((assign_before_eq_iff x y R j).mp hag j₀ h1) hne
        have hj' := (assign_eq_iff hRj).mp (hb j hpre)
        rw [ite_eq_right]
        rintro (hs | hs)
        · exact hxy (hj'.2 hs)
        · exact hxy (hj'.2 (hj'.1.mpr hs))
      · rw [ite_eq_right hag]

include ha hR in
/-- Stage II when `x` and `y` disagree on `R`: every stage-II vertex extends `R`. -/
theorem stageII_disagree (h : assign x R ≠ assign y R) : stageII x y a R = 0 := by
  unfold stageII
  refine sum_eq_zero fun s _ => ?_
  by_cases hs : 1 ≤ s.val
  · rw [ite_eq_left hs]
    refine sum_eq_zero fun Dt _ => ?_
    by_cases h1 : x (a s.val) = y (a s.val)
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right (disagree_mono (sub_insertCert ha hR (by omega)) h)]
  · rw [ite_eq_right hs]

/-- Stage I when `x` and `y` agree on `R`: a shown element has equal values. -/
theorem stageI_agree (h : assign x R = assign y R) : stageI x y R = 0 := by
  unfold stageI
  refine sum_eq_zero fun j _ => ?_
  cases hRj : R j with
  | none => simp
  | some ℓ =>
    rw [ite_eq_right (by simp)]
    by_cases hxy : x j = y j
    · rw [ite_eq_left hxy]
    rw [ite_eq_right hxy]
    have hj' := (assign_eq_iff hRj).mp (congrFun h j)
    split_ifs with hag hs
    · rcases hs with hs | hs
      · exact absurd (hj'.2 hs) hxy
      · exact absurd (hj'.2 (hj'.1.mpr hs)) hxy
    · rfl
    · rfl

include ha hinj hxv hyneg hR in
/-- Stage II when `x` and `y` agree on `R`: only the least `s` with `x_{a_s} ≠ y_{a_s}`
contributes, and it contributes `1` (Lemma 9). -/
theorem stageII_agree (hk : 2 ≤ k) (h : assign x R = assign y R) : stageII x y a R = 1 := by
  have hxa : ∀ i, 1 ≤ i → i ≤ k → x (a i) = v := fun i h1 h2 => (hxv _).mpr ⟨i, h1, h2, rfl⟩
  have hex : ∃ s, 1 ≤ s ∧ s ≤ k ∧ x (a s) ≠ y (a s) := by
    by_contra hc
    push Not at hc
    have hsub : (Icc 1 k).image a ⊆ univ.filter fun t => y t = v := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      rw [mem_Icc] at hi
      exact mem_filter.mpr ⟨mem_univ _, by rw [← hc i hi.1 hi.2, hxa i hi.1 hi.2]⟩
    have := card_le_card hsub
    rw [card_image_of_injOn (fun i hi j hj he => by
      simp only [coe_Icc, Set.mem_Icc] at hi hj
      exact hinj i j hi.1 hi.2 hj.1 hj.2 he), Nat.card_Icc] at this
    have := hyneg v
    omega
  classical
  let s₀ := Nat.find hex
  have hs₀ : 1 ≤ s₀ ∧ s₀ ≤ k ∧ x (a s₀) ≠ y (a s₀) := Nat.find_spec hex
  have hmin : ∀ s, 1 ≤ s → s < s₀ → x (a s) = y (a s) := by
    intro s h1 h2
    by_contra hc
    exact Nat.find_min hex h2 ⟨h1, by omega, hc⟩
  have hys : ∀ i, 1 ≤ i → i < s₀ → y (a i) = v := fun i h1 h2 => by
    rw [← hmin i h1 h2, hxa i h1 (by omega)]
  unfold stageII
  rw [Fintype.sum_eq_single (⟨s₀, by omega⟩ : Fin (k + 1))]
  · simp only
    rw [ite_eq_left hs₀.1]
    refine Eq.trans (sum_congr rfl fun Dt _ => ?_)
      (stageII_block ha hinj hxv hR hys hyneg hs₀.1 hs₀.2.1 h)
    rw [ite_eq_right hs₀.2.2]
  · intro s hs
    have hs' : s.val ≠ s₀ := fun he => hs (Fin.ext he)
    by_cases h1 : 1 ≤ s.val
    · rw [ite_eq_left h1]
      refine sum_eq_zero fun Dt hDt => ?_
      rcases lt_or_gt_of_ne hs' with hlt | hgt
      · rw [ite_eq_left (hmin s h1 hlt)]
      · by_cases hxs : x (a s.val) = y (a s.val)
        · rw [ite_eq_left hxs]
        rw [ite_eq_right hxs]
        by_cases hag : assign x (insertCert k x Dt (s.val - 1) R)
            = assign y (insertCert k x Dt (s.val - 1) R)
        · exfalso
          have hD := (mem_filter.mp hDt).2
          have hsk : s.val ≤ k := by omega
          have hshown := a_mem_shown (R := R) ha hinj (by omega) hD.prefixValid
            (z := x) (fun i h1 h2 => by rw [hxa i h1 (by omega), hxa 1 le_rfl (by omega)])
            s₀ hs₀.1 (by omega)
          have hS : insertCert k x Dt (s.val - 1) R (a s₀) = keyLabel Dt s₀ :=
            insertCert_apply_a ha hinj (by omega) hs₀.1 (by omega)
          obtain ⟨κ, hκ, -⟩ := keyLabel_of_prefixValid hD.prefixValid hs₀.1 (by omega)
            (by omega)
          rw [hκ] at hS
          have := congrFun hag (a s₀)
          rw [assign_of_mem_shown hshown, assign_of_eq_some hS] at this
          split_ifs at this with hy'
          · exact hs₀.2.2 (Option.some.inj (Option.some.inj this))
          · exact absurd this (by simp)
        · rw [ite_eq_right hag]
    · rw [ite_eq_right h1]

include ha hinj hxv hyneg hR in
/-- **One consistent vertex contributes `q`**: the stage-I and stage-II terms of `R` sum to
`1`. -/
theorem stageI_add_stageII (hk : 2 ≤ k) : stageI x y R + stageII x y a R = 1 := by
  by_cases h : assign x R = assign y R
  · rw [stageI_agree h, stageII_agree ha hinj hxv hyneg hR hk h, zero_add]
  · rw [stageI_disagree h, stageII_disagree ha hR h, add_zero]

end Stages

end QuantumQueryProblems.KDistinctness.Upper
