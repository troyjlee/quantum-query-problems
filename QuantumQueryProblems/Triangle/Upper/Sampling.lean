import QuantumQueryProblems.Triangle.Upper.Candidates

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The sampling bound

CLM, Lemma A.1, proved here without replacement by a finite count. Fix a vertex set `B`. Take the
sample `X` uniform among the `s`-subsets of the `n` vertices and `w` independently uniform. For a
pair with common-neighbour set `T` of size `t`, the favourable choices `(X, w)` (with `w ∈ T` and
`X ∩ T = ∅`) number `t · C(n − t, s)`. The map `(X, w) ↦ X ∪ {w}` injects them into the
`(s + 1)`-subsets (`card_mul_choose_le`: its inverse recovers `w` as the unique element of `T`), so
for `1 ≤ s` the probability is at most `C(n, s + 1) / (n C(n, s)) = (n − s)/(n (s + 1))`. Summing
over the at most `|B|²/2` pairs of `B` gives `E_{X,w} |Δ_G(X, B, w)| ≤ |B|²/s`
(`sum_card_candPairs_le`, in counting form).
-/

namespace QuantumQueryProblems.Triangle.Upper

open QuantumQueryComplexity Finset Lower

/-- **The injection count**: for `T ⊆ U`, `|T| · C(|U| − |T|, s) ≤ C(|U|, s + 1)`. -/
theorem card_mul_choose_le {α : Type} [DecidableEq α] (U T : Finset α) (hTU : T ⊆ U) (s : ℕ) :
    #T * (#U - #T).choose s ≤ (#U).choose (s + 1) := by
  have H : #(((U \ T).powersetCard s) ×ˢ T) ≤ #(U.powersetCard (s + 1)) := by
    apply Finset.card_le_card_of_injOn (fun p : Finset α × α => insert p.2 p.1)
    · rintro ⟨X, w⟩ hp
      obtain ⟨hX, hw⟩ := Finset.mem_product.mp hp
      obtain ⟨hsub, hsize⟩ := Finset.mem_powersetCard.mp hX
      have hn : w ∉ X := fun hm => (Finset.mem_sdiff.mp (hsub hm)).2 hw
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, by simpa [hn] using hsize⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hTU hw
      · exact (Finset.mem_sdiff.mp (hsub hv)).1
    · rintro ⟨X, w⟩ hp ⟨Y, v⟩ hq h
      change insert w X = insert v Y at h
      obtain ⟨hX, hw⟩ := Finset.mem_product.mp hp
      obtain ⟨hY, _⟩ := Finset.mem_product.mp hq
      have hwX : w ∉ X :=
        fun hm => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hX).1 hm)).2 hw
      have hwY : w ∉ Y :=
        fun hm => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hY).1 hm)).2 hw
      have hw' : w ∈ insert v Y := h ▸ Finset.mem_insert_self w X
      obtain rfl : w = v := (Finset.mem_insert.mp hw').resolve_right hwY
      have he := congrArg (fun Z : Finset α => Z.erase w) h
      have hXY : X = Y := by simpa [hwX, hwY] using he
      exact Prod.ext hXY rfl
  simpa [Finset.card_powersetCard, Finset.card_sdiff_of_subset hTU, Nat.mul_comm] using H

/-- **The mean number of residual candidates** (CLM, Lemma A.1): summed over the `s`-subsets `X`
of the `n` vertices and over the vertices `w`, the candidates in a fixed `B` number at most
`C(n, s) · n · |B|²/s`. -/
theorem sum_card_candPairs_le {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) {s : ℕ}
    (hs : 1 ≤ s) :
    (∑ X ∈ (univ : Finset (Fin n)).powersetCard s, ∑ w : Fin n, (#(candPairs G X B w) : ℝ))
      ≤ (n.choose s : ℝ) * n * (#B : ℝ) ^ 2 / s := by
  classical
  set P := (univ : Finset (Fin n)).powersetCard s with hP
  -- each candidate set is bounded by a sum of indicators over `B.sym2`
  have hcard : ∀ X w, #(candPairs G X B w) ≤
      ∑ e ∈ B.sym2, if (IsCommonNbr G w e ∧ ∀ z ∈ X, ¬ IsCommonNbr G z e) then 1 else 0 := by
    intro X w
    rw [← Finset.card_filter]
    apply Finset.card_le_card
    intro e he
    unfold candPairs at he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1, he.2.2⟩
  -- for a fixed pair, the favourable `(X, w)` number at most `C(n, s + 1)`
  have hinner : ∀ e : Sym2 (Fin n), (∑ X ∈ P, ∑ w : Fin n,
      if (IsCommonNbr G w e ∧ ∀ z ∈ X, ¬ IsCommonNbr G z e) then 1 else 0) ≤ n.choose (s + 1) := by
    intro e
    set T := (univ : Finset (Fin n)).filter (fun z => IsCommonNbr G z e) with hT
    have h1 : (∑ X ∈ P, ∑ w : Fin n,
        if (IsCommonNbr G w e ∧ ∀ z ∈ X, ¬ IsCommonNbr G z e) then 1 else 0)
        = #((P ×ˢ (univ : Finset (Fin n))).filter
            (fun p => IsCommonNbr G p.2 e ∧ ∀ z ∈ p.1, ¬ IsCommonNbr G z e)) := by
      rw [Finset.card_filter, Finset.sum_product]
    have h2 : (P ×ˢ (univ : Finset (Fin n))).filter
            (fun p => IsCommonNbr G p.2 e ∧ ∀ z ∈ p.1, ¬ IsCommonNbr G z e)
          ⊆ ((univ \ T).powersetCard s) ×ˢ T := by
      rintro ⟨X, w⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, hP, Finset.mem_powersetCard,
        Finset.mem_univ, and_true, hT, Finset.subset_univ, true_and] at hp ⊢
      refine ⟨⟨?_, hp.1⟩, hp.2.1⟩
      intro z hz
      simpa [hT] using hp.2.2 z hz
    have h3 := card_mul_choose_le (univ : Finset (Fin n)) T (subset_univ T) s
    rw [h1]
    calc _ ≤ #(((univ \ T).powersetCard s) ×ˢ T) := card_le_card h2
      _ = #T * (#(univ : Finset (Fin n)) - #T).choose s := by
          rw [card_product, card_powersetCard, card_sdiff_of_subset (subset_univ T), mul_comm]
      _ ≤ _ := by simpa using h3
  have hN : ∑ X ∈ P, ∑ w : Fin n, #(candPairs G X B w) ≤ #B.sym2 * n.choose (s + 1) := by
    calc _ ≤ ∑ X ∈ P, ∑ w : Fin n, ∑ e ∈ B.sym2,
          (if (IsCommonNbr G w e ∧ ∀ z ∈ X, ¬ IsCommonNbr G z e) then 1 else 0) :=
          sum_le_sum fun X _ => sum_le_sum fun w _ => hcard X w
      _ = ∑ e ∈ B.sym2, ∑ X ∈ P, ∑ w : Fin n,
          (if (IsCommonNbr G w e ∧ ∀ z ∈ X, ¬ IsCommonNbr G z e) then 1 else 0) := by
          rw [Finset.sum_congr rfl fun X _ => Finset.sum_comm, Finset.sum_comm]
      _ ≤ ∑ _e ∈ B.sym2, n.choose (s + 1) := sum_le_sum fun e _ => hinner e
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hsym : #B.sym2 ≤ #B * #B := by
    rw [sym2_eq_image]
    exact card_image_le.trans (card_product B B).le
  have hchoose : n.choose (s + 1) * s ≤ n.choose s * n := by
    calc n.choose (s + 1) * s ≤ n.choose (s + 1) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = n.choose s * (n - s) := Nat.choose_succ_right_eq n s
      _ ≤ n.choose s * n := Nat.mul_le_mul_left _ (Nat.sub_le n s)
  have hNat : (∑ X ∈ P, ∑ w : Fin n, #(candPairs G X B w)) * s ≤ n.choose s * n * #B ^ 2 := by
    calc (∑ X ∈ P, ∑ w : Fin n, #(candPairs G X B w)) * s
        ≤ #B.sym2 * n.choose (s + 1) * s := Nat.mul_le_mul_right _ hN
      _ ≤ (#B * #B) * n.choose (s + 1) * s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsym)
      _ = (#B * #B) * (n.choose (s + 1) * s) := by ring
      _ ≤ (#B * #B) * (n.choose s * n) := Nat.mul_le_mul_left _ hchoose
      _ = n.choose s * n * #B ^ 2 := by ring
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [le_div_iff₀ hs']
  exact_mod_cast hNat

end QuantumQueryProblems.Triangle.Upper
