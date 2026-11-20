import QuantumQueryProblems.KDistinctness.Upper.Certificate

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the normalization `q`

`qNorm n k r = 1/#{R ∈ V_1 avoiding {0, …, k − 1}}` (`Construction.lean`).

* `card_consistent`: for a positive `KBounded k` input `x`, the number of `R ∈ V_1` consistent
  with `x` (no element of `M(x)` loaded) is that number. A permutation of the indices taking
  `M(x)` onto `{0, …, k − 1}` relabels one family onto the other.
* `card_avoid_pos`: the number is positive when `r + k ≤ n` (`r = totalSize k r`): load the parts
  one after another into the indices `k, k + 1, …, k + r − 1`.
* `card_consistent_mul_qNorm`: hence `#{R consistent with x} · q = 1`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-- The vertices of `V_1` avoiding the first `k` indices, whose number defines `qNorm`. -/
def avoidSet (n k : ℕ) (r : ℕ → ℕ) : Finset (LSet n k) :=
  univ.filter fun R => IsV1 r R ∧ ∀ t : Fin n, t.val < k → R t = none

theorem qNorm_eq (n k : ℕ) (r : ℕ → ℕ) : qNorm n k r = 1 / ((avoidSet n k r).card : ℝ) := rfl

theorem card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (univ.filter fun t : Fin n => t.val < k).card = k := by
  have : (univ.filter fun t : Fin n => t.val < k).map Fin.valEmbedding = range k := by
    ext m
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← card_map, this, card_range]

/-- Relabelling a labelled set along a permutation keeps every part size. -/
theorem partSize_comp (S : LSet n k) (π : Equiv.Perm (Fin n)) (ℓ : Label k) :
    LSet.partSize (fun t => S (π.symm t)) ℓ = S.partSize ℓ := by
  unfold LSet.partSize
  refine card_bij (fun t _ => π.symm t) (fun t ht => ?_) (fun t₁ _ t₂ _ h => π.symm.injective h)
    (fun u hu => ⟨π u, ?_, by simp⟩)
  · simpa using ht
  · simpa using hu

/-- **The number of consistent vertices** does not depend on the positive input. -/
theorem card_consistent (hk : 1 ≤ k) {x : Fin n → σ} (hx : KBounded k x)
    (hxp : kdFun k x = true) (r : ℕ → ℕ) :
    (univ.filter (Consistent k r x)).card = (avoidSet n k r).card := by
  obtain ⟨v, a, hcx, ha, hinj, hxv⟩ := exists_certSeq hk hx hxp
  have hcard : (cert k x).card = k := by
    have : cert k x = (Icc 1 k).image a := by
      ext t
      rw [hcx, hxv, mem_image]
      simp only [mem_Icc]
      constructor
      · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨i, h1, h2, rfl⟩
    rw [this, card_image_of_injOn (fun i hi j hj he => by
      simp only [coe_Icc, Set.mem_Icc] at hi hj
      exact hinj i j hi.1 hi.2 hj.1 hj.2 he), Nat.card_Icc]
    omega
  have hkn : k ≤ n := by
    have := card_le_univ (cert k x)
    rw [hcard, Fintype.card_fin] at this
    exact this
  have hc1 : Fintype.card {t : Fin n // t ∈ cert k x} = Fintype.card {t : Fin n // t.val < k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_val_lt hkn, filter_mem_eq_inter,
      univ_inter, hcard]
  have hc2 : Fintype.card {t : Fin n // ¬ t ∈ cert k x}
      = Fintype.card {t : Fin n // ¬ t.val < k} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc1]
  let π : Equiv.Perm (Fin n) :=
    Equiv.subtypeCongr (Fintype.equivOfCardEq hc1) (Fintype.equivOfCardEq hc2)
  have hπ : ∀ t, (π t).val < k ↔ t ∈ cert k x := by
    intro t
    by_cases ht : t ∈ cert k x
    · simp only [ht, iff_true]
      have : π t = ((Fintype.equivOfCardEq hc1) ⟨t, ht⟩).1 := by
        simp [π, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos ht]
      rw [this]
      exact ((Fintype.equivOfCardEq hc1) ⟨t, ht⟩).2
    · simp only [ht, iff_false]
      have : π t = ((Fintype.equivOfCardEq hc2) ⟨t, ht⟩).1 := by
        simp [π, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg ht]
      rw [this]
      exact ((Fintype.equivOfCardEq hc2) ⟨t, ht⟩).2
  refine card_bij (fun R _ => fun t => R (π.symm t)) (fun R hR => ?_)
    (fun R₁ _ R₂ _ h => ?_) (fun R' hR' => ⟨fun u => R' (π u), ?_, ?_⟩)
  · obtain ⟨hV, hav⟩ := (mem_filter.mp hR).2
    refine mem_filter.mpr ⟨mem_univ _, fun ℓ => by rw [partSize_comp]; exact hV ℓ, fun t ht => ?_⟩
    exact hav _ ((hπ _).mp (by simpa using ht))
  · funext u
    have := congrFun h (π u)
    simpa using this
  · obtain ⟨hV, hav⟩ := (mem_filter.mp hR').2
    refine mem_filter.mpr ⟨mem_univ _, fun ℓ => ?_, fun t ht => hav _ ((hπ t).mpr ht)⟩
    have := partSize_comp (fun u => R' (π u)) π ℓ
    simp only [Equiv.apply_symm_apply] at this
    rw [← this]
    exact hV ℓ
  · funext t
    simp

/-- **Positivity**: when `r + k ≤ n`, some vertex of `V_1` avoids the first `k` indices. -/
theorem card_avoid_pos (r : ℕ → ℕ) (hr : totalSize k r + k ≤ n) : 0 < (avoidSet n k r).card := by
  set N := totalSize k r
  let T := Σ ℓ : Label k, Fin (r ℓ.level)
  have hT : Fintype.card T = N := by
    simp only [T, Fintype.card_sigma, Fintype.card_fin]
    rfl
  let e : T ≃ Fin N := Fintype.equivOfCardEq (by rw [hT, Fintype.card_fin])
  let R0 : LSet n k := fun t =>
    if h : k ≤ t.val ∧ t.val - k < N then some (e.symm ⟨t.val - k, h.2⟩).1 else none
  apply card_pos.mpr
  refine ⟨R0, mem_filter.mpr ⟨mem_univ _, fun ℓ => ?_, fun t ht => ?_⟩⟩
  · unfold LSet.partSize
    have hfib : (univ.filter fun p : T => p.1 = ℓ).card = r ℓ.level := by
      have : univ.filter (fun p : T => p.1 = ℓ)
          = (univ : Finset (Fin (r ℓ.level))).map ⟨Sigma.mk ℓ, sigma_mk_injective⟩ := by
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro rfl; exact ⟨p.2, rfl⟩
        · rintro ⟨i, rfl⟩; rfl
      rw [this, card_map, card_univ, Fintype.card_fin]
    rw [← hfib]
    symm
    refine card_bij (fun p _ => (⟨k + (e p).val, by have := (e p).2; omega⟩ : Fin n))
      (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_) (fun t ht => ?_)
    · have hp' : p.1 = ℓ := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hc : k ≤ k + (e p).val ∧ k + (e p).val - k < N := ⟨by omega, by have := (e p).2; omega⟩
      simp only [R0, dite_eq_left hc]
      rw [← hp']
      congr
      rw [show (⟨k + (e p).val - k, hc.2⟩ : Fin N) = e p from Fin.ext (by simp)]
      simp
    · have : (e p₁).val = (e p₂).val := by
        have := congrArg Fin.val h
        simp only at this
        omega
      exact e.injective (Fin.ext this)
    · have ht' := (mem_filter.mp ht).2
      simp only [R0] at ht'
      split_ifs at ht' with hc
      · refine ⟨e.symm ⟨t.val - k, hc.2⟩, mem_filter.mpr ⟨mem_univ _, Option.some.inj ht'⟩, ?_⟩
        apply Fin.ext
        simp only [Equiv.apply_symm_apply]
        omega
  · simp only [R0]
    rw [dite_eq_right (by omega)]

/-- **The normalization**: the consistent vertices of a positive `KBounded k` input, each
weighted by `q`, add up to `1`. -/
theorem card_consistent_mul_qNorm (hk : 1 ≤ k) {x : Fin n → σ} (hx : KBounded k x)
    (hxp : kdFun k x = true) (r : ℕ → ℕ) (hr : totalSize k r + k ≤ n) :
    ((univ.filter (Consistent k r x)).card : ℝ) * qNorm n k r = 1 := by
  rw [card_consistent hk hx hxp r, qNorm_eq]
  have := card_avoid_pos (n := n) r hr
  field_simp

end QuantumQueryProblems.KDistinctness.Upper
