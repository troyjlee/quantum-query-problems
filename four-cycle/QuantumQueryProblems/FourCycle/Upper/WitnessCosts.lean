import QuantumQueryProblems.FourCycle.Upper.Dual
import Mathlib.Algebra.Order.Chebyshev

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The witness sizes

*A log-free quantum query upper bound for four-cycle detection*, "Reading the first
neighborhood", "Checking a second vertex" and "Summing over vertices". Write `d = |S|` for the
degree of the scanned vertex `v` and `t ≥ 1` for the weight parameter.

* **Positive row**: each zero costs `1/N`, and the ones together cost
  `∑_{k<d} 1/h(k) = 1 − t/(t + d) ≤ 1`, since `1/h(k) = t(1/(t+k) − 1/(t+k+1))`; at most `2`.
* **Positive continuation**: at most `d` zeros of cost `1/max(1, d)` and two ones of cost `1`;
  at most `3`. So every positive witness has squared norm at most `5` (`posCost_le`).
* **Negative row**: zeros cost at most `h(d)` (`h` is increasing) and ones cost `N`; at most
  `N h(d) + N d`.
* **Negative continuation**: at most one present edge, so at most `2d` (`0` when `d = 0`); the
  `N − 1` continuations of `v` cost at most `2Nd`.

Summing, `∑_e ‖a_{G,e}‖² ≤ ∑_v (N h(d_v) + 3N d_v)` (`negCost_le`). With `h(d) ≤ 4(t + d²/t)`
(`hW_le`), `t = D`, `∑_v d_v² ≤ N D²` and Cauchy–Schwarz `∑_v d_v ≤ N D`, this is at most `11N²D`
(`negCost_le_rms`).
-/

namespace QuantumQueryProblems.FourCycle.Upper

open QuantumQueryComplexity Finset Lower

variable {N : ℕ}

private lemma onesIn_prefixOf (r : Fin N → Bool) (w : Fin N) :
    onesIn (prefixOf r w) = onesBefore r w := by
  unfold onesIn onesBefore
  refine congrArg card (filter_congr fun w' _ => ?_)
  simp only [prefixOf]
  split_ifs with h <;> simp [h]

private lemma onesBefore_lt_of_lt {r : Fin N → Bool} {w₁ w₂ : Fin N} (h₁ : r w₁ = true)
    (h : idxRank w₁ < idxRank w₂) : onesBefore r w₁ < onesBefore r w₂ := by
  unfold onesBefore
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨w₁, by simp [h, h₁], by simp⟩
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.1.trans h, hx.2⟩

private lemma onesBefore_injOn (r : Fin N → Bool) :
    Set.InjOn (onesBefore r) {w | r w = true} := by
  intro w₁ h₁ w₂ h₂ he
  rcases lt_trichotomy (idxRank w₁) (idxRank w₂) with h | h | h
  · exact absurd he (onesBefore_lt_of_lt h₁ h).ne
  · exact idxRank_inj h
  · exact absurd he (onesBefore_lt_of_lt h₂ h).ne'

private lemma onesBefore_le (r : Fin N → Bool) (w : Fin N) :
    onesBefore r w ≤ #(univ.filter fun w' => r w' = true) := by
  unfold onesBefore
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact hx.2

private lemma onesBefore_lt (r : Fin N → Bool) {w : Fin N} (hw : r w = true) :
    onesBefore r w < #(univ.filter fun w' => r w' = true) := by
  unfold onesBefore
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨w, by simp [hw], by simp⟩
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.2

private lemma hW_nonneg {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 ≤ hW t k := by
  unfold hW; positivity

private lemma hW_mono {t : ℝ} (ht : 0 < t) {k l : ℕ} (h : k ≤ l) : hW t k ≤ hW t l := by
  unfold hW
  have hkl : (k : ℝ) ≤ l := by exact_mod_cast h
  gcongr

/-- `h(k) ≤ 4(t + k²/t)` for `t ≥ 1`. -/
theorem hW_le {t : ℝ} (ht : 1 ≤ t) (k : ℕ) : hW t k ≤ 4 * (t + (k : ℝ) ^ 2 / t) := by
  have ht0 : 0 < t := by linarith
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  unfold hW
  rw [div_le_iff₀ ht0]
  have h4 : 4 * (t + (k : ℝ) ^ 2 / t) * t = 4 * t ^ 2 + 4 * (k : ℝ) ^ 2 := by
    field_simp
  rw [h4]
  nlinarith [sq_nonneg (t - (k : ℝ))]

private lemma sum_hW_inv (t : ℝ) (ht : 0 < t) (d : ℕ) :
    ∑ k ∈ range d, 1 / hW t k = 1 - t / (t + d) := by
  induction d with
  | zero => simp [ht.ne']
  | succ d ih =>
    rw [sum_range_succ, ih]
    unfold hW
    push_cast
    have h1 : 0 < t + d := by positivity
    have h2 : 0 < t + d + 1 := by positivity
    field_simp
    ring

private lemma sum_inl_collapse (π : Fin N → Fin N → (Fin N → Option Bool))
    (f : Fin N → Fin N → (Fin N → Option Bool) → ℝ) :
    ∑ x : Fin N × Fin N × (Fin N → Option Bool),
      (if x.2.2 = π x.1 x.2.1 then f x.1 x.2.1 x.2.2 else 0)
      = ∑ v, ∑ w, f v w (π v w) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  simp

private lemma sum_inr_collapse (σ : Fin N → Finset (Fin N))
    (π : Fin N → Finset (Fin N) → Fin N → Fin N → (Fin N → Option Bool))
    (f : Fin N → Finset (Fin N) → Fin N → Fin N → (Fin N → Option Bool) → ℝ) :
    ∑ x : Fin N × Finset (Fin N) × Fin N × Fin N × (Fin N → Option Bool),
      (if x.2.1 = σ x.1 ∧ x.2.2.2.2 = π x.1 x.2.1 x.2.2.1 x.2.2.2.1
        then f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 else 0)
      = ∑ v, ∑ u, ∑ w, f v (σ v) u w (π v (σ v) u w) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single (σ v)]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    simp
  · intro S _ hS
    exact sum_eq_zero fun x _ => by simp [hS]
  · simp

private lemma sum_negPay_inl (t : ℝ) (G : SimpleGraph (Fin N)) :
    ∑ x : Fin N × Fin N × (Fin N → Option Bool), negPay t G (Sum.inl x)
      = ∑ v, ∑ w, (if rowOf G v w = true then (N : ℝ)
          else hW t (onesBefore (rowOf G v) w)) := by
  refine Eq.trans ?_ (sum_inl_collapse (fun v w => prefixOf (rowOf G v) w)
    (fun v w _ => if rowOf G v w = true then (N : ℝ) else hW t (onesBefore (rowOf G v) w)))
  refine sum_congr rfl fun ⟨v, w, p⟩ _ => ?_
  by_cases h : p = prefixOf (rowOf G v) w
  · subst h
    simp only [negPay, NegVisits, weight, Node.edge, onesIn_prefixOf]
    split_ifs <;> simp_all [rowOf]
  · simp [negPay, NegVisits, h]

private lemma sum_negPay_inr (t : ℝ) (G : SimpleGraph (Fin N)) :
    ∑ x : Fin N × Finset (Fin N) × Fin N × Fin N × (Fin N → Option Bool), negPay t G (Sum.inr x)
      = ∑ v, ∑ u, ∑ w, (if u ≠ v ∧ w ∈ (nbrs G v).erase u ∧
          onesBefore (maskRow G (nbrs G v) u) w < 2 then
          (if rowOf G u w = true then max 1 (#(nbrs G v) : ℝ) else 1) else 0) := by
  refine Eq.trans ?_ (sum_inr_collapse (fun v => nbrs G v)
    (fun _ S u w => prefixOf (maskRow G S u) w)
    (fun v S u w _ => if u ≠ v ∧ w ∈ S.erase u ∧ onesBefore (maskRow G S u) w < 2 then
          (if rowOf G u w = true then max 1 (#S : ℝ) else 1) else 0))
  refine sum_congr rfl fun ⟨v, S, u, w, p⟩ _ => ?_
  by_cases hS : S = nbrs G v
  · by_cases h : p = prefixOf (maskRow G S u) w
    · subst hS h
      simp only [negPay, NegVisits, weight, Node.edge]
      split_ifs <;> simp_all [rowOf]
    · simp [negPay, NegVisits, h]
  · simp [negPay, NegVisits, hS]

private lemma row_neg_le {t : ℝ} (ht : 0 < t) (G : SimpleGraph (Fin N)) (v : Fin N) :
    ∑ w, (if rowOf G v w = true then (N : ℝ) else hW t (onesBefore (rowOf G v) w))
      ≤ N * hW t #(nbrs G v) + N * #(nbrs G v) := by
  have hb : ∀ w, (if rowOf G v w = true then (N : ℝ) else hW t (onesBefore (rowOf G v) w))
      ≤ (N : ℝ) * (if rowOf G v w = true then 1 else 0) + hW t #(nbrs G v) := by
    intro w
    have h0 := hW_nonneg ht #(nbrs G v)
    by_cases hr : rowOf G v w = true
    · simp [hr, h0]
    · have h2 : hW t (onesBefore (rowOf G v) w) ≤ hW t #(nbrs G v) :=
        hW_mono ht (onesBefore_le (rowOf G v) w)
      simpa [hr] using h2
  calc _ ≤ ∑ w, ((N : ℝ) * (if rowOf G v w = true then 1 else 0) + hW t #(nbrs G v)) :=
        sum_le_sum fun w _ => hb w
    _ = N * hW t #(nbrs G v) + N * #(nbrs G v) := by
        rw [sum_add_distrib, ← mul_sum]
        simp [nbrs]
        ring

private lemma cont_neg_le {G : SimpleGraph (Fin N)} (hG : ¬ HasFourCycle G) (v u : Fin N) :
    ∑ w, (if u ≠ v ∧ w ∈ (nbrs G v).erase u ∧
          onesBefore (maskRow G (nbrs G v) u) w < 2 then
          (if rowOf G u w = true then max 1 (#(nbrs G v) : ℝ) else 1) else 0)
      ≤ 2 * #(nbrs G v) := by
  by_cases huv : u = v
  · simp [huv]
  set S := nbrs G v
  have hd : (0 : ℝ) ≤ #S := by positivity
  have hb : ∀ w, (if u ≠ v ∧ w ∈ S.erase u ∧ onesBefore (maskRow G S u) w < 2 then
          (if rowOf G u w = true then max 1 (#S : ℝ) else 1) else 0)
      ≤ (if w ∈ S then 1 else 0) + (#S : ℝ) * (if w ∈ S ∩ nbrs G u then 1 else 0) := by
    intro w
    by_cases h : u ≠ v ∧ w ∈ S.erase u ∧ onesBefore (maskRow G S u) w < 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      have hwS : w ∈ S := (mem_erase.mp h.2.1).2
      by_cases hr : rowOf G u w = true
      · have hwu : w ∈ S ∩ nbrs G u := mem_inter.mpr ⟨hwS, by simp [nbrs, hr]⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr), ite_eq_left_of_eq_true _ _ (eq_true hwS),
          ite_eq_left_of_eq_true _ _ (eq_true hwu), mul_one]
        exact max_le (by linarith) (by linarith)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), ite_eq_left_of_eq_true _ _ (eq_true hwS)]
        have : 0 ≤ (#S : ℝ) * (if w ∈ S ∩ nbrs G u then 1 else 0) := by positivity
        linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      positivity
  calc _ ≤ ∑ w, ((if w ∈ S then (1 : ℝ) else 0)
          + (#S : ℝ) * (if w ∈ S ∩ nbrs G u then 1 else 0)) :=
        sum_le_sum fun w _ => hb w
    _ = #S + #S * #(S ∩ nbrs G u) := by
        rw [sum_add_distrib, ← mul_sum, Fintype.sum_ite_mem, Fintype.sum_ite_mem]
        simp
    _ ≤ 2 * #S := by
        have h1 : (#(S ∩ nbrs G u) : ℝ) ≤ 1 := by exact_mod_cast card_inter_nbrs_le_one hG huv
        nlinarith

/-- **The negative witness size**, vertex by vertex: at most `N h(d_v) + 3N d_v` for each `v`. -/
theorem negCost_le {t : ℝ} (ht : 1 ≤ t) {G : SimpleGraph (Fin N)} (hG : ¬ HasFourCycle G) :
    ∑ e, ∑ q, negCoef t G e q * negCoef t G e q
      ≤ ∑ v, ((N : ℝ) * hW t #(nbrs G v) + 3 * N * #(nbrs G v)) := by
  have ht0 : 0 < t := by linarith
  rw [sum_negCoef_sq ht0, Fintype.sum_sum_type, sum_negPay_inl, sum_negPay_inr,
    ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have h1 := row_neg_le ht0 G v
  have h2 := sum_le_sum (s := univ) fun u _ => cont_neg_le hG v u
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

/-- **The negative witness size under the moment bound**: with `t = D ≥ 1` and
`∑_v d_v² ≤ N D²`, at most `11N²D`. -/
theorem negCost_le_rms {D : ℝ} (hD : 1 ≤ D) {G : SimpleGraph (Fin N)} (hG : ¬ HasFourCycle G)
    (hdeg : ∑ v, (#(nbrs G v) : ℝ) ^ 2 ≤ N * D ^ 2) :
    ∑ e, ∑ q, negCoef D G e q * negCoef D G e q ≤ 11 * (N : ℝ) ^ 2 * D := by
  have hD0 : 0 < D := by linarith
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  refine (negCost_le hD hG).trans ?_
  have hpt : ∀ v, (N : ℝ) * hW D #(nbrs G v) + 3 * N * #(nbrs G v)
      ≤ 4 * N * D + 4 * N * ((#(nbrs G v) : ℝ) ^ 2 / D) + 3 * N * #(nbrs G v) := by
    intro v
    have := mul_le_mul_of_nonneg_left (hW_le hD #(nbrs G v)) hN
    linarith
  have hsq : ∑ v, (#(nbrs G v) : ℝ) ^ 2 / D ≤ N * D := by
    rw [← sum_div, div_le_iff₀ hD0]
    nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N)))
    (f := fun v => (#(nbrs G v) : ℝ))
  rw [card_univ, Fintype.card_fin] at hcs
  have hs0 : 0 ≤ ∑ v, (#(nbrs G v) : ℝ) := by positivity
  have hs : ∑ v, (#(nbrs G v) : ℝ) ≤ N * D := by
    have h2 : (∑ v, (#(nbrs G v) : ℝ)) ^ 2 ≤ (N * D) ^ 2 := by
      calc _ ≤ (N : ℝ) * ∑ v, (#(nbrs G v) : ℝ) ^ 2 := hcs
        _ ≤ N * (N * D ^ 2) := mul_le_mul_of_nonneg_left hdeg hN
        _ = (N * D) ^ 2 := by ring
    nlinarith [mul_nonneg hN hD0.le]
  calc _ ≤ ∑ v, (4 * N * D + 4 * N * ((#(nbrs G v) : ℝ) ^ 2 / D) + 3 * N * #(nbrs G v)) :=
        sum_le_sum fun v _ => hpt v
    _ = N * (4 * N * D) + 4 * N * ∑ v, (#(nbrs G v) : ℝ) ^ 2 / D
          + 3 * N * ∑ v, (#(nbrs G v) : ℝ) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ 11 * (N : ℝ) ^ 2 * D := by
        have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * N)
        have h2 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 3 * N)
        nlinarith

private lemma sum_posPay_inl (t : ℝ) (H : SimpleGraph (Fin N)) (v₀ u₀ : Fin N) :
    ∑ x : Fin N × Fin N × (Fin N → Option Bool), posPay t H v₀ u₀ (Sum.inl x)
      = ∑ w, (if rowOf H v₀ w = true then 1 / hW t (onesBefore (rowOf H v₀) w)
          else 1 / (N : ℝ)) := by
  refine Eq.trans ?_ ((sum_inl_collapse (fun v w => prefixOf (rowOf H v) w)
    (fun v w _ => if v = v₀ then (if rowOf H v w = true then
      1 / hW t (onesBefore (rowOf H v) w) else 1 / (N : ℝ)) else 0)).trans ?_)
  · refine sum_congr rfl fun ⟨v, w, p⟩ _ => ?_
    by_cases h : p = prefixOf (rowOf H v) w
    · subst h
      simp only [posPay, PosVisits, weight, Node.edge, onesIn_prefixOf]
      split_ifs <;> simp_all [rowOf]
    · simp [posPay, PosVisits, h]
  · rw [sum_eq_single v₀]
    · simp
    · intro v _ hv
      simp [hv]
    · simp

private lemma sum_posPay_inr (t : ℝ) (H : SimpleGraph (Fin N)) (v₀ u₀ : Fin N) :
    ∑ x : Fin N × Finset (Fin N) × Fin N × Fin N × (Fin N → Option Bool),
        posPay t H v₀ u₀ (Sum.inr x)
      = ∑ w, (if w ∈ (nbrs H v₀).erase u₀ ∧
          onesBefore (maskRow H (nbrs H v₀) u₀) w < 2 then
          (if rowOf H u₀ w = true then 1 else 1 / max 1 (#(nbrs H v₀) : ℝ)) else 0) := by
  refine Eq.trans ?_ ((sum_inr_collapse (fun v => nbrs H v)
    (fun _ S u w => prefixOf (maskRow H S u) w)
    (fun v S u w _ => if v = v₀ ∧ u = u₀ ∧ w ∈ S.erase u ∧ onesBefore (maskRow H S u) w < 2
      then (if rowOf H u w = true then 1 else 1 / max 1 (#S : ℝ)) else 0)).trans ?_)
  · refine sum_congr rfl fun ⟨v, S, u, w, p⟩ _ => ?_
    by_cases hS : S = nbrs H v
    · by_cases h : p = prefixOf (maskRow H S u) w
      · by_cases hv : v = v₀
        · by_cases hu : u = u₀
          · subst hS h hv hu
            simp only [posPay, PosVisits, weight, Node.edge]
            split_ifs <;> simp_all [rowOf]
          · simp [posPay, PosVisits, hu]
        · simp [posPay, PosVisits, hv]
      · simp [posPay, PosVisits, h]
    · simp [posPay, PosVisits, hS]
  · rw [sum_eq_single v₀]
    · rw [sum_eq_single u₀]
      · simp
      · intro u _ hu
        simp [hu]
      · simp
    · intro v _ hv
      simp [hv]
    · simp

private lemma row_pos_le {t : ℝ} (ht : 0 < t) (H : SimpleGraph (Fin N)) (v : Fin N) :
    ∑ w, (if rowOf H v w = true then 1 / hW t (onesBefore (rowOf H v) w)
      else 1 / (N : ℝ)) ≤ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos v
  set r := rowOf H v
  have hb : ∀ w, (if r w = true then 1 / hW t (onesBefore r w) else 1 / (N : ℝ))
      ≤ 1 / (N : ℝ) + (if r w = true then 1 / hW t (onesBefore r w) else 0) := by
    intro w
    by_cases hr : r w = true
    · simp [hr]
    · simp [hr]
  set R := univ.filter fun w => r w = true
  have hones : ∑ w, (if r w = true then 1 / hW t (onesBefore r w) else 0) ≤ 1 := by
    rw [← sum_filter, ← sum_image (f := fun k => 1 / hW t k) (s := R)
      ((onesBefore_injOn r).mono fun w hw => by simpa [R] using hw)]
    calc ∑ k ∈ R.image (onesBefore r), 1 / hW t k ≤ ∑ k ∈ range #R, 1 / hW t k := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_
          · intro k hk
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hk
            exact mem_range.mpr (onesBefore_lt r (by simpa [R] using hw))
          · have := hW_nonneg ht k
            positivity
      _ = 1 - t / (t + #R) := sum_hW_inv t ht _
      _ ≤ 1 := by
          have : 0 ≤ t / (t + #R) := by positivity
          linarith
  calc _ ≤ ∑ w, (1 / (N : ℝ) + (if r w = true then 1 / hW t (onesBefore r w) else 0)) :=
        sum_le_sum fun w _ => hb w
    _ = 1 + ∑ w, (if r w = true then 1 / hW t (onesBefore r w) else 0) := by
        rw [sum_add_distrib]
        simp [hN.ne']
    _ ≤ 2 := by linarith

private lemma cont_pos_le (H : SimpleGraph (Fin N)) (S : Finset (Fin N)) (u : Fin N) :
    ∑ w, (if w ∈ S.erase u ∧ onesBefore (maskRow H S u) w < 2 then
          (if rowOf H u w = true then 1 else 1 / max 1 (#S : ℝ)) else 0) ≤ 3 := by
  set m := maskRow H S u
  have hpos : 0 ≤ 1 / max 1 (#S : ℝ) := by positivity
  have hb : ∀ w, (if w ∈ S.erase u ∧ onesBefore m w < 2 then
          (if rowOf H u w = true then 1 else 1 / max 1 (#S : ℝ)) else 0)
      ≤ (if w ∈ S then 1 / max 1 (#S : ℝ) else 0)
        + (if m w = true ∧ onesBefore m w < 2 then 1 else 0) := by
    intro w
    by_cases h : w ∈ S.erase u ∧ onesBefore m w < 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      have hwS : w ∈ S := (mem_erase.mp h.1).2
      by_cases hr : rowOf H u w = true
      · have hm : m w = true ∧ onesBefore m w < 2 := ⟨by simp [m, maskRow, h.1, hr], h.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr), ite_eq_left_of_eq_true _ _ (eq_true hwS),
          ite_eq_left_of_eq_true _ _ (eq_true hm)]
        linarith
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), ite_eq_left_of_eq_true _ _ (eq_true hwS)]
        have : (0 : ℝ) ≤ (if m w = true ∧ onesBefore m w < 2 then 1 else 0) := by positivity
        linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      positivity
  have hcard : #(univ.filter fun w => m w = true ∧ onesBefore m w < 2) ≤ 2 := by
    calc _ ≤ #(range 2) := by
          refine card_le_card_of_injOn (onesBefore m) (fun w hw => ?_)
            ((onesBefore_injOn m).mono fun w hw => ?_)
          · simp only [coe_filter, mem_univ, true_and] at hw
            simpa using hw.2
          · simp only [coe_filter, mem_univ, true_and] at hw
            exact hw.1
      _ = 2 := card_range 2
  have hz : (#S : ℝ) * (1 / max 1 (#S : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_max_right _ _
  have hc : (#(univ.filter fun w => m w = true ∧ onesBefore m w < 2) : ℝ) ≤ 2 := by
    exact_mod_cast hcard
  calc _ ≤ ∑ w, ((if w ∈ S then 1 / max 1 (#S : ℝ) else 0)
          + (if m w = true ∧ onesBefore m w < 2 then 1 else 0)) :=
        sum_le_sum fun w _ => hb w
    _ = #S * (1 / max 1 (#S : ℝ))
          + #(univ.filter fun w => m w = true ∧ onesBefore m w < 2) := by
        rw [sum_add_distrib, Fintype.sum_ite_mem]
        simp
    _ ≤ 3 := by linarith

/-- **The positive witness size** is at most `5`, for every degree and every pair `(v, u)`: the
path reads at most two ones in the continuation. -/
theorem posCost_le {t : ℝ} (ht : 1 ≤ t) (H : SimpleGraph (Fin N)) (v u : Fin N) :
    ∑ e, ∑ q, posCoef t H v u e q * posCoef t H v u e q ≤ 5 := by
  have ht0 : 0 < t := by linarith
  rw [sum_posCoef_sq ht0, Fintype.sum_sum_type, sum_posPay_inl, sum_posPay_inr]
  have h1 := row_pos_le ht0 H v
  have h2 := cont_pos_le H (nbrs H v) u
  linarith

end QuantumQueryProblems.FourCycle.Upper
