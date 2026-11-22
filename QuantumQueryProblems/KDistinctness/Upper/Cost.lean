import QuantumQueryProblems.KDistinctness.Upper.Feasibility
import QuantumQueryProblems.KDistinctness.Upper.Chains
import QuantumQueryComplexity.LearningGraph.ArcSystem

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the cost of an input

The weights are powers of `n` (`powWeights n e f`): on stage `I.s`, `w₁ = n^{−e(s)}` and
`w₀ = n^{e(s)}`; on stage `II.s`, `w = n^{−f(s)}`. With `e(1) = 0` the stage-I.1 weight is `1`.

**Stage I** (`sum_sq_stI_le`, `sum_stIBound`). For every input `z` (positive or negative), an arc
of `R ∈ V_1` loading `j` into the part `ℓ` costs at most `q n^{−e(ℓ)}`, plus `q n^{e(ℓ)}` if
`z_j` is matched: a positive input pays `q/w₁ = q n^{e}` matched and `q/w₀ = q n^{−e}` unmatched
(and only on the consistent `R`), a negative input pays `q w₁ = q n^{−e}` and, matched,
`q w₀ = q n^{e}` more.
Summed over the arcs: `q #V_1 ∑_ℓ r_ℓ n^{−e(ℓ)} + ∑_ℓ q n^{e(ℓ)} · #{(R, j) : R ∈ V_1, j matched
at ℓ}`.

**Stage II** (`sum_sq_stII_pos`, `sum_sq_stII_neg`). A positive input `x` pays `q/w = q n^{f(s)}` on
each arc it takes, at most one per consistent `R` and `D`-tuple: at most
`#D-tuples · q #C · n^{f(s)}` at stage `s` (`#C` the number of consistent `R`). A negative input
pays `q w = q n^{−f(s)}` on each pair `(S, j)` with `S ∈ V_s(D_1, …, D_{s−1})` and `j` unloaded.

`cost_le_pos` and `cost_le_neg` add the stages up. The arc system of the construction on the
promise `KBounded k` (feasible by `feasible`, KU2) is assembled in `Main.lean`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-- **Weights as powers of `n`**: `w₁(s) = n^{−e(s)}`, `w₀(s) = n^{e(s)}`, `w_II(s) = n^{−f(s)}`. -/
noncomputable def powWeights (n : ℕ) (e f : ℕ → ℝ) : Weights :=
  ⟨fun s => (n : ℝ) ^ (-e s), fun s => (n : ℝ) ^ (e s), fun s => (n : ℝ) ^ (-f s)⟩

theorem powWeights_pos (hn : 1 ≤ n) (e f : ℕ → ℝ) : (powWeights n e f).Pos := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact fun s => ⟨Real.rpow_pos_of_pos hn0 _, Real.rpow_pos_of_pos hn0 _,
    Real.rpow_pos_of_pos hn0 _⟩

/-- `√a · √a = a` for `a ≥ 0`. -/
theorem sqrt_mul_self' {a : ℝ} (ha : 0 ≤ a) : Real.sqrt a * Real.sqrt a = a :=
  Real.mul_self_sqrt ha

theorem div_rpow_neg (hn : 1 ≤ n) (q a : ℝ) : q / (n : ℝ) ^ (-a) = q * (n : ℝ) ^ a := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_neg hn0.le, div_inv_eq_mul]

theorem div_rpow (hn : 1 ≤ n) (q a : ℝ) : q / (n : ℝ) ^ a = q * (n : ℝ) ^ (-a) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_neg hn0.le, div_eq_mul_inv]

/-! ## Stage I -/

/-- The stage-I bound of the arc of `R` loading `j`. -/
noncomputable def stIBound (n k : ℕ) (r : ℕ → ℕ) (e : ℕ → ℝ) (z : Fin n → σ) (R : LSet n k)
    (j : Fin n) : ℝ :=
  if IsV1 r R then ∑ ℓ : Label k, if R j = some ℓ then
      qNorm n k r * (n : ℝ) ^ (-e ℓ.level) +
        (if Matched z (R.before j) ℓ (z j) then qNorm n k r * (n : ℝ) ^ (e ℓ.level) else 0)
    else 0
  else 0

theorem stIBound_of_eq_some (n : ℕ) (r : ℕ → ℕ) (e : ℕ → ℝ) (z : Fin n → σ) {R : LSet n k}
    {j : Fin n} {ℓ : Label k} (hj : R j = some ℓ) :
    stIBound n k r e z R j = if IsV1 r R then
      qNorm n k r * (n : ℝ) ^ (-e ℓ.level) +
        (if Matched z (R.before j) ℓ (z j) then qNorm n k r * (n : ℝ) ^ (e ℓ.level) else 0)
      else 0 := by
  unfold stIBound
  simp only [hj, Option.some.injEq]
  rw [sum_ite_eq]
  simp

theorem stIBound_nonneg (n : ℕ) (r : ℕ → ℕ) (e : ℕ → ℝ) (z : Fin n → σ) (R : LSet n k)
    (j : Fin n) : 0 ≤ stIBound n k r e z R j := by
  have hq := qNorm_nonneg n k r
  have hp : ∀ a : ℝ, 0 ≤ (n : ℝ) ^ a := fun a => Real.rpow_nonneg (Nat.cast_nonneg n) a
  unfold stIBound
  split_ifs
  · refine sum_nonneg fun ℓ _ => ?_
    split_ifs
    · exact add_nonneg (mul_nonneg hq (hp _)) (mul_nonneg hq (hp _))
    · simpa using mul_nonneg hq (hp _)
    · exact le_refl 0
  · exact le_refl 0

/-- **The cost of a stage-I arc**, for any input. -/
theorem sum_sq_stI_le (hn : 1 ≤ n) {r : ℕ → ℕ} {e f : ℕ → ℝ} (he1 : e 1 = 0) (z : Fin n → σ)
    (R : LSet n k) (j : Fin n) :
    ∑ c : Fin 2, amp k r (powWeights n e f) z (.stI R j) c
        * amp k r (powWeights n e f) z (.stI R j) c
      ≤ stIBound n k r e z R j := by
  have hq := qNorm_nonneg n k r
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : ∀ a : ℝ, 0 ≤ (n : ℝ) ^ a := fun a => (Real.rpow_pos_of_pos hn0 a).le
  rw [Fin.sum_univ_two]
  cases hj : R j with
  | none =>
    simp only [amp, hj, mul_zero, add_zero]
    exact stIBound_nonneg n r e z R j
  | some ℓ =>
    rw [stIBound_of_eq_some n r e z hj]
    simp only [amp, hj, powWeights]
    cases hz : kdFun k z
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hV : IsV1 r R
      · simp only [hV, ite_true]
        by_cases hl : ℓ.level = 1
        · simp only [hl, ite_true, Fin.isValue, one_ne_zero, ite_false, mul_zero, add_zero,
            sqrt_mul_self' (mul_nonneg hq (hp _)), he1]
          have := not_matched_of_level_one (z := z) (S := R.before j) hl (z j)
          simp [this]
        · simp only [hl, ite_false, Fin.isValue, one_ne_zero,
            sqrt_mul_self' (mul_nonneg hq (hp _))]
          split_ifs <;> simp [sqrt_mul_self' (mul_nonneg hq (hp _))]
      · simp [hV]
    · simp only [ite_true]
      by_cases hC : Consistent k r z R
      · simp only [hC, hC.1, ite_true]
        by_cases hl : ℓ.level = 1
        · simp only [hl, ite_true, Fin.isValue, one_ne_zero, ite_false, mul_zero, add_zero]
          rw [sqrt_mul_self' (div_nonneg hq (hp _)), he1, neg_zero]
          have := not_matched_of_level_one (z := z) (S := R.before j) hl (z j)
          simp [this]
        · simp only [hl, ite_false]
          by_cases hm : Matched z (R.before j) ℓ (z j)
          · simp only [hm, ite_true, Fin.isValue, one_ne_zero, ite_false, mul_zero, add_zero]
            rw [sqrt_mul_self' (div_nonneg hq (hp _)), div_rpow_neg hn]
            linarith [mul_nonneg hq (hp (-e ℓ.level))]
          · simp only [hm, ite_false, Fin.isValue, zero_ne_one, mul_zero, zero_add, add_zero]
            rw [sqrt_mul_self' (div_nonneg hq (hp _)), div_rpow hn]
      · simp only [hC, ite_false, mul_zero, add_zero]
        rw [← stIBound_of_eq_some n r e z hj]
        exact stIBound_nonneg n r e z R j

/-- **The stage-I total**:
`q #V_1 ∑_ℓ r_ℓ n^{−e(ℓ)} + ∑_ℓ q n^{e(ℓ)} · #{(R, j) : R ∈ V_1, j matched at ℓ}`. -/
theorem sum_stIBound (n : ℕ) (r : ℕ → ℕ) (e : ℕ → ℝ) (z : Fin n → σ) :
    ∑ R : LSet n k, ∑ j, stIBound n k r e z R j
      = qNorm n k r * (univ.filter (IsV1 (n := n) (k := k) r)).card
          * ∑ ℓ : Label k, (r ℓ.level : ℝ) * (n : ℝ) ^ (-e ℓ.level)
        + ∑ ℓ : Label k, qNorm n k r * (n : ℝ) ^ (e ℓ.level)
          * (∑ R ∈ univ.filter (IsV1 (n := n) (k := k) r),
              (univ.filter fun j => R j = some ℓ ∧ Matched z (R.before j) ℓ (z j)).card : ℕ) := by
  have hRsum : ∀ R : LSet n k, IsV1 r R → ∑ j, stIBound n k r e z R j
      = ∑ ℓ : Label k, ((r ℓ.level : ℝ) * (qNorm n k r * (n : ℝ) ^ (-e ℓ.level))
        + ((univ.filter fun j => R j = some ℓ ∧ Matched z (R.before j) ℓ (z j)).card : ℝ)
          * (qNorm n k r * (n : ℝ) ^ (e ℓ.level))) := by
    intro R hV
    simp only [stIBound, hV, ite_true]
    rw [sum_comm]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [← sum_filter, sum_add_distrib, sum_const, ← sum_filter, filter_filter, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    congr 2
    exact_mod_cast hV ℓ
  rw [← sum_filter_add_sum_filter_not univ (IsV1 (n := n) (k := k) r)]
  rw [sum_eq_zero (s := univ.filter fun R => ¬ IsV1 r R) fun R hR => sum_eq_zero fun j _ => by
    simp [stIBound, (mem_filter.mp hR).2], add_zero]
  rw [sum_congr rfl fun R hR => hRsum R (mem_filter.mp hR).2, sum_comm]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [mul_sum]
  congr 1
  · exact sum_congr rfl fun ℓ _ => by ring
  · refine sum_congr rfl fun ℓ _ => ?_
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun R _ => by ring

/-! ## Stage II -/

/-- **The cost of a stage-II arc for a positive input.** -/
theorem sum_sq_stII_pos (hn : 1 ≤ n) {r : ℕ → ℕ} {e f : ℕ → ℝ} {x : Fin n → σ}
    (hxp : kdFun k x = true) (s : Fin (k + 1)) (Dt : Fin k → Finset (Fin k)) (S : LSet n k)
    (j : Fin n) :
    ∑ c : Fin 2, amp k r (powWeights n e f) x (.stII s Dt S j) c
        * amp k r (powWeights n e f) x (.stII s Dt S j) c
      = if (1 ≤ s.val ∧ IsDTuple k s.val Dt) ∧ (∃ R, Consistent k r x R ∧
          S = insertCert k x Dt (s.val - 1) R ∧ certElem k x s.val = some j)
        then qNorm n k r * (n : ℝ) ^ f s.val else 0 := by
  have hq := qNorm_nonneg n k r
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : ∀ a : ℝ, 0 ≤ (n : ℝ) ^ a := fun a => (Real.rpow_pos_of_pos hn0 a).le
  rw [Fin.sum_univ_two]
  simp only [amp, Fin.isValue, one_ne_zero, false_and, ite_false, mul_zero, add_zero, true_and,
    hxp, ite_true, powWeights]
  by_cases h1 : 1 ≤ s.val ∧ IsDTuple k s.val Dt
  · by_cases h2 : ∃ R, Consistent k r x R ∧ S = insertCert k x Dt (s.val - 1) R ∧
        certElem k x s.val = some j
    · simp only [h1, h2, and_self, ite_true]
      rw [sqrt_mul_self' (div_nonneg hq (hp _)), div_rpow_neg hn]
    · simp [h1, h2]
  · simp [h1]

/-- **The cost of a stage-II arc for a negative input.** -/
theorem sum_sq_stII_neg (hn : 1 ≤ n) {r : ℕ → ℕ} {e f : ℕ → ℝ} {y : Fin n → σ}
    (hy : kdFun k y = false) (s : Fin (k + 1)) (Dt : Fin k → Finset (Fin k)) (S : LSet n k)
    (j : Fin n) :
    ∑ c : Fin 2, amp k r (powWeights n e f) y (.stII s Dt S j) c
        * amp k r (powWeights n e f) y (.stII s Dt S j) c
      = if (1 ≤ s.val ∧ IsDTuple k s.val Dt) ∧ (IsVs r s.val Dt S ∧ S j = none)
        then qNorm n k r * (n : ℝ) ^ (-f s.val) else 0 := by
  have hq := qNorm_nonneg n k r
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : ∀ a : ℝ, 0 ≤ (n : ℝ) ^ a := fun a => (Real.rpow_pos_of_pos hn0 a).le
  have hsign : ∀ m : ℕ, ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := fun m => by
    rw [← mul_pow]; norm_num
  rw [Fin.sum_univ_two]
  simp only [amp, Fin.isValue, one_ne_zero, false_and, ite_false, mul_zero, add_zero, true_and,
    hy, Bool.false_eq_true, powWeights]
  by_cases h1 : 1 ≤ s.val ∧ IsDTuple k s.val Dt
  · by_cases h2 : IsVs r s.val Dt S ∧ S j = none
    · simp only [h1, h2, and_self, ite_true]
      rw [show ∀ a b : ℝ, a * b * (a * b) = (a * a) * (b * b) from fun a b => by ring, hsign,
        one_mul, sqrt_mul_self' (mul_nonneg hq (hp _))]
    · simp [h1, h2]
  · simp [h1]

/-- For a positive input, the stage-II arcs of one `D`-tuple that it takes are at most the number
of consistent `R`. -/
theorem card_taken_stII_le (x : Fin n → σ) (r : ℕ → ℕ) (s : ℕ) (Dt : Fin k → Finset (Fin k)) :
    ((univ : Finset (LSet n k × Fin n)).filter fun p => ∃ R, Consistent k r x R ∧
        p.1 = insertCert k x Dt (s - 1) R ∧ certElem k x s = some p.2).card
      ≤ (univ.filter (Consistent k r x)).card := by
  classical
  cases ha : certElem k x s with
  | none =>
    rw [card_eq_zero.mpr]
    · exact Nat.zero_le _
    · rw [filter_eq_empty_iff]
      rintro p - ⟨R, -, -, h⟩
      exact absurd h (by simp)
  | some a =>
    refine (card_le_card fun p hp => ?_).trans
      (card_image_le (f := fun R => (insertCert k x Dt (s - 1) R, a)))
    obtain ⟨R, hR, h1, h2⟩ := (mem_filter.mp hp).2
    refine mem_image.mpr ⟨R, mem_filter.mpr ⟨mem_univ _, hR⟩, ?_⟩
    rw [Option.some.injEq] at h2
    exact Prod.ext h1.symm h2

/-- The sum over `(S, j)` of an indicator, as a count. -/
theorem sum_sum_ite_eq_card (P : LSet n k → Fin n → Prop) [∀ S j, Decidable (P S j)] (c : ℝ) :
    ∑ S : LSet n k, ∑ j : Fin n, (if P S j then c else 0)
      = ((univ : Finset (LSet n k × Fin n)).filter fun p => P p.1 p.2).card * c := by
  rw [card_filter, Nat.cast_sum, sum_mul, ← univ_product_univ, sum_product]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]

/-- The pairs `(S, j)` with `S` in a family and `j` unloaded in `S`. -/
theorem card_pairs_eq_sum_fibre (A : LSet n k → Prop) [DecidablePred A] :
    ((univ : Finset (LSet n k × Fin n)).filter fun p => A p.1 ∧ p.1 p.2 = none).card
      = ∑ S ∈ univ.filter A, fibre S none := by
  rw [card_filter, ← univ_product_univ, sum_product, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : A S
  · simp only [hS, true_and, ite_true, fibre, card_filter]
  · simp [hS]

/-! ## The cost of an input -/

/-- **The cost of a positive input**: the stage-I total plus, at each stage `s`, the number of
`D`-tuples times `q #C n^{f(s)}`. -/
theorem cost_le_pos (hn : 1 ≤ n) {r : ℕ → ℕ} {e f : ℕ → ℝ} (he1 : e 1 = 0) {x : Fin n → σ}
    (hxp : kdFun k x = true) :
    ∑ a : Arc n k, ∑ c : Fin 2, amp k r (powWeights n e f) x a c * amp k r (powWeights n e f) x a c
      ≤ ∑ R : LSet n k, ∑ j, stIBound n k r e x R j
        + ∑ s : Fin (k + 1), ((univ.filter fun Dt : Fin k → Finset (Fin k) =>
            1 ≤ s.val ∧ IsDTuple k s.val Dt).card : ℝ)
            * (qNorm n k r * (univ.filter (Consistent k r x)).card * (n : ℝ) ^ f s.val) := by
  have hq := qNorm_nonneg n k r
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : ∀ a : ℝ, 0 ≤ (n : ℝ) ^ a := fun a => (Real.rpow_pos_of_pos hn0 a).le
  rw [sum_arc]
  refine add_le_add (sum_le_sum fun R _ => sum_le_sum fun j _ => sum_sq_stI_le hn he1 x R j) ?_
  refine sum_le_sum fun s _ => ?_
  simp only [sum_sq_stII_pos hn hxp]
  rw [← sum_filter_add_sum_filter_not univ (fun Dt => 1 ≤ s.val ∧ IsDTuple k s.val Dt)]
  rw [sum_eq_zero (s := univ.filter fun Dt => ¬ (1 ≤ s.val ∧ IsDTuple k s.val Dt))
    fun Dt hD => sum_eq_zero fun S _ => sum_eq_zero fun j _ => by
      rw [ite_eq_right]; intro h; exact (mem_filter.mp hD).2 h.1, add_zero]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun Dt hD => ?_
  have hD' := (mem_filter.mp hD).2
  simp only [hD', true_and]
  rw [sum_sum_ite_eq_card]
  calc _ ≤ ((univ.filter (Consistent k r x)).card : ℝ) * (qNorm n k r * (n : ℝ) ^ f s.val) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_taken_stII_le x r s.val Dt)
          (mul_nonneg hq (hp _))
    _ = _ := by ring

/-- **The cost of a negative input**: the stage-I total plus, at each stage `s` and `D`-tuple,
`q n^{−f(s)}` times the pairs `(S, j)` with `S ∈ V_s(D_1, …, D_{s−1})` and `j` unloaded. -/
theorem cost_le_neg (hn : 1 ≤ n) {r : ℕ → ℕ} {e f : ℕ → ℝ} (he1 : e 1 = 0) {y : Fin n → σ}
    (hy : kdFun k y = false) :
    ∑ a : Arc n k, ∑ c : Fin 2, amp k r (powWeights n e f) y a c * amp k r (powWeights n e f) y a c
      ≤ ∑ R : LSet n k, ∑ j, stIBound n k r e y R j
        + ∑ s : Fin (k + 1), ∑ Dt ∈ univ.filter (fun Dt : Fin k → Finset (Fin k) =>
            1 ≤ s.val ∧ IsDTuple k s.val Dt),
            qNorm n k r * (n : ℝ) ^ (-f s.val)
              * (∑ S ∈ univ.filter (IsVs (n := n) (k := k) r s.val Dt), fibre S none : ℕ) := by
  have hq := qNorm_nonneg n k r
  rw [sum_arc]
  refine add_le_add (sum_le_sum fun R _ => sum_le_sum fun j _ => sum_sq_stI_le hn he1 y R j)
    (le_of_eq ?_)
  refine sum_congr rfl fun s _ => ?_
  simp only [sum_sq_stII_neg hn hy]
  rw [← sum_filter_add_sum_filter_not univ (fun Dt => 1 ≤ s.val ∧ IsDTuple k s.val Dt)]
  rw [sum_eq_zero (s := univ.filter fun Dt => ¬ (1 ≤ s.val ∧ IsDTuple k s.val Dt))
    fun Dt hD => sum_eq_zero fun S _ => sum_eq_zero fun j _ => by
      rw [ite_eq_right]; intro h; exact (mem_filter.mp hD).2 h.1, add_zero]
  refine sum_congr rfl fun Dt hD => ?_
  have hD' := (mem_filter.mp hD).2
  simp only [hD', true_and]
  rw [sum_sum_ite_eq_card, mul_comm, card_pairs_eq_sum_fibre]

end QuantumQueryProblems.KDistinctness.Upper
