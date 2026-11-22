import QuantumQueryProblems.KDistinctness.Upper.Parameters

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the cost bound with the chosen parameters

With `r = rPar k n` (so `4k · r ≤ n`) and the weights `powWeights n (eExp k) (fExp k)`, for
`n ≥ B = thresh k` every input of the promise `KBounded k` has cost at most
`stageConst k · n^β` (`cost_le_stageConst_pos`, `cost_le_stageConst_neg`). The pieces:
* `qNorm_mul_card_v1_le`: `q #V_1 = (n)_k/(n − r)_k ≤ 2^k` (`descFactorial_le_two_pow_mul`);
* `stageI_base_le`: `∑_ℓ r_ℓ n^{−e(ℓ)} ≤ Λ · 2 n^β` (`ρ_s − e(s) = β`);
* `matched_term_le`: `q n^{e(ℓ)} · #{(R, j) matched at ℓ} ≤ 2^{3k} k^k Λ^k n^β` (chains, the
  symmetric count, `n^s ≤ 2^s (n)_s`, and `e(t) + 1 − t + ∑ ρ = β`);
* `stageII_neg_term_le`: `q n^{−f(s)} · #{(S, j)} ≤ 2^k B^k n^β` for each `D`-tuple (the stage-II
  count, `r_i + 1 ≥ n^{ρ_i}/B`, and `s − ∑ ρ = 2 f(s)`, `f(s) ≤ β`);
* the positive stage II pays `#D-tuples · n^{f(s)} ≤ 2^{k²} n^β` per stage, since `q #C = 1`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-- `(n)_m ≤ 2^m (n − r)_m` when `2r + m ≤ n`. -/
theorem descFactorial_le_two_pow_mul {n r : ℕ} :
    ∀ {m : ℕ}, 2 * r + m ≤ n → n.descFactorial m ≤ 2 ^ m * (n - r).descFactorial m
  | 0, _ => by simp
  | m + 1, h => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    have ih := descFactorial_le_two_pow_mul (n := n) (r := r) (m := m) (by omega)
    have h2 : n - m ≤ 2 * (n - r - m) := by omega
    calc (n - m) * n.descFactorial m
        ≤ (2 * (n - r - m)) * (2 ^ m * (n - r).descFactorial m) := Nat.mul_le_mul h2 ih
      _ = 2 ^ m * 2 * ((n - r - m) * (n - r).descFactorial m) := by ring

/-- `n^s ≤ 2^s (n)_s` when `2s ≤ n + 2`. -/
theorem pow_le_two_pow_mul_descFactorial {n s : ℕ} (h : 2 * s ≤ n + 2) :
    n ^ s ≤ 2 ^ s * n.descFactorial s := by
  calc n ^ s ≤ (2 * (n + 1 - s)) ^ s := Nat.pow_le_pow_left (by omega) s
    _ = 2 ^ s * (n + 1 - s) ^ s := mul_pow _ _ _
    _ ≤ 2 ^ s * n.descFactorial s := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n s)

/-- **`q #V_1 ≤ 2^k`** when `2r + k ≤ n`. -/
theorem qNorm_mul_card_v1_le {r : ℕ → ℕ} (h : 2 * totalSize k r + k ≤ n) :
    qNorm n k r * (univ.filter (IsV1 (n := n) (k := k) r)).card ≤ 2 ^ k := by
  have hA := card_avoid_pos (n := n) (k := k) r (by omega)
  have hmul := card_avoid_mul (n := n) (k := k) r (by omega)
  have hdf := descFactorial_le_two_pow_mul (n := n) (r := totalSize k r) h
  have hpos : 0 < (n - totalSize k r).descFactorial k :=
    Nat.pos_of_ne_zero fun h0 => by rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega
  have hV : (univ.filter (IsV1 (n := n) (k := k) r)).card ≤ 2 ^ k * (avoidSet n k r).card := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    rw [← hmul]
    calc (avoidSet n k r).card * n.descFactorial k
        ≤ (avoidSet n k r).card * (2 ^ k * (n - totalSize k r).descFactorial k) :=
          Nat.mul_le_mul_left _ hdf
      _ = 2 ^ k * (avoidSet n k r).card * (n - totalSize k r).descFactorial k := by ring
  have hAR : (0 : ℝ) < (avoidSet n k r).card := by exact_mod_cast hA
  have hVR : ((univ.filter (IsV1 (n := n) (k := k) r)).card : ℝ)
      ≤ 2 ^ k * (avoidSet n k r).card := by exact_mod_cast hV
  rw [qNorm_eq, one_div, inv_mul_le_iff₀ hAR]
  linarith

/-- The parameters satisfy `4k · r ≤ n`; for `n ≥ B` this gives `2r + k ≤ n` and `2k ≤ n`. -/
theorem rPar_conditions (hk : 2 ≤ k) (hn : thresh k ≤ n) :
    2 * totalSize k (rPar k n) + k ≤ n ∧ totalSize k (rPar k n) + k ≤ n ∧ 2 * k ≤ n ∧ 1 ≤ n := by
  have h1 := totalSize_rPar_mul_le k n
  have h2 := le_thresh k
  have h3 : 8 * totalSize k (rPar k n) ≤ totalSize k (rPar k n) * (4 * k) := by nlinarith
  omega

/-- **The base stage-I terms**: `∑_ℓ r_ℓ n^{−e(ℓ)} ≤ Λ · 2 n^β`. -/
theorem stageI_base_le (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∑ ℓ : Label k, (rPar k n ℓ.level : ℝ) * (n : ℝ) ^ (-eExp k ℓ.level)
      ≤ Fintype.card (Label k) * (2 * (n : ℝ) ^ betaExp k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc _ ≤ ∑ _ℓ : Label k, 2 * (n : ℝ) ^ betaExp k := sum_le_sum fun ℓ _ => by
          have h1 := ℓ.one_le_level
          have h2 := ℓ.level_lt
          calc (rPar k n ℓ.level : ℝ) * (n : ℝ) ^ (-eExp k ℓ.level)
              ≤ 2 * (n : ℝ) ^ rho k ℓ.level * (n : ℝ) ^ (-eExp k ℓ.level) :=
                mul_le_mul_of_nonneg_right (rPar_le hn (by omega) h1) (by positivity)
            _ = 2 * (n : ℝ) ^ (rho k ℓ.level - eExp k ℓ.level) := by
                rw [mul_assoc, ← Real.rpow_add hn0, sub_eq_add_neg]
            _ = 2 * (n : ℝ) ^ betaExp k := by rw [rho_sub_eExp hk h1 (by omega)]
    _ = _ := by simp

/-- `∏_{i<t} r_{i+1} ≤ 2^t n^{∑ ρ_{i+1}}`. -/
theorem prod_rPar_le (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) :
    ((∏ i : Fin t, rPar k n (i.val + 1) : ℕ) : ℝ)
      ≤ 2 ^ t * (n : ℝ) ^ (∑ i : Fin t, rho k (i.val + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  calc ∏ i : Fin t, (rPar k n (i.val + 1) : ℝ)
      ≤ ∏ i : Fin t, (2 * (n : ℝ) ^ rho k (i.val + 1)) :=
        prod_le_prod₀ (fun i _ => by positivity) fun i _ => rPar_le hn hk (by omega)
    _ = 2 ^ t * (n : ℝ) ^ (∑ i : Fin t, rho k (i.val + 1)) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          Real.rpow_sum_of_pos hn0]

/-- `n^{∑ ρ_{i+1}}/B^m ≤ ∏_{i<m} (r_{i+1} + 1)`. -/
theorem le_prod_rPar_add_one (hk : 1 ≤ k) (hn : 1 ≤ n) (m : ℕ) :
    (n : ℝ) ^ (∑ i : Fin m, rho k (i.val + 1)) / (thresh k : ℝ) ^ m
      ≤ ((∏ i : Fin m, (rPar k n (i.val + 1) + 1) : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : (0 : ℝ) < thresh k := by exact_mod_cast thresh_pos hk
  push_cast
  calc (n : ℝ) ^ (∑ i : Fin m, rho k (i.val + 1)) / (thresh k : ℝ) ^ m
      = ∏ i : Fin m, ((n : ℝ) ^ rho k (i.val + 1) / thresh k) := by
        rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
          Real.rpow_sum_of_pos hn0]
    _ ≤ ∏ i : Fin m, ((rPar k n (i.val + 1) : ℝ) + 1) :=
        prod_le_prod₀ (fun i _ => by positivity) fun i _ => le_rPar_add_one hn hk _

/-- The real arithmetic of the matched stage-I bound. -/
theorem matched_algebra {q M D V P N Nt Nρ kt Λt : ℝ} {k t : ℕ} (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hP0 : 0 ≤ P) (hN : 0 ≤ N) (hkt : 0 ≤ kt) (hΛt : 0 ≤ Λt)
    (hMR : M * D ≤ N * kt * (Λt * (V * P))) (hD : Nt ≤ 2 ^ t * D) (hqV : q * V ≤ 2 ^ k)
    (hP : P ≤ 2 ^ t * Nρ) :
    q * M * Nt ≤ 2 ^ (k + 2 * t) * kt * Λt * (N * Nρ) := by
  calc q * M * Nt ≤ q * M * (2 ^ t * D) := mul_le_mul_of_nonneg_left hD (mul_nonneg hq hM)
    _ = 2 ^ t * q * (M * D) := by ring
    _ ≤ 2 ^ t * q * (N * kt * (Λt * (V * P))) := mul_le_mul_of_nonneg_left hMR (by positivity)
    _ = 2 ^ t * N * kt * Λt * (q * V) * P := by ring
    _ ≤ 2 ^ t * N * kt * Λt * 2 ^ k * (2 ^ t * Nρ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqV (by positivity)) hP hP0 (by positivity)
    _ = 2 ^ (k + 2 * t) * kt * Λt * (N * Nρ) := by ring

/-- The last step: divide by `n^t` and multiply by the weight. -/
theorem weight_algebra {q M Nt Ne X B C C' : ℝ} (hNt : 0 < Nt) (hkey : q * M * Nt ≤ C * X)
    (hexp : Ne * X / Nt = B) (hC : C ≤ C') (hB : 0 ≤ B) (hNe : 0 ≤ Ne) :
    q * Ne * M ≤ C' * B := by
  have h1 : q * Ne * M = (q * M * Nt) * (Ne / Nt) := by field_simp
  have h2 : C * X * (Ne / Nt) = C * B := by rw [← hexp]; ring
  rw [h1]
  calc (q * M * Nt) * (Ne / Nt) ≤ C * X * (Ne / Nt) :=
        mul_le_mul_of_nonneg_right hkey (div_nonneg hNe hNt.le)
    _ = C * B := h2
    _ ≤ C' * B := mul_le_mul_of_nonneg_right hC hB

/-- **The matched stage-I terms**: `q n^{e(ℓ)} · #{(R, j) : R ∈ V_1, j matched at ℓ} ≤
2^{3k} k^k Λ^k n^β`. -/
theorem matched_term_le (hk : 2 ≤ k) (hn : thresh k ≤ n) {z : Fin n → σ} (hz : KBounded k z)
    (ℓ : Label k) :
    qNorm n k (rPar k n) * (n : ℝ) ^ (eExp k ℓ.level)
        * ((∑ R ∈ univ.filter (IsV1 (n := n) (k := k) (rPar k n)),
            (univ.filter fun j => R j = some ℓ ∧ Matched z (R.before j) ℓ (z j)).card : ℕ) : ℝ)
      ≤ 2 ^ (3 * k) * k ^ k * (Fintype.card (Label k) : ℝ) ^ k * (n : ℝ) ^ betaExp k := by
  obtain ⟨h2r, -, h2k, hn1⟩ := rPar_conditions hk hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq : 0 ≤ qNorm n k (rPar k n) := qNorm_nonneg n k _
  have hΛ : 1 ≤ Fintype.card (Label k) := Fintype.card_pos_iff.mpr ⟨ℓ⟩
  have hRHS : 0 ≤ 2 ^ (3 * k) * k ^ k * (Fintype.card (Label k) : ℝ) ^ k
      * (n : ℝ) ^ betaExp k := by positivity
  have h1 := ℓ.one_le_level
  have hlt := ℓ.level_lt
  by_cases hl1 : ℓ.level = 1
  · rw [sum_eq_zero fun R _ => card_eq_zero.mpr (filter_eq_empty_iff.mpr
      fun j _ h => not_matched_of_level_one hl1 (z j) h.2), Nat.cast_zero, mul_zero]
    exact hRHS
  obtain ⟨s, hs⟩ : ∃ s, ℓ.level = s + 2 := ⟨ℓ.level - 2, by omega⟩
  have hM := sum_card_matched_mul_le (rPar k n) hz hs
  have hD : ((n : ℝ) ^ (s + 2)) ≤ 2 ^ (s + 2) * (n.descFactorial (s + 2) : ℝ) := by
    exact_mod_cast pow_le_two_pow_mul_descFactorial (n := n) (s := s + 2) (by omega)
  have hP := prod_rPar_le (k := k) (by omega) hn1 (s + 2)
  have hqV := qNorm_mul_card_v1_le (n := n) (k := k) (r := rPar k n) h2r
  have hMR : ((∑ R ∈ univ.filter (IsV1 (n := n) (k := k) (rPar k n)),
      (univ.filter fun j => R j = some ℓ ∧ Matched z (R.before j) ℓ (z j)).card : ℕ) : ℝ)
        * (n.descFactorial (s + 2) : ℝ)
      ≤ (n : ℝ) * (k : ℝ) ^ (s + 1) * ((Fintype.card (Label k) : ℝ) ^ (s + 2)
        * (((univ.filter (IsV1 (n := n) (k := k) (rPar k n))).card : ℝ)
          * ((∏ i : Fin (s + 2), rPar k n (i.val + 1) : ℕ) : ℝ))) := by exact_mod_cast hM
  have key := matched_algebra hq (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hn0.le (by positivity) (by positivity) hMR hD hqV hP
  have hexp : (n : ℝ) ^ eExp k (s + 2)
      * ((n : ℝ) * (n : ℝ) ^ (∑ i : Fin (s + 2), rho k (i.val + 1))) / (n : ℝ) ^ (s + 2)
      = (n : ℝ) ^ betaExp k := by
    have hid := eExp_add_sum_rho hk (t := s + 2) (by omega) (by omega)
    rw [show (n : ℝ) * (n : ℝ) ^ (∑ i : Fin (s + 2), rho k (i.val + 1))
        = (n : ℝ) ^ (1 + ∑ i : Fin (s + 2), rho k (i.val + 1)) by
          rw [Real.rpow_add hn0, Real.rpow_one],
      ← Real.rpow_add hn0, ← Real.rpow_natCast, ← Real.rpow_sub hn0]
    congr 1
    push_cast at hid ⊢
    linarith
  have hconst : 2 ^ (k + 2 * (s + 2)) * (k : ℝ) ^ (s + 1) * (Fintype.card (Label k) : ℝ) ^ (s + 2)
      ≤ 2 ^ (3 * k) * k ^ k * (Fintype.card (Label k) : ℝ) ^ k := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hΛR : (1 : ℝ) ≤ Fintype.card (Label k) := by exact_mod_cast hΛ
    exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ hkR (by omega)) (by positivity) (by positivity))
      (pow_le_pow_right₀ hΛR (by omega)) (by positivity) (by positivity)
  rw [hs]
  exact weight_algebra (by positivity) key hexp hconst (by positivity) (by positivity)

/-- The real arithmetic of the stage-II bound. -/
theorem stageII_algebra {q F Pr V Dn Nρ Bm Nm : ℝ} {k : ℕ} (hq : 0 ≤ q) (hF : 0 ≤ F)
    (hBm : 0 < Bm) (hFPr : F * Pr ≤ V * Dn) (hPr : Nρ / Bm ≤ Pr) (hqV : q * V ≤ 2 ^ k)
    (hDn : Dn ≤ Nm) (hDn0 : 0 ≤ Dn) :
    q * F * Nρ ≤ 2 ^ k * Bm * Nm := by
  calc q * F * Nρ = q * F * (Nρ / Bm) * Bm := by field_simp
    _ ≤ q * F * Pr * Bm :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPr (mul_nonneg hq hF)) hBm.le
    _ = q * (F * Pr) * Bm := by ring
    _ ≤ q * (V * Dn) * Bm :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFPr hq) hBm.le
    _ = (q * V) * Dn * Bm := by ring
    _ ≤ 2 ^ k * Nm * Bm :=
        mul_le_mul_of_nonneg_right (mul_le_mul hqV hDn hDn0 (by positivity)) hBm.le
    _ = 2 ^ k * Bm * Nm := by ring

/-- **The negative stage-II terms**: for a `D`-tuple of stage `s = m + 1 ≤ k`,
`q n^{−f(s)} · #{(S, j) : S ∈ V_s(D), j unloaded} ≤ 2^k B^k n^β`. -/
theorem stageII_neg_term_le (hk : 2 ≤ k) (hn : thresh k ≤ n) {m : ℕ} (hm : m + 1 ≤ k)
    {Dt : Fin k → Finset (Fin k)} (hD : IsDTuple k (m + 1) Dt) :
    qNorm n k (rPar k n) * (n : ℝ) ^ (-fExp k (m + 1))
        * ((∑ S ∈ univ.filter (IsVs (n := n) (k := k) (rPar k n) (m + 1) Dt),
            fibre S none : ℕ) : ℝ)
      ≤ 2 ^ k * (thresh k : ℝ) ^ k * (n : ℝ) ^ betaExp k := by
  obtain ⟨h2r, -, -, hn1⟩ := rPar_conditions hk hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq : 0 ≤ qNorm n k (rPar k n) := qNorm_nonneg n k _
  have hB1 : (1 : ℝ) ≤ thresh k := by exact_mod_cast thresh_pos (by omega : 1 ≤ k)
  have hF := (sum_vs_fibre_none_mul (n := n) (rPar k n) hm hD).le
  have hFR : ((∑ S ∈ univ.filter (IsVs (n := n) (k := k) (rPar k n) (m + 1) Dt),
        fibre S none : ℕ) : ℝ) * ((∏ i : Fin m, (rPar k n (i.val + 1) + 1) : ℕ) : ℝ)
      ≤ ((univ.filter (IsV1 (n := n) (k := k) (rPar k n))).card : ℝ)
        * ((n - totalSize k (rPar k n)).descFactorial (m + 1) : ℝ) := by exact_mod_cast hF
  have hPr := le_prod_rPar_add_one (k := k) (by omega) hn1 m
  have hqV := qNorm_mul_card_v1_le (n := n) (k := k) (r := rPar k n) h2r
  have hDn : ((n - totalSize k (rPar k n)).descFactorial (m + 1) : ℝ) ≤ (n : ℝ) ^ (m + 1) := by
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have key := stageII_algebra hq (Nat.cast_nonneg _) (by positivity) hFR hPr hqV hDn
    (Nat.cast_nonneg _)
  have hexp : (n : ℝ) ^ (-fExp k (m + 1)) * (n : ℝ) ^ (m + 1)
      / (n : ℝ) ^ (∑ i : Fin m, rho k (i.val + 1)) = (n : ℝ) ^ fExp k (m + 1) := by
    have hid := sum_rho_fExp (k := k) m
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0, ← Real.rpow_sub hn0]
    congr 1
    push_cast
    linarith
  have hconst : 2 ^ k * (thresh k : ℝ) ^ m ≤ 2 ^ k * (thresh k : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
  have h1 := weight_algebra (by positivity) key hexp hconst (by positivity) (by positivity)
  have hfb : (n : ℝ) ^ fExp k (m + 1) ≤ (n : ℝ) ^ betaExp k :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (fExp_le_betaExp hk hm)
  calc _ ≤ 2 ^ k * (thresh k : ℝ) ^ k * (n : ℝ) ^ fExp k (m + 1) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left hfb (by positivity)

/-- The number of `D`-tuples is at most `2^{k²}`. -/
theorem card_dtuples_le (k s : ℕ) :
    ((univ.filter fun Dt : Fin k → Finset (Fin k) => 1 ≤ s ∧ IsDTuple k s Dt).card : ℝ)
      ≤ 2 ^ (k * k) := by
  have h : (univ.filter fun Dt : Fin k → Finset (Fin k) => 1 ≤ s ∧ IsDTuple k s Dt).card
      ≤ 2 ^ (k * k) := by
    refine (card_filter_le _ _).trans ?_
    simp [Fintype.card_finset, ← pow_mul]
  exact_mod_cast h

/-- **The stage-I total** with the chosen parameters. -/
theorem stageI_le (hk : 2 ≤ k) (hn : thresh k ≤ n) {z : Fin n → σ} (hz : KBounded k z) :
    ∑ R : LSet n k, ∑ j, stIBound n k (rPar k n) (eExp k) z R j
      ≤ (2 ^ (k + 1) * Fintype.card (Label k)
          + 2 ^ (3 * k) * k ^ k * Fintype.card (Label k) ^ (k + 1) : ℕ) * (n : ℝ) ^ betaExp k := by
  obtain ⟨h2r, -, -, hn1⟩ := rPar_conditions hk hn
  have hqV := qNorm_mul_card_v1_le (n := n) (k := k) (r := rPar k n) h2r
  have hbase := stageI_base_le hk hn1
  have hp : 0 ≤ (n : ℝ) ^ betaExp k := by positivity
  rw [sum_stIBound]
  have hsum0 : 0 ≤ ∑ ℓ : Label k, (rPar k n ℓ.level : ℝ) * (n : ℝ) ^ (-eExp k ℓ.level) :=
    sum_nonneg fun ℓ _ => by positivity
  have hI1 : qNorm n k (rPar k n) * ((univ.filter (IsV1 (n := n) (k := k) (rPar k n))).card : ℝ)
        * ∑ ℓ : Label k, (rPar k n ℓ.level : ℝ) * (n : ℝ) ^ (-eExp k ℓ.level)
      ≤ 2 ^ k * (Fintype.card (Label k) * (2 * (n : ℝ) ^ betaExp k)) :=
    mul_le_mul hqV hbase hsum0 (by positivity)
  have hI2 : ∑ ℓ : Label k, qNorm n k (rPar k n) * (n : ℝ) ^ (eExp k ℓ.level)
        * ((∑ R ∈ univ.filter (IsV1 (n := n) (k := k) (rPar k n)),
            (univ.filter fun j => R j = some ℓ ∧ Matched z (R.before j) ℓ (z j)).card : ℕ) : ℝ)
      ≤ ∑ _ℓ : Label k, 2 ^ (3 * k) * k ^ k * (Fintype.card (Label k) : ℝ) ^ k
          * (n : ℝ) ^ betaExp k :=
    sum_le_sum fun ℓ _ => matched_term_le hk hn hz ℓ
  rw [sum_const, card_univ, nsmul_eq_mul] at hI2
  calc _ ≤ 2 ^ k * (Fintype.card (Label k) * (2 * (n : ℝ) ^ betaExp k))
          + (Fintype.card (Label k) : ℝ) * (2 ^ (3 * k) * k ^ k
            * (Fintype.card (Label k) : ℝ) ^ k * (n : ℝ) ^ betaExp k) := add_le_add hI1 hI2
    _ = _ := by push_cast; ring

/-- **The cost of a positive input** with the chosen parameters: at most `stageConst k · n^β`. -/
theorem cost_le_stageConst_pos (hk : 2 ≤ k) (hn : thresh k ≤ n) {x : Fin n → σ}
    (hx : KBounded k x) (hxp : kdFun k x = true) :
    ∑ a : Arc n k, ∑ c : Fin 2, amp k (rPar k n) (powWeights n (eExp k) (fExp k)) x a c
        * amp k (rPar k n) (powWeights n (eExp k) (fExp k)) x a c
      ≤ (stageConst k : ℝ) * (n : ℝ) ^ betaExp k := by
  obtain ⟨-, hr, -, hn1⟩ := rPar_conditions hk hn
  have hp : 0 ≤ (n : ℝ) ^ betaExp k := by positivity
  have hqC := card_consistent_mul_qNorm (by omega : 1 ≤ k) hx hxp (rPar k n) hr
  refine (cost_le_pos hn1 (eExp_one k) hxp).trans ?_
  have hII : ∑ s : Fin (k + 1), ((univ.filter fun Dt : Fin k → Finset (Fin k) =>
        1 ≤ s.val ∧ IsDTuple k s.val Dt).card : ℝ)
        * (qNorm n k (rPar k n) * (univ.filter (Consistent k (rPar k n) x)).card
          * (n : ℝ) ^ fExp k s.val)
      ≤ ∑ _s : Fin (k + 1), (2 : ℝ) ^ (k * k) * (n : ℝ) ^ betaExp k := by
    refine sum_le_sum fun s _ => ?_
    rw [mul_comm (qNorm n k (rPar k n)), hqC, one_mul]
    by_cases hs : 1 ≤ s.val
    · exact mul_le_mul (card_dtuples_le k s.val)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          (fExp_le_betaExp hk (by omega))) (by positivity) (by positivity)
    · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun Dt _ h => hs h.1)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hII
  calc _ ≤ (2 ^ (k + 1) * Fintype.card (Label k)
          + 2 ^ (3 * k) * k ^ k * Fintype.card (Label k) ^ (k + 1) : ℕ) * (n : ℝ) ^ betaExp k
        + ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (k * k) * (n : ℝ) ^ betaExp k) :=
        add_le_add (stageI_le hk hn hx) (by push_cast at hII ⊢; exact hII)
    _ ≤ (stageConst k : ℝ) * (n : ℝ) ^ betaExp k := by
        unfold stageConst
        push_cast
        nlinarith [hp, show (0 : ℝ) ≤ (k + 1) * 2 ^ (k * k) * (2 ^ k * (thresh k : ℝ) ^ k)
          * (n : ℝ) ^ betaExp k by positivity]

/-- **The cost of a negative input** with the chosen parameters: at most `stageConst k · n^β`. -/
theorem cost_le_stageConst_neg (hk : 2 ≤ k) (hn : thresh k ≤ n) {y : Fin n → σ}
    (hy' : KBounded k y) (hy : kdFun k y = false) :
    ∑ a : Arc n k, ∑ c : Fin 2, amp k (rPar k n) (powWeights n (eExp k) (fExp k)) y a c
        * amp k (rPar k n) (powWeights n (eExp k) (fExp k)) y a c
      ≤ (stageConst k : ℝ) * (n : ℝ) ^ betaExp k := by
  obtain ⟨-, -, -, hn1⟩ := rPar_conditions hk hn
  have hp : 0 ≤ (n : ℝ) ^ betaExp k := by positivity
  refine (cost_le_neg hn1 (eExp_one k) hy).trans ?_
  have hII : ∑ s : Fin (k + 1), ∑ Dt ∈ univ.filter (fun Dt : Fin k → Finset (Fin k) =>
        1 ≤ s.val ∧ IsDTuple k s.val Dt),
        qNorm n k (rPar k n) * (n : ℝ) ^ (-fExp k s.val)
          * ((∑ S ∈ univ.filter (IsVs (n := n) (k := k) (rPar k n) s.val Dt),
              fibre S none : ℕ) : ℝ)
      ≤ ∑ _s : Fin (k + 1), (2 : ℝ) ^ (k * k) * (2 ^ k * (thresh k : ℝ) ^ k
          * (n : ℝ) ^ betaExp k) := by
    refine sum_le_sum fun s _ => ?_
    calc _ ≤ ∑ _Dt ∈ univ.filter (fun Dt : Fin k → Finset (Fin k) =>
            1 ≤ s.val ∧ IsDTuple k s.val Dt), 2 ^ k * (thresh k : ℝ) ^ k * (n : ℝ) ^ betaExp k :=
          sum_le_sum fun Dt hD => by
            obtain ⟨hs1, hDt⟩ := (mem_filter.mp hD).2
            obtain ⟨m, hm⟩ : ∃ m, s.val = m + 1 := ⟨s.val - 1, by omega⟩
            rw [hm] at hDt ⊢
            exact stageII_neg_term_le hk hn (by omega) hDt
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_dtuples_le k s.val) (by positivity)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hII
  calc _ ≤ (2 ^ (k + 1) * Fintype.card (Label k)
          + 2 ^ (3 * k) * k ^ k * Fintype.card (Label k) ^ (k + 1) : ℕ) * (n : ℝ) ^ betaExp k
        + ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (k * k) * (2 ^ k * (thresh k : ℝ) ^ k
          * (n : ℝ) ^ betaExp k)) :=
        add_le_add (stageI_le hk hn hy') (by push_cast at hII ⊢; exact hII)
    _ ≤ (stageConst k : ℝ) * (n : ℝ) ^ betaExp k := by
        unfold stageConst
        push_cast
        nlinarith [hp, show (0 : ℝ) ≤ (k + 1) * 2 ^ (k * k) * (n : ℝ) ^ betaExp k by positivity]

end QuantumQueryProblems.KDistinctness.Upper
