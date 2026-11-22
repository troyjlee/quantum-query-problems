import QuantumQueryProblems.KDistinctness.Upper.Cost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: exponents, parameters and constants

**Exponents** (plan, "Parameters"). `c_i = 2^{k−1−i}/(2^k − 1)` and `ρ_i = 1 − c_i` (so `ρ_1 = β`
and `ρ_{i+1} = (1 + ρ_i)/2`); the stage-I weights use `e(s) = ½ ∑_{1≤i<s} c_i` and the stage-II
weights `f(s) = ½ + e(s)`. Writing `β = (3·2^{k−2} − 1)/(2^k − 1)` (`betaExp`, the exponent
`beta` of `Main.lean`), the identities are
* `ρ_s − e(s) = β` for `1 ≤ s ≤ k − 1` (`rho_sub_eExp`), from `c_s + e(s) = c_1` by induction;
* `e(t) + 1 − t + ∑_{i ≤ t} ρ_i = β` for `1 ≤ t ≤ k − 1` (`eExp_add_sum_rho`: the matched stage-I
  terms);
* `(m + 1) − ∑_{i ≤ m} ρ_i = 2 f(m + 1)` (`sum_rho_fExp`: the stage-II terms) and `f(s) ≤ β` for
  `s ≤ k`, with equality at `s = k` (`fExp_le_betaExp`).

**Parameters.** `B = 4k(Λ + 1)` with `Λ` the number of labels (`thresh`), and
`r_i = min(⌈n^{ρ_i}⌉, ⌊n/B⌋)` (`rPar`). Then `4k · r ≤ n` for the total size `r`
(`totalSize_rPar_mul_le`), `r_i ≤ 2 n^{ρ_i}` and `n^{ρ_i}/B ≤ r_i + 1` for `n ≥ 1`.

**Constant.** `Λ ≤ k^{k+1} 2^k` (labels inject into raw label data), and the stage bounds add up to
at most `(4k)^{4k²}` (`stage_const_le`).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open Finset

/-! ## Exponents -/

/-- `c_i = 2^{k−1−i}/(2^k − 1)`. -/
noncomputable def cExp (k i : ℕ) : ℝ := (2 : ℝ) ^ (k - 1 - i) / (2 ^ k - 1)

/-- `ρ_i = 1 − c_i = 1 − 2^{k−1−i}/(2^k − 1)`. -/
noncomputable def rho (k i : ℕ) : ℝ := 1 - cExp k i

/-- `e(s) = ½ ∑_{1 ≤ i < s} c_i`, the stage-I weight exponent. -/
noncomputable def eExp (k s : ℕ) : ℝ := (∑ i ∈ range (s - 1), cExp k (i + 1)) / 2

/-- `f(s) = ½ + e(s)`, the stage-II weight exponent. -/
noncomputable def fExp (k s : ℕ) : ℝ := 1 / 2 + eExp k s

/-- `β = (3·2^{k−2} − 1)/(2^k − 1)`, the exponent `beta` of `Main.lean`. -/
noncomputable def betaExp (k : ℕ) : ℝ := (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)

variable {k : ℕ}

theorem two_pow_sub_one_pos (hk : 1 ≤ k) : (0 : ℝ) < 2 ^ k - 1 := by
  have : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

theorem eExp_one (k : ℕ) : eExp k 1 = 0 := by simp [eExp]

theorem cExp_nonneg (k i : ℕ) (hk : 1 ≤ k) : 0 ≤ cExp k i :=
  div_nonneg (by positivity) (two_pow_sub_one_pos hk).le

theorem cExp_le_one (hk : 1 ≤ k) {i : ℕ} (hi : 1 ≤ i) : cExp k i ≤ 1 := by
  have hpos := two_pow_sub_one_pos hk
  rw [cExp, div_le_one hpos]
  have h1 : (2 : ℝ) ^ (k - 1 - i) ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  linarith

theorem rho_nonneg (hk : 1 ≤ k) {i : ℕ} (hi : 1 ≤ i) : 0 ≤ rho k i := by
  have := cExp_le_one hk hi; unfold rho; linarith

theorem rho_le_one (hk : 1 ≤ k) (i : ℕ) : rho k i ≤ 1 := by
  have := cExp_nonneg k i hk; unfold rho; linarith

/-- `c_{i+1} = c_i/2` below the top level. -/
theorem cExp_succ {i : ℕ} (hi : i + 2 ≤ k) : cExp k (i + 1) = cExp k i / 2 := by
  unfold cExp
  rw [div_div, mul_comm (2 ^ k - 1 : ℝ) 2, ← div_div]
  congr 1
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ]
  congr 1
  omega

theorem eExp_succ {s : ℕ} (hs : 1 ≤ s) : eExp k (s + 1) = eExp k s + cExp k s / 2 := by
  unfold eExp
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel, sum_range_succ]
  ring

/-- `c_s + e(s) = c_1` for `1 ≤ s ≤ k − 1`. -/
theorem cExp_add_eExp {s : ℕ} (hs : 1 ≤ s) (hsk : s + 1 ≤ k) : cExp k s + eExp k s = cExp k 1 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp [eExp_one]
    · rw [eExp_succ (by omega), cExp_succ (by omega), ← ih hs0 (by omega)]
      ring

theorem betaExp_eq (hk : 2 ≤ k) : betaExp k = 1 - cExp k 1 := by
  have hpos := two_pow_sub_one_pos (k := k) (by omega)
  have h4 : (2 : ℝ) ^ k = 4 * 2 ^ (k - 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have h1 : (2 : ℝ) ^ (k - 1 - 1) = 2 ^ (k - 2) := by congr 1
  unfold betaExp cExp
  rw [h1, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne', h4]
  ring

/-- **The stage-I exponent identity**: `ρ_s − e(s) = β` for `1 ≤ s ≤ k − 1`. -/
theorem rho_sub_eExp (hk : 2 ≤ k) {s : ℕ} (hs : 1 ≤ s) (hsk : s + 1 ≤ k) :
    rho k s - eExp k s = betaExp k := by
  rw [betaExp_eq hk, ← cExp_add_eExp hs hsk, rho]
  ring

/-- **The matched stage-I exponent identity**: `e(t) + 1 − t + ∑_{i < t} ρ_{i+1} = β` for
`1 ≤ t ≤ k − 1`. -/
theorem eExp_add_sum_rho (hk : 2 ≤ k) {t : ℕ} (ht : 1 ≤ t) (htk : t + 1 ≤ k) :
    eExp k t + 1 - t + ∑ i : Fin t, rho k (i.val + 1) = betaExp k := by
  have hsum : ∑ i : Fin t, rho k (i.val + 1) = t - (2 * eExp k t + cExp k t) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => rho k (i + 1)) t]
    simp only [rho, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    rw [sum_range_succ]
    simp only [eExp, Nat.add_sub_cancel]
    push_cast
    ring
  rw [hsum, ← rho_sub_eExp hk ht htk, rho]
  ring

/-- **The stage-II exponent identity**: `(m + 1) − ∑_{i < m} ρ_{i+1} = 2 f(m + 1)`. -/
theorem sum_rho_fExp (m : ℕ) :
    (m + 1 : ℝ) - ∑ i : Fin m, rho k (i.val + 1) = 2 * fExp k (m + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => rho k (i + 1)) m]
  simp only [rho, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, fExp, eExp,
    Nat.add_sub_cancel]
  ring

theorem eExp_mono (hk : 1 ≤ k) {s t : ℕ} (hst : s ≤ t) : eExp k s ≤ eExp k t := by
  unfold eExp
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : s - 1 ≤ t - 1))
    fun i _ _ => cExp_nonneg k _ hk

/-- **`f(s) ≤ β`** for `s ≤ k` (equality at `s = k`). -/
theorem fExp_le_betaExp (hk : 2 ≤ k) {s : ℕ} (hs : s ≤ k) : fExp k s ≤ betaExp k := by
  have hpos := two_pow_sub_one_pos (k := k) (by omega)
  have htop : fExp k k = betaExp k := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hce := cExp_add_eExp (k := k) (s := k - 1) (by omega) (by omega)
    have hlast : cExp k (k - 1) = 1 / (2 ^ k - 1) := by
      unfold cExp; rw [show k - 1 - (k - 1) = 0 by omega, pow_zero]
    rw [fExp, show k = (k - 1) + 1 by omega, eExp_succ (by omega), ← show k = (k - 1) + 1 by omega,
      betaExp_eq hk]
    have hc1 : cExp k 1 = 2 ^ (k - 2) / (2 ^ k - 1) := by
      unfold cExp; congr 2
    have h4 : (2 : ℝ) ^ k = 4 * 2 ^ (k - 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have he : eExp k (k - 1) = cExp k 1 - cExp k (k - 1) := by linarith
    rw [he, hlast, hc1]
    field_simp
    rw [h4]
    ring
  rw [← htop, fExp, fExp]
  linarith [eExp_mono (k := k) (by omega) hs]

theorem betaExp_pos (hk : 2 ≤ k) : 0 < betaExp k := by
  have hpos := two_pow_sub_one_pos (k := k) (by omega)
  unfold betaExp
  have : (1 : ℝ) ≤ 2 ^ (k - 2) := one_le_pow₀ (by norm_num)
  exact div_pos (by linarith) hpos

theorem betaExp_le_one (hk : 2 ≤ k) : betaExp k ≤ 1 := by
  rw [betaExp_eq hk]; linarith [cExp_nonneg k 1 (by omega)]

/-! ## Parameters -/

/-- The threshold `B = 4k(Λ + 1)`, `Λ` the number of labels. -/
def thresh (k : ℕ) : ℕ := 4 * k * (Fintype.card (Label k) + 1)

/-- **The part sizes** `r_i = min(⌈n^{ρ_i}⌉, ⌊n/B⌋)`. -/
noncomputable def rPar (k n : ℕ) (i : ℕ) : ℕ := min ⌈(n : ℝ) ^ rho k i⌉₊ (n / thresh k)

theorem le_thresh (k : ℕ) : 4 * k ≤ thresh k := by
  unfold thresh; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem thresh_pos (hk : 1 ≤ k) : 0 < thresh k := by have := le_thresh k; omega

/-- The total size of a vertex of `V_1`, times `4k`, is at most `n`. -/
theorem totalSize_rPar_mul_le (k n : ℕ) : totalSize k (rPar k n) * (4 * k) ≤ n := by
  have h1 : totalSize k (rPar k n) ≤ Fintype.card (Label k) * (n / thresh k) := by
    unfold totalSize
    calc ∑ ℓ : Label k, rPar k n ℓ.level ≤ ∑ _ℓ : Label k, n / thresh k :=
          sum_le_sum fun ℓ _ => min_le_right _ _
      _ = _ := by simp
  calc totalSize k (rPar k n) * (4 * k)
      ≤ Fintype.card (Label k) * (n / thresh k) * (4 * k) := Nat.mul_le_mul_right _ h1
    _ = n / thresh k * (4 * k * Fintype.card (Label k)) := by ring
    _ ≤ n / thresh k * thresh k :=
        Nat.mul_le_mul_left _ (by unfold thresh; exact Nat.mul_le_mul_left _ (Nat.le_succ _))
    _ ≤ n := Nat.div_mul_le_self n _

/-- `r_i ≤ 2 n^{ρ_i}`. -/
theorem rPar_le {n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {i : ℕ} (hi : 1 ≤ i) :
    (rPar k n i : ℝ) ≤ 2 * (n : ℝ) ^ rho k i := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ rho k i :=
    Real.one_le_rpow (by exact_mod_cast hn) (rho_nonneg hk hi)
  have h2 : (rPar k n i : ℝ) ≤ ⌈(n : ℝ) ^ rho k i⌉₊ := by exact_mod_cast min_le_left _ _
  have h3 : (⌈(n : ℝ) ^ rho k i⌉₊ : ℝ) < (n : ℝ) ^ rho k i + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-- `n^{ρ_i}/B ≤ r_i + 1`. -/
theorem le_rPar_add_one {n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (i : ℕ) :
    (n : ℝ) ^ rho k i / thresh k ≤ rPar k n i + 1 := by
  have hB : (1 : ℝ) ≤ thresh k := by exact_mod_cast thresh_pos hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ (n : ℝ) ^ rho k i := by positivity
  have hdiv : (n : ℝ) ^ rho k i / thresh k ≤ (n : ℝ) ^ rho k i := div_le_self hp hB
  rcases min_choice ⌈(n : ℝ) ^ rho k i⌉₊ (n / thresh k) with h | h
  · rw [rPar, h]
    have := Nat.le_ceil ((n : ℝ) ^ rho k i)
    linarith
  · rw [rPar, h]
    have hle : (n : ℝ) ^ rho k i ≤ n := by
      calc (n : ℝ) ^ rho k i ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (rho_le_one hk i)
        _ = n := Real.rpow_one _
    have hlt : (n : ℝ) / thresh k < ((n / thresh k : ℕ) : ℝ) + 1 := by
      have hlt : n < n / thresh k * thresh k + thresh k := Nat.lt_div_mul_add (thresh_pos hk)
      have hBpos : (0 : ℝ) < thresh k := by linarith
      rw [div_lt_iff₀ hBpos]
      have : (n : ℝ) < ((n / thresh k : ℕ) : ℝ) * thresh k + thresh k := by exact_mod_cast hlt
      linarith
    calc (n : ℝ) ^ rho k i / thresh k ≤ n / thresh k :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ ≤ _ := hlt.le

/-! ## The constant -/

/-- Labels inject into raw label data: `Λ ≤ k · k^k · 2^k`. -/
theorem card_label_le (k : ℕ) : Fintype.card (Label k) ≤ k ^ (k + 1) * 2 ^ k := by
  calc Fintype.card (Label k) ≤ Fintype.card (RawLabel k) := Fintype.card_subtype_le _
    _ ≤ Fintype.card (Fin k × (Fin k → Fin k) × Finset (Fin k)) := by
        refine Fintype.card_le_of_injective (fun ℓ => (ℓ.level, ℓ.pre, ℓ.D)) ?_
        rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
    _ = k ^ (k + 1) * 2 ^ k := by
        simp [Fintype.card_prod, Fintype.card_finset, pow_succ]
        ring

/-- The constant collected from the stage bounds. -/
def stageConst (k : ℕ) : ℕ :=
  2 ^ (k + 1) * Fintype.card (Label k)
    + 2 ^ (3 * k) * k ^ k * Fintype.card (Label k) ^ (k + 1)
    + (k + 1) * 2 ^ (k * k) * (1 + 2 ^ k * thresh k ^ k)

theorem pow_le_pow_of_le {a m m' : ℕ} (ha : 1 ≤ a) (h : m ≤ m') : a ^ m ≤ a ^ m' :=
  Nat.pow_le_pow_right ha h

/-- **The constant**: the stage bounds add up to at most `(4k)^{4k²}`, and so does `2B`. -/
theorem stageConst_le (hk : 2 ≤ k) :
    stageConst k ≤ (4 * k) ^ (4 * k ^ 2) ∧ 2 * thresh k ≤ (4 * k) ^ (4 * k ^ 2) := by
  set L := Fintype.card (Label k)
  have hL : L ≤ k ^ (k + 1) * 2 ^ k := card_label_le k
  have hk1 : 1 ≤ k := by omega
  have hkpow : 1 ≤ k ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have h2pow : ∀ m, 1 ≤ 2 ^ m := fun m => Nat.one_le_two_pow
  have hB : thresh k ≤ 2 ^ (k + 3) * k ^ (k + 2) := by
    unfold thresh
    calc 4 * k * (L + 1) ≤ 4 * k * (2 * (k ^ (k + 1) * 2 ^ k)) := by
          refine Nat.mul_le_mul_left _ ?_
          have : 1 ≤ k ^ (k + 1) * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
          omega
      _ = 2 ^ (k + 3) * k ^ (k + 2) := by ring
  have hfour : (4 * k) ^ (4 * k ^ 2) = 2 ^ (8 * k ^ 2) * k ^ (4 * k ^ 2) := by
    rw [mul_pow, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  set M := 2 ^ (2 * k ^ 2 + 5 * k) * k ^ (k ^ 2 + 3 * k + 1) with hM
  have hk2 : 2 ^ k ≥ k + 1 := Nat.lt_two_pow_self
  -- the four pieces
  have t1 : 2 ^ (k + 1) * L ≤ M := by
    calc 2 ^ (k + 1) * L ≤ 2 ^ (k + 1) * (k ^ (k + 1) * 2 ^ k) := Nat.mul_le_mul_left _ hL
      _ = 2 ^ (2 * k + 1) * k ^ (k + 1) := by ring
      _ ≤ M := Nat.mul_le_mul (pow_le_pow_of_le (by norm_num) (by nlinarith))
          (pow_le_pow_of_le hk1 (by nlinarith))
  have t2 : 2 ^ (3 * k) * k ^ k * L ^ (k + 1) ≤ M := by
    calc 2 ^ (3 * k) * k ^ k * L ^ (k + 1)
        ≤ 2 ^ (3 * k) * k ^ k * (k ^ (k + 1) * 2 ^ k) ^ (k + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
      _ = 2 ^ (3 * k + k * (k + 1)) * k ^ (k + (k + 1) * (k + 1)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]; ring
      _ ≤ M := Nat.mul_le_mul (pow_le_pow_of_le (by norm_num) (by nlinarith))
          (pow_le_pow_of_le hk1 (by nlinarith))
  have t3 : (k + 1) * 2 ^ (k * k) * 1 ≤ M := by
    calc (k + 1) * 2 ^ (k * k) * 1 ≤ 2 ^ k * 2 ^ (k * k) * 1 := by
          rw [mul_one, mul_one]; exact Nat.mul_le_mul_right _ hk2
      _ = 2 ^ (k + k * k) * 1 := by rw [pow_add]
      _ ≤ M := Nat.mul_le_mul (pow_le_pow_of_le (by norm_num) (by nlinarith))
          (Nat.one_le_pow _ _ (by omega))
  have t4 : (k + 1) * 2 ^ (k * k) * (2 ^ k * thresh k ^ k) ≤ M := by
    calc (k + 1) * 2 ^ (k * k) * (2 ^ k * thresh k ^ k)
        ≤ 2 ^ k * 2 ^ (k * k) * (2 ^ k * (2 ^ (k + 3) * k ^ (k + 2)) ^ k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hk2)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _))
      _ = 2 ^ (k + k * k + k + (k + 3) * k) * k ^ ((k + 2) * k) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ M := Nat.mul_le_mul (pow_le_pow_of_le (by norm_num) (by nlinarith))
          (pow_le_pow_of_le hk1 (by nlinarith))
  have h4M : 4 * M ≤ (4 * k) ^ (4 * k ^ 2) := by
    rw [hfour, hM, show 4 * (2 ^ (2 * k ^ 2 + 5 * k) * k ^ (k ^ 2 + 3 * k + 1))
      = 2 ^ (2 * k ^ 2 + 5 * k + 2) * k ^ (k ^ 2 + 3 * k + 1) by ring]
    exact Nat.mul_le_mul (pow_le_pow_of_le (by norm_num) (by nlinarith))
      (pow_le_pow_of_le hk1 (by nlinarith))
  refine ⟨?_, ?_⟩
  · change 2 ^ (k + 1) * L + 2 ^ (3 * k) * k ^ k * L ^ (k + 1)
      + (k + 1) * 2 ^ (k * k) * (1 + 2 ^ k * thresh k ^ k) ≤ _
    rw [mul_add]
    omega
  · calc 2 * thresh k ≤ 2 * (2 ^ (k + 3) * k ^ (k + 2)) := Nat.mul_le_mul_left _ hB
      _ = 2 ^ (k + 4) * k ^ (k + 2) := by ring
      _ ≤ (4 * k) ^ (4 * k ^ 2) := by
          rw [hfour]
          exact Nat.mul_le_mul (pow_le_pow_of_le (by norm_num) (by nlinarith))
            (pow_le_pow_of_le hk1 (by nlinarith))

end QuantumQueryProblems.KDistinctness.Upper
