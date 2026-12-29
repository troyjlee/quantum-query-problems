import QuantumQueryProblems.FourCycle.Lower.Parameters
import QuantumQueryProblems.FourCycle.Improved.CompTotal

/-!
# Choosing the parameters (improved bound)

The parameter evaluation for the improved comparison map (RESOLVENT.md §4). The edge
density is the same as in Lee's argument, `p = n^{-2/3}/100` (`qOf`), but the amount of
averaging is the new scale `R = n^{1/4}` (`ROfI`), so that `t = 1/R` beats the resolvent
sums. Writing `n = e^{12}` (the twelfth root `e = n^{1/12}`), the parameters are
`p = e^{-8}/100`, `R = e³` and `np = e⁴/100`; the target exponent `13/12` becomes
`n^{-13/6} = e^{-26}`.

* **Parameters.** For `n ≥ 10⁶`: `np ≥ 1` (`one_le_n_mul_p`, reused), `1000n²p³ ≤ 1`
  (`thousand_mul_le`, reused), `1 ≤ R` (`one_le_ROfI`) and `96 ≤ R²` (`ROfI_sq_ge_96`).
* **Degree threshold.** `dThr ≤ 5np`, whence `dThr² + n ≤ 2e^{12}` and
  `9dThr² + n ≤ 10e^{12}` (`dThr_sq_add_n_le`, `nine_dThr_sq_add_n_le`).
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle

/-! ## The parameters and the twelfth root -/

/-- **The amount of averaging** `R = n^{1/4}`, the new scale of RESOLVENT.md §4. -/
noncomputable def ROfI (n : ℕ) : ℝ := ((n : ℝ)) ^ ((1 : ℝ) / 4)

/-- `N^{k/12} = (N^{1/12})^k`. -/
private lemma rpow_twelfth {N : ℝ} (hN : 0 < N) (k : ℕ) :
    N ^ ((k : ℝ) / 12) = (N ^ ((1 : ℝ) / 12)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1
  ring

/-- `np = e⁴/100` in terms of the twelfth root. -/
private lemma n_mul_p_eq_I {n : ℕ} {e : ℝ} (he : 1 ≤ e) (hN : (n : ℝ) = e ^ 12)
    (hp : (qOf n).p = (e ^ 8)⁻¹ / 100) : (n : ℝ) * (qOf n).p = e ^ 4 / 100 := by
  have e0 : 0 < e := by linarith
  rw [hN, hp]
  field_simp

/-- Twelfth roots: for `n ≥ 1`, `n = e^{12}` with `e ≥ 1`, `p = e^{-8}/100`, `R = e³`,
`np = e⁴/100` and `n^{-13/6} = e^{-26}`. -/
private lemma exists_twelfth_root {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : ℝ, 1 ≤ e ∧ (n : ℝ) = e ^ 12 ∧ (qOf n).p = (e ^ 8)⁻¹ / 100
      ∧ ROfI n = e ^ 3 ∧ (n : ℝ) * (qOf n).p = e ^ 4 / 100
      ∧ (n : ℝ) ^ (-(13 / 6 : ℝ)) = (e ^ 26)⁻¹ := by
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n := by linarith
  have h12 : (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 12 := by
    have h := rpow_twelfth hN 12
    norm_num at h
    exact h
  have hp8 : (qOf n).p = (((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 8)⁻¹ / 100 := by
    have h := rpow_twelfth hN 8
    norm_num at h
    rw [qOf_p, pOf_eq hn, Real.rpow_neg hN.le, h]
  have he1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := Real.one_le_rpow hN1 (by norm_num)
  refine ⟨(n : ℝ) ^ ((1 : ℝ) / 12), he1, h12, hp8, ?_, ?_, ?_⟩
  · have h := rpow_twelfth hN 3
    norm_num at h
    rw [ROfI, h]
  · exact n_mul_p_eq_I he1 h12 hp8
  · have h := rpow_twelfth hN 26
    norm_num at h
    rw [Real.rpow_neg hN.le, h]

/-- For `n ≥ 10⁶`, the twelfth root `e = n^{1/12}` has `e⁴ ≥ 100` (as `100³ = 10⁶ ≤ e¹²`). -/
private lemma hundred_le_e4 {n : ℕ} (hn : 10 ^ 6 ≤ n) {e : ℝ} (he : 1 ≤ e)
    (hN : (n : ℝ) = e ^ 12) : 100 ≤ e ^ 4 := by
  have hN6 : (10 : ℝ) ^ 6 ≤ n := by exact_mod_cast hn
  refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  rw [← pow_mul]
  norm_num
  linarith

/-- **`1 ≤ R`** for `n ≥ 1`. -/
theorem one_le_ROfI {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ROfI n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- **`96 ≤ R²`** for `n ≥ 10⁶`. -/
theorem ROfI_sq_ge_96 {n : ℕ} (hn : 10 ^ 6 ≤ n) : 96 ≤ ROfI n ^ 2 := by
  obtain ⟨e, he, hN, -, hR, -, -⟩ := exists_twelfth_root (le_trans (by norm_num) hn)
  have he4 := hundred_le_e4 hn he hN
  have hR2 : ROfI n ^ 2 = e ^ 6 := by rw [hR, ← pow_mul]
  have he46 : e ^ 4 ≤ e ^ 6 := pow_le_pow_right₀ he (by norm_num)
  rw [hR2]
  linarith

/-- `n⁷ = e⁸⁴` in terms of the twelfth root. -/
private lemma n_pow_seven {n : ℕ} {e : ℝ} (hn : (n : ℝ) = e ^ 12) :
    (n : ℝ) ^ 7 = e ^ 84 := by rw [hn, ← pow_mul]

/-! ## The degree threshold -/

/-- `dThr ≤ 5np` when `np ≥ 1`. -/
private lemma dThr_cast_le {n : ℕ} {q : Density} (h1 : 1 ≤ (n : ℝ) * q.p) :
    (dThr n q : ℝ) ≤ 5 * (n : ℝ) * q.p := by
  have hp0 : (0 : ℝ) ≤ q.p := q.pos.le
  have h4 : ((dThr n q : ℕ) : ℝ) < 4 * (n : ℝ) * q.p + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hp0)
  have hnn : (0 : ℝ) ≤ (dThr n q : ℝ) := by positivity
  nlinarith

/-- `dThr² + n ≤ 2e^{12}` in terms of the twelfth root, when `np = e⁴/100 ≥ 1`. -/
private lemma dThr_sq_add_n_le {n : ℕ} {e : ℝ} (he : 1 ≤ e) (hN : (n : ℝ) = e ^ 12)
    (h1 : 1 ≤ (n : ℝ) * (qOf n).p) (hnp : (n : ℝ) * (qOf n).p = e ^ 4 / 100) :
    (dThr n (qOf n) : ℝ) ^ 2 + (n : ℝ) ≤ 2 * e ^ 12 := by
  have hd := dThr_cast_le (q := qOf n) h1
  rw [mul_assoc, hnp] at hd
  have hdnn : (0 : ℝ) ≤ (dThr n (qOf n) : ℝ) := by positivity
  have hd20 : ((dThr n (qOf n) : ℝ)) ≤ e ^ 4 / 20 := by linarith
  have he42 : (0 : ℝ) ≤ e ^ 4 / 20 := div_nonneg (pow_nonneg (by linarith) 4) (by norm_num)
  have hd2 : ((dThr n (qOf n) : ℝ)) * (dThr n (qOf n) : ℝ)
      ≤ (e ^ 4 / 20) * (e ^ 4 / 20) :=
    mul_le_mul hd20 hd20 hdnn he42
  have hd8 : (e ^ 4 / 20) ^ 2 = e ^ 8 / 400 := by ring
  have he812 : e ^ 8 ≤ e ^ 12 := pow_le_pow_right₀ he (by norm_num)
  have he40 : (0 : ℝ) ≤ e ^ 4 := pow_nonneg (by linarith) 4
  rw [hN]
  nlinarith

/-- `9dThr² + n ≤ 10e^{12}` in terms of the twelfth root, when `np = e⁴/100 ≥ 1`. -/
private lemma nine_dThr_sq_add_n_le {n : ℕ} {e : ℝ} (he : 1 ≤ e) (hN : (n : ℝ) = e ^ 12)
    (h1 : 1 ≤ (n : ℝ) * (qOf n).p) (hnp : (n : ℝ) * (qOf n).p = e ^ 4 / 100) :
    9 * ((dThr n (qOf n) : ℝ) ^ 2) + (n : ℝ) ≤ 10 * e ^ 12 := by
  have hd := dThr_cast_le (q := qOf n) h1
  rw [mul_assoc, hnp] at hd
  have hdnn : (0 : ℝ) ≤ (dThr n (qOf n) : ℝ) := by positivity
  have hd20 : ((dThr n (qOf n) : ℝ)) ≤ e ^ 4 / 20 := by linarith
  have he42 : (0 : ℝ) ≤ e ^ 4 / 20 := div_nonneg (pow_nonneg (by linarith) 4) (by norm_num)
  have hd2 : ((dThr n (qOf n) : ℝ)) * (dThr n (qOf n) : ℝ)
      ≤ (e ^ 4 / 20) * (e ^ 4 / 20) :=
    mul_le_mul hd20 hd20 hdnn he42
  have hd8 : (e ^ 4 / 20) ^ 2 = e ^ 8 / 400 := by ring
  have he812 : e ^ 8 ≤ e ^ 12 := pow_le_pow_right₀ he (by norm_num)
  have he40 : (0 : ℝ) ≤ e ^ 4 := pow_nonneg (by linarith) 4
  rw [hN]
  nlinarith

/-! ## The family constants at the parameters -/

/-- The common monomial facts for `e ≥ 1`: every monomial `e^b` and `(e^b)⁻¹` with
`b ≤ k` is at most `e^k`. -/
private lemma mono_e {e : ℝ} (he : 1 ≤ e) {b k : ℕ} (hbk : b ≤ k) :
    e ^ b ≤ e ^ k := pow_le_pow_right₀ he hbk

/-- **`p2hK₁ ≤ 5000e⁶`** at the parameters: after the twelfth-root substitution every
term of the order-zero part is a positive multiple of `e^b` or `(e^b)⁻¹` with `b ≤ 6`,
dominated by `e⁶`. -/
private lemma p2hK₁_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3) :
    p2hK₁ n q R ≤ 5000 * e ^ 6 := by
  have hR2 : R ^ 2 = e ^ 6 := by rw [hR, ← pow_mul]
  have hi2 : (R⁻¹ : ℝ) ^ 2 = (e ^ 6)⁻¹ := by rw [hR, inv_pow, ← pow_mul]
  have hi1 : (R⁻¹ : ℝ) = (e ^ 3)⁻¹ := by rw [hR]
  have hsplit : p2hK₁ n q R = 4704 * e ^ 6 + (192 * 56 / 100) * e ^ 1
      + (192 * 4 / 100 / 100) * (e ^ 1)⁻¹ + (1600 / 100 / 100) * e ^ 2
      + (32 * 28 / 100) * e ^ 4 + (32 * 224 / 100) * (e ^ 2)⁻¹
      + (32 * 2 / 100 / 100) * e ^ 2 + (32 * 16 / 100 / 100) * (e ^ 4)⁻¹
      + (48 / 100 / 100) * e ^ 5 := by
    have hne : e ≠ 0 := by
      have : (0 : ℝ) < e := by linarith
      exact ne_of_gt this
    unfold p2hK₁
    rw [hn, hq, hR2, hi2, hi1, hR]
    field_simp
    ring
  rw [hsplit]
  have he6 : (1 : ℝ) ≤ e ^ 6 :=
    le_trans (show (1 : ℝ) ≤ e ^ 1 by rw [pow_one]; exact he) (mono_e he (by norm_num))
  have he60 : (0 : ℝ) ≤ e ^ 6 := le_trans (by norm_num) he6
  have h1 : e ^ 1 ≤ e ^ 6 := mono_e he (by norm_num)
  have h2 : e ^ 2 ≤ e ^ 6 := mono_e he (by norm_num)
  have h4 : e ^ 4 ≤ e ^ 6 := mono_e he (by norm_num)
  have h5 : e ^ 5 ≤ e ^ 6 := mono_e he (by norm_num)
  have hn1 : (1 : ℝ) ≤ e ^ 1 := by rw [pow_one]; exact he
  have hn2 : (1 : ℝ) ≤ e ^ 2 :=
    le_trans (show (1 : ℝ) ≤ e ^ 1 by rw [pow_one]; exact he) (mono_e he (by norm_num))
  have hn4 : (1 : ℝ) ≤ e ^ 4 :=
    le_trans (show (1 : ℝ) ≤ e ^ 1 by rw [pow_one]; exact he) (mono_e he (by norm_num))
  have hi1' : (e ^ 1)⁻¹ ≤ e ^ 6 := le_trans (inv_le_one_of_one_le₀ hn1) he6
  have hi2' : (e ^ 2)⁻¹ ≤ e ^ 6 := le_trans (inv_le_one_of_one_le₀ hn2) he6
  have hi4' : (e ^ 4)⁻¹ ≤ e ^ 6 := le_trans (inv_le_one_of_one_le₀ hn4) he6
  linarith

/-- **`b1qK₁ ≤ 144e²`** at the parameters. -/
private lemma b1qK₁_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3) :
    b1qK₁ n q R ≤ 144 * e ^ 2 := by
  have hi2 : (R⁻¹ : ℝ) ^ 2 = (e ^ 6)⁻¹ := by rw [hR, inv_pow, ← pow_mul]
  have hi1 : (R⁻¹ : ℝ) = (e ^ 3)⁻¹ := by rw [hR]
  have hsplit : b1qK₁ n q R = (256 * 56 / 100) * e ^ 1
      + (256 * 4 / 100 / 100) * (e ^ 1)⁻¹ + (256 / 100 / 100) * e ^ 2
      + (256 / 100 / 100) * (e ^ 1)⁻¹ := by
    have hne : e ≠ 0 := by
      have : (0 : ℝ) < e := by linarith
      exact ne_of_gt this
    unfold b1qK₁
    rw [hn, hq, hi2, hi1, hR]
    field_simp
  rw [hsplit]
  have he2 : (1 : ℝ) ≤ e ^ 2 :=
    le_trans (show (1 : ℝ) ≤ e ^ 1 by rw [pow_one]; exact he) (mono_e he (by norm_num))
  have he20 : (0 : ℝ) ≤ e ^ 2 := le_trans (by norm_num) he2
  have h1 : e ^ 1 ≤ e ^ 2 := mono_e he (by norm_num)
  have hn1 : (1 : ℝ) ≤ e ^ 1 := by rw [pow_one]; exact he
  have hi1' : (e ^ 1)⁻¹ ≤ e ^ 2 := le_trans (inv_le_one_of_one_le₀ hn1) he2
  linarith

/-- **`p2qK₁ ≤ 13000e⁻⁶`** at the parameters: the dominant term is
`256·p·R⁻²·4704R² = 12042e⁻⁸`, and every other term is smaller. -/
private lemma p2qK₁_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3) :
    p2qK₁ n q R ≤ 13000 * (e ^ 6)⁻¹ := by
  have hR2 : R ^ 2 = e ^ 6 := by rw [hR, ← pow_mul]
  have hi2 : (R⁻¹ : ℝ) ^ 2 = (e ^ 6)⁻¹ := by rw [hR, inv_pow, ← pow_mul]
  have hi1 : (R⁻¹ : ℝ) = (e ^ 3)⁻¹ := by rw [hR]
  have hsplit : p2qK₁ n q R = (256 * 4704 / 100) * (e ^ 8)⁻¹
      + (256 * 192 * 56 / 100 / 100) * (e ^ 13)⁻¹
      + (256 * 192 * 4 / 100 / 100 / 100) * (e ^ 15)⁻¹
      + (256 * 1600 / 100 / 100 / 100) * (e ^ 12)⁻¹
      + (256 * 32 * 28 / 100 / 100) * (e ^ 10)⁻¹
      + (256 * 32 * 224 / 100 / 100) * (e ^ 16)⁻¹
      + (256 * 32 * 2 / 100 / 100 / 100) * (e ^ 12)⁻¹
      + (256 * 32 * 16 / 100 / 100 / 100) * (e ^ 18)⁻¹
      + (256 * 48 / 100 / 100 / 100) * (e ^ 9)⁻¹
      + (256 * 56 / 100 / 100) * (e ^ 7)⁻¹
      + (256 * 4 / 100 / 100 / 100) * (e ^ 9)⁻¹
      + (1024 / 100 / 100 / 100) * (e ^ 6)⁻¹
      + (2048 * 56 / 100 / 100) * (e ^ 10)⁻¹
      + (2048 * 4 / 100 / 100 / 100) * (e ^ 12)⁻¹
      + (4096 / 100 / 100 / 100) * (e ^ 9)⁻¹
      + (192 * 256 * 56 / 100 / 100) * (e ^ 13)⁻¹
      + (192 * 256 * 4 / 100 / 100 / 100) * (e ^ 15)⁻¹
      + (192 * 256 / 100 / 100 / 100) * (e ^ 12)⁻¹
      + (192 * 256 / 100 / 100 / 100) * (e ^ 15)⁻¹
      + (128 * 256 * 56 / 100 / 100) * (e ^ 16)⁻¹
      + (128 * 256 * 4 / 100 / 100 / 100) * (e ^ 18)⁻¹
      + (128 * 256 / 100 / 100 / 100) * (e ^ 15)⁻¹
      + (128 * 256 / 100 / 100 / 100) * (e ^ 18)⁻¹
      + (25600 / 100 / 100 / 100) * (e ^ 12)⁻¹
      + (3072 / 100 / 100 / 100) * (e ^ 9)⁻¹
      + (4096 / 100 / 100 / 100) * (e ^ 12)⁻¹ := by
    have hne : e ≠ 0 := by
      have : (0 : ℝ) < e := by linarith
      exact ne_of_gt this
    unfold p2qK₁
    rw [hn, hq, hR2, hi2, hi1, hR]
    field_simp
    ring
  rw [hsplit]
  have he0 : (0 : ℝ) < e := by linarith
  have h6 : (0 : ℝ) < e ^ 6 := pow_pos he0 6
  have hinv : ∀ b : ℕ, 6 ≤ b → (e ^ b)⁻¹ ≤ (e ^ 6)⁻¹ := by
    intro b hb
    exact inv_anti₀ h6 (pow_le_pow_right₀ he hb)
  have h7 := hinv 7 (by norm_num)
  have h8 := hinv 8 (by norm_num)
  have h9 := hinv 9 (by norm_num)
  have h10 := hinv 10 (by norm_num)
  have h12 := hinv 12 (by norm_num)
  have h13 := hinv 13 (by norm_num)
  have h15 := hinv 15 (by norm_num)
  have h16 := hinv 16 (by norm_num)
  have h18 := hinv 18 (by norm_num)
  have h6i : (0 : ℝ) ≤ (e ^ 6)⁻¹ := (inv_pos.mpr h6).le
  linarith

/-- **`p2hK₂ ≤ 182e⁴⁰`** at the parameters, given the degree-threshold bounds
`dThr² + n ≤ 2e¹²` and `9dThr² + n ≤ 10e¹²`. -/
private lemma p2hK₂_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3)
    (hx : (dThr n q : ℝ) ^ 2 + (n : ℝ) ≤ 2 * e ^ 12)
    (hy : 9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ) ≤ 10 * e ^ 12) :
    p2hK₂ n q R ≤ 182 * e ^ 40 := by
  have hi2 : (R⁻¹ : ℝ) ^ 2 = (e ^ 6)⁻¹ := by rw [hR, inv_pow, ← pow_mul]
  rw [hn] at hx hy
  calc p2hK₂ n q R
      ≤ 4 * (57456 * e ^ 3 * (((e ^ 8)⁻¹ / 100) ^ 2) * (2 * e ^ 12) * ((e ^ 12) ^ 3)
          + 256 * ((e ^ 8)⁻¹ / 100) * ((e ^ 12) ^ 4))
        + 192 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ * (48 * (((e ^ 8)⁻¹ / 100) ^ 2)
            * (10 * e ^ 12) * ((e ^ 12) ^ 3) + 192 * ((e ^ 8)⁻¹ / 100) * ((e ^ 12) ^ 3)
          + 512 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((e ^ 12) ^ 4))
        + 32 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ * (24 * e ^ 3 * (((e ^ 8)⁻¹ / 100) ^ 2)
            * (10 * e ^ 12) * ((e ^ 12) ^ 3)
          + 192 * (((e ^ 8)⁻¹ / 100) ^ 2) * (10 * e ^ 12) * ((e ^ 12) ^ 3)
          + 864 * ((e ^ 8)⁻¹ / 100) * ((e ^ 12) ^ 3)
          + 2304 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((e ^ 12) ^ 4))
        + 4 * (e ^ 6)⁻¹ * (120 * (6 * ((e ^ 8)⁻¹ / 100) * (4 * (e ^ 12))
            + 4 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((4 * (e ^ 12)) ^ 2))
          + 32 * (((e ^ 8)⁻¹ / 100) ^ 3) * (4 * (e ^ 12))) * ((e ^ 12) ^ 2) := by
        unfold p2hK₂
        rw [hn, hq, hi2, hR]
        gcongr
    _ ≤ 182 * e ^ 40 := by
        have hne : e ≠ 0 := by
          have : (0 : ℝ) < e := by linarith
          exact ne_of_gt this
        rw [show 4 * (57456 * e ^ 3 * (((e ^ 8)⁻¹ / 100) ^ 2) * (2 * e ^ 12) * ((e ^ 12) ^ 3)
            + 256 * ((e ^ 8)⁻¹ / 100) * ((e ^ 12) ^ 4))
          + 192 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ * (48 * (((e ^ 8)⁻¹ / 100) ^ 2)
              * (10 * e ^ 12) * ((e ^ 12) ^ 3) + 192 * ((e ^ 8)⁻¹ / 100) * ((e ^ 12) ^ 3)
            + 512 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((e ^ 12) ^ 4))
          + 32 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ * (24 * e ^ 3 * (((e ^ 8)⁻¹ / 100) ^ 2)
              * (10 * e ^ 12) * ((e ^ 12) ^ 3)
            + 192 * (((e ^ 8)⁻¹ / 100) ^ 2) * (10 * e ^ 12) * ((e ^ 12) ^ 3)
            + 864 * ((e ^ 8)⁻¹ / 100) * ((e ^ 12) ^ 3)
            + 2304 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((e ^ 12) ^ 4))
          + 4 * (e ^ 6)⁻¹ * (120 * (6 * ((e ^ 8)⁻¹ / 100) * (4 * (e ^ 12))
              + 4 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((4 * (e ^ 12)) ^ 2))
            + 32 * (((e ^ 8)⁻¹ / 100) ^ 3) * (4 * (e ^ 12))) * ((e ^ 12) ^ 2)
          = (459648 / 10000) * e ^ 35 + (1024 / 100) * e ^ 40
            + (92160 / 1000000) * e ^ 18 + (36864 / 10000) * e ^ 14
            + (98304 / 1000000) * e ^ 18 + (7680 / 1000000) * e ^ 21
            + (61440 / 1000000) * e ^ 18 + (73728 / 1000000) * e ^ 18
            + (27648 / 10000) * e ^ 14 + (11520 / 100) * e ^ 22
            + (30720 / 10000) * e ^ 26 + (512 / 1000000) * e ^ 6 from by
          field_simp
          ring]
        have h6 : e ^ 6 ≤ e ^ 40 := mono_e he (by norm_num)
        have h14 : e ^ 14 ≤ e ^ 40 := mono_e he (by norm_num)
        have h18 : e ^ 18 ≤ e ^ 40 := mono_e he (by norm_num)
        have h21 : e ^ 21 ≤ e ^ 40 := mono_e he (by norm_num)
        have h22 : e ^ 22 ≤ e ^ 40 := mono_e he (by norm_num)
        have h26 : e ^ 26 ≤ e ^ 40 := mono_e he (by norm_num)
        have h35 : e ^ 35 ≤ e ^ 40 := mono_e he (by norm_num)
        have h40 : (0 : ℝ) ≤ e ^ 40 :=
          le_trans (by norm_num) (le_trans (show (1 : ℝ) ≤ e ^ 1 by rw [pow_one]; exact he)
            (mono_e he (by norm_num)))
        linarith

/-- **`b1qK₂ ≤ 40e²⁰`** at the parameters, given `9dThr² + n ≤ 10e¹²`. -/
private lemma b1qK₂_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3)
    (hy : 9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ) ≤ 10 * e ^ 12) :
    b1qK₂ n q R ≤ 40 * e ^ 20 := by
  have hi2 : (R⁻¹ : ℝ) ^ 2 = (e ^ 6)⁻¹ := by rw [hR, inv_pow, ← pow_mul]
  rw [hn] at hy
  calc b1qK₂ n q R
      ≤ 256 * (e ^ 6)⁻¹ * ((e ^ 8)⁻¹ / 100) * (48 * (((e ^ 8)⁻¹ / 100) ^ 2)
          * (10 * e ^ 12) * ((e ^ 12) ^ 3) + 192 * ((e ^ 8)⁻¹ / 100) * ((e ^ 12) ^ 3)
        + 512 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((e ^ 12) ^ 4))
        + 128 * (e ^ 6)⁻¹ * (e ^ 6)⁻¹ * (6 * ((e ^ 8)⁻¹ / 100) * (4 * (e ^ 12))
          + 4 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((4 * (e ^ 12)) ^ 2))
          * (e ^ 12) * (e ^ 12) := by
        unfold b1qK₂
        rw [hn, hq, hi2]
        gcongr
    _ ≤ 40 * e ^ 20 := by
        have hne : e ≠ 0 := by
          have : (0 : ℝ) < e := by linarith
          exact ne_of_gt this
        rw [show 256 * (e ^ 6)⁻¹ * ((e ^ 8)⁻¹ / 100) * (48 * (((e ^ 8)⁻¹ / 100) ^ 2)
              * (10 * e ^ 12) * ((e ^ 12) ^ 3) + 192 * ((e ^ 8)⁻¹ / 100) * ((e ^ 12) ^ 3)
            + 512 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((e ^ 12) ^ 4))
            + 128 * (e ^ 6)⁻¹ * (e ^ 6)⁻¹ * (6 * ((e ^ 8)⁻¹ / 100) * (4 * (e ^ 12))
              + 4 * (((e ^ 8)⁻¹ / 100) ^ 2) * ((4 * (e ^ 12)) ^ 2))
            * (e ^ 12) * (e ^ 12)
          = (122880 / 1000000) * e ^ 18 + (49152 / 10000) * e ^ 14
            + (131072 / 1000000) * e ^ 18 + (3072 / 100) * e ^ 16
            + (8192 / 10000) * e ^ 20 from by
          field_simp
          ring]
        have h14 : e ^ 14 ≤ e ^ 20 := mono_e he (by norm_num)
        have h16 : e ^ 16 ≤ e ^ 20 := mono_e he (by norm_num)
        have h18 : e ^ 18 ≤ e ^ 20 := mono_e he (by norm_num)
        have h20 : (0 : ℝ) ≤ e ^ 20 :=
          le_trans (by norm_num) (le_trans (show (1 : ℝ) ≤ e ^ 1 by rw [pow_one]; exact he)
            (mono_e he (by norm_num)))
        linarith

/-- **`p2qK₂ ≤ 3000e²⁶`** at the parameters, given the degree-threshold bounds
`dThr² + n ≤ 2e¹²` and `9dThr² + n ≤ 10e¹²`. The proof splits `p2qK₂` into the six pieces
`256pu·p2hK₂`, `256p²u·S₂`, `2048p²ut·S₂`, `(192pu + 128put)·b1qK₂`, `64u²·C₂·n²` and
`2048pu²t·C₁·n²` (an exact ring identity after unfolding), bounds each piece separately,
and sums. -/
private lemma p2qK₂_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3)
    (hx : (dThr n q : ℝ) ^ 2 + (n : ℝ) ≤ 2 * e ^ 12)
    (hy : 9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ) ≤ 10 * e ^ 12) :
    p2qK₂ n q R ≤ 3000 * e ^ 26 := by
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  have hb1 : (0 : ℝ) ≤ b1qK₂ n q R := b1qK₂_nonneg n q R hR0.le
  have h1 := p2hK₂_bound he hn hq hR hx hy
  have h2 := b1qK₂_bound he hn hq hR hy
  rw [hn] at hx hy
  have hu : (R⁻¹ : ℝ) ^ 2 = (e ^ 6)⁻¹ := by rw [hR, inv_pow, ← pow_mul]
  have ht : (R⁻¹ : ℝ) = (e ^ 3)⁻¹ := by rw [hR]
  -- the second inner sum at the parameters
  have hS2 : 48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
      + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4 ≤ 3 * e ^ 32 := by
    rw [hn, hq]
    have b1 : 48 * ((e ^ 8)⁻¹ / 100) ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + e ^ 12) * (e ^ 12) ^ 3
        ≤ (48 * 10 / 100 / 100) * e ^ 32 := by
      calc 48 * ((e ^ 8)⁻¹ / 100) ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + e ^ 12) * (e ^ 12) ^ 3
          ≤ 48 * ((e ^ 8)⁻¹ / 100) ^ 2 * (10 * e ^ 12) * (e ^ 12) ^ 3 := by gcongr
        _ = (48 * 10 / 100 / 100) * e ^ 32 := by field_simp
    have b2 : 192 * ((e ^ 8)⁻¹ / 100) * (e ^ 12) ^ 3 ≤ (192 / 100) * e ^ 32 := by
      calc 192 * ((e ^ 8)⁻¹ / 100) * (e ^ 12) ^ 3 = (192 / 100) * e ^ 28 := by field_simp
        _ ≤ (192 / 100) * e ^ 32 := mul_le_mul_of_nonneg_left (mono_e he (by norm_num))
            (by norm_num)
    have b3 : 512 * ((e ^ 8)⁻¹ / 100) ^ 2 * (e ^ 12) ^ 4
        = (512 / 100 / 100) * e ^ 32 := by field_simp
    rw [b3]
    have hcomb : (48 * 10 / 100 / 100) * e ^ 32 + (192 / 100) * e ^ 32
        + (512 / 100 / 100) * e ^ 32 ≤ 3 * e ^ 32 := by
      have hrw : (48 * 10 / 100 / 100) * e ^ 32 + (192 / 100) * e ^ 32
          + (512 / 100 / 100) * e ^ 32
          = ((48 * 10 / 100 / 100) + (192 / 100) + (512 / 100 / 100)) * e ^ 32 := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (add_le_add (add_le_add b1 b2) (le_refl _)).trans hcomb
  -- the first commutator-error inner sum at the parameters
  have hC1 : 6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2
      ≤ (25 / 100) * e ^ 8 := by
    rw [hn, hq]
    have f1 : 6 * ((e ^ 8)⁻¹ / 100) * (4 * e ^ 12) = (24 / 100) * e ^ 4 := by
      field_simp
      norm_num
    have f2 : 4 * ((e ^ 8)⁻¹ / 100) ^ 2 * (4 * e ^ 12) ^ 2
        = (64 / 100 / 100) * e ^ 8 := by
      field_simp
      norm_num
    rw [f1, f2]
    have m1 : (24 / 100) * e ^ 4 ≤ (24 / 100) * e ^ 8 :=
      mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
    have hcomb : (24 / 100) * e ^ 8 + (64 / 100 / 100) * e ^ 8 ≤ (25 / 100) * e ^ 8 := by
      have hrw : (24 / 100) * e ^ 8 + (64 / 100 / 100) * e ^ 8
          = ((24 / 100) + (64 / 100 / 100)) * e ^ 8 := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (add_le_add m1 (le_refl _)).trans hcomb
  -- the second commutator-error inner sum at the parameters
  have hC2 : 120 * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2)
      + 32 * q.p ^ 3 * (4 * (n : ℝ)) ≤ 31 * e ^ 8 := by
    have s1 : 120 * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2)
        ≤ 30 * e ^ 8 := by
      calc 120 * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2)
          ≤ 120 * ((25 / 100) * e ^ 8) := mul_le_mul_of_nonneg_left hC1 (by norm_num)
        _ = 30 * e ^ 8 := by ring
    have s2 : 32 * q.p ^ 3 * (4 * (n : ℝ)) ≤ 1 * e ^ 8 := by
      rw [hn, hq]
      have f3 : 32 * ((e ^ 8)⁻¹ / 100) ^ 3 * (4 * e ^ 12)
          = (128 / 100 / 100 / 100) * (e ^ 12)⁻¹ := by
        field_simp
        norm_num
      rw [f3]
      have he1 : (1 : ℝ) ≤ e ^ 1 := by rw [pow_one]; exact he
      have hinv : (e ^ 12)⁻¹ ≤ e ^ 8 :=
        (inv_le_one_of_one_le₀ (le_trans he1 (mono_e he (by norm_num)))).trans
          (le_trans he1 (mono_e he (by norm_num)))
      calc (128 / 100 / 100 / 100) * (e ^ 12)⁻¹ ≤ (128 / 100 / 100 / 100) * e ^ 8 :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ ≤ 1 * e ^ 8 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (add_le_add s1 s2).trans (le_of_eq (by ring))
  rw [hn, hq] at hS2 hC1 hC2
  -- the exact split into the six pieces
  have hsplit : p2qK₂ n q R
      = 256 * q.p * (R⁻¹ : ℝ) ^ 2 * p2hK₂ n q R
        + 256 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (48 * q.p ^ 2
          * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
          + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
        + 2048 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (48 * q.p ^ 2
          * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
          + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
        + (192 * q.p * (R⁻¹ : ℝ) ^ 2 + 128 * q.p * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ))
          * b1qK₂ n q R
        + 64 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ)))
          * (n : ℝ) ^ 2
        + 2048 * q.p * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ)
          * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) ^ 2 := by
    unfold p2qK₂ p2hK₂ b1qK₂
    ring
  rw [hsplit]
  -- the six pieces
  have p1 : 256 * q.p * (R⁻¹ : ℝ) ^ 2 * p2hK₂ n q R ≤ (256 * 182 / 100) * e ^ 26 := by
    rw [hq, hu]
    calc 256 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ * p2hK₂ n q R
        ≤ 256 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ * (182 * e ^ 40) := by gcongr
      _ = (256 * 182 / 100) * e ^ 26 := by field_simp
  have p2 : 256 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (48 * q.p ^ 2
        * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
        + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
      ≤ (256 * 3 / 100 / 100) * e ^ 26 := by
    rw [hq, hn, hu]
    calc 256 * ((e ^ 8)⁻¹ / 100) ^ 2 * (e ^ 6)⁻¹ * (48 * ((e ^ 8)⁻¹ / 100) ^ 2
          * (9 * ((dThr n q : ℝ) ^ 2) + e ^ 12) * (e ^ 12) ^ 3
          + 192 * ((e ^ 8)⁻¹ / 100) * (e ^ 12) ^ 3
          + 512 * ((e ^ 8)⁻¹ / 100) ^ 2 * (e ^ 12) ^ 4)
        ≤ 256 * ((e ^ 8)⁻¹ / 100) ^ 2 * (e ^ 6)⁻¹ * (3 * e ^ 32) := by gcongr
      _ = (256 * 3 / 100 / 100) * e ^ 10 := by field_simp
      _ ≤ (256 * 3 / 100 / 100) * e ^ 26 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  have p3 : 2048 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) * (48 * q.p ^ 2
        * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
        + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
      ≤ (2048 * 3 / 100 / 100) * e ^ 26 := by
    rw [hq, hn, hu, ht]
    calc 2048 * ((e ^ 8)⁻¹ / 100) ^ 2 * (e ^ 6)⁻¹ * (e ^ 3)⁻¹ * (48 * ((e ^ 8)⁻¹ / 100) ^ 2
          * (9 * ((dThr n q : ℝ) ^ 2) + e ^ 12) * (e ^ 12) ^ 3
          + 192 * ((e ^ 8)⁻¹ / 100) * (e ^ 12) ^ 3
          + 512 * ((e ^ 8)⁻¹ / 100) ^ 2 * (e ^ 12) ^ 4)
        ≤ 2048 * ((e ^ 8)⁻¹ / 100) ^ 2 * (e ^ 6)⁻¹ * (e ^ 3)⁻¹ * (3 * e ^ 32) := by gcongr
      _ = (2048 * 3 / 100 / 100) * e ^ 7 := by field_simp
      _ ≤ (2048 * 3 / 100 / 100) * e ^ 26 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  have p4 : (192 * q.p * (R⁻¹ : ℝ) ^ 2 + 128 * q.p * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ))
      * b1qK₂ n q R ≤ 160 * e ^ 26 := by
    rw [hq, hu, ht]
    have fA : 192 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ = (192 / 100) * (e ^ 14)⁻¹ := by field_simp
    have fB : 128 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ * (e ^ 3)⁻¹
        = (128 / 100) * (e ^ 17)⁻¹ := by field_simp
    rw [fA, fB]
    have he1 : (1 : ℝ) ≤ e ^ 1 := by rw [pow_one]; exact he
    have i14 : (e ^ 14)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans he1 (mono_e he (by norm_num)))
    have i17 : (e ^ 17)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans he1 (mono_e he (by norm_num)))
    have hAB : (192 / 100) * (e ^ 14)⁻¹ + (128 / 100) * (e ^ 17)⁻¹ ≤ 4 := by
      have hA := mul_le_mul_of_nonneg_left i14 (by norm_num : (0 : ℝ) ≤ 192 / 100)
      have hB := mul_le_mul_of_nonneg_left i17 (by norm_num : (0 : ℝ) ≤ 128 / 100)
      linarith
    calc ((192 / 100) * (e ^ 14)⁻¹ + (128 / 100) * (e ^ 17)⁻¹) * b1qK₂ n q R
        ≤ 4 * (40 * e ^ 20) := mul_le_mul hAB h2 hb1 (by norm_num)
      _ = 160 * e ^ 20 := by ring
      _ ≤ 160 * e ^ 26 := mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  have p5 : 64 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ)))
        * (n : ℝ) ^ 2 ≤ 1984 * e ^ 26 := by
    rw [hn, hu, hq]
    calc 64 * (e ^ 6)⁻¹ * (e ^ 6)⁻¹ * (120 * (6 * ((e ^ 8)⁻¹ / 100) * (4 * e ^ 12)
          + 4 * ((e ^ 8)⁻¹ / 100) ^ 2 * (4 * e ^ 12) ^ 2)
          + 32 * ((e ^ 8)⁻¹ / 100) ^ 3 * (4 * e ^ 12)) * (e ^ 12) ^ 2
        ≤ 64 * (e ^ 6)⁻¹ * (e ^ 6)⁻¹ * (31 * e ^ 8) * (e ^ 12) ^ 2 := by gcongr
      _ = 1984 * e ^ 20 := by
        field_simp
        norm_num
      _ ≤ 1984 * e ^ 26 := mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  have p6 : 2048 * q.p * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2 * (R⁻¹ : ℝ)
        * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * (n : ℝ) ^ 2
      ≤ (2048 * 25 / 100 / 100) * e ^ 26 := by
    rw [hq, hn, hu, ht]
    calc 2048 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ * (e ^ 6)⁻¹ * (e ^ 3)⁻¹
          * (6 * ((e ^ 8)⁻¹ / 100) * (4 * e ^ 12)
            + 4 * ((e ^ 8)⁻¹ / 100) ^ 2 * (4 * e ^ 12) ^ 2) * (e ^ 12) ^ 2
        ≤ 2048 * ((e ^ 8)⁻¹ / 100) * (e ^ 6)⁻¹ * (e ^ 6)⁻¹ * (e ^ 3)⁻¹
          * ((25 / 100) * e ^ 8) * (e ^ 12) ^ 2 := by gcongr
      _ = (2048 * 25 / 100 / 100) * e ^ 9 := by field_simp
      _ ≤ (2048 * 25 / 100 / 100) * e ^ 26 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  -- the sum of the six pieces
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add p1 p2) p3) p4) p5)
    p6).trans ?_
  have hrw : (256 * 182 / 100) * e ^ 26 + (256 * 3 / 100 / 100) * e ^ 26
      + (2048 * 3 / 100 / 100) * e ^ 26 + 160 * e ^ 26 + 1984 * e ^ 26
      + (2048 * 25 / 100 / 100) * e ^ 26
      = ((256 * 182 / 100) + (256 * 3 / 100 / 100) + (2048 * 3 / 100 / 100) + 160 + 1984
        + (2048 * 25 / 100 / 100)) * e ^ 26 := by ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ## The class constants at the parameters -/

/-- **`thruK₁ ≤ 1.49·10¹¹·e²²`** at the parameters: each of the four summands of `thruK₁`
is a positive multiple of a family constant or of `16pn²/R²`, bounded by the family bounds
of this module. -/
private lemma thruK₁_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3) :
    thruK₁ n q R ≤ 149000000000 * e ^ 22 := by
  have hA := p2hK₁_bound he hn hq hR
  have hB := b1qK₁_bound he hn hq hR
  have hC := p2qK₁_bound he hn hq hR
  have hR2 : R ^ 2 = e ^ 6 := by rw [hR, ← pow_mul]
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  have hp2 : (0 : ℝ) < q.p ^ 2 := pow_pos q.pos 2
  have hb1 : (0 : ℝ) ≤ 2 * b1qK₁ n q R :=
    mul_nonneg (by norm_num) (b1qK₁_nonneg n q R hR0.le)
  -- the three P₂(h) family bounds at 408/p²
  have s1 : 408 / q.p ^ 2 * (3 * p2hK₁ n q R) ≤ (408 * 3 * 5000 * 100 * 100) * e ^ 22 := by
    have h3 : 3 * p2hK₁ n q R ≤ 3 * (5000 * e ^ 6) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    calc 408 / q.p ^ 2 * (3 * p2hK₁ n q R)
        ≤ 408 / q.p ^ 2 * (3 * (5000 * e ^ 6)) :=
          mul_le_mul_of_nonneg_left h3 (div_pos (by norm_num : (0 : ℝ) < 408) hp2).le
      _ = (408 * 3 * 5000 * 100 * 100) * e ^ 22 := by
          rw [hq]
          field_simp
  -- the B₀(q) bound at 2210 + 2210/p
  have s2 : (2210 + 2210 / q.p) * (16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2)
      ≤ ((2210 + 2210 * 100) * 16 / 100) * e ^ 22 := by
    rw [hq, hn, hR2]
    have f1 : 2210 / ((e ^ 8)⁻¹ / 100) = (2210 * 100) * e ^ 8 := by field_simp
    have f2 : 16 * ((e ^ 8)⁻¹ / 100) * e ^ 12 * e ^ 12 / e ^ 6 = (16 / 100) * e ^ 10 := by
      field_simp
    rw [f1, f2]
    have he1 : (1 : ℝ) ≤ e ^ 1 := by rw [pow_one]; exact he
    have he8 : (1 : ℝ) ≤ e ^ 8 := le_trans he1 (mono_e he (by norm_num))
    have hsum : 2210 + (2210 * 100) * e ^ 8 ≤ (2210 + 2210 * 100) * e ^ 8 := by
      have h := mul_le_mul_of_nonneg_left he8 (by norm_num : (0 : ℝ) ≤ 2210)
      linarith
    calc (2210 + (2210 * 100) * e ^ 8) * ((16 / 100) * e ^ 10)
        ≤ ((2210 + 2210 * 100) * e ^ 8) * ((16 / 100) * e ^ 10) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = ((2210 + 2210 * 100) * 16 / 100) * e ^ 18 := by field_simp
      _ ≤ ((2210 + 2210 * 100) * 16 / 100) * e ^ 22 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  -- the two B₁(q) family bounds at 2210/p + 221/p²
  have s3 : (2210 / q.p + 221 / q.p ^ 2) * (2 * b1qK₁ n q R)
      ≤ ((2210 * 100 + 221 * 100 * 100) * 2 * 144) * e ^ 22 := by
    rw [hq]
    have f1 : 2210 / ((e ^ 8)⁻¹ / 100) = (2210 * 100) * e ^ 8 := by field_simp
    have f2 : 221 / ((e ^ 8)⁻¹ / 100) ^ 2 = (221 * 100 * 100) * e ^ 16 := by field_simp
    rw [f1, f2]
    have h816 : e ^ 8 ≤ e ^ 16 := mono_e he (by norm_num)
    have hsum : (2210 * 100) * e ^ 8 + (221 * 100 * 100) * e ^ 16
        ≤ ((2210 * 100) + (221 * 100 * 100)) * e ^ 16 := by
      have h := mul_le_mul_of_nonneg_left h816 (by norm_num : (0 : ℝ) ≤ 2210 * 100)
      linarith
    have h2b : 2 * b1qK₁ n q R ≤ 2 * (144 * e ^ 2) :=
      mul_le_mul_of_nonneg_left hB (by norm_num)
    have hnn : (0 : ℝ) ≤ ((2210 * 100) + (221 * 100 * 100)) * e ^ 16 :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) 16)
    calc ((2210 * 100) * e ^ 8 + (221 * 100 * 100) * e ^ 16) * (2 * b1qK₁ n q R)
        ≤ (((2210 * 100) + (221 * 100 * 100)) * e ^ 16) * (2 * b1qK₁ n q R) :=
          mul_le_mul_of_nonneg_right hsum hb1
      _ ≤ (((2210 * 100) + (221 * 100 * 100)) * e ^ 16) * (2 * (144 * e ^ 2)) :=
          mul_le_mul_of_nonneg_left h2b hnn
      _ = ((2210 * 100 + 221 * 100 * 100) * 2 * 144) * e ^ 18 := by field_simp
      _ ≤ ((2210 * 100 + 221 * 100 * 100) * 2 * 144) * e ^ 22 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  -- the three P₂(q) family bounds at 221/p²
  have s4 : 221 / q.p ^ 2 * (3 * p2qK₁ n q R)
      ≤ ((221 * 100 * 100) * 3 * 13000) * e ^ 22 := by
    rw [hq]
    have f2 : 221 / ((e ^ 8)⁻¹ / 100) ^ 2 = (221 * 100 * 100) * e ^ 16 := by field_simp
    rw [f2]
    have h3 : 3 * p2qK₁ n q R ≤ 3 * (13000 * (e ^ 6)⁻¹) :=
      mul_le_mul_of_nonneg_left hC (by norm_num)
    have hnn : (0 : ℝ) ≤ (221 * 100 * 100) * e ^ 16 :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) 16)
    calc (221 * 100 * 100) * e ^ 16 * (3 * p2qK₁ n q R)
        ≤ (221 * 100 * 100) * e ^ 16 * (3 * (13000 * (e ^ 6)⁻¹)) :=
          mul_le_mul_of_nonneg_left h3 hnn
      _ = ((221 * 100 * 100) * 3 * 13000) * e ^ 10 := by field_simp
      _ ≤ ((221 * 100 * 100) * 3 * 13000) * e ^ 22 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  unfold thruK₁
  refine (add_le_add (add_le_add (add_le_add s1 s2) s3) s4).trans ?_
  have hrw : (408 * 3 * 5000 * 100 * 100) * e ^ 22
      + ((2210 + 2210 * 100) * 16 / 100) * e ^ 22
      + ((2210 * 100 + 221 * 100 * 100) * 2 * 144) * e ^ 22
      + ((221 * 100 * 100) * 3 * 13000) * e ^ 22
      = ((408 * 3 * 5000 * 100 * 100) + ((2210 + 2210 * 100) * 16 / 100)
        + ((2210 * 100 + 221 * 100 * 100) * 2 * 144) + ((221 * 100 * 100) * 3 * 13000))
        * e ^ 22 := by ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **`oneEndK₁ ≤ 8.63·10¹⁰·e²²`** at the parameters. -/
private lemma oneEndK₁_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3) :
    oneEndK₁ n q R ≤ 86300000000 * e ^ 22 := by
  have hB := b1qK₁_bound he hn hq hR
  have hC := p2qK₁_bound he hn hq hR
  have hR2 : R ^ 2 = e ^ 6 := by rw [hR, ← pow_mul]
  -- the B₀(q) order-zero part 1105 · 16pn³/R²
  have t1 : 1105 * ((n : ℝ) * (16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2))
      ≤ (1105 * 16 / 100) * e ^ 22 := by
    rw [hq, hn, hR2]
    have f : e ^ 12 * (16 * ((e ^ 8)⁻¹ / 100) * e ^ 12 * e ^ 12 / e ^ 6)
        = (16 / 100) * e ^ 22 := by field_simp
    rw [f]
    exact le_of_eq (by ring)
  -- the first-difference parts 1105/p · 2n
  have t2 : 1105 / q.p * ((n : ℝ) * (2 * b1qK₁ n q R))
      ≤ (1105 * 100 * 2 * 144) * e ^ 22 := by
    rw [hq, hn]
    have f : 1105 / ((e ^ 8)⁻¹ / 100) = (1105 * 100) * e ^ 8 := by field_simp
    rw [f]
    have h2 : e ^ 12 * (2 * b1qK₁ n q R) ≤ e ^ 12 * (2 * (144 * e ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))
        (pow_nonneg (by linarith) 12)
    have hnn : (0 : ℝ) ≤ (1105 * 100) * e ^ 8 :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) 8)
    calc (1105 * 100) * e ^ 8 * (e ^ 12 * (2 * b1qK₁ n q R))
        ≤ (1105 * 100) * e ^ 8 * (e ^ 12 * (2 * (144 * e ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 hnn
      _ = (1105 * 100 * 2 * 144) * e ^ 22 := by field_simp
  -- the second-difference parts 221/2p² · 6n
  have t3 : 221 / 2 / q.p ^ 2 * ((n : ℝ) * (6 * p2qK₁ n q R))
      ≤ (221 * 100 * 100 / 2 * 6 * 13000) * e ^ 22 := by
    rw [hq, hn]
    have f : 221 / 2 / ((e ^ 8)⁻¹ / 100) ^ 2 = (221 * 100 * 100 / 2) * e ^ 16 := by field_simp
    rw [f]
    have h6 : e ^ 12 * (6 * p2qK₁ n q R) ≤ e ^ 12 * (6 * (13000 * (e ^ 6)⁻¹)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 6))
        (pow_nonneg (by linarith) 12)
    have hnn : (0 : ℝ) ≤ (221 * 100 * 100 / 2) * e ^ 16 :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) 16)
    calc (221 * 100 * 100 / 2) * e ^ 16 * (e ^ 12 * (6 * p2qK₁ n q R))
        ≤ (221 * 100 * 100 / 2) * e ^ 16 * (e ^ 12 * (6 * (13000 * (e ^ 6)⁻¹))) :=
          mul_le_mul_of_nonneg_left h6 hnn
      _ = (221 * 100 * 100 / 2 * 6 * 13000) * e ^ 22 := by field_simp
  unfold oneEndK₁
  refine (add_le_add (add_le_add t1 t2) t3).trans ?_
  have hrw : (1105 * 16 / 100) * e ^ 22 + (1105 * 100 * 2 * 144) * e ^ 22
      + (221 * 100 * 100 / 2 * 6 * 13000) * e ^ 22
      = ((1105 * 16 / 100) + (1105 * 100 * 2 * 144) + (221 * 100 * 100 / 2 * 6 * 13000))
        * e ^ 22 := by ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **`thruK₁ + 2·oneEndK₁ ≤ 4·10¹¹·e²²`**: the numerator of the coefficient `α` of the
improved comparison criterion at the parameters. -/
theorem alpha_num_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3) :
    thruK₁ n q R + 2 * oneEndK₁ n q R ≤ 4 * 10 ^ 11 * e ^ 22 := by
  have h1 := thruK₁_bound he hn hq hR
  have h2 := oneEndK₁_bound he hn hq hR
  have he22 : (0 : ℝ) ≤ e ^ 22 := pow_nonneg (by linarith) 22
  linarith

/-- **`thruK₂ ≤ 2.24·10¹⁰·e⁵⁶`** at the parameters, given the degree-threshold bounds. -/
private lemma thruK₂_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3)
    (hx : (dThr n q : ℝ) ^ 2 + (n : ℝ) ≤ 2 * e ^ 12)
    (hy : 9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ) ≤ 10 * e ^ 12) :
    thruK₂ n q R ≤ 22400000000 * e ^ 56 := by
  have hA := p2hK₂_bound he hn hq hR hx hy
  have hB := b1qK₂_bound he hn hq hR hy
  have hC := p2qK₂_bound he hn hq hR hx hy
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  have hp2 : (0 : ℝ) < q.p ^ 2 := pow_pos q.pos 2
  have hb2 : (0 : ℝ) ≤ 2 * b1qK₂ n q R :=
    mul_nonneg (by norm_num) (b1qK₂_nonneg n q R hR0.le)
  -- the three P₂(h) family bounds at 408/p²
  have u1 : 408 / q.p ^ 2 * (3 * p2hK₂ n q R) ≤ (408 * 3 * 182 * 100 * 100) * e ^ 56 := by
    have h3 : 3 * p2hK₂ n q R ≤ 3 * (182 * e ^ 40) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    calc 408 / q.p ^ 2 * (3 * p2hK₂ n q R)
        ≤ 408 / q.p ^ 2 * (3 * (182 * e ^ 40)) :=
          mul_le_mul_of_nonneg_left h3 (div_pos (by norm_num : (0 : ℝ) < 408) hp2).le
      _ = (408 * 3 * 182 * 100 * 100) * e ^ 56 := by
          rw [hq]
          field_simp
  -- the two B₁(q) family bounds at 2210/p + 221/p²
  have u2 : (2210 / q.p + 221 / q.p ^ 2) * (2 * b1qK₂ n q R)
      ≤ ((2210 * 100 + 221 * 100 * 100) * 2 * 40) * e ^ 56 := by
    rw [hq]
    have f1 : 2210 / ((e ^ 8)⁻¹ / 100) = (2210 * 100) * e ^ 8 := by field_simp
    have f2 : 221 / ((e ^ 8)⁻¹ / 100) ^ 2 = (221 * 100 * 100) * e ^ 16 := by field_simp
    rw [f1, f2]
    have h816 : e ^ 8 ≤ e ^ 16 := mono_e he (by norm_num)
    have hsum : (2210 * 100) * e ^ 8 + (221 * 100 * 100) * e ^ 16
        ≤ ((2210 * 100) + (221 * 100 * 100)) * e ^ 16 := by
      have h := mul_le_mul_of_nonneg_left h816 (by norm_num : (0 : ℝ) ≤ 2210 * 100)
      linarith
    have h2b : 2 * b1qK₂ n q R ≤ 2 * (40 * e ^ 20) :=
      mul_le_mul_of_nonneg_left hB (by norm_num)
    have hnn : (0 : ℝ) ≤ ((2210 * 100) + (221 * 100 * 100)) * e ^ 16 :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) 16)
    calc ((2210 * 100) * e ^ 8 + (221 * 100 * 100) * e ^ 16) * (2 * b1qK₂ n q R)
        ≤ (((2210 * 100) + (221 * 100 * 100)) * e ^ 16) * (2 * b1qK₂ n q R) :=
          mul_le_mul_of_nonneg_right hsum hb2
      _ ≤ (((2210 * 100) + (221 * 100 * 100)) * e ^ 16) * (2 * (40 * e ^ 20)) :=
          mul_le_mul_of_nonneg_left h2b hnn
      _ = ((2210 * 100 + 221 * 100 * 100) * 2 * 40) * e ^ 36 := by field_simp
      _ ≤ ((2210 * 100 + 221 * 100 * 100) * 2 * 40) * e ^ 56 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  -- the three P₂(q) family bounds at 221/p²
  have u3 : 221 / q.p ^ 2 * (3 * p2qK₂ n q R)
      ≤ ((221 * 100 * 100) * 3 * 3000) * e ^ 56 := by
    rw [hq]
    have f2 : 221 / ((e ^ 8)⁻¹ / 100) ^ 2 = (221 * 100 * 100) * e ^ 16 := by field_simp
    rw [f2]
    have h3 : 3 * p2qK₂ n q R ≤ 3 * (3000 * e ^ 26) :=
      mul_le_mul_of_nonneg_left hC (by norm_num)
    have hnn : (0 : ℝ) ≤ (221 * 100 * 100) * e ^ 16 :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) 16)
    calc (221 * 100 * 100) * e ^ 16 * (3 * p2qK₂ n q R)
        ≤ (221 * 100 * 100) * e ^ 16 * (3 * (3000 * e ^ 26)) :=
          mul_le_mul_of_nonneg_left h3 hnn
      _ = ((221 * 100 * 100) * 3 * 3000) * e ^ 42 := by field_simp
      _ ≤ ((221 * 100 * 100) * 3 * 3000) * e ^ 56 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  unfold thruK₂
  refine (add_le_add (add_le_add u1 u2) u3).trans ?_
  have hrw : (408 * 3 * 182 * 100 * 100) * e ^ 56
      + ((2210 * 100 + 221 * 100 * 100) * 2 * 40) * e ^ 56
      + ((221 * 100 * 100) * 3 * 3000) * e ^ 56
      = ((408 * 3 * 182 * 100 * 100) + ((2210 * 100 + 221 * 100 * 100) * 2 * 40)
        + ((221 * 100 * 100) * 3 * 3000)) * e ^ 56 := by ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **`oneEndK₂ ≤ 1.99·10¹⁰·e⁵⁶`** at the parameters, given the degree-threshold bounds. -/
private lemma oneEndK₂_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3)
    (hx : (dThr n q : ℝ) ^ 2 + (n : ℝ) ≤ 2 * e ^ 12)
    (hy : 9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ) ≤ 10 * e ^ 12) :
    oneEndK₂ n q R ≤ 19900000000 * e ^ 56 := by
  have hB := b1qK₂_bound he hn hq hR hy
  have hC := p2qK₂_bound he hn hq hR hx hy
  -- the first-difference parts 1105/p · 2n
  have v1 : 1105 / q.p * ((n : ℝ) * (2 * b1qK₂ n q R))
      ≤ (1105 * 100 * 2 * 40) * e ^ 56 := by
    rw [hq, hn]
    have f : 1105 / ((e ^ 8)⁻¹ / 100) = (1105 * 100) * e ^ 8 := by field_simp
    rw [f]
    have h2 : e ^ 12 * (2 * b1qK₂ n q R) ≤ e ^ 12 * (2 * (40 * e ^ 20)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))
        (pow_nonneg (by linarith) 12)
    have hnn : (0 : ℝ) ≤ (1105 * 100) * e ^ 8 :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) 8)
    calc (1105 * 100) * e ^ 8 * (e ^ 12 * (2 * b1qK₂ n q R))
        ≤ (1105 * 100) * e ^ 8 * (e ^ 12 * (2 * (40 * e ^ 20))) :=
          mul_le_mul_of_nonneg_left h2 hnn
      _ = (1105 * 100 * 2 * 40) * e ^ 40 := by field_simp
      _ ≤ (1105 * 100 * 2 * 40) * e ^ 56 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  -- the second-difference parts 221/2p² · 6n
  have v2 : 221 / 2 / q.p ^ 2 * ((n : ℝ) * (6 * p2qK₂ n q R))
      ≤ (221 * 100 * 100 / 2 * 6 * 3000) * e ^ 56 := by
    rw [hq, hn]
    have f : 221 / 2 / ((e ^ 8)⁻¹ / 100) ^ 2 = (221 * 100 * 100 / 2) * e ^ 16 := by field_simp
    rw [f]
    have h6 : e ^ 12 * (6 * p2qK₂ n q R) ≤ e ^ 12 * (6 * (3000 * e ^ 26)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 6))
        (pow_nonneg (by linarith) 12)
    have hnn : (0 : ℝ) ≤ (221 * 100 * 100 / 2) * e ^ 16 :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) 16)
    calc (221 * 100 * 100 / 2) * e ^ 16 * (e ^ 12 * (6 * p2qK₂ n q R))
        ≤ (221 * 100 * 100 / 2) * e ^ 16 * (e ^ 12 * (6 * (3000 * e ^ 26))) :=
          mul_le_mul_of_nonneg_left h6 hnn
      _ = (221 * 100 * 100 / 2 * 6 * 3000) * e ^ 54 := by field_simp
      _ ≤ (221 * 100 * 100 / 2 * 6 * 3000) * e ^ 56 :=
          mul_le_mul_of_nonneg_left (mono_e he (by norm_num)) (by norm_num)
  unfold oneEndK₂
  refine (add_le_add v1 v2).trans ?_
  have hrw : (1105 * 100 * 2 * 40) * e ^ 56 + (221 * 100 * 100 / 2 * 6 * 3000) * e ^ 56
      = ((1105 * 100 * 2 * 40) + (221 * 100 * 100 / 2 * 6 * 3000)) * e ^ 56 := by ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **`thruK₂ + 2·oneEndK₂ ≤ 10¹¹·e⁵⁶`**: the numerator of the coefficient `β` of the
improved comparison criterion at the parameters. -/
theorem beta_num_bound {n : ℕ} {q : Density} {R e : ℝ}
    (he : 1 ≤ e) (hn : (n : ℝ) = e ^ 12) (hq : q.p = (e ^ 8)⁻¹ / 100) (hR : R = e ^ 3)
    (hx : (dThr n q : ℝ) ^ 2 + (n : ℝ) ≤ 2 * e ^ 12)
    (hy : 9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ) ≤ 10 * e ^ 12) :
    thruK₂ n q R + 2 * oneEndK₂ n q R ≤ 10 ^ 11 * e ^ 56 := by
  have h1 := thruK₂_bound he hn hq hR hx hy
  have h2 := oneEndK₂_bound he hn hq hR hx hy
  have he56 : (0 : ℝ) ≤ e ^ 56 := pow_nonneg (by linarith) 56
  linarith

/-! ## The final estimate -/

/-- **The final constant of the improved bound** `K = 64·10¹¹ + 16·10¹¹·K₃`. -/
noncomputable def finalConstI : ℝ := 64 * 10 ^ 11 + 16 * 10 ^ 11 * tailConst

/-- The algebraic core of the `α` bound: with `M ≥ e⁴⁸/16`, any `T ≤ 4·10¹¹·e²²` satisfies
`T / M ≤ 64·10¹¹·e⁻²⁶`. -/
private lemma alphaI_core {T M e : ℝ} (he : 1 ≤ e) (hM : e ^ 48 / 16 ≤ M) (hM0 : 0 < M)
    (hA : T ≤ 4 * 10 ^ 11 * e ^ 22) : T / M ≤ 64 * 10 ^ 11 * (e ^ 26)⁻¹ := by
  have e0 : (0 : ℝ) < e := by linarith
  have hMinv : (1 : ℝ) / M ≤ 16 / e ^ 48 :=
    calc (1 : ℝ) / M ≤ 1 / (e ^ 48 / 16) :=
          one_div_le_one_div_of_le (div_pos (pow_pos e0 48) (by norm_num : (0 : ℝ) < 16)) hM
      _ = 16 / e ^ 48 := by field_simp
  have hc22 : (0 : ℝ) ≤ 4 * 10 ^ 11 * e ^ 22 :=
    mul_nonneg (by norm_num) (pow_nonneg e0.le 22)
  calc T / M = T * (1 / M) := by ring
    _ ≤ (4 * 10 ^ 11 * e ^ 22) * (1 / M) :=
        mul_le_mul_of_nonneg_right hA (div_nonneg zero_le_one hM0.le)
    _ ≤ (4 * 10 ^ 11 * e ^ 22) * (16 / e ^ 48) := mul_le_mul_of_nonneg_left hMinv hc22
    _ = 4 * 10 ^ 11 * 16 * (e ^ 26)⁻¹ := by field_simp
    _ = 64 * 10 ^ 11 * (e ^ 26)⁻¹ := by ring

/-- The algebraic core of the `n²β` bound: with `M ≥ e⁴⁸/16`, `0 ≤ T ≤ 10¹¹·e⁵⁶` and
`b ≤ K₃/e⁸⁴` (no sign condition on `b`), one has
`e²⁴·(T·b/M) ≤ 16·10¹¹·K₃·e⁻²⁶`. -/
private lemma betaI_core {T M e b : ℝ} (he : 1 ≤ e) (hM : e ^ 48 / 16 ≤ M) (hM0 : 0 < M)
    (hT : 0 ≤ T) (hB : T ≤ 10 ^ 11 * e ^ 56) (hb : b ≤ tailConst / e ^ 84) :
    (e ^ 12) ^ 2 * (T * b / M) ≤ 16 * 10 ^ 11 * tailConst * (e ^ 26)⁻¹ := by
  have e0 : (0 : ℝ) < e := by linarith
  have hMinv : (1 : ℝ) / M ≤ 16 / e ^ 48 :=
    calc (1 : ℝ) / M ≤ 1 / (e ^ 48 / 16) :=
          one_div_le_one_div_of_le (div_pos (pow_pos e0 48) (by norm_num : (0 : ℝ) < 16)) hM
      _ = 16 / e ^ 48 := by field_simp
  have hK : (0 : ℝ) ≤ tailConst / e ^ 84 :=
    div_nonneg tailConst_pos.le (pow_nonneg e0.le 84)
  have hmul : b * T ≤ (tailConst / e ^ 84) * (10 ^ 11 * e ^ 56) := mul_le_mul hb hB hT hK
  have hinner : b * T * (1 / M) ≤ (tailConst / e ^ 84) * (10 ^ 11 * e ^ 56) * (1 / M) :=
    mul_le_mul_of_nonneg_right hmul (div_nonneg zero_le_one hM0.le)
  have hxnonneg : (0 : ℝ) ≤ (tailConst / e ^ 84) * (10 ^ 11 * e ^ 56) :=
    mul_nonneg hK (mul_nonneg (by norm_num) (pow_nonneg e0.le 56))
  have hinner2 : (tailConst / e ^ 84) * (10 ^ 11 * e ^ 56) * (1 / M)
      ≤ (tailConst / e ^ 84) * (10 ^ 11 * e ^ 56) * (16 / e ^ 48) :=
    mul_le_mul_of_nonneg_left hMinv hxnonneg
  have hinv : (e ^ 52)⁻¹ ≤ (e ^ 26)⁻¹ := by
    rw [← one_div (e ^ 52), ← one_div (e ^ 26)]
    exact one_div_le_one_div_of_le (pow_pos e0 26) (mono_e he (by norm_num))
  have hc : (0 : ℝ) ≤ 16 * 10 ^ 11 * tailConst :=
    mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) tailConst_pos.le
  calc (e ^ 12) ^ 2 * (T * b / M) = e ^ 24 * (b * T * (1 / M)) := by ring
    _ ≤ e ^ 24 * ((tailConst / e ^ 84) * (10 ^ 11 * e ^ 56) * (1 / M)) :=
        mul_le_mul_of_nonneg_left hinner (pow_nonneg e0.le 24)
    _ ≤ e ^ 24 * ((tailConst / e ^ 84) * (10 ^ 11 * e ^ 56) * (16 / e ^ 48)) :=
        mul_le_mul_of_nonneg_left hinner2 (pow_nonneg e0.le 24)
    _ = 16 * 10 ^ 11 * tailConst * (e ^ 52)⁻¹ := by field_simp
    _ ≤ 16 * 10 ^ 11 * tailConst * (e ^ 26)⁻¹ := mul_le_mul_of_nonneg_left hinv hc

/-- **The final estimate, improved bound**: for `n ≥ 10⁶`, `p = n^{-2/3}/100`, `R = n^{1/4}`
and any `b ≤ K₃ n^{-7}` (no sign condition on `b`), the coefficients
`α = alphaI n (qOf n) (ROfI n)` and `β = betaI n (qOf n) (ROfI n) b` of the improved
comparison criterion satisfy `α + n²β ≤ K n^{-13/6}` with `K = finalConstI`. Here `n²` is
the number of query coordinates. -/
theorem alphaI_add_betaI_le {n : ℕ} (hn : 10 ^ 6 ≤ n) {b : ℝ}
    (hb : b ≤ tailConst / (n : ℝ) ^ 7) :
    alphaI n (qOf n) (ROfI n) + (n : ℝ) ^ 2 * betaI n (qOf n) (ROfI n) b
      ≤ finalConstI * (n : ℝ) ^ (-(13 / 6 : ℝ)) := by
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hMcard := card_rect_ge (n := n) hn2
  obtain ⟨e, he, hN, hp, hR, hnp, h26⟩ := exists_twelfth_root (le_trans (by norm_num) hn)
  have e0 : (0 : ℝ) < e := by linarith
  have he4 := hundred_le_e4 hn he hN
  have hR0 : (0 : ℝ) ≤ ROfI n := by rw [hR]; exact pow_nonneg (by linarith) 3
  have h1np : (1 : ℝ) ≤ (n : ℝ) * (qOf n).p := by rw [hnp]; linarith
  have hx := dThr_sq_add_n_le he hN h1np hnp
  have hy := nine_dThr_sq_add_n_le he hN h1np hnp
  have hA : thruK₁ n (qOf n) (ROfI n) + 2 * oneEndK₁ n (qOf n) (ROfI n)
      ≤ 4 * 10 ^ 11 * e ^ 22 := alpha_num_bound he hN hp hR
  have hB : thruK₂ n (qOf n) (ROfI n) + 2 * oneEndK₂ n (qOf n) (ROfI n)
      ≤ 10 ^ 11 * e ^ 56 := beta_num_bound he hN hp hR hx hy
  have hT2 : (0 : ℝ) ≤ thruK₂ n (qOf n) (ROfI n) + 2 * oneEndK₂ n (qOf n) (ROfI n) :=
    add_nonneg (thruK₂_nonneg n (qOf n) (ROfI n) hR0)
      (mul_nonneg (by norm_num) (oneEndK₂_nonneg n (qOf n) (ROfI n) hR0))
  rw [n_pow_seven hN] at hb
  have hM48 : e ^ 48 / 16 ≤ (Fintype.card (Rect (Fin n) (Fin n)) : ℝ) := by
    have h4 : e ^ 48 = (n : ℝ) ^ 4 := by rw [hN]; ring
    rw [h4]
    exact hMcard
  have hM0 : (0 : ℝ) < (Fintype.card (Rect (Fin n) (Fin n)) : ℝ) :=
    lt_of_lt_of_le (div_pos (pow_pos e0 48) (by norm_num : (0 : ℝ) < 16)) hM48
  unfold alphaI betaI
  rw [h26, hN]
  calc _ ≤ 64 * 10 ^ 11 * (e ^ 26)⁻¹ + 16 * 10 ^ 11 * tailConst * (e ^ 26)⁻¹ :=
        add_le_add (alphaI_core he hM48 hM0 hA) (betaI_core he hM48 hM0 hT2 hB hb)
    _ = finalConstI * (e ^ 26)⁻¹ := by unfold finalConstI; ring

/-- **The square-root form** used with the comparison theorem:
`√(α + n²β) ≤ √K · n^{-13/12}`. -/
theorem sqrt_alphaI_add_betaI_le {n : ℕ} (hn : 10 ^ 6 ≤ n) {b : ℝ}
    (hb : b ≤ tailConst / (n : ℝ) ^ 7) :
    Real.sqrt (alphaI n (qOf n) (ROfI n) + (n : ℝ) ^ 2 * betaI n (qOf n) (ROfI n) b)
      ≤ Real.sqrt finalConstI * (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
  have hN : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num) hn
    linarith
  calc _ ≤ Real.sqrt (finalConstI * (n : ℝ) ^ (-(13 / 6 : ℝ))) :=
        Real.sqrt_le_sqrt (alphaI_add_betaI_le hn hb)
    _ = _ := by
      rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ _),
        ← Real.rpow_mul hN.le]
      norm_num

end QuantumQueryProblems.FourCycle.Improved
