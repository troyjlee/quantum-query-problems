import QuantumQueryProblems.FourCycle.Quadratic.QueryBound
import QuantumQueryProblems.FourCycle.Lower.Parameters
import QuantumQueryProblems.FourCycle.Lower.Finding
import QuantumQueryComplexity.Quantum.Transfer.Comparison

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Parameters and the planted finding bound ([Ta, (7), (12), §8.3], Route R)

[Ta] is The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle Detection*
(29 December 2026). This is milestone Q8 of `four-cycle/LOWER_BOUND_13_12_PLAN.md`: it fixes the
parameters of [Ta, (7)], checks the hypotheses of the query bound `queryBound13` at them, bounds
the degree tail, and applies the library's comparison theorem to the comparison map
`upsilon13` of `Quadratic.QueryBound`.

## Main results

* **The parameters** of [Ta, (7)]. The density is `p = n^{-2/3}/100` (`pOf`, as a `Density`:
  `qOf n`), the density of `Lower`; its facts `np ≥ 1` (`one_le_n_mul_p`) and `1000 n² p³ ≤ 1`
  (`thousand_mul_le`) for `n ≥ 10⁶` are reused from `Lower.Parameters`. The amount of averaging
  is `R₁₃ n = n^{1/4}`, Route R's `R = 1/T` at Ta's final time `T = n^{-1/4}`. It satisfies the
  other hypotheses of `queryBound13`: `1 ≤ R ≤ n` for `n ≥ 1` (`one_le_R₁₃`, `R₁₃_le`),
  `R² ≥ 12` for `n ≥ 144` (`twelve_le_R₁₃_sq`: `R² = √n`) and `(np)² ≤ R³` for `n ≥ 1`
  (`n_mul_p_sq_le_R₁₃_cube`: `(np)² = n^{2/3}/10⁴` and `R³ = n^{3/4}`).
* **The degree tail** (`tail_le13`): for `n ≥ 10¹⁹`, `b₀ = μ(max_w deg_x(w) > D) ≤ n^{-20}`,
  with `Lower`'s threshold `D = ⌈4np⌉` (`dThr`; plan, §4.3). [Ta] bounds its remainder terms
  (of size `n⁶ρ`, `ρ = n⁴√b`) by `ξ = n^{-20}` after (12) (§7.1); here the exceptional terms are
  explicit, `β₁₃ = K₂n⁷b/M`, and the tail `b ≤ n^{-20}` itself suffices.
* **The final estimate** (`alpha13_add_beta13_le`): for constants `K₁, K₂ ≥ 0`, `n ≥ 2`,
  `p = pOf n`, `R = R₁₃ n` and any `b ≤ n^{-20}` (no sign condition on `b` is needed), the
  coefficients `α₁₃ = alpha13 K₁ n p R` and `β₁₃ = beta13 K₂ n b` of `queryBound13` satisfy
  `α₁₃ + n²β₁₃ ≤ (16(10⁴ + 2)K₁ + 16K₂) n^{-13/6}`, the order `n^{-13/6}` of [Ta, (46)]. Here
  `n²` is the number of query coordinates. At `K₁ = qb13K₁ = 2·10⁹` and `K₂ = qb13K₂ = 10¹¹` the
  constant is `quadConst = 3.21664·10¹⁴`, so `√(α₁₃ + n²β₁₃) ≤ √quadConst · n^{-13/12}`
  (`sqrt_alpha13_add_beta13_le`), and `√quadConst ≤ 2·10⁷` (`sqrt_quadConst_le`).
* **The planted finding bound.** `finding_bound13` (XOR oracle) and `finding_bound13_std` (value
  oracle): under the hypotheses of `queryBound13`, a `t`-query algorithm that outputs a
  rectangle succeeds under the planted law `μ⁺` with average probability `σ` satisfying
  `√σ ≤ (t + 4)√(α₁₃ + n²β₁₃)`, resp. `(2t + 4)√(α₁₃ + n²β₁₃)` for `t` value queries.
  `finding_bound13_params` and `finding_bound13_params_std`: for `n ≥ 10¹⁹`,
  `√σ ≤ (t + 4)√quadConst · n^{-13/12}`, resp. `(2t + 4)√quadConst · n^{-13/12}`.

## Proofs

**Twelfth roots.** For `n ≥ 1` write `n = s¹²` with `s = n^{1/12} ≥ 1`. Then `p = s^{-8}/100`,
`np = s⁴/100`, `R₁₃ = s³`, `n^{-13/6} = s^{-26}` and `n^{-13/12} = s^{-13}`, and every
statement becomes one about powers of `s`.

**The tail.** `negDist_probOf_maxDegIn_gt` gives `b₀ ≤ 2n exp(−c₀np)` with `c₀ ≥ 1`
(`one_le_cTail`). From `1 + x ≤ eˣ` at `x = y/k`, `eʸ ≥ (y/k)ᵏ`; at `y = np = s⁴/100` and
`k = 252`, `b₀ ≤ 2s¹² (25200/s⁴)^{252}`. This is at most `s^{-240} = n^{-20}` as soon as
`2·(25200 s)^{252} ≤ (s⁴)^{252}`, which holds once `s³ ≥ 2·25200`, that is
`n ≥ 50400⁴ ≈ 6.45·10¹⁸`. (`Lower.tail_le`, `b₀ ≤ 2·24!·10⁴⁸ n^{-7}`, is too weak here.)

**The final estimate.** `α₁₃ = (K₁/M)(R²/p² + n³p/R² + n²/R)`, and the three monomials of the
bracket are `R²/p² = 10⁴s²²`, `n³p/R² = s²²/100` and `n²/R = s²¹`, of sum at most
`(10⁴ + 2)s²²`; with `K₁ ≥ 0` and `M ≥ n⁴/16 = s⁴⁸/16` (`card_rect_ge`) this gives
`α₁₃ ≤ 16(10⁴ + 2)K₁ s^{-26}`. The exceptional part is, with `K₂ ≥ 0`,
`n²β₁₃ = K₂n⁹b/M ≤ K₂n⁹n^{-20}/M ≤ 16K₂ n^{-15} ≤ 16K₂ n^{-13/6}` (first `b ≤ n^{-20}`, then
`M ≥ n⁴/16`, so that no sign condition on `b` is needed).

**The finding bound.** As in `Lower.Finding`, the library's `theorem_4_1` (resp.
`theorem_4_1_std`) is applied to the negative law `μ` (`negDist`) read by the identity, the
labelled positive law `μ⁺` (`posMix`) read through `y`, the relation `RectOut`, the comparison
map `upsilon13 n q R` (constant preservation: `upsilon13_mulVec_ket`), the four-query verifier
`rectVerifier`, and the query bound `queryBound13` on the verified workspace. The coefficients
are constant in `e`, so `sup α + ∑ₑ β = α + n²β`.

## The numerals of the endpoints (Decision D3)

Milestone Q9 derives the endpoints from `finding_bound13_params_std` and the masked finder, as
`Lower.promised_square_bound` and `Lower.unique_bipartite_detection_lower` do:
`7/64 ≤ (1344t + 4)√quadConst · n^{-13/12}` with `n = ⌊N/2⌋`, and `N^{13/12} ≤ 4 n^{13/12}`.
With `√quadConst ≤ 2·10⁷` this gives `N^{13/12}/10²⁴ ≤ t` once `n^{13/12} ≥ 10⁹`, so the
proposed `N ≥ 10³⁰` and `N^{13/12}/10²⁴ ≤ t` hold with a wide margin (the threshold of this
module, `n ≥ 10¹⁹`, is the binding one; `N ≥ 10²⁰` and `N^{13/12}/10¹² ≤ t` would also follow).
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity

/-! ## The parameters -/

/-- **The amount of averaging** `R₁₃ = n^{1/4}`: Route R's `R = 1/T` at [Ta]'s final time
`T = n^{-1/4}` ([Ta, (7)]). -/
noncomputable def R₁₃ (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)

/-- `N^{k/12} = (N^{1/12})^k`. -/
private lemma rpow_twelfth {N : ℝ} (hN : 0 < N) (k : ℕ) :
    N ^ ((k : ℝ) / 12) = (N ^ ((1 : ℝ) / 12)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1
  ring

/-- **Twelfth roots**: for `n ≥ 1`, `n = s¹²` with `s = n^{1/12} ≥ 1`, and then
`p = s^{-8}/100`, `R₁₃ = s³`, `n^{-13/6} = s^{-26}` and `n^{-13/12} = s^{-13}`. -/
private lemma exists_twelfth_root {n : ℕ} (hn : 1 ≤ n) :
    ∃ s : ℝ, 1 ≤ s ∧ (n : ℝ) = s ^ 12 ∧ (qOf n).p = (s ^ 8)⁻¹ / 100 ∧ R₁₃ n = s ^ 3
      ∧ (n : ℝ) ^ (-(13 / 6 : ℝ)) = (s ^ 26)⁻¹ ∧ (n : ℝ) ^ (-(13 / 12 : ℝ)) = (s ^ 13)⁻¹ := by
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n := by linarith
  refine ⟨(n : ℝ) ^ ((1 : ℝ) / 12), Real.one_le_rpow hN1 (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · have h := rpow_twelfth hN 12
    norm_num at h
    exact h
  · have h := rpow_twelfth hN 8
    norm_num at h
    rw [qOf_p, pOf_eq hn, Real.rpow_neg hN.le, h]
  · have h := rpow_twelfth hN 3
    norm_num at h
    exact h
  · have h := rpow_twelfth hN 26
    norm_num at h
    rw [Real.rpow_neg hN.le, h]
  · have h := rpow_twelfth hN 13
    norm_num at h
    rw [Real.rpow_neg hN.le, h]

/-- `np = s⁴/100` in terms of the twelfth root `s = n^{1/12}`. -/
private lemma n_mul_p_eq {n : ℕ} {s : ℝ} (hs : 1 ≤ s) (hN : (n : ℝ) = s ^ 12)
    (hp : (qOf n).p = (s ^ 8)⁻¹ / 100) : (n : ℝ) * (qOf n).p = s ^ 4 / 100 := by
  have s0 : 0 < s := by linarith
  rw [hN, hp]
  field_simp

/-- **`R₁₃ ≥ 1`** for `n ≥ 1`. -/
theorem one_le_R₁₃ {n : ℕ} (hn : 1 ≤ n) : 1 ≤ R₁₃ n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- **`R₁₃ ≤ n`** for `n ≥ 1`. -/
theorem R₁₃_le {n : ℕ} (hn : 1 ≤ n) : R₁₃ n ≤ n := by
  obtain ⟨s, hs, hN, -, hR, -, -⟩ := exists_twelfth_root hn
  rw [hR, hN]
  exact pow_le_pow_right₀ hs (by norm_num)

/-- **`R₁₃² ≥ 12`** for `n ≥ 144`, as `R₁₃² = √n`. -/
theorem twelve_le_R₁₃_sq {n : ℕ} (hn : 144 ≤ n) : 12 ≤ R₁₃ n ^ 2 := by
  obtain ⟨s, hs, hN, -, hR, -, -⟩ := exists_twelfth_root (le_trans (by norm_num) hn)
  have h144 : (144 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (12 : ℝ) ^ 2 ≤ ((s ^ 3) ^ 2) ^ 2 := by
    have e : ((s ^ 3) ^ 2) ^ 2 = (n : ℝ) := by
      rw [hN]
      ring
    rw [e]
    linarith
  rw [hR]
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h2

/-- **`(np)² ≤ R₁₃³`** for `n ≥ 1`: `(np)² = n^{2/3}/10⁴` and `R₁₃³ = n^{3/4}`. -/
theorem n_mul_p_sq_le_R₁₃_cube {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * (qOf n).p) ^ 2 ≤ R₁₃ n ^ 3 := by
  obtain ⟨s, hs, hN, hp, hR, -, -⟩ := exists_twelfth_root hn
  rw [n_mul_p_eq hs hN hp, hR]
  have h8 : 0 ≤ s ^ 8 := by positivity
  have h89 : s ^ 8 ≤ s ^ 9 := pow_le_pow_right₀ hs (by norm_num)
  calc (s ^ 4 / 100) ^ 2 = s ^ 8 / 10000 := by ring
    _ ≤ s ^ 9 := by linarith
    _ = (s ^ 3) ^ 3 := by ring

/-! ## The degree tail -/

/-- `(x/k)ᵏ ≤ eˣ` for `x ≥ 0` and `k ≥ 1`, from `1 + x/k ≤ e^{x/k}`. -/
private lemma pow_div_le_exp {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    (x / k) ^ k ≤ Real.exp x := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc (x / k) ^ k ≤ (x / k + 1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    _ ≤ Real.exp (x / k) ^ k := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k
    _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

/-- `2xᵏ ≤ yᵏ` when `0 ≤ x`, `2x ≤ y` and `k ≥ 1`. -/
private lemma two_mul_pow_le {x y : ℝ} (hx : 0 ≤ x) (hxy : 2 * x ≤ y) {k : ℕ} (hk : k ≠ 0) :
    2 * x ^ k ≤ y ^ k :=
  calc 2 * x ^ k ≤ 2 ^ k * x ^ k :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hk) (by positivity)
    _ = (2 * x) ^ k := (mul_pow 2 x k).symm
    _ ≤ y ^ k := pow_le_pow_left₀ (by positivity) hxy k

/-- The algebraic core of the tail bound, with `n = s¹²` (and `c = 25200`): if `2c ≤ s³`, then
`2s¹²/(s⁴/c)^{252} ≤ 1/(s¹²)^{20}`. -/
private lemma tail_core {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (hsc : 2 * c ≤ s ^ 3) :
    2 * s ^ 12 / (s ^ 4 / c) ^ 252 ≤ 1 / (s ^ 12) ^ 20 := by
  have h2 : 2 * (c * s) ≤ s ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hsc hs.le
    calc 2 * (c * s) = 2 * c * s := by ring
      _ ≤ s ^ 3 * s := h
      _ = s ^ 4 := by ring
  have key := two_mul_pow_le (by positivity) h2 (by norm_num : (252 : ℕ) ≠ 0)
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_pow, one_mul,
    le_div_iff₀ (by positivity)]
  calc 2 * s ^ 12 * (s ^ 12) ^ 20 * c ^ 252 = 2 * (c * s) ^ 252 := by ring
    _ ≤ (s ^ 4) ^ 252 := key

/-- **The degree tail** `b₀ = μ(max_w deg_x(w) > D) ≤ n^{-20}` for `n ≥ 10¹⁹`, at
`p = n^{-2/3}/100` and with `Lower`'s threshold `D = ⌈4np⌉`: by `b₀ ≤ 2n exp(−c₀np)` with
`c₀ ≥ 1`, `np = n^{1/3}/100` and `eʸ ≥ (y/252)^{252}`. -/
theorem tail_le13 {n : ℕ} (hn : 10 ^ 19 ≤ n) :
    (negDist n (qOf n)).probOf (fun x => dThr n (qOf n) < maxDegIn x)
      ≤ 1 / (n : ℝ) ^ 20 := by
  obtain ⟨s, hs, hN, hp, -, -, -⟩ := exists_twelfth_root (le_trans (by norm_num) hn)
  have s0 : 0 < s := by linarith
  have hnp := n_mul_p_eq hs hN hp
  have hs3 : 2 * 25200 ≤ s ^ 3 := by
    have h19 : (10 : ℝ) ^ 19 ≤ n := by exact_mod_cast hn
    have h4 : (2 * 25200 : ℝ) ^ 4 ≤ (s ^ 3) ^ 4 :=
      calc (2 * 25200 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 19 := by norm_num
        _ ≤ (n : ℝ) := h19
        _ = (s ^ 3) ^ 4 := by
            rw [hN]
            ring
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 h4
  have hy0 : 0 ≤ s ^ 4 / 100 := by positivity
  have h1 : Real.exp (-(cTail * n * (qOf n).p)) ≤ Real.exp (-(s ^ 4 / 100)) := by
    apply Real.exp_le_exp.2
    have hc := one_le_cTail
    rw [mul_assoc, hnp]
    nlinarith
  have h2 : (s ^ 4 / 25200) ^ 252 ≤ Real.exp (s ^ 4 / 100) := by
    have h := pow_div_le_exp hy0 (by norm_num : 0 < 252)
    have e : s ^ 4 / 100 / ((252 : ℕ) : ℝ) = s ^ 4 / 25200 := by
      push_cast
      ring
    rwa [e] at h
  calc (negDist n (qOf n)).probOf (fun x => dThr n (qOf n) < maxDegIn x)
      ≤ 2 * n * Real.exp (-(cTail * n * (qOf n).p)) := negDist_probOf_maxDegIn_gt (qOf n)
    _ ≤ 2 * n * Real.exp (-(s ^ 4 / 100)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * n / Real.exp (s ^ 4 / 100) := by
        rw [Real.exp_neg]
        ring
    _ ≤ 2 * n / (s ^ 4 / 25200) ^ 252 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    _ ≤ 1 / (n : ℝ) ^ 20 := by
        rw [hN]
        exact tail_core s0 (by norm_num) hs3

/-! ## The final estimate -/

/-- `K₁ = qb13K₁ ≥ 0`. -/
theorem qb13K₁_nonneg : 0 ≤ qb13K₁ := by
  unfold qb13K₁
  norm_num

/-- `K₂ = qb13K₂ ≥ 0`. -/
theorem qb13K₂_nonneg : 0 ≤ qb13K₂ := by
  unfold qb13K₂
  norm_num

/-- **The constant of the planted finding bound**: `quadConst = 16(10⁴ + 2)K₁ + 16K₂` at
`K₁ = qb13K₁ = 2·10⁹` and `K₂ = qb13K₂ = 10¹¹`, that is `3.21664·10¹⁴`. -/
noncomputable def quadConst : ℝ := 16 * (10 ^ 4 + 2) * qb13K₁ + 16 * qb13K₂

/-- `quadConst ≥ 0`. -/
theorem quadConst_nonneg : 0 ≤ quadConst := by
  unfold quadConst qb13K₁ qb13K₂
  norm_num

/-- The algebraic core of the `α₁₃` bound, with `n = s¹²`, `p = s^{-8}/100` and `R = s³`. -/
private lemma alpha13_core {K₁ M s : ℝ} (hK₁ : 0 ≤ K₁) (hs : 1 ≤ s)
    (hM : (s ^ 12) ^ 4 / 16 ≤ M) :
    K₁ / M * ((s ^ 3) ^ 2 / ((s ^ 8)⁻¹ / 100) ^ 2
      + (s ^ 12) ^ 3 * ((s ^ 8)⁻¹ / 100) / (s ^ 3) ^ 2 + (s ^ 12) ^ 2 / s ^ 3)
      ≤ 16 * (10 ^ 4 + 2) * K₁ * (s ^ 26)⁻¹ := by
  have s0 : 0 < s := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hsum : (s ^ 3) ^ 2 / ((s ^ 8)⁻¹ / 100) ^ 2
      + (s ^ 12) ^ 3 * ((s ^ 8)⁻¹ / 100) / (s ^ 3) ^ 2 + (s ^ 12) ^ 2 / s ^ 3
      = 10 ^ 4 * s ^ 22 + s ^ 22 / 100 + s ^ 21 := by
    field_simp
    ring
  have h21 : s ^ 21 ≤ s ^ 22 := pow_le_pow_right₀ hs (by norm_num)
  have h22 : 0 ≤ s ^ 22 := by positivity
  have hle : 10 ^ 4 * s ^ 22 + s ^ 22 / 100 + s ^ 21 ≤ (10 ^ 4 + 2) * s ^ 22 := by linarith
  have hMinv : K₁ / M ≤ K₁ * (16 / (s ^ 12) ^ 4) := by
    have h : 1 / M ≤ 16 / (s ^ 12) ^ 4 :=
      calc 1 / M ≤ 1 / ((s ^ 12) ^ 4 / 16) := one_div_le_one_div_of_le (by positivity) hM
        _ = 16 / (s ^ 12) ^ 4 := by field_simp
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h hK₁
  rw [hsum]
  calc K₁ / M * (10 ^ 4 * s ^ 22 + s ^ 22 / 100 + s ^ 21)
      ≤ K₁ * (16 / (s ^ 12) ^ 4) * ((10 ^ 4 + 2) * s ^ 22) :=
        mul_le_mul hMinv hle (by positivity) (by positivity)
    _ = 16 * (10 ^ 4 + 2) * K₁ * (s ^ 26)⁻¹ := by
        field_simp

/-- The algebraic core of the `n²β₁₃` bound, with `n = s¹²`. -/
private lemma beta13_core {K₂ M b s : ℝ} (hK₂ : 0 ≤ K₂) (hs : 1 ≤ s)
    (hM : (s ^ 12) ^ 4 / 16 ≤ M) (hb : b ≤ 1 / (s ^ 12) ^ 20) :
    (s ^ 12) ^ 2 * (K₂ * (s ^ 12) ^ 7 * b / M) ≤ 16 * K₂ * (s ^ 26)⁻¹ := by
  have s0 : 0 < s := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hMinv : 1 / M ≤ 16 / (s ^ 12) ^ 4 :=
    calc 1 / M ≤ 1 / ((s ^ 12) ^ 4 / 16) := one_div_le_one_div_of_le (by positivity) hM
      _ = 16 / (s ^ 12) ^ 4 := by field_simp
  have h26 : (s ^ 180)⁻¹ ≤ (s ^ 26)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hs (by norm_num))
  calc (s ^ 12) ^ 2 * (K₂ * (s ^ 12) ^ 7 * b / M) = K₂ * (s ^ 12) ^ 9 * b * (1 / M) := by ring
    _ ≤ K₂ * (s ^ 12) ^ 9 * (1 / (s ^ 12) ^ 20) * (16 / (s ^ 12) ^ 4) := by
        refine mul_le_mul ?_ hMinv (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 16 * K₂ * (s ^ 180)⁻¹ := by
        field_simp
    _ ≤ 16 * K₂ * (s ^ 26)⁻¹ := mul_le_mul_of_nonneg_left h26 (by positivity)

/-- **The final estimate**: for constants `K₁, K₂ ≥ 0`, `n ≥ 2`, `p = n^{-2/3}/100`,
`R = n^{1/4}` and any `b ≤ n^{-20}` (no sign condition on `b` is needed), the coefficients
`α₁₃ = K₁/M · (R²/p² + n³p/R² + n²/R)` and `β₁₃ = K₂ n⁷ b/M` of `queryBound13` satisfy
`α₁₃ + n²β₁₃ ≤ (16(10⁴ + 2)K₁ + 16K₂) n^{-13/6}`. Here `n²` is the number of query
coordinates. -/
theorem alpha13_add_beta13_le {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) {n : ℕ} (hn : 2 ≤ n)
    {b : ℝ} (hb : b ≤ 1 / (n : ℝ) ^ 20) :
    alpha13 K₁ n (qOf n) (R₁₃ n) + (n : ℝ) ^ 2 * beta13 K₂ n b
      ≤ (16 * (10 ^ 4 + 2) * K₁ + 16 * K₂) * (n : ℝ) ^ (-(13 / 6 : ℝ)) := by
  have hM := card_rect_ge hn
  obtain ⟨s, hs, hN, hp, hR, h26, -⟩ := exists_twelfth_root (le_trans (by norm_num) hn)
  unfold alpha13 beta13
  rw [hR, h26, hp, hN]
  rw [hN] at hb hM
  generalize (Fintype.card (Rect (Fin n) (Fin n)) : ℝ) = M at *
  calc _ ≤ 16 * (10 ^ 4 + 2) * K₁ * (s ^ 26)⁻¹ + 16 * K₂ * (s ^ 26)⁻¹ :=
        add_le_add (alpha13_core hK₁ hs hM) (beta13_core hK₂ hs hM hb)
    _ = _ := by ring

/-- **The square-root form** used with the comparison theorem: for `n ≥ 2` and `b ≤ n^{-20}`,
`√(α₁₃ + n²β₁₃) ≤ √quadConst · n^{-13/12}` at `K₁ = qb13K₁`, `K₂ = qb13K₂`. -/
theorem sqrt_alpha13_add_beta13_le {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : b ≤ 1 / (n : ℝ) ^ 20) :
    Real.sqrt (alpha13 qb13K₁ n (qOf n) (R₁₃ n) + (n : ℝ) ^ 2 * beta13 qb13K₂ n b)
      ≤ Real.sqrt quadConst * (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc _ ≤ Real.sqrt (quadConst * (n : ℝ) ^ (-(13 / 6 : ℝ))) :=
        Real.sqrt_le_sqrt (alpha13_add_beta13_le qb13K₁_nonneg qb13K₂_nonneg hn hb)
    _ = _ := by
      rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ _),
        ← Real.rpow_mul hN.le]
      norm_num

/-- **`√quadConst ≤ 2·10⁷`** (`quadConst = 3.21664·10¹⁴`). -/
theorem sqrt_quadConst_le : Real.sqrt quadConst ≤ 2 * 10 ^ 7 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  unfold quadConst qb13K₁ qb13K₂
  norm_num

/-! ## The planted finding bound -/

variable (n : ℕ) (q : Density)

/-- For coefficients constant in `e`, `sup α + ∑ β = α + n² β` (`Lower.Finding`'s private
helper, reproduced). -/
private lemma iSup_add_sum_const [Nonempty (Rect (Fin n) (Fin n))] (a c : ℝ) :
    (⨆ _e : Fin n × Fin n, a) + ∑ _e : Fin n × Fin n, c = a + (n : ℝ) ^ 2 * c := by
  have := nonempty_coord n
  rw [ciSup_const, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The planted finding bound**, XOR model, [Ta, §8.3] under Route R. Assume the hypotheses
of `queryBound13`: `np ≥ 1`, `1000n²p³ ≤ 1`, `μ(max degree > D) ≤ b`, `1 ≤ R ≤ n`, `R² ≥ 12`
and `(np)² ≤ R³`. Every `t`-query algorithm outputting a rectangle succeeds under `μ⁺` with
average probability `σ` satisfying `√σ ≤ (t + 4) √(α₁₃ + n²β₁₃)`, where
`α₁₃ = alpha13 qb13K₁ n q R` and `β₁₃ = beta13 qb13K₂ n b`. -/
theorem finding_bound13 [Nonempty (Rect (Fin n) (Fin n))] (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {R : ℝ} (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    Real.sqrt ((posMix n q).avgXorSuccessProb A t (fun ty => ty.2) (fun ty o => RectOut n ty.2 o))
      ≤ ((t : ℝ) + 4)
        * Real.sqrt (alpha13 qb13K₁ n q R + (n : ℝ) ^ 2 * beta13 qb13K₂ n b) := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := le_trans ((negDist n q).probOf_nonneg _) hb
  have h := theorem_4_1 (negDist n q) (fun x => x) (posMix n q) (fun ty => ty.2)
    (fun ty o => RectOut n ty.2 o) (upsilon13 n q R) (upsilon13_mulVec_ket n q hR0)
    (α := fun _ => alpha13 qb13K₁ n q R) (β := fun _ => beta13 qb13K₂ n b)
    (fun _ => alpha13_nonneg qb13K₁_nonneg n q hR0)
    (fun _ => beta13_nonneg qb13K₂_nonneg n hb0)
    (rectVerifier n) (rectVerifier_complete n q) (rectVerifier_sound n q) A t
    (queryBound13 n q h1 h2 hb hR hRn hR12 hnp _)
  rw [iSup_add_sum_const] at h
  push_cast at h
  exact h

/-- **The planted finding bound**, value-oracle model: `t` value queries give the factor
`2t + 4`. -/
theorem finding_bound13_std [Nonempty (Rect (Fin n) (Fin n))] (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {R : ℝ} (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    Real.sqrt ((posMix n q).avgSuccessProb A t (fun ty => ty.2) (fun ty o => RectOut n ty.2 o))
      ≤ (2 * (t : ℝ) + 4)
        * Real.sqrt (alpha13 qb13K₁ n q R + (n : ℝ) ^ 2 * beta13 qb13K₂ n b) := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := le_trans ((negDist n q).probOf_nonneg _) hb
  -- Keeps instance synthesis for `DecidableEq (VerWS (Fin n × Fin n) _ 4)` within the size limit.
  let : DecidableEq (Option (Fin n × Fin n) × Option Bool) := inferInstance
  have h := theorem_4_1_std (negDist n q) (fun x => x) (posMix n q) (fun ty => ty.2)
    (fun ty o => RectOut n ty.2 o) (upsilon13 n q R) (upsilon13_mulVec_ket n q hR0)
    (α := fun _ => alpha13 qb13K₁ n q R) (β := fun _ => beta13 qb13K₂ n b)
    (fun _ => alpha13_nonneg qb13K₁_nonneg n q hR0)
    (fun _ => beta13_nonneg qb13K₂_nonneg n hb0)
    (rectVerifier n) (rectVerifier_complete n q) (rectVerifier_sound n q) A t
    (queryBound13 n q h1 h2 hb hR hRn hR12 hnp _)
  rw [iSup_add_sum_const] at h
  push_cast at h
  exact h

/-- **The planted finding bound at the parameters of [Ta, (7)]**, XOR model. For `n ≥ 10¹⁹`,
with `p = n^{-2/3}/100` (`qOf n`), `R = n^{1/4}` (`R₁₃ n`) and `b = n^{-20}`, every `t`-query
algorithm finds a rectangle under `μ⁺` with average probability `σ` satisfying
`√σ ≤ (t + 4) √quadConst · n^{-13/12}`. -/
theorem finding_bound13_params {n : ℕ} (hn : 10 ^ 19 ≤ n) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    haveI := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
    Real.sqrt ((posMix n (qOf n)).avgXorSuccessProb A t (fun ty => ty.2)
        (fun ty o => RectOut n ty.2 o))
      ≤ ((t : ℝ) + 4) * Real.sqrt quadConst * (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
  have := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn6 : 10 ^ 6 ≤ n := le_trans (by norm_num) hn
  have h := finding_bound13 n (qOf n) (one_le_n_mul_p hn6) (thousand_mul_le hn6) (tail_le13 hn)
    (one_le_R₁₃ hn1) (R₁₃_le hn1) (twelve_le_R₁₃_sq (le_trans (by norm_num) hn))
    (n_mul_p_sq_le_R₁₃_cube hn1) A t
  have hc := sqrt_alpha13_add_beta13_le (le_trans (by norm_num) hn) (le_refl _)
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

/-- **The planted finding bound at the parameters of [Ta, (7)]**, value-oracle model: for
`n ≥ 10¹⁹`, `√σ ≤ (2t + 4) √quadConst · n^{-13/12}`. -/
theorem finding_bound13_params_std {n : ℕ} (hn : 10 ^ 19 ≤ n) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    haveI := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
    Real.sqrt ((posMix n (qOf n)).avgSuccessProb A t (fun ty => ty.2)
        (fun ty o => RectOut n ty.2 o))
      ≤ (2 * (t : ℝ) + 4) * Real.sqrt quadConst * (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
  have := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn6 : 10 ^ 6 ≤ n := le_trans (by norm_num) hn
  have h := finding_bound13_std n (qOf n) (one_le_n_mul_p hn6) (thousand_mul_le hn6)
    (tail_le13 hn) (one_le_R₁₃ hn1) (R₁₃_le hn1) (twelve_le_R₁₃_sq (le_trans (by norm_num) hn))
    (n_mul_p_sq_le_R₁₃_cube hn1) A t
  have hc := sqrt_alpha13_add_beta13_le (le_trans (by norm_num) hn) (le_refl _)
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

end QuantumQueryProblems.FourCycle.Quadratic
