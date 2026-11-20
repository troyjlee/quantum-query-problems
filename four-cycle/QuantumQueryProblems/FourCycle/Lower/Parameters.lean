import QuantumQueryProblems.FourCycle.Lower.Interactions

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Choosing the parameters

The end of the section "The lower bound" of the paper (tex lines ~339–356), just before the proof
of Theorem 1, fixes the edge density and the amount of averaging and evaluates the coefficients
of the comparison criterion.

* **Parameters.** `p = n^{-2/3}/100` (`pOf`, as a `Density`: `qOf n`; paper line 77) and
  `R = (np)^{2/3}` (`ROf`), which balances the first and last terms of `Mα`. Then
  `np = n^{1/3}/100` (`n_mul_qOf_p`). For `n ≥ 10⁶`: `np ≥ 1` (`one_le_n_mul_p`),
  `1000 n² p³ ≤ 1` (`thousand_mul_le`), `1/p ≤ n` (`inv_p_le`) and `R ≥ 1` (`one_le_ROf`).
* **Rectangles.** `M = C(n,2)² ≥ n⁴/16` for `n ≥ 2` (`card_rect_ge`).
* **Degree tail.** `b₀ = μ(max_w deg_x(w) > D) ≤ 2n exp(−c₀ np) ≤ 2n exp(−np)`, and
  `exp(y) ≥ y²⁴/24!` at `y = np = n^{1/3}/100` gives `b₀ ≤ K₃ n^{-7}` with
  `K₃ = 2 · 24! · 10⁴⁸` (`tailConst`, `tail_le`).
* **The final estimate.** With `M` the number of rectangles, the coefficients of the paper,
  `α = K₁/M · (nR/p + n²/R + n²/R² + n³p/R²)` (`alphaShape`) and `β = K₂ n⁶ b/M` (`betaShape`),
  satisfy `α + n²β ≤ K n^{-19/9}` with `K = 320 K₁ + 16 K₃ K₂` (`finalConst`,
  `alpha_add_beta_le`), and hence `√(α + n²β) ≤ √K · n^{-19/18}` (`sqrt_alpha_add_beta_le`).
  Writing `c = (np)^{1/3}`, so that `R = c²`, the four terms of `Mα/K₁` are
  `n²/c, n²/c², n²/c⁴, n²/c`, of orders `n^{17/9}, n^{16/9}, n^{14/9}, n^{17/9}`; as `c ≥ 1` and
  `c ≥ n^{1/9}/5`, their sum is at most `20 n^{17/9}`, and `M ≥ n⁴/16` gives
  `α ≤ 320 K₁ n^{-19/9}`. The exceptional part is `n²β ≤ 16 K₂ n⁴ b ≤ 16 K₂ K₃ n^{-3}`.
  The coefficients `K₁, K₂` are left abstract here; the query bound instantiates them.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity

/-! ## The parameters -/

/-- **The edge density** `p = n^{-2/3}/100`. So that it is a `Density` for every `n`, `n` is
replaced by `max n 1`, which changes nothing for `n ≥ 1` (`pOf_eq`). -/
noncomputable def pOf (n : ℕ) : ℝ := (max (n : ℝ) 1) ^ (-(2 / 3 : ℝ)) / 100

/-- `p > 0`. -/
theorem pOf_pos (n : ℕ) : 0 < pOf n := by
  unfold pOf
  have : 0 < max (n : ℝ) 1 := lt_max_of_lt_right one_pos
  positivity

/-- `p ≤ 1/100 ≤ 1/2`. -/
theorem pOf_le_half (n : ℕ) : pOf n ≤ 1 / 2 := by
  unfold pOf
  have h := Real.rpow_le_one_of_one_le_of_nonpos (le_max_right (n : ℝ) 1)
    (by norm_num : -(2 / 3 : ℝ) ≤ 0)
  linarith

/-- **The edge density as a `Density`**: `p = n^{-2/3}/100`. -/
noncomputable def qOf (n : ℕ) : Density := ⟨pOf n, pOf_pos n, pOf_le_half n⟩

/-- The density of `qOf n` is `pOf n`. -/
@[simp] theorem qOf_p (n : ℕ) : (qOf n).p = pOf n := rfl

/-- `p = n^{-2/3}/100` for `n ≥ 1`. -/
theorem pOf_eq {n : ℕ} (hn : 1 ≤ n) : pOf n = (n : ℝ) ^ (-(2 / 3 : ℝ)) / 100 := by
  unfold pOf
  rw [max_eq_left (by exact_mod_cast hn)]

/-- **The amount of averaging** `R = (np)^{2/3}`. -/
noncomputable def ROf (n : ℕ) : ℝ := ((n : ℝ) * (qOf n).p) ^ ((2 : ℝ) / 3)

/-- `N^{k/9} = (N^{1/9})^k`. -/
private lemma rpow_ninth {N : ℝ} (hN : 0 < N) (k : ℕ) :
    N ^ ((k : ℝ) / 9) = (N ^ ((1 : ℝ) / 9)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1
  ring

/-- Ninth roots: for `n ≥ 1`, `n = e⁹` with `e ≥ 1`, `p = e^{-6}/100` and
`n^{-19/9} = e^{-19}`. -/
private lemma exists_ninth_root {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : ℝ, 1 ≤ e ∧ (n : ℝ) = e ^ 9 ∧ (qOf n).p = (e ^ 6)⁻¹ / 100
      ∧ (n : ℝ) ^ (-(19 / 9 : ℝ)) = (e ^ 19)⁻¹ ∧ (n : ℝ) ^ ((1 : ℝ) / 3) = e ^ 3 := by
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n := by linarith
  refine ⟨(n : ℝ) ^ ((1 : ℝ) / 9), Real.one_le_rpow hN1 (by norm_num), ?_, ?_, ?_, ?_⟩
  · have h := rpow_ninth hN 9
    norm_num at h
    exact h
  · have h := rpow_ninth hN 6
    norm_num at h
    rw [qOf_p, pOf_eq hn, Real.rpow_neg hN.le, h]
  · have h := rpow_ninth hN 19
    norm_num at h
    rw [Real.rpow_neg hN.le, h]
  · have h := rpow_ninth hN 3
    norm_num at h
    exact h

/-- For `n ≥ 10⁶`, the ninth root `e = n^{1/9}` has `e³ ≥ 100`. -/
private lemma hundred_le_cube {n : ℕ} (hn : 10 ^ 6 ≤ n) {e : ℝ} (he : 1 ≤ e)
    (hN : (n : ℝ) = e ^ 9) : 100 ≤ e ^ 3 := by
  have hN6 : (10 : ℝ) ^ 6 ≤ n := by exact_mod_cast hn
  refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  rw [← pow_mul]
  norm_num
  linarith

/-- `np = e³/100` in terms of the ninth root `e = n^{1/9}`. -/
private lemma n_mul_p_eq {n : ℕ} {e : ℝ} (he : 1 ≤ e) (hN : (n : ℝ) = e ^ 9)
    (hp : (qOf n).p = (e ^ 6)⁻¹ / 100) : (n : ℝ) * (qOf n).p = e ^ 3 / 100 := by
  have e0 : 0 < e := by linarith
  rw [hN, hp]
  field_simp

/-- `np = n^{1/3}/100` for `n ≥ 1`. -/
theorem n_mul_qOf_p {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (qOf n).p = (n : ℝ) ^ ((1 : ℝ) / 3) / 100 := by
  obtain ⟨e, he, hN, hp, -, h3⟩ := exists_ninth_root hn
  rw [n_mul_p_eq he hN hp, h3]

/-- **`np ≥ 1`** for `n ≥ 10⁶`. -/
theorem one_le_n_mul_p {n : ℕ} (hn : 10 ^ 6 ≤ n) : 1 ≤ (n : ℝ) * (qOf n).p := by
  obtain ⟨e, he, hN, hp, -, -⟩ := exists_ninth_root (le_trans (by norm_num) hn)
  rw [n_mul_p_eq he hN hp]
  linarith [hundred_le_cube hn he hN]

/-- **`1000 n² p³ ≤ 1`** for `n ≥ 10⁶` (indeed `n²p³ = 10⁻⁶` for every `n ≥ 1`). -/
theorem thousand_mul_le {n : ℕ} (hn : 10 ^ 6 ≤ n) :
    1000 * (n : ℝ) ^ 2 * (qOf n).p ^ 3 ≤ 1 := by
  obtain ⟨e, he, hN, hp, -, -⟩ := exists_ninth_root (le_trans (by norm_num) hn)
  have e0 : 0 < e := by linarith
  have h : 1000 * (n : ℝ) ^ 2 * (qOf n).p ^ 3 = 1 / 1000 := by
    rw [hN, hp]
    field_simp
    ring
  rw [h]
  norm_num

/-- **`1/p ≤ n`** for `n ≥ 10⁶`. -/
theorem inv_p_le {n : ℕ} (hn : 10 ^ 6 ≤ n) : (qOf n).p⁻¹ ≤ n := by
  obtain ⟨e, he, hN, hp, -, -⟩ := exists_ninth_root (le_trans (by norm_num) hn)
  have e0 : 0 < e := by linarith
  have h3 := hundred_le_cube hn he hN
  have h : (qOf n).p⁻¹ = 100 * e ^ 6 := by
    rw [hp]
    field_simp
  rw [h, hN]
  have h6 : 0 ≤ e ^ 6 := by positivity
  nlinarith

/-- **`R ≥ 1`** for `n ≥ 10⁶`. -/
theorem one_le_ROf {n : ℕ} (hn : 10 ^ 6 ≤ n) : 1 ≤ ROf n :=
  Real.one_le_rpow (one_le_n_mul_p hn) (by norm_num)

/-- **`M ≥ n⁴/16`** for `n ≥ 2`, as `C(n,2) = n(n−1)/2 ≥ n²/4`. -/
theorem card_rect_ge {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 4 / 16 ≤ Fintype.card (Rect (Fin n) (Fin n)) := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [card_rect_fin, Nat.cast_pow, Nat.cast_choose_two]
  have h : (n : ℝ) ^ 2 / 4 ≤ n * (n - 1) / 2 := by nlinarith
  calc (n : ℝ) ^ 4 / 16 = ((n : ℝ) ^ 2 / 4) ^ 2 := by ring
    _ ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2

/-! ## The degree tail -/

/-- **The tail constant** `K₃ = 2 · 24! · 10⁴⁸`. -/
noncomputable def tailConst : ℝ := 2 * (Nat.factorial 24 : ℝ) * 10 ^ 48

/-- `K₃ > 0`. -/
theorem tailConst_pos : 0 < tailConst := by
  unfold tailConst
  positivity

/-- **The degree tail** `b₀ = μ(max_w deg_x(w) > D) ≤ K₃ n^{-7}` for `n ≥ 1`: by
`b₀ ≤ 2n exp(−c₀ np)` with `c₀ ≥ 1`, `np = n^{1/3}/100` and `exp(y) ≥ y²⁴/24!`. -/
theorem tail_le {n : ℕ} (hn : 1 ≤ n) :
    (negDist n (qOf n)).probOf (fun x => dThr n (qOf n) < maxDegIn x)
      ≤ tailConst / (n : ℝ) ^ 7 := by
  obtain ⟨e, he, hN, hp, -, -⟩ := exists_ninth_root hn
  have e0 : 0 < e := by linarith
  have hnp := n_mul_p_eq he hN hp
  have hy0 : 0 < e ^ 3 / 100 := by positivity
  have h1 : Real.exp (-(cTail * n * (qOf n).p)) ≤ Real.exp (-(e ^ 3 / 100)) := by
    apply Real.exp_le_exp.2
    have hc := one_le_cTail
    rw [mul_assoc, hnp]
    nlinarith
  have h2 : Real.exp (-(e ^ 3 / 100)) ≤ (Nat.factorial 24 : ℝ) / (e ^ 3 / 100) ^ 24 := by
    rw [Real.exp_neg]
    have hf := Real.pow_div_factorial_le_exp (e ^ 3 / 100) hy0.le 24
    have hpos : 0 < (e ^ 3 / 100) ^ 24 / (Nat.factorial 24 : ℝ) := by positivity
    calc (Real.exp (e ^ 3 / 100))⁻¹ ≤ ((e ^ 3 / 100) ^ 24 / (Nat.factorial 24 : ℝ))⁻¹ :=
          inv_anti₀ hpos hf
      _ = _ := by rw [inv_div]
  calc (negDist n (qOf n)).probOf (fun x => dThr n (qOf n) < maxDegIn x)
      ≤ 2 * n * Real.exp (-(cTail * n * (qOf n).p)) := negDist_probOf_maxDegIn_gt (qOf n)
    _ ≤ 2 * n * ((Nat.factorial 24 : ℝ) / (e ^ 3 / 100) ^ 24) := by
      gcongr
      exact h1.trans h2
    _ = tailConst / (n : ℝ) ^ 7 := by
      rw [hN, tailConst]
      field_simp
      ring

/-! ## The final estimate -/

/-- **The coefficient `α`** of the comparison criterion, in the shape of the paper:
`α = K₁/M · (nR/p + n²/R + n²/R² + n³p/R²)`, where `M` is the number of rectangles. -/
noncomputable def alphaShape (K₁ : ℝ) (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  K₁ / (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)
    * ((n : ℝ) * R / q.p + (n : ℝ) ^ 2 / R + (n : ℝ) ^ 2 / R ^ 2 + (n : ℝ) ^ 3 * q.p / R ^ 2)

/-- **The exceptional coefficient `β`** of the comparison criterion, in the shape of the paper:
`β = K₂ n⁶ b / M`, where `M` is the number of rectangles and `b` the degree tail. -/
noncomputable def betaShape (K₂ : ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  K₂ * (n : ℝ) ^ 6 * b / (Fintype.card (Rect (Fin n) (Fin n)) : ℝ)

/-- **The constant of the final estimate**, `K = 320 K₁ + 16 K₃ K₂`. -/
noncomputable def finalConst (K₁ K₂ : ℝ) : ℝ := 320 * K₁ + 16 * tailConst * K₂

/-- `α ≥ 0` for `K₁ ≥ 0` and `R > 0`. -/
theorem alphaShape_nonneg {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (n : ℕ) (q : Density) {R : ℝ} (hR : 0 < R) :
    0 ≤ alphaShape K₁ n q R := by
  unfold alphaShape
  have := q.pos
  positivity

/-- `β ≥ 0` for `K₂ ≥ 0` and `b ≥ 0`. -/
theorem betaShape_nonneg {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ betaShape K₂ n b := by
  unfold betaShape
  positivity

/-- `K ≥ 0` for `K₁, K₂ ≥ 0`. -/
theorem finalConst_nonneg {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) : 0 ≤ finalConst K₁ K₂ := by
  unfold finalConst
  have := tailConst_pos
  positivity

/-- Cube roots: a positive real is `c³` with `x^{2/3} = c²`. -/
private lemma exists_cube_root {x : ℝ} (hx : 0 < x) :
    ∃ c : ℝ, 0 < c ∧ x = c ^ 3 ∧ x ^ ((2 : ℝ) / 3) = c ^ 2 := by
  refine ⟨x ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hx _, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

/-- The algebraic core of the `α` bound, with `n = e⁹`, `p = c³/e⁹` and `R = c²`. -/
private lemma alpha_core {K₁ M c e : ℝ} (hK₁ : 0 ≤ K₁) (he : 1 ≤ e) (hc : 1 ≤ c)
    (hce : e ≤ 5 * c) (hM : (e ^ 9) ^ 4 / 16 ≤ M) :
    K₁ / M * (e ^ 9 * c ^ 2 / (c ^ 3 / e ^ 9) + (e ^ 9) ^ 2 / c ^ 2 + (e ^ 9) ^ 2 / (c ^ 2) ^ 2
      + (e ^ 9) ^ 3 * (c ^ 3 / e ^ 9) / (c ^ 2) ^ 2) ≤ 320 * K₁ * (e ^ 19)⁻¹ := by
  have e0 : 0 < e := by linarith
  have c0 : 0 < c := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hu0 : 0 ≤ c⁻¹ := by positivity
  have hu1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have hu3 : c⁻¹ ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu5 : c⁻¹ ≤ 5 / e := by
    rw [inv_eq_one_div, div_le_div_iff₀ c0 e0]
    linarith
  have hsum : e ^ 9 * c ^ 2 / (c ^ 3 / e ^ 9) + (e ^ 9) ^ 2 / c ^ 2 + (e ^ 9) ^ 2 / (c ^ 2) ^ 2
      + (e ^ 9) ^ 3 * (c ^ 3 / e ^ 9) / (c ^ 2) ^ 2
      = (e ^ 9) ^ 2 * c⁻¹ * (2 + c⁻¹ + c⁻¹ ^ 3) := by
    field_simp
    ring
  have hMinv : K₁ / M ≤ K₁ * (16 / (e ^ 9) ^ 4) := by
    have h : 1 / M ≤ 16 / (e ^ 9) ^ 4 :=
      calc 1 / M ≤ 1 / ((e ^ 9) ^ 4 / 16) := one_div_le_one_div_of_le (by positivity) hM
        _ = 16 / (e ^ 9) ^ 4 := by field_simp
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h hK₁
  rw [hsum]
  calc K₁ / M * ((e ^ 9) ^ 2 * c⁻¹ * (2 + c⁻¹ + c⁻¹ ^ 3))
      ≤ K₁ * (16 / (e ^ 9) ^ 4) * ((e ^ 9) ^ 2 * (5 / e) * 4) := by
        gcongr
        linarith
    _ = 320 * K₁ * (e ^ 19)⁻¹ := by
      field_simp
      ring

/-- The algebraic core of the `n²β` bound, with `n = e⁹`. -/
private lemma beta_core {K₂ K₃ M b e : ℝ} (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (he : 1 ≤ e)
    (hM : (e ^ 9) ^ 4 / 16 ≤ M) (hb : b ≤ K₃ / (e ^ 9) ^ 7) :
    (e ^ 9) ^ 2 * (K₂ * (e ^ 9) ^ 6 * b / M) ≤ 16 * K₃ * K₂ * (e ^ 19)⁻¹ := by
  have e0 : 0 < e := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hMinv : 1 / M ≤ 16 / (e ^ 9) ^ 4 :=
    calc 1 / M ≤ 1 / ((e ^ 9) ^ 4 / 16) := one_div_le_one_div_of_le (by positivity) hM
      _ = 16 / (e ^ 9) ^ 4 := by field_simp
  have h1927 : e ^ 19 ≤ e ^ 27 := pow_le_pow_right₀ he (by norm_num)
  calc (e ^ 9) ^ 2 * (K₂ * (e ^ 9) ^ 6 * b / M) = K₂ * (e ^ 9) ^ 8 * b * (1 / M) := by ring
    _ ≤ K₂ * (e ^ 9) ^ 8 * (K₃ / (e ^ 9) ^ 7) * (16 / (e ^ 9) ^ 4) := by gcongr
    _ = 16 * K₃ * K₂ * (e ^ 27)⁻¹ := by
      field_simp
    _ ≤ 16 * K₃ * K₂ * (e ^ 19)⁻¹ := by gcongr

/-- **The final estimate**: for `n ≥ 10⁶`, `p = n^{-2/3}/100`, `R = (np)^{2/3}` and any
`b ≤ K₃ n^{-7}` (no sign condition is needed), the coefficients
`α = K₁/M · (nR/p + n²/R + n²/R² + n³p/R²)` and `β = K₂ n⁶ b/M` satisfy
`α + n²β ≤ K n^{-19/9}` with `K = 320 K₁ + 16 K₃ K₂`. Here `n²` is the number of query
coordinates. -/
theorem alpha_add_beta_le {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) {n : ℕ} (hn : 10 ^ 6 ≤ n)
    {b : ℝ} (hb : b ≤ tailConst / (n : ℝ) ^ 7) :
    alphaShape K₁ n (qOf n) (ROf n) + (n : ℝ) ^ 2 * betaShape K₂ n b
      ≤ finalConst K₁ K₂ * (n : ℝ) ^ (-(19 / 9 : ℝ)) := by
  have hM := card_rect_ge (n := n) (le_trans (by norm_num) hn)
  obtain ⟨e, he, hN, hp, h19, -⟩ := exists_ninth_root (le_trans (by norm_num) hn)
  have e0 : 0 < e := by linarith
  have he3 := hundred_le_cube hn he hN
  have hnp := n_mul_p_eq he hN hp
  obtain ⟨c, c0, hc3, hc2⟩ := exists_cube_root (lt_of_lt_of_le one_pos (one_le_n_mul_p hn))
  have hc1 : 1 ≤ c := by
    by_contra hlt
    have h := pow_lt_one₀ c0.le (not_le.1 hlt) (by norm_num : (3 : ℕ) ≠ 0)
    linarith [one_le_n_mul_p hn]
  have hce : e ≤ 5 * c := by
    refine (pow_le_pow_iff_left₀ e0.le (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, ← hc3, hnp]
    nlinarith
  have hpc : (qOf n).p = c ^ 3 / e ^ 9 := by
    rw [← hN, ← hc3]
    have hN0 : (0 : ℝ) < n := by rw [hN]; positivity
    field_simp
  unfold alphaShape betaShape ROf finalConst
  rw [hc2, h19, hpc, hN]
  rw [hN] at hb hM
  generalize (Fintype.card (Rect (Fin n) (Fin n)) : ℝ) = M at *
  calc _ ≤ 320 * K₁ * (e ^ 19)⁻¹ + 16 * tailConst * K₂ * (e ^ 19)⁻¹ :=
        add_le_add (alpha_core hK₁ he hc1 hce hM)
          (beta_core hK₂ tailConst_pos.le he hM hb)
    _ = _ := by ring

/-- **The square-root form** used with the comparison theorem:
`√(α + n²β) ≤ √K · n^{-19/18}`. -/
theorem sqrt_alpha_add_beta_le {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) {n : ℕ}
    (hn : 10 ^ 6 ≤ n) {b : ℝ} (hb : b ≤ tailConst / (n : ℝ) ^ 7) :
    Real.sqrt (alphaShape K₁ n (qOf n) (ROf n) + (n : ℝ) ^ 2 * betaShape K₂ n b)
      ≤ Real.sqrt (finalConst K₁ K₂) * (n : ℝ) ^ (-(19 / 18 : ℝ)) := by
  have hN : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num) hn
    linarith
  calc _ ≤ Real.sqrt (finalConst K₁ K₂ * (n : ℝ) ^ (-(19 / 9 : ℝ))) :=
        Real.sqrt_le_sqrt (alpha_add_beta_le hK₁ hK₂ hn hb)
    _ = _ := by
      rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ _),
        ← Real.rpow_mul hN.le]
      norm_num

end QuantumQueryProblems.FourCycle
