import QuantumQueryProblems.MinimumCut.Upper.PaperOracles
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 19 with closed polylogarithmic bounds

The budgets of Theorem 19 (`mcBudgetMatrix`, `mcBudgetArray`, `Upper/Main.lean`) are explicit
compositions of floors, ceilings, `Nat.log 2` and square roots. Here they are bounded by closed
forms in `n`, `m`, `τ` and `log₂ n` with explicit constants, for `n ≥ 2` and `τ ≥ 1`:

* **Adjacency matrix** (`mcBudgetMatrix_le_closed`), with `λ = log₂ n + 3 = log₂ 8n`:
  `mcBudgetMatrix n τ ≤ 470000 n^{3/2} √τ + 5.5 · 10¹⁰ n^{3/2} λ⁴ (8 + log₂ λ)²`.
* **Adjacency array** (`mcBudgetArray_le_closed`), with `1 ≤ m ≤ n(n − 1)/2` and
  `μ = log₂ n + 4 = log₂ 16n`:
  `mcBudgetArray n m τ ≤ 1.7 · 10⁶ √(mnτ) + 1.2 · 10¹¹ √(mn) μ⁴ (9 + log₂ μ)²`.

The first term carries the part of LearnContraction (enumeration with cap `⌊100 τ n⌋`) that grows
with `τ`, and has no logarithm. The second does not depend on `τ`: it covers FindMinStar, the
sparsifier, and the rest of LearnContraction (its constant and, in the array, its
`113515 √(mn)` term; `enumBudget_matrix_le`, `arrayParts_le`). The logarithms come from the
sparsifier (`sparsBudget_le`). In the matrix, the rounds and packing levels are equal,
`L = b ≤ 2λ`, confidence and amplification `t, s ≤ 8 + log₂ λ`, and the forests
`k ≤ 2662401 λ³` (`16 L² / ε²` times `ln(256 n N² L) ≤ 6 ln 2 · λ`, with `ε = 1/100`). In the
array (`2m` slots, error `1/32`), `b < L ≤ 2μ`, `t, s ≤ 9 + log₂ μ` and `k ≤ 2662401 μ³`.

**Theorem 19 with the closed bounds** (`theorem_19_matrix_closed`, `theorem_19_array_closed`, the
edge outputs `theorem_19_matrix_edges_closed`, `theorem_19_array_edges_closed`, and the paper's
additive oracles `theorem_19_matrix_add_closed`, `theorem_19_matrix_edges_add_closed`,
`theorem_19_array_add_closed`, `theorem_19_array_edges_add_closed`): some number of queries `q`
at most the closed bound (for the edges plus the bound of Proposition 14, `57344 n^{3/2} √τ` and
`286720 √(mnτ)`; for the additive oracles times `2` and `4`) and at most the read-all cap suffices.
The array statements take `m ≥ 1`; the edgeless case needs no query (`theorem_19_array_zero`).

The constants are not optimized, and they are large. A numerical evaluation (outside Lean) at
`τ = 1` on the grid `n = 2^e`: in the matrix, the exact budget and the closed bound fall below
`n(n − 1)/2` from `e = 147`; in the array with `m = n(n − 1)/2`, the exact budget falls below
`n + 2m` from `e = 146` and the closed bound from `e = 147`. For sparse arrays the exact budget is
much smaller than the closed bound (with `m = 1` it is below `n + 2` from `e = 45`, the closed
bound from `e = 148`), and with `m = n` neither falls below `3n`.
-/

namespace QuantumQueryProblems.MinimumCut.Upper

open Finset QuantumQueryComplexity Sparsifier

variable {n : ℕ}

/-! ## The closed bounds -/

/-- **The closed bound in the adjacency matrix**:
`470000 n^{3/2} √τ + 5.5 · 10¹⁰ n^{3/2} λ⁴ (8 + log₂ λ)²` with `λ = log₂ n + 3`. -/
noncomputable def mcClosedMatrix (n : ℕ) (τ : ℝ) : ℝ :=
  47 * 10 ^ 4 * (n * Real.sqrt n) * Real.sqrt τ + 55 * 10 ^ 9 * (n * Real.sqrt n) *
    (Real.logb 2 n + 3) ^ 4 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2

/-- **The closed bound in the adjacency array**:
`1.7 · 10⁶ √(mnτ) + 1.2 · 10¹¹ √(mn) μ⁴ (9 + log₂ μ)²` with `μ = log₂ n + 4`. -/
noncomputable def mcClosedArray (n m : ℕ) (τ : ℝ) : ℝ :=
  17 * 10 ^ 5 * Real.sqrt (m * n * τ) + 12 * 10 ^ 10 * Real.sqrt (m * n) *
    (Real.logb 2 n + 4) ^ 4 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2

/-! ## Logarithms -/

/-- `log₂ 2^k = k`. -/
private lemma logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- `log₂ (2^c x) = c + log₂ x`. -/
private lemma logb_two_pow_mul (c : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (2 ^ c * x) = c + Real.logb 2 x := by
  rw [Real.logb_mul (by positivity) hx.ne', logb_two_pow]

/-- `⌊log₂ (2^c x)⌋ + 1 ≤ c + 2 + log₂ y` when `x ≤ 2y`. -/
private lemma natLog_le_of_le {c k x : ℕ} (hk : k = 2 ^ c) (hx : x ≠ 0) {y : ℝ}
    (hxy : (x : ℝ) ≤ 2 * y) : ((Nat.log 2 (k * x) + 1 : ℕ) : ℝ) ≤ c + 2 + Real.logb 2 y := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
  subst hk
  have h := Real.natLog_le_logb (2 ^ c * x) 2
  push_cast at h ⊢
  rw [logb_two_pow_mul c hx0] at h
  have hy := Real.logb_le_logb_of_le one_lt_two hx0 hxy
  rw [show (2 : ℝ) * y = 2 ^ 1 * y by ring, logb_two_pow_mul 1 (by linarith)] at hy
  push_cast at hy
  linarith

/-- `ln (2^c x) = ln 2 · (log₂ x + c)`. -/
private lemma log_two_pow_mul_eq (c : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.log (2 ^ c * x) = Real.log 2 * (Real.logb 2 x + c) := by
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow, Real.logb, mul_add,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  ring

/-- `1 ≤ log₂ n` for `n ≥ 2`, and `log₂ n ≤ n`. -/
private lemma one_le_logb (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n ∧ Real.logb 2 n ≤ n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨?_, ?_⟩
  · rw [Real.le_logb_iff_rpow_le one_lt_two hn0, Real.rpow_one]
    exact hn'
  · have h : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have := Real.logb_le_logb_of_le one_lt_two hn0 h
    rwa [logb_two_pow] at this

/-- The ceiling of a natural number written as `4x/δ`. -/
private lemma ceil_four_mul_div {x c : ℕ} {δ : ℝ} (h : 4 * (x : ℝ) / δ = ((c * x : ℕ) : ℝ)) :
    ⌈4 * (x : ℝ) / δ⌉₊ = c * x := by
  rw [h, Nat.ceil_natCast]

/-- `n(n − 1)/2 · 2 ≤ n²`. -/
private lemma choose_two_mul_two_le (n : ℕ) : (n.choose 2 : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by
  have h : n.choose 2 * 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [sq]
  exact_mod_cast h

/-! ## The sparsifier in closed form -/

/-- **The forests**: `k ≤ 2662401 ν³` when `L ≤ 2ν` and the logarithm in `k` is at most
`6 ln 2 · ν`. -/
private lemma sparsForests_le_of {N n : ℕ} {δ ν : ℝ} (hν : 1 ≤ ν)
    (hL1 : 1 ≤ (sparsRounds N δ : ℝ)) (hL : (sparsRounds N δ : ℝ) ≤ 2 * ν)
    (hlog0 : 0 ≤ Real.log (4 * n * (N : ℝ) ^ 2 / (δ / (4 * sparsRounds N δ))))
    (hlog : Real.log (4 * n * (N : ℝ) ^ 2 / (δ / (4 * sparsRounds N δ))) ≤ 6 * Real.log 2 * ν) :
    (sparsForests N n (1 / 100) δ : ℝ) ≤ 2662401 * ν ^ 3 := by
  unfold sparsForests
  set L := (sparsRounds N δ : ℝ)
  set G := Real.log (4 * n * (N : ℝ) ^ 2 / (δ / (4 * L)))
  have h1 : 4 / ((1 / 100 : ℝ) / (2 * L)) ^ 2 = 160000 * L ^ 2 := by
    field_simp
    ring
  rw [h1]
  have hl2 := Real.log_two_lt_d9
  norm_num at hl2
  have hG : G ≤ 416 / 100 * ν :=
    hlog.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hL2 : L ^ 2 ≤ 4 * ν ^ 2 :=
    (pow_le_pow_left₀ (by linarith) hL 2).trans (le_of_eq (by ring))
  have hc := Nat.ceil_lt_add_one (mul_nonneg (by positivity) hlog0 : 0 ≤ 160000 * L ^ 2 * G)
  have hprod : 160000 * L ^ 2 * G ≤ 160000 * (4 * ν ^ 2) * (416 / 100 * ν) := by gcongr
  have hν3 : 1 ≤ ν ^ 3 := one_le_pow₀ hν
  linarith

/-- **The sparsifier budget** (`sparsBudget_le`) when `L, b ≤ 2ν`, `t, s ≤ U` and
`k ≤ 2662401 ν³`: at most `524288 ν² U² (1 + 147688 ν² √(N n))`. -/
private lemma sparsBudget_le_of {N n : ℕ} {ε δ ν U : ℝ} (hn : 1 ≤ n) (hν : 1 ≤ ν) (hU : 0 ≤ U)
    (hL : (sparsRounds N δ : ℝ) ≤ 2 * ν) (hb : (packLevels N : ℝ) ≤ 2 * ν)
    (ht : (sparsConf N δ : ℝ) ≤ U) (hs : (packAmp (packLevels N) : ℝ) ≤ U)
    (hk : (sparsForests N n ε δ : ℝ) ≤ 2662401 * ν ^ 3) :
    (sparsBudget N n ε δ : ℝ) ≤
      524288 * (ν ^ 2 * U ^ 2) + 77431046144 * (ν ^ 4 * U ^ 2 * Real.sqrt (N * n)) := by
  have hsq : Real.sqrt (N * (64 * packLevels N * ((sparsForests N n ε δ * (n - 1) : ℕ) : ℝ) + 1))
      ≤ 18461 * ν ^ 2 * Real.sqrt (N * n) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_mul, Nat.cast_sub hn,
      Nat.cast_one]
    set k := (sparsForests N n ε δ : ℝ)
    set b := (packLevels N : ℝ)
    have hk0 : 0 ≤ k := Nat.cast_nonneg _
    have hn1 : (0 : ℝ) ≤ n - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h0 : 64 * b * (k * (n - 1)) ≤ 64 * (2 * ν) * (2662401 * ν ^ 3 * (n - 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) (mul_le_mul_of_nonneg_right hk hn1)
        (mul_nonneg hk0 hn1) (by positivity)
    have hK : 1 ≤ 128 * ν * (2662401 * ν ^ 3) := by
      have := one_le_pow₀ (n := 3) hν
      nlinarith
    have h1 : 64 * b * (k * (n - 1)) + 1 ≤ 128 * ν * (2662401 * ν ^ 3) * n := by nlinarith
    have hNn : (0 : ℝ) ≤ N * n := by positivity
    calc (N : ℝ) * (64 * b * (k * (n - 1)) + 1)
        ≤ N * (128 * ν * (2662401 * ν ^ 3) * n) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 340787328 * (ν ^ 4 * (N * n)) := by ring
      _ ≤ 18461 ^ 2 * (ν ^ 2) ^ 2 * (N * n) := by
          have := mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ ν) 4) hNn
          nlinarith
  have hν0 : 0 ≤ ν := by linarith
  calc (sparsBudget N n ε δ : ℝ) ≤ _ := sparsBudget_le N n ε δ
    _ ≤ 2 * ν * (16 * U * (2 * ν) * U *
          (8192 * (1 + 8 * (18461 * ν ^ 2 * Real.sqrt (N * n))))) := by
        gcongr
    _ = _ := by ring

/-- **The sparsifier in the adjacency matrix**: `N = n(n − 1)/2`, error `1/16`, `ν = λ`,
`U = 8 + log₂ λ`. -/
private lemma sparsBudget_matrix_le (hn : 2 ≤ n) :
    (sparsBudget (n.choose 2) n (1 / 100) (1 / 16) : ℝ) ≤
      524288 * ((Real.logb 2 n + 3) ^ 2 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2) +
        77431046144 * ((Real.logb 2 n + 3) ^ 4 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2 *
          Real.sqrt (n.choose 2 * n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN0 : n.choose 2 ≠ 0 := (Nat.choose_pos hn).ne'
  have hN2 := choose_two_mul_two_le n
  have hN1 : (1 : ℝ) ≤ n.choose 2 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN0
  obtain ⟨hℓ1, hℓn⟩ := one_le_logb hn
  set N := n.choose 2 with hNdef
  set ℓ := Real.logb 2 n with hℓ
  set lam := ℓ + 3 with hlam
  set T := 8 + Real.logb 2 lam with hT
  have hlam4 : 4 ≤ lam := by linarith
  have hT10 : 10 ≤ T := by
    have h := Real.logb_le_logb_of_le one_lt_two (by norm_num) hlam4
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_two_pow] at h
    push_cast at h
    linarith
  have hc : ⌈4 * (N : ℝ) / (1 / 16)⌉₊ = 64 * N := ceil_four_mul_div (by push_cast; ring)
  have hLb : sparsRounds N (1 / 16) = packLevels N := by rw [sparsRounds, hc, packLevels]
  have hb0 : packLevels N ≠ 0 := by rw [packLevels]; omega
  have hb : (packLevels N : ℝ) ≤ 2 * lam := by
    have h := natLog_le_of_le (c := 6) (k := 64) (x := N) (by norm_num) hN0 (y := n ^ 2 / 4)
      (by linarith)
    have hy : Real.logb 2 ((n : ℝ) ^ 2 / 4) = 2 * ℓ - 2 := by
      rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, logb_two_pow, ← hℓ]
      push_cast
      ring
    rw [packLevels]
    push_cast at h ⊢
    linarith
  have hL : (sparsRounds N (1 / 16) : ℝ) ≤ 2 * lam := by rw [hLb]; exact hb
  have hL0 : sparsRounds N (1 / 16) ≠ 0 := by rw [hLb]; exact hb0
  have hL1 : (1 : ℝ) ≤ sparsRounds N (1 / 16) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL0
  have ht : (sparsConf N (1 / 16) : ℝ) ≤ T := by
    have hcL : ⌈4 * (sparsRounds N (1 / 16) : ℝ) / (1 / 16)⌉₊ = 64 * sparsRounds N (1 / 16) :=
      ceil_four_mul_div (by push_cast; ring)
    have h := natLog_le_of_le (c := 6) (k := 64) (by norm_num) hL0 (y := lam) hL
    rw [sparsConf, hcL, hT]
    push_cast at h ⊢
    linarith
  have hs : (packAmp (packLevels N) : ℝ) ≤ T := by
    have h := natLog_le_of_le (c := 6) (k := 64) (by norm_num) hb0 (y := lam) hb
    rw [packAmp, hT]
    push_cast at h ⊢
    linarith
  -- The logarithm in `k`: `ln(256 n N² L) ≤ ln((8n)⁶) = 6 ln 2 · λ`.
  set L := (sparsRounds N (1 / 16) : ℝ) with hLdef
  have harg : 4 * (n : ℝ) * (N : ℝ) ^ 2 / ((1 / 16 : ℝ) / (4 * L)) = 2 ^ 8 * (n * N ^ 2 * L) := by
    field_simp
    ring
  have hN4 : (N : ℝ) ^ 2 ≤ n ^ 4 / 4 := by
    have h : (N : ℝ) ≤ n ^ 2 / 2 := by linarith
    calc (N : ℝ) ^ 2 ≤ (n ^ 2 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = n ^ 4 / 4 := by ring
  have hle : (n : ℝ) * N ^ 2 * L ≤ 2 ^ 10 * (n : ℝ) ^ 6 := by
    have hL5 : L ≤ 5 * n := by linarith
    calc (n : ℝ) * N ^ 2 * L ≤ (n : ℝ) * ((n : ℝ) ^ 4 / 4) * (5 * (n : ℝ)) := by gcongr
      _ ≤ 2 ^ 10 * (n : ℝ) ^ 6 := by nlinarith [pow_pos hn0 6]
  have h1 : (1 : ℝ) ≤ n * N ^ 2 * L :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hN1)) hL1
  have hlog : Real.log (4 * n * (N : ℝ) ^ 2 / ((1 / 16) / (4 * L))) ≤ 6 * Real.log 2 * lam := by
    rw [harg]
    calc Real.log (2 ^ 8 * (n * N ^ 2 * L)) ≤ Real.log ((2 ^ 3 * n) ^ 6) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 6 * Real.log (2 ^ 3 * n) := by rw [Real.log_pow]; push_cast; ring
      _ = 6 * Real.log 2 * lam := by rw [log_two_pow_mul_eq 3 hn0, ← hℓ, hlam]; push_cast; ring
  have hlog0 : 0 ≤ Real.log (4 * n * (N : ℝ) ^ 2 / ((1 / 16) / (4 * L))) := by
    rw [harg]
    exact Real.log_nonneg (by linarith)
  have hk := sparsForests_le_of (n := n) (by linarith) hL1 hL hlog0 hlog
  exact sparsBudget_le_of (by omega) (by linarith) (by linarith) hL hb ht hs hk

/-- **The enumeration of LearnContraction in the adjacency matrix**: at most
`8192 + 465961 n^{3/2} √τ`. -/
private lemma enumBudget_matrix_le (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ) :
    (enumBudget (n.choose 2) ⌊100 * τ * n⌋₊ : ℝ) ≤
      8192 + 465961 * (n * Real.sqrt n * Real.sqrt τ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN2 := choose_two_mul_two_le n
  unfold enumBudget
  have hfl := Nat.floor_le (show 0 ≤ 100 * τ * n by positivity)
  have hτn : 1 ≤ τ * n := by nlinarith
  have hsq : Real.sqrt ((n.choose 2 : ℝ) * ((⌊100 * τ * n⌋₊ : ℕ) + 1)) ≤
      711 / 100 * (n * Real.sqrt n * Real.sqrt τ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hXt : (n * Real.sqrt n * Real.sqrt τ) ^ 2 = n ^ 3 * τ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt (by linarith)]
      ring
    calc (n.choose 2 : ℝ) * ((⌊100 * τ * n⌋₊ : ℕ) + 1) ≤ (n ^ 2 / 2) * (101 * (τ * n)) :=
          mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
      _ = 505 / 10 * (n ^ 3 * τ) := by ring
      _ ≤ (711 / 100 * (n * Real.sqrt n * Real.sqrt τ)) ^ 2 := by
          rw [mul_pow, hXt]
          nlinarith [mul_nonneg (pow_pos hn0 3).le (by linarith : (0 : ℝ) ≤ τ)]
  have h := Nat.floor_le (show 0 ≤ 8192 * (1 + 8 * Real.sqrt ((n.choose 2 : ℝ) *
    ((⌊100 * τ * n⌋₊ : ℕ) + 1))) by positivity)
  have hY : 0 ≤ (n : ℝ) * Real.sqrt n * Real.sqrt τ := by positivity
  linarith

/-- **The matrix budget in closed form**: for `n ≥ 2` and `τ ≥ 1`,
`mcBudgetMatrix n τ ≤ 470000 n^{3/2} √τ + 5.5 · 10¹⁰ n^{3/2} λ⁴ (8 + log₂ λ)²`, `λ = log₂ n + 3`. -/
theorem mcBudgetMatrix_le_closed (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ) :
    (mcBudgetMatrix n τ : ℝ) ≤ mcClosedMatrix n τ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN2 := choose_two_mul_two_le n
  obtain ⟨hℓ1, -⟩ := one_le_logb hn
  have hsn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by linarith)
  have hst1 : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.2 hτ
  have hB := sparsBudget_matrix_le hn
  have hC := enumBudget_matrix_le hn hτ
  -- `√(N n) ≤ 0.7072 n√n`.
  have hNn : Real.sqrt (n.choose 2 * n) ≤ 7072 / 10000 * (n * Real.sqrt n) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hn0.le]
    nlinarith [pow_pos hn0 3]
  -- FindMinStar.
  have hA : (⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊ : ℝ) ≤
      8192 + 393216 * (n * Real.sqrt n) := by
    have h0 : 0 ≤ ((n : ℝ) - 1) * Real.sqrt n := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h := Nat.floor_le (by nlinarith : 0 ≤ 8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n))
    nlinarith
  unfold mcBudgetMatrix mcClosedMatrix
  push_cast
  set lam := Real.logb 2 n + 3 with hlam
  set T := 8 + Real.logb 2 lam with hT
  set X := (n : ℝ) * Real.sqrt n with hX
  set S := Real.sqrt (n.choose 2 * n)
  have hlam4 : 4 ≤ lam := by linarith
  have hT10 : 10 ≤ T := by
    have h := Real.logb_le_logb_of_le one_lt_two (by norm_num) hlam4
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_two_pow] at h
    push_cast at h
    linarith
  have hX2 : 1 ≤ X := by nlinarith
  have hY1 : 1 ≤ lam ^ 4 * T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hZ : lam ^ 2 * T ^ 2 ≤ lam ^ 4 * T ^ 2 * X := by
    have : lam ^ 2 ≤ lam ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc lam ^ 2 * T ^ 2 ≤ lam ^ 4 * T ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ lam ^ 4 * T ^ 2 * X := le_mul_of_one_le_right (by positivity) hX2
  have hXY : X ≤ lam ^ 4 * T ^ 2 * X := le_mul_of_one_le_left (by linarith) hY1
  have hYS : lam ^ 4 * T ^ 2 * S ≤ lam ^ 4 * T ^ 2 * (7072 / 10000 * X) :=
    mul_le_mul_of_nonneg_left hNn (by positivity)
  have hXt0 : 0 ≤ X * Real.sqrt τ := by positivity
  nlinarith

/-- **The sparsifier in the adjacency array**: `N = 2m`, error `1/32`, `ν = μ`, `U = 9 + log₂ μ`. -/
private lemma sparsBudget_array_le (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (sparsBudget (2 * m) n (1 / 100) (1 / 16 / 2) : ℝ) ≤
      524288 * ((Real.logb 2 n + 4) ^ 2 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2) +
        77431046144 * ((Real.logb 2 n + 4) ^ 4 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2 *
          Real.sqrt (((2 * m : ℕ) : ℝ) * n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN0 : 2 * m ≠ 0 := by omega
  have hN2 : (((2 * m : ℕ) : ℝ)) ≤ n ^ 2 := by
    have h1 := choose_two_mul_two_le n
    have h2 : (m : ℝ) ≤ n.choose 2 := by exact_mod_cast hmn
    push_cast
    linarith
  have hN1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
  obtain ⟨hℓ1, hℓn⟩ := one_le_logb hn
  set N := 2 * m with hNdef
  set ℓ := Real.logb 2 n with hℓ
  set mu := ℓ + 4 with hmu
  set U := 9 + Real.logb 2 mu with hU
  have hmu5 : 5 ≤ mu := by linarith
  have hU11 : 11 ≤ U := by
    have h := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith : (4 : ℝ) ≤ mu)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_two_pow] at h
    push_cast at h
    linarith
  have hy : Real.logb 2 ((n : ℝ) ^ 2 / 2) = 2 * ℓ - 1 := by
    rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, ← hℓ]
    push_cast
    ring
  have hc : ⌈4 * (N : ℝ) / (1 / 16 / 2)⌉₊ = 128 * N := ceil_four_mul_div (by push_cast; ring)
  have hL : (sparsRounds N (1 / 16 / 2) : ℝ) ≤ 2 * mu := by
    have h := natLog_le_of_le (c := 7) (k := 128) (x := N) (by norm_num) hN0 (y := n ^ 2 / 2)
      (by linarith)
    rw [sparsRounds, hc]
    push_cast at h ⊢
    linarith
  have hL0 : sparsRounds N (1 / 16 / 2) ≠ 0 := by rw [sparsRounds]; omega
  have hL1 : (1 : ℝ) ≤ sparsRounds N (1 / 16 / 2) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hL0
  have hb0 : packLevels N ≠ 0 := by rw [packLevels]; omega
  have hb : (packLevels N : ℝ) ≤ 2 * mu := by
    have h := natLog_le_of_le (c := 6) (k := 64) (x := N) (by norm_num) hN0 (y := n ^ 2 / 2)
      (by linarith)
    rw [packLevels]
    push_cast at h ⊢
    linarith
  have ht : (sparsConf N (1 / 16 / 2) : ℝ) ≤ U := by
    have hcL : ⌈4 * (sparsRounds N (1 / 16 / 2) : ℝ) / (1 / 16 / 2)⌉₊ =
        128 * sparsRounds N (1 / 16 / 2) := ceil_four_mul_div (by push_cast; ring)
    have h := natLog_le_of_le (c := 7) (k := 128) (by norm_num) hL0 (y := mu) hL
    rw [sparsConf, hcL, hU]
    push_cast at h ⊢
    linarith
  have hs : (packAmp (packLevels N) : ℝ) ≤ U := by
    have h := natLog_le_of_le (c := 6) (k := 64) (by norm_num) hb0 (y := mu) hb
    rw [packAmp, hU]
    push_cast at h ⊢
    linarith
  -- The logarithm in `k`: `ln(2048 n m² L) ≤ ln((16n)⁶) = 6 ln 2 · μ`.
  set L := (sparsRounds N (1 / 16 / 2) : ℝ) with hLdef
  have harg : 4 * (n : ℝ) * (N : ℝ) ^ 2 / ((1 / 16 / 2 : ℝ) / (4 * L)) =
      2 ^ 9 * (n * N ^ 2 * L) := by
    field_simp
    ring
  have hN4 : (N : ℝ) ^ 2 ≤ n ^ 4 :=
    (pow_le_pow_left₀ (by positivity) hN2 2).trans (le_of_eq (by ring))
  have hle : (n : ℝ) * N ^ 2 * L ≤ 2 ^ 15 * (n : ℝ) ^ 6 := by
    have hL6 : L ≤ 6 * n := by linarith
    calc (n : ℝ) * N ^ 2 * L ≤ (n : ℝ) * (n : ℝ) ^ 4 * (6 * (n : ℝ)) := by gcongr
      _ ≤ 2 ^ 15 * (n : ℝ) ^ 6 := by nlinarith [pow_pos hn0 6]
  have h1 : (1 : ℝ) ≤ n * N ^ 2 * L :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hN1)) hL1
  have hlog : Real.log (4 * n * (N : ℝ) ^ 2 / ((1 / 16 / 2) / (4 * L))) ≤
      6 * Real.log 2 * mu := by
    rw [harg]
    calc Real.log (2 ^ 9 * (n * N ^ 2 * L)) ≤ Real.log ((2 ^ 4 * n) ^ 6) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 6 * Real.log (2 ^ 4 * n) := by rw [Real.log_pow]; push_cast; ring
      _ = 6 * Real.log 2 * mu := by rw [log_two_pow_mul_eq 4 hn0, ← hℓ, hmu]; push_cast; ring
  have hlog0 : 0 ≤ Real.log (4 * n * (N : ℝ) ^ 2 / ((1 / 16 / 2) / (4 * L))) := by
    rw [harg]
    exact Real.log_nonneg (by linarith)
  have hk := sparsForests_le_of (n := n) (by linarith) hL1 hL hlog0 hlog
  exact sparsBudget_le_of (by omega) (by linarith) (by linarith) hL hb ht hs hk

/-- `√(n (2m + 1)) ≤ 1.7321 √(mn)` for `m ≥ 1`. -/
private lemma sqrt_two_mul_add_one_le {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt ((n : ℝ) * (2 * m + 1)) ≤ 17321 / 10000 * Real.sqrt (m * n) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **FindMinStar, the degrees and LearnContraction in the adjacency array**: at most
`212992 + 3405454 √(mn) + 1609565 √(mnτ)`. -/
private lemma arrayParts_le (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : 1 ≤ τ) :
    (⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊ : ℝ) +
        4 * (degConf (1 / 16) : ℝ) * (enumBudget n (2 * m) : ℝ) +
        (arrayBudget n m (2 * ⌊100 * τ * n⌋₊) : ℝ) ≤
      212992 + 3405454 * Real.sqrt (m * n) + 1609565 * Real.sqrt (m * n * τ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS := sqrt_two_mul_add_one_le (n := n) hm
  have hS0 := Real.sqrt_nonneg ((m : ℝ) * n)
  have hR0 := Real.sqrt_nonneg ((m : ℝ) * n * τ)
  have hdeg : degConf (1 / 16) = 6 := by
    rw [degConf, show (2 : ℝ) / (1 / 16) = ((2 ^ 5 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast,
      Nat.log_pow (by norm_num)]
  have hA := Nat.floor_le (show 0 ≤ 8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1))) by
    positivity)
  have hE : (enumBudget n (2 * m) : ℝ) ≤ 8192 + 113515 * Real.sqrt (m * n) := by
    unfold enumBudget
    have h := Nat.floor_le (show 0 ≤ 8192 * (1 + 8 * Real.sqrt ((n : ℝ) *
      (((2 * m : ℕ) : ℝ) + 1))) by positivity)
    push_cast at h ⊢
    linarith
  have hC : (arrayBudget n m (2 * ⌊100 * τ * n⌋₊) : ℝ) ≤
      8192 + 113515 * Real.sqrt (m * n) + 1609565 * Real.sqrt (m * n * τ) := by
    unfold arrayBudget
    have hfl := Nat.floor_le (show 0 ≤ 100 * τ * n by positivity)
    have hτn : 1 ≤ τ * n := by nlinarith
    have hR : Real.sqrt ((2 * (m : ℝ) + 1) * (((2 * ⌊100 * τ * n⌋₊ : ℕ) : ℝ) + 1)) ≤
        2456 / 100 * Real.sqrt (m * n * τ) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      have h1 : 2 * (m : ℝ) + 1 ≤ 3 * m := by linarith
      have h2 : 2 * (⌊100 * τ * n⌋₊ : ℝ) + 1 ≤ 201 * (τ * n) := by linarith
      calc (2 * (m : ℝ) + 1) * (2 * (⌊100 * τ * n⌋₊ : ℝ) + 1) ≤ (3 * m) * (201 * (τ * n)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 603 * (m * n * τ) := by ring
        _ ≤ (2456 / 100) ^ 2 * (m * n * τ) := by
            have : (0 : ℝ) ≤ m * n * τ := by positivity
            nlinarith
    have h := Nat.floor_le (show 0 ≤ 8192 * (1 + 8 * (Real.sqrt ((n : ℝ) * (2 * m + 1)) +
      Real.sqrt ((2 * (m : ℝ) + 1) * (((2 * ⌊100 * τ * n⌋₊ : ℕ) : ℝ) + 1)))) by positivity)
    linarith
  rw [hdeg]
  push_cast
  linarith

/-- **The array budget in closed form**: for `n ≥ 2`, `1 ≤ m ≤ n(n − 1)/2` and `τ ≥ 1`,
`mcBudgetArray n m τ ≤ 1.7 · 10⁶ √(mnτ) + 1.2 · 10¹¹ √(mn) μ⁴ (9 + log₂ μ)²`, `μ = log₂ n + 4`. -/
theorem mcBudgetArray_le_closed (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n.choose 2) {τ : ℝ}
    (hτ : 1 ≤ τ) : (mcBudgetArray n m τ : ℝ) ≤ mcClosedArray n m τ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hℓ1, -⟩ := one_le_logb hn
  have hB := sparsBudget_array_le hn hm hmn
  have hP := arrayParts_le hn hm hτ
  -- `√(2m · n) ≤ 1.41422 √(mn)`.
  have h2 : Real.sqrt (((2 * m : ℕ) : ℝ) * n) ≤ 141422 / 100000 * Real.sqrt (m * n) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n)]
  have hS1 : 1 ≤ Real.sqrt ((m : ℝ) * n) := Real.one_le_sqrt.2 (by nlinarith)
  have hR0 := Real.sqrt_nonneg ((m : ℝ) * n * τ)
  unfold mcBudgetArray sparsArrayBudget mcClosedArray
  push_cast
  set mu := Real.logb 2 n + 4 with hmu
  set U := 9 + Real.logb 2 mu with hU
  set S := Real.sqrt ((m : ℝ) * n)
  set S2 := Real.sqrt (((2 * m : ℕ) : ℝ) * n)
  have hmu5 : 5 ≤ mu := by linarith
  have hU11 : 11 ≤ U := by
    have h := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith : (4 : ℝ) ≤ mu)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_two_pow] at h
    push_cast at h
    linarith
  have hY1 : 1 ≤ mu ^ 4 * U ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hZ : mu ^ 2 * U ^ 2 ≤ mu ^ 4 * U ^ 2 * S := by
    have : mu ^ 2 ≤ mu ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc mu ^ 2 * U ^ 2 ≤ mu ^ 4 * U ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ mu ^ 4 * U ^ 2 * S := le_mul_of_one_le_right (by positivity) hS1
  have hSY : S ≤ mu ^ 4 * U ^ 2 * S := le_mul_of_one_le_left (by linarith) hY1
  have hY : 1 ≤ mu ^ 4 * U ^ 2 * S := le_trans hY1 (le_mul_of_one_le_right (by positivity) hS1)
  have hYS : mu ^ 4 * U ^ 2 * S2 ≤ mu ^ 4 * U ^ 2 * (141422 / 100000 * S) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-- A graph on `n` vertices has at most `n(n − 1)/2` edges. -/
theorem card_edges_le_choose (G : WGraph (Fin n)) : G.edges.card ≤ n.choose 2 := by
  have hsub : G.edges ⊆ univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag := by
    intro e he
    simp only [WGraph.edges, mem_filter, mem_univ, true_and] at he ⊢
    induction e using Sym2.ind with
    | h u v =>
      intro hd
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      simp [G.loopless] at he
  calc G.edges.card ≤ (univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag).card := card_le_card hsub
    _ = Fintype.card {e : Sym2 (Fin n) // ¬ e.IsDiag} := (Fintype.card_subtype _).symm
    _ = n.choose 2 := by rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- The closed array bound is nonnegative. -/
private lemma mcClosedArray_nonneg {m : ℕ} {τ : ℝ} : 0 ≤ mcClosedArray n m τ := by
  unfold mcClosedArray
  positivity

/-- The bound of Proposition 14 in the matrix: `⌊57344 n √(nτ)⌋ ≤ 57344 n^{3/2} √τ`. -/
private lemma floor_edges_matrix_le {τ : ℝ} :
    (⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊ : ℝ) ≤ 57344 * (n * Real.sqrt n) * Real.sqrt τ := by
  have h := Nat.floor_le (show 0 ≤ 57344 * (n : ℝ) * Real.sqrt (n * τ) by positivity)
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at h
  have : (⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊ : ℝ) =
      (⌊57344 * (n : ℝ) * (Real.sqrt n * Real.sqrt τ)⌋₊ : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [this]
  linarith

/-! ## Theorem 19 with the closed bounds -/

section Native

variable {C X : Type} [Fintype C] [DecidableEq C] [Fintype X]

/-- **Theorem 19, adjacency matrix, closed bound**: `λ(G)` and a minimum-cut shore with error at
most `1/4`, with `q` matrix queries for some `q ≤ mcClosedMatrix n τ` and `q ≤ n(n − 1)/2`. -/
theorem theorem_19_matrix_closed (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ mcClosedMatrix n τ ∧ q ≤ n.choose 2 ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Pair n) C (ℚ × Finset (Fin n)) W),
        SolvesWithErrorOn A q (fun x => matrixRead code (G x))
          (fun x o => IsMinCutAnswer (G x) o) (1 / 4) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_19_matrix G code dec hdec hn hτ hratio
  exact ⟨_, (Nat.cast_le.2 (min_le_left _ _)).trans (mcBudgetMatrix_le_closed hn hτ),
    min_le_right _ _, W, hW, hW', A, hA⟩

/-- **Theorem 19 with the cut edges, adjacency matrix, closed bound**: with `q` matrix queries for
some `q ≤ mcClosedMatrix n τ + 57344 n^{3/2} √τ` and `q ≤ n(n − 1)/2`. -/
theorem theorem_19_matrix_edges_closed (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ mcClosedMatrix n τ + 57344 * (n * Real.sqrt n) * Real.sqrt τ ∧
      q ≤ n.choose 2 ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Pair n) C (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
        SolvesWithErrorOn A q (fun x => matrixRead code (G x))
          (fun x o => IsMinCutAnswerEdges (G x) o) (1 / 4) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_19_matrix_edges G code dec hdec hn hτ hratio
  refine ⟨_, (Nat.cast_le.2 (min_le_left _ _)).trans ?_, min_le_right _ _, W, hW, hW', A, hA⟩
  push_cast
  linarith [mcBudgetMatrix_le_closed hn hτ, floor_edges_matrix_le (n := n) (τ := τ)]

/-- **Theorem 19, adjacency array, closed bound**: for `m ≥ 1`, `λ(G)` and a minimum-cut shore with
error at most `1/4`, for every valid neighbour order, with `q` array queries for some
`q ≤ mcClosedArray n m τ` and `q ≤ n + 2m`. -/
theorem theorem_19_array_closed (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m)
    (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ mcClosedArray n m τ ∧ q ≤ n + 2 * m ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
        SolvesWithErrorOn A q (fun x => arrayRead code (G x) (nb x))
          (fun x o => IsMinCutAnswer (G x) o) (1 / 4) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨0, ?_, Nat.zero_le _, Unit, inferInstance, inferInstance,
      constAlg (ArrayQuery n) (ArrayAnswer n C) ((0 : ℚ), (∅ : Finset (Fin n))),
      fun x => isEmptyElim x⟩
    rw [Nat.cast_zero]
    exact mcClosedArray_nonneg
  have hmn : m ≤ n.choose 2 := hm x₀ ▸ card_edges_le_choose (G x₀)
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_19_array G nb code dec hdec m hnb hm hn hτ hratio
  exact ⟨_, (Nat.cast_le.2 (min_le_left _ _)).trans (mcBudgetArray_le_closed hn hm0 hmn hτ),
    min_le_right _ _, W, hW, hW', A, hA⟩

/-- **Theorem 19 with the cut edges, adjacency array, closed bound**: for `m ≥ 1`, with `q` array
queries for some `q ≤ mcClosedArray n m τ + 286720 √(mnτ)` and `q ≤ n + 2m`. -/
theorem theorem_19_array_edges_closed (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (code : ℚ → C) (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m)
    (hm0 : 1 ≤ m) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ mcClosedArray n m τ + 286720 * Real.sqrt (m * n * τ) ∧
      q ≤ n + 2 * m ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (ArrayQuery n) (ArrayAnswer n C)
          (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
        SolvesWithErrorOn A q (fun x => arrayRead code (G x) (nb x))
          (fun x o => IsMinCutAnswerEdges (G x) o) (1 / 4) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨0, ?_, Nat.zero_le _, Unit, inferInstance, inferInstance,
      constAlg (ArrayQuery n) (ArrayAnswer n C)
        ((0 : ℚ), (∅ : Finset (Fin n)), (∅ : Finset (Sym2 (Fin n)))), fun x => isEmptyElim x⟩
    rw [Nat.cast_zero]
    linarith [mcClosedArray_nonneg (n := n) (m := m) (τ := τ),
      Real.sqrt_nonneg ((m : ℝ) * n * τ)]
  have hmn : m ≤ n.choose 2 := hm x₀ ▸ card_edges_le_choose (G x₀)
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_19_array_edges G nb code dec hdec m hnb hm hn hτ hratio
  refine ⟨_, (Nat.cast_le.2 (min_le_left _ _)).trans ?_, min_le_right _ _, W, hW, hW', A, hA⟩
  push_cast
  linarith [mcBudgetArray_le_closed hn hm0 hmn hτ,
    Nat.floor_le (show 0 ≤ 286720 * Real.sqrt (m * n * τ) by positivity)]

end Native

section Additive

variable {H X : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype X]

/-- **Theorem 19, the paper's matrix oracle, closed bound**, in the library's additive model:
with `q` additive queries for some `q ≤ 2 · mcClosedMatrix n τ` and `q ≤ n(n − 1)`. -/
theorem theorem_19_matrix_add_closed (G : X → WGraph (Fin n)) (bin : ℚ → H) (dec : H → ℚ)
    (hdec : ∀ x u v, dec (bin ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ 2 * mcClosedMatrix n τ ∧ q ≤ 2 * n.choose 2 ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Pair n) H (ℚ × Finset (Fin n)) W),
        AddSolvesWithErrorOn A q (fun x => matrixRead bin (G x))
          (fun x o => IsMinCutAnswer (G x) o) (1 / 4) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_19_matrix_add G bin dec hdec hn hτ hratio
  refine ⟨_, ?_, Nat.mul_le_mul_left 2 (min_le_right _ _), W, hW, hW', A, hA⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith [(Nat.cast_le (α := ℝ).2 (min_le_left (mcBudgetMatrix n τ) (n.choose 2))).trans
    (mcBudgetMatrix_le_closed hn hτ)]

/-- **Theorem 19 with the cut edges, the paper's matrix oracle, closed bound**: with `q` additive
queries for some `q ≤ 2 (mcClosedMatrix n τ + 57344 n^{3/2} √τ)` and `q ≤ n(n − 1)`. -/
theorem theorem_19_matrix_edges_add_closed (G : X → WGraph (Fin n)) (bin : ℚ → H) (dec : H → ℚ)
    (hdec : ∀ x u v, dec (bin ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ 2 * (mcClosedMatrix n τ + 57344 * (n * Real.sqrt n) * Real.sqrt τ) ∧
      q ≤ 2 * n.choose 2 ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Pair n) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
        AddSolvesWithErrorOn A q (fun x => matrixRead bin (G x))
          (fun x o => IsMinCutAnswerEdges (G x) o) (1 / 4) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_19_matrix_edges_add G bin dec hdec hn hτ hratio
  refine ⟨_, ?_, Nat.mul_le_mul_left 2 (min_le_right _ _), W, hW, hW', A, hA⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have h := Nat.cast_le (α := ℝ).2 (min_le_left
    (mcBudgetMatrix n τ + ⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊) (n.choose 2))
  rw [Nat.cast_add] at h
  linarith [mcBudgetMatrix_le_closed hn hτ, floor_edges_matrix_le (n := n) (τ := τ)]

/-- **Theorem 19, the paper's array oracle, closed bound**, in the library's additive model: with
public degrees `d` (the `n` classical degree queries are not counted) and `m ≥ 1`, with `q`
additive slot queries for some `q ≤ 4 · mcClosedArray n m τ` and `q ≤ 4 (n + 2m)`. -/
theorem theorem_19_array_add_closed (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ)
    (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b)) (d : Fin n → ℕ) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hd : ∀ x v, (G x).deg v = d v)
    (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ 4 * mcClosedArray n m τ ∧ q ≤ 4 * (n + 2 * m) ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n)) W),
        AddSolvesWithErrorOn A q (fun x => slotRead enc (G x) (nb x) d)
          (fun x o => IsMinCutAnswer (G x) o) (1 / 4) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨0, ?_, Nat.zero_le _, Unit, inferInstance, inferInstance,
      constAlg (ArraySlot n d) H ((0 : ℚ), (∅ : Finset (Fin n))), fun x => isEmptyElim x⟩
    rw [Nat.cast_zero]
    linarith [mcClosedArray_nonneg (n := n) (m := m) (τ := τ)]
  have hmn : m ≤ n.choose 2 := hm x₀ ▸ card_edges_le_choose (G x₀)
  obtain ⟨W, hW, hW', A, hA⟩ :=
    theorem_19_array_add G nb enc de hde d m hnb hd hm hm0 hn hτ hratio
  refine ⟨_, ?_, Nat.mul_le_mul_left 4 (min_le_right _ _), W, hW, hW', A, hA⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith [(Nat.cast_le (α := ℝ).2 (min_le_left (mcBudgetArray n m τ) (n + 2 * m))).trans
    (mcBudgetArray_le_closed hn hm0 hmn hτ)]

/-- **Theorem 19 with the cut edges, the paper's array oracle, closed bound**: with `q` additive
slot queries for some `q ≤ 4 (mcClosedArray n m τ + 286720 √(mnτ))` and `q ≤ 4 (n + 2m)`. -/
theorem theorem_19_array_edges_add_closed (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ)
    (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b)) (d : Fin n → ℕ) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hd : ∀ x v, (G x).deg v = d v)
    (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ 4 * (mcClosedArray n m τ + 286720 * Real.sqrt (m * n * τ)) ∧
      q ≤ 4 * (n + 2 * m) ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
        AddSolvesWithErrorOn A q (fun x => slotRead enc (G x) (nb x) d)
          (fun x o => IsMinCutAnswerEdges (G x) o) (1 / 4) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨0, ?_, Nat.zero_le _, Unit, inferInstance, inferInstance,
      constAlg (ArraySlot n d) H ((0 : ℚ), (∅ : Finset (Fin n)), (∅ : Finset (Sym2 (Fin n)))),
      fun x => isEmptyElim x⟩
    rw [Nat.cast_zero]
    linarith [mcClosedArray_nonneg (n := n) (m := m) (τ := τ),
      Real.sqrt_nonneg ((m : ℝ) * n * τ)]
  have hmn : m ≤ n.choose 2 := hm x₀ ▸ card_edges_le_choose (G x₀)
  obtain ⟨W, hW, hW', A, hA⟩ :=
    theorem_19_array_edges_add G nb enc de hde d m hnb hd hm hm0 hn hτ hratio
  refine ⟨_, ?_, Nat.mul_le_mul_left 4 (min_le_right _ _), W, hW, hW', A, hA⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have h := Nat.cast_le (α := ℝ).2 (min_le_left
    (mcBudgetArray n m τ + ⌊286720 * Real.sqrt (m * n * τ)⌋₊) (n + 2 * m))
  rw [Nat.cast_add] at h
  linarith [mcBudgetArray_le_closed hn hm0 hmn hτ,
    Nat.floor_le (show 0 ≤ 286720 * Real.sqrt (m * n * τ) by positivity)]

end Additive

end QuantumQueryProblems.MinimumCut.Upper
