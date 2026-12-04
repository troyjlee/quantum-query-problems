import QuantumQueryProblems.FourCycle.Lower.QueryError
import QuantumQueryProblems.FourCycle.Lower.RectangleSums
import QuantumQueryProblems.FourCycle.Lower.Parameters

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The query bound

Milestone 4 of the plan (second half). The comparison map `Υ = upsilon n q R`, `(Υf)_C = T_C F_C f`,
satisfies the comparison criterion (the library's `CompBound`, [CGZ, (4.1)]) for every queried
edge `e` and every finite workspace, with

`α = (K₁/M)(nR/p + n²/R + n²/R² + n³p/R²)` and `β = K₂ n⁶ b / M`

(`alphaShape qbK₁ n q R` and `betaShape qbK₂ n b` from `Lower/Parameters.lean`), where `M` is the
number of rectangles and `b` bounds the degree tail.

Paper: Lemma 23 (One rectangle) and Proposition 24 (The query bound), with Lemma 22 for the
averaging over the `M` labels.

Throughout, `e = (u, v)` is the queried edge, `g_C = (Q⁺ₑT_CF_C − T_CF_CQₑ) f`, and we assume
`np ≥ 1`, `1000n²p³ ≤ 1`, `μ(max degree > D) ≤ b` and `R ≥ 1`; in particular `1/p ≤ n` and
`n ≥ 1`. By `phaseComm_fiveMap_rectAvg`, `g_C = (Q⁺ₑT_C − T_CQₑ) F_C f + T_C [Qₑ, F_C] f`, and
`[Qₑ, F_C] = (h_C(e)/R) F_C Kₑ F_C` (`rectAvg_phase_comm`).

* **`C ∈ 𝒜`** (`rectThrough e`, `h_C(e) = 2`). The first term is bounded by Lemma 15(d)
  (`jNormSq_phaseComm_fiveMap_mul_le`), the second by the operator form of Lemma 15(c)
  (`jNormSq_fiveMap_mul_le_div`) and the library's (4.15), `‖[Qₑ, F_C]‖² ≤ 4h_C(e)²p/R²`:
  `‖g_C‖² ≤ (408/p) ∑_{i∈C∖e} ‖DᵢF_Cf‖² + (13600/R²)‖f‖²` (`g_A_le`). With (5) and
  `|𝒜| ≤ n²` this gives `sum_rectThrough_le`.
* **`C ∈ 𝓑_u` or `C ∈ 𝓑_v`** (`oneEndRow u v`, `oneEndCol u v`, `h_C(e) = 1`, `e ∉ C`). The
  first term vanishes and `g_C = T_C q_C`, `q_C = R⁻¹ F_C Kₑ F_C f`. We use the
  conditional-variance form of Lemma 15(c) (`jNormSq_fiveMap_mul_le`); the operator form would
  lose a
  factor `1/p`. For `i ∈ C`, `Dᵢ Kₑ = Kₑ Dᵢ + [Dᵢ, Kₑ]` and (move) (`rectAvg_move`) give
  `‖Dᵢq_C‖² ≤ (32p/R²)‖DᵢF_Cf‖² + (36p²/R²)‖f‖² + (4τ/R⁴)‖f‖∞²` with `τ = 64p²(4n)²b`
  (`jNormSq_condDiff_q_le`), hence
  `‖g_C‖² ≤ (12580p/R²)‖f‖² + (2720/R²) ∑_{i∈C} ‖DᵢF_Cf‖² + (1360τ/(pR⁴))‖f‖∞²` (`g_B_le`).
  With (6) and `|𝓑_u|, |𝓑_v| ≤ n³/2` this gives `sum_oneEndRow_le` and `sum_oneEndCol_le`.
* **The query bound** (`queryBound`): the other rectangles contribute nothing
  (`phaseComm_fiveMap_rectAvg_eq_zero`), and dividing by `M` (`jNormSq_phaseComm_upsilon`) gives
  the criterion with `K₁ = K₂ = 10¹²` (`qbK₁`, `qbK₂`).

**Constants.** The three families give
`∑_𝒜 ‖g_C‖² ≤ (15000nR/p + 1300n²/R + 14000n²/R²)‖f‖² + 320000n⁶b‖f‖∞²` and, for each of
`𝓑_u`, `𝓑_v`, `∑ ‖g_C‖² ≤ (70000n²/R + 12000n³p/R²)‖f‖² + 3·10⁶ n⁶b‖f‖∞²`. Summing the three
families, the criterion would already hold with `K₁ = 141300` (the coefficient of `n²/R`,
`1300 + 2·70000`, is the largest) and `K₂ = 6320000` (`320000 + 2·3·10⁶`); `queryBound` states
it with `K₁ = K₂ = 10¹²`, which leaves ample room. The coefficients come from:
* `r_C ≤ 17` (`rC_le`);
* `‖Kₑ‖² ≤ 4p`, `‖Kₑ f‖∞² ≤ 4‖f‖∞²`, `‖[Dᵢ, Kₑ]‖² ≤ 4p²` (`i ≠ e`) and
  `‖[Qₑ, F_C]‖² ≤ 4h_C(e)²p/R²`;
* the constants of Lemma 15(c) and (d), (move), (5) and (6).
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder

/-- The explicit coefficient `K₁` of `α` in the query bound. -/
noncomputable def qbK₁ : ℝ := 10 ^ 12

/-- The explicit coefficient `K₂` of `β` in the query bound. -/
noncomputable def qbK₂ : ℝ := 10 ^ 12

theorem qbK₁_nonneg : 0 ≤ qbK₁ := by unfold qbK₁; positivity

theorem qbK₂_nonneg : 0 ≤ qbK₂ := by unfold qbK₂; positivity

/-! ### Private helpers -/

section Helpers

variable {X : Type} [Fintype X] {A : Type} [Fintype A] [DecidableEq A]

private lemma jNormSq_add_le_two_qb (f g : JVec X A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  simp only [jNormSq, qNormSq_def, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => ?_
  have h := Complex.normSq_add (f x a) (g x a)
  have h' := Complex.normSq_sub (f x a) (g x a)
  have h0 := Complex.normSq_nonneg (f x a - g x a)
  linarith

private lemma jNormSq_smul_qb (c : ℂ) (f : JVec X A) :
    jNormSq (c • f) = Complex.normSq c * jNormSq f := by
  unfold jNormSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => qNormSq_smul c (f x)

private lemma jNormSq_zero_qb : jNormSq (0 : JVec X A) = 0 := by
  simp [jNormSq, qNormSq_def]

end Helpers

/-- Splitting a nonnegative sum over three index sets outside which it vanishes. -/
private lemma sum_le_three {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (s₁ s₂ s₃ : Finset ι) (h0 : ∀ i, i ∉ s₁ → i ∉ s₂ → i ∉ s₃ → g i = 0) :
    ∑ i, g i ≤ ∑ i ∈ s₁, g i + ∑ i ∈ s₂, g i + ∑ i ∈ s₃, g i := by
  have h : ∀ s : Finset ι, ∑ i ∈ s, g i = ∑ i, if i ∈ s then g i else 0 := fun s => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h s₁, h s₂, h s₃, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hgi := hg i
  by_cases h₁ : i ∈ s₁ <;> by_cases h₂ : i ∈ s₂ <;> by_cases h₃ : i ∈ s₃ <;>
    simp only [h₁, h₂, h₃, ↓reduceIte] <;>
    first | linarith | linarith [h0 i h₁ h₂ h₃]

/-! ### Scalar inequalities -/

private lemma scalar_A_term {p R r S N a c k : ℝ} (hp : 0 < p) (hR : 0 < R) (hr : r ≤ 17)
    (hS : 0 ≤ S) (hk0 : 0 ≤ k) (ha : a ≤ 12 * r / p * S)
    (hc : c ≤ 25 * r / p * k) (hk : k ≤ 4 * 2 ^ 2 * p / R ^ 2 * N) :
    2 * a + 2 * c ≤ 408 / p * S + 13600 / R ^ 2 * N := by
  have e1 : 12 * r / p * S ≤ 204 / p * S :=
    mul_le_mul_of_nonneg_right (by gcongr; linarith) hS
  have e2 : 25 * r / p * k ≤ 425 / p * k := mul_le_mul_of_nonneg_right (by gcongr; linarith) hk0
  have e3 : 425 / p * k ≤ 425 / p * (4 * 2 ^ 2 * p / R ^ 2 * N) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have e4 : 425 / p * (4 * 2 ^ 2 * p / R ^ 2 * N) = 6800 / R ^ 2 * N := by
    field_simp
    ring
  have e5 : 408 / p * S = 2 * (204 / p * S) := by ring
  have e6 : 13600 / R ^ 2 * N = 2 * (6800 / R ^ 2 * N) := by ring
  linarith

private lemma scalar_A_sum {p R m b c N I S : ℝ} (hp : 0 < p) (hR : 1 ≤ R) (hm : 1 ≤ m)
    (hmp : 1 ≤ m * p) (hb : 0 ≤ b) (hN : 0 ≤ N) (hI : 0 ≤ I) (hc : c ≤ m ^ 2)
    (hS : S ≤ (36 * m * R + 3 * m ^ 2 * p / R) * N + 780 * m ^ 4 * b * I) :
    408 / p * S + c * (13600 / R ^ 2 * N)
      ≤ (15000 * m * R / p + 1300 * m ^ 2 / R + 14000 * m ^ 2 / R ^ 2) * N
        + 320000 * m ^ 6 * b * I := by
  have hR0 : 0 < R := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hinv : 1 / p ≤ m := by rw [div_le_iff₀ hp]; linarith
  have k1 : m ^ 4 * b / p * I ≤ m ^ 6 * b * I := by
    refine mul_le_mul_of_nonneg_right ?_ hI
    calc m ^ 4 * b / p = m ^ 4 * b * (1 / p) := by ring
      _ ≤ m ^ 4 * b * m := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = m ^ 5 * b := by ring
      _ ≤ m ^ 6 * b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by norm_num)) hb
  calc 408 / p * S + c * (13600 / R ^ 2 * N)
      ≤ 408 / p * ((36 * m * R + 3 * m ^ 2 * p / R) * N + 780 * m ^ 4 * b * I)
        + m ^ 2 * (13600 / R ^ 2 * N) := by gcongr
    _ = 14688 * (m * R / p * N) + 1224 * (m ^ 2 / R * N) + 13600 * (m ^ 2 / R ^ 2 * N)
        + 318240 * (m ^ 4 * b / p * I) := by
      field_simp
      ring
    _ ≤ 15000 * (m * R / p * N) + 1300 * (m ^ 2 / R * N) + 14000 * (m ^ 2 / R ^ 2 * N)
        + 320000 * (m ^ 6 * b * I) := by
      have n1 : 0 ≤ m * R / p * N := by positivity
      have n2 : 0 ≤ m ^ 2 / R * N := by positivity
      have n3 : 0 ≤ m ^ 2 / R ^ 2 * N := by positivity
      have n4 : 0 ≤ m ^ 4 * b / p * I := by positivity
      linarith
    _ = _ := by ring

private lemma scalar_Di {p R t N I X Y Z W H Hi M Mi : ℝ} (hp : 0 < p) (hR : 1 ≤ R)
    (ht : 0 ≤ t) (hN : 0 ≤ N)
    (hY : Y ≤ 4 * Z + p / R * H + t / R ^ 2 * Hi)
    (hZ : Z ≤ W) (hW : W ≤ 2 * (4 * p * X) + 2 * (4 * p ^ 2 * M))
    (hH : H ≤ 4 * p * M) (hHi : Hi ≤ 4 * Mi) (hM : M ≤ N) (hMi : Mi ≤ I) :
    1 / R * (1 / R) * Y ≤ 32 * p / R ^ 2 * X + 36 * p ^ 2 / R ^ 2 * N + 4 * t / R ^ 4 * I := by
  have hR0 : 0 < R := by linarith
  have e1 : p / R * H ≤ p / R * (4 * p * N) :=
    mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul_of_nonneg_left hM (by positivity)))
      (by positivity)
  have e2 : p / R * (4 * p * N) ≤ 4 * p ^ 2 * N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg p) hN) (sub_nonneg.mpr hR)]
  have e3 : t / R ^ 2 * Hi ≤ t / R ^ 2 * (4 * I) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e4 : p ^ 2 * M ≤ p ^ 2 * N := mul_le_mul_of_nonneg_left hM (sq_nonneg p)
  have e5 : t / R ^ 2 * (4 * I) = 4 * (t / R ^ 2 * I) := by ring
  have hYb : Y ≤ 32 * (p * X) + 36 * (p ^ 2 * N) + 4 * (t / R ^ 2 * I) := by linarith
  calc 1 / R * (1 / R) * Y
      ≤ 1 / R * (1 / R) * (32 * (p * X) + 36 * (p ^ 2 * N) + 4 * (t / R ^ 2 * I)) :=
        mul_le_mul_of_nonneg_left hYb (by positivity)
    _ = _ := by ring

private lemma scalar_B_term {p R r t N I X g Q s : ℝ} (hp : 0 < p) (hR : 0 < R) (hr0 : 0 < r)
    (hr : r ≤ 17) (hN : 0 ≤ N) (hI : 0 ≤ I) (hX : 0 ≤ X) (ht : 0 ≤ t)
    (hg : g ≤ 5 * r * (Q + 1 / p * s)) (hQ : Q ≤ 4 * 1 ^ 2 * p / R ^ 2 * N)
    (hs : s ≤ 32 * p / R ^ 2 * X + 36 * p ^ 2 / R ^ 2 * (4 * N) + 4 * t / R ^ 4 * (4 * I)) :
    g ≤ 12580 * p / R ^ 2 * N + 2720 / R ^ 2 * X + 1360 * t / (p * R ^ 4) * I := by
  have e2 : 1 / p * s
      ≤ 1 / p * (32 * p / R ^ 2 * X + 36 * p ^ 2 / R ^ 2 * (4 * N) + 4 * t / R ^ 4 * (4 * I)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have e3 : 1 / p * (32 * p / R ^ 2 * X + 36 * p ^ 2 / R ^ 2 * (4 * N)
      + 4 * t / R ^ 4 * (4 * I))
      = 32 * (X / R ^ 2) + 144 * (p * N / R ^ 2) + 16 * (t * I / (p * R ^ 4)) := by
    field_simp
    ring
  have e4 : 4 * 1 ^ 2 * p / R ^ 2 * N = 4 * (p * N / R ^ 2) := by ring
  have hB : Q + 1 / p * s
      ≤ 148 * (p * N / R ^ 2) + 32 * (X / R ^ 2) + 16 * (t * I / (p * R ^ 4)) := by linarith
  have hB0 : 0 ≤ 148 * (p * N / R ^ 2) + 32 * (X / R ^ 2) + 16 * (t * I / (p * R ^ 4)) := by
    positivity
  calc g ≤ 5 * r * (Q + 1 / p * s) := hg
    _ ≤ 5 * r * (148 * (p * N / R ^ 2) + 32 * (X / R ^ 2) + 16 * (t * I / (p * R ^ 4))) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ 85 * (148 * (p * N / R ^ 2) + 32 * (X / R ^ 2) + 16 * (t * I / (p * R ^ 4))) :=
        mul_le_mul_of_nonneg_right (by linarith) hB0
    _ = _ := by ring

private lemma scalar_B_sum {p R m b c N I X : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hR : 1 ≤ R)
    (hm : 1 ≤ m) (hb : 0 ≤ b) (hN : 0 ≤ N) (hI : 0 ≤ I) (hc : c ≤ m ^ 3 / 2)
    (hX : X ≤ (24 * m ^ 2 * R + 2 * m ^ 3 * p / R) * N + 520 * m ^ 5 * b * I) :
    c * (12580 * p / R ^ 2 * N) + 2720 / R ^ 2 * X
        + c * (1360 * (64 * p ^ 2 * (4 * m) ^ 2 * b) / (p * R ^ 4) * I)
      ≤ (70000 * m ^ 2 / R + 12000 * m ^ 3 * p / R ^ 2) * N + 3000000 * m ^ 6 * b * I := by
  have hR0 : 0 < R := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hm56 : m ^ 5 * b ≤ m ^ 6 * b :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by norm_num)) hb
  have k1 : m ^ 3 * p / R ^ 3 * N ≤ m ^ 3 * p / R ^ 2 * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hR (by norm_num))
  have k2 : m ^ 5 * b / R ^ 2 * I ≤ m ^ 6 * b * I := by
    refine mul_le_mul_of_nonneg_right ?_ hI
    exact (div_le_self (by positivity) (one_le_pow₀ hR)).trans hm56
  have k3 : p * m ^ 5 * b / R ^ 4 * I ≤ m ^ 6 * b * I := by
    refine mul_le_mul_of_nonneg_right ?_ hI
    calc p * m ^ 5 * b / R ^ 4 ≤ p * (m ^ 5 * b) := by
          rw [mul_assoc]
          exact div_le_self (by positivity) (one_le_pow₀ hR)
      _ ≤ 1 * (m ^ 5 * b) := mul_le_mul_of_nonneg_right hp1 (by positivity)
      _ ≤ m ^ 6 * b := by rw [one_mul]; exact hm56
  calc c * (12580 * p / R ^ 2 * N) + 2720 / R ^ 2 * X
        + c * (1360 * (64 * p ^ 2 * (4 * m) ^ 2 * b) / (p * R ^ 4) * I)
      ≤ m ^ 3 / 2 * (12580 * p / R ^ 2 * N)
        + 2720 / R ^ 2 * ((24 * m ^ 2 * R + 2 * m ^ 3 * p / R) * N + 520 * m ^ 5 * b * I)
        + m ^ 3 / 2 * (1360 * (64 * p ^ 2 * (4 * m) ^ 2 * b) / (p * R ^ 4) * I) := by gcongr
    _ = 65280 * (m ^ 2 / R * N) + 6290 * (m ^ 3 * p / R ^ 2 * N)
        + 5440 * (m ^ 3 * p / R ^ 3 * N) + 1414400 * (m ^ 5 * b / R ^ 2 * I)
        + 696320 * (p * m ^ 5 * b / R ^ 4 * I) := by
      field_simp
      ring
    _ ≤ 70000 * (m ^ 2 / R * N) + 12000 * (m ^ 3 * p / R ^ 2 * N)
        + 3000000 * (m ^ 6 * b * I) := by
      have n1 : 0 ≤ m ^ 2 / R * N := by positivity
      have n2 : 0 ≤ m ^ 3 * p / R ^ 2 * N := by positivity
      have n3 : 0 ≤ m ^ 5 * b / R ^ 2 * I := by positivity
      have n4 : 0 ≤ p * m ^ 5 * b / R ^ 4 * I := by positivity
      linarith
    _ = _ := by ring

private lemma scalar_final {M p R m b N I S SA SB SC : ℝ} (hM : 0 < M) (hp : 0 < p)
    (hR : 0 < R) (hm : 0 ≤ m) (hb : 0 ≤ b) (hN : 0 ≤ N) (hI : 0 ≤ I)
    (hS : S ≤ SA + SB + SC)
    (hA : SA ≤ (15000 * m * R / p + 1300 * m ^ 2 / R + 14000 * m ^ 2 / R ^ 2) * N
        + 320000 * m ^ 6 * b * I)
    (hB : SB ≤ (70000 * m ^ 2 / R + 12000 * m ^ 3 * p / R ^ 2) * N + 3000000 * m ^ 6 * b * I)
    (hC : SC ≤ (70000 * m ^ 2 / R + 12000 * m ^ 3 * p / R ^ 2) * N + 3000000 * m ^ 6 * b * I) :
    M⁻¹ * S ≤ 10 ^ 12 / M * (m * R / p + m ^ 2 / R + m ^ 2 / R ^ 2 + m ^ 3 * p / R ^ 2) * N
      + 10 ^ 12 * m ^ 6 * b / M * I := by
  have n1 : 0 ≤ m * R / p * N := by positivity
  have n2 : 0 ≤ m ^ 2 / R * N := by positivity
  have n3 : 0 ≤ m ^ 2 / R ^ 2 * N := by positivity
  have n4 : 0 ≤ m ^ 3 * p / R ^ 2 * N := by positivity
  have n5 : 0 ≤ m ^ 6 * b * I := by positivity
  have eA : (15000 * m * R / p + 1300 * m ^ 2 / R + 14000 * m ^ 2 / R ^ 2) * N
      + 320000 * m ^ 6 * b * I
      = 15000 * (m * R / p * N) + 1300 * (m ^ 2 / R * N) + 14000 * (m ^ 2 / R ^ 2 * N)
        + 320000 * (m ^ 6 * b * I) := by ring
  have eB : (70000 * m ^ 2 / R + 12000 * m ^ 3 * p / R ^ 2) * N + 3000000 * m ^ 6 * b * I
      = 70000 * (m ^ 2 / R * N) + 12000 * (m ^ 3 * p / R ^ 2 * N)
        + 3000000 * (m ^ 6 * b * I) := by ring
  have key : S ≤ 10 ^ 12 * (m * R / p * N) + 10 ^ 12 * (m ^ 2 / R * N)
      + 10 ^ 12 * (m ^ 2 / R ^ 2 * N) + 10 ^ 12 * (m ^ 3 * p / R ^ 2 * N)
      + 10 ^ 12 * (m ^ 6 * b * I) := by
    rw [eA] at hA
    rw [eB] at hB hC
    norm_num
    linarith
  calc M⁻¹ * S
      ≤ M⁻¹ * (10 ^ 12 * (m * R / p * N) + 10 ^ 12 * (m ^ 2 / R * N)
      + 10 ^ 12 * (m ^ 2 / R ^ 2 * N) + 10 ^ 12 * (m ^ 3 * p / R ^ 2 * N)
      + 10 ^ 12 * (m ^ 6 * b * I)) := mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hM.le)
    _ = _ := by ring

/-! ### Operator bounds -/

section Operators

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A] {R : ℝ}

private lemma jNormSq_recordComm_le (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).recordComm e * f) ≤ 4 * q.p * jNormSq f :=
  jNormSq_mul_le_smul ((negCB n q).recordComm_sq_le e) f

private lemma infNormSq_recordComm_le (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    (negDist n q).infNormSq ((negDist n q).recordComm e * f)
      ≤ 4 * (negDist n q).infNormSq f :=
  (negCB n q).infNormSq_recordComm_mul_le e f

private lemma jNormSq_condDiff_recordComm_le {i e : Fin n × Fin n} (hie : i ≠ e)
    (f : JVec (negDist n q).Supp A) :
    jNormSq (((negDist n q).condDiff i * (negDist n q).recordComm e
        - (negDist n q).recordComm e * (negDist n q).condDiff i) * f)
      ≤ 4 * q.p ^ 2 * jNormSq f :=
  jNormSq_mul_le_smul ((negCB n q).condDiff_comm_recordComm_sq_le hie) f

private lemma jNormSq_phase_rectAvg_le (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    jNormSq ((readPhase (fun x : (negDist n q).Supp => x.1) e * rectAvg n q R C
        - rectAvg n q R C * readPhase (fun x : (negDist n q).Supp => x.1) e) * f)
      ≤ 4 * hC C e ^ 2 * q.p / R ^ 2 * jNormSq f :=
  jNormSq_mul_le_smul ((negCB n q).phaseOp_comm_resolvent_sq_le hR (hC_nonneg C) e) f

/-! ### One rectangle -/

/-- One rectangle of `𝒜`: `‖g_C‖² ≤ (408/p) ∑_{i∈C∖e} ‖DᵢF_Cf‖² + (13600/R²)‖f‖²`. -/
private lemma g_A_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hR : 1 ≤ R) (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n} (he : e ∈ C.edges)
    (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (fiveMap n q C * rectAvg n q R C) e * f)
      ≤ 408 / q.p * ∑ i ∈ C.edges.erase e,
          jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
        + 13600 / R ^ 2 * jNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  rw [phaseComm_fiveMap_rectAvg, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  refine (jNormSq_add_le_two_qb _ _).trans ?_
  have ha := jNormSq_phaseComm_fiveMap_mul_le n q C he (rectAvg n q R C * f)
  have hc := jNormSq_fiveMap_mul_le_div n q C
    ((readPhase (fun x : (negDist n q).Supp => x.1) e * rectAvg n q R C
      - rectAvg n q R C * readPhase (fun x : (negDist n q).Supp => x.1) e) * f)
  have hk := jNormSq_phase_rectAvg_le hR0 C e f
  rw [hC_eq_two_of_mem_rectThrough (mem_rectThrough.mpr he)] at hk
  exact scalar_A_term q.pos hR0 (rC_le n q C h1 h2)
    (Finset.sum_nonneg fun i _ => jNormSq_nonneg _) (jNormSq_nonneg _) ha hc hk

/-- For `h_C(e) = 1` and `i ≠ e`, with `q_C = [Qₑ, F_C] f` and `τ = 64p²(4n)²b`:
`‖Dᵢ q_C‖² ≤ (32p/R²)‖DᵢF_Cf‖² + (36p²/R²)‖f‖² + (4τ/R⁴)‖f‖∞²`. -/
private lemma jNormSq_condDiff_q_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (C : Rect (Fin n) (Fin n)) {e i : Fin n × Fin n} (hie : i ≠ e) (hh : hC C e = 1)
    (f : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff i
        * ((readPhase (fun x : (negDist n q).Supp => x.1) e * rectAvg n q R C
          - rectAvg n q R C * readPhase (fun x : (negDist n q).Supp => x.1) e) * f))
      ≤ 32 * q.p / R ^ 2 * jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
        + 36 * q.p ^ 2 / R ^ 2 * jNormSq f
        + 4 * (64 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b) / R ^ 4 * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  rw [rectAvg_phase_comm hR0 C e, Matrix.smul_mul, Matrix.mul_smul, jNormSq_smul_qb,
    Complex.normSq_ofReal, Matrix.mul_assoc, Matrix.mul_assoc, hh]
  have hsplit : (negDist n q).condDiff i * ((negDist n q).recordComm e * (rectAvg n q R C * f))
      = (negDist n q).recordComm e * ((negDist n q).condDiff i * (rectAvg n q R C * f))
        + ((negDist n q).condDiff i * (negDist n q).recordComm e
          - (negDist n q).recordComm e * (negDist n q).condDiff i) * (rectAvg n q R C * f) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  have hmove := rectAvg_move h1 h2 hb C i hR
    ((negDist n q).recordComm e * (rectAvg n q R C * f))
  have hZ := jNormSq_rectAvg_mul_le hR0 C
    ((negDist n q).condDiff i * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
  have hW : jNormSq ((negDist n q).condDiff i
        * ((negDist n q).recordComm e * (rectAvg n q R C * f)))
      ≤ 2 * (4 * q.p * jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f)))
        + 2 * (4 * q.p ^ 2 * jNormSq (rectAvg n q R C * f)) := by
    rw [hsplit]
    refine (jNormSq_add_le_two_qb _ _).trans ?_
    have h3 := jNormSq_recordComm_le e ((negDist n q).condDiff i * (rectAvg n q R C * f))
    have h4 := jNormSq_condDiff_recordComm_le hie (rectAvg n q R C * f)
    linarith
  have hH := jNormSq_recordComm_le e (rectAvg n q R C * f)
  have hHi := infNormSq_recordComm_le e (rectAvg n q R C * f)
  have hM := jNormSq_rectAvg_mul_le hR0 C f
  have hMi := infNormSq_rectAvg_mul_le hR0 C f
  exact scalar_Di hp hR (by positivity) (jNormSq_nonneg f) hmove hZ hW hH hHi hM hMi

/-- One rectangle of `𝓑_u` or `𝓑_v` (`e ∉ C`, `h_C(e) = 1`), with `τ = 64p²(4n)²b`:
`‖g_C‖² ≤ (12580p/R²)‖f‖² + (2720/R²) ∑_{i∈C} ‖DᵢF_Cf‖² + (1360τ/(pR⁴))‖f‖∞²`. -/
private lemma g_B_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n} (heC : e ∉ C.edges) (hh : hC C e = 1)
    (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (fiveMap n q C * rectAvg n q R C) e * f)
      ≤ 12580 * q.p / R ^ 2 * jNormSq f
        + 2720 / R ^ 2 * ∑ i ∈ C.edges,
            jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
        + 1360 * (64 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b) / (q.p * R ^ 4)
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  rw [phaseComm_fiveMap_rectAvg, phaseComm_fiveMap_of_not_mem n q C heC, Matrix.zero_mul,
    zero_add, Matrix.mul_assoc]
  have hloc := jNormSq_fiveMap_mul_le n q C
    ((readPhase (fun x : (negDist n q).Supp => x.1) e * rectAvg n q R C
      - rectAvg n q R C * readPhase (fun x : (negDist n q).Supp => x.1) e) * f)
  have hq := jNormSq_phase_rectAvg_le hR0 C e f
  rw [hh] at hq
  have hDi := Finset.sum_le_sum fun i (hi : i ∈ C.edges) =>
    jNormSq_condDiff_q_le h1 h2 hb hR C (ne_of_mem_of_not_mem hi heC) hh f
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Rect.card_edges,
    nsmul_eq_mul, Nat.cast_ofNat] at hDi
  exact scalar_B_term hp hR0 (rC_pos n q C) (rC_le n q C h1 h2)
    (jNormSq_nonneg f) ((negDist n q).infNormSq_nonneg f)
    (Finset.sum_nonneg fun i _ => jNormSq_nonneg _) (by positivity) hloc hq hDi

end Operators

/-! ### The three families -/

section Families

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A] {R : ℝ}

/-- `n ≥ 1` when `np ≥ 1`. -/
private lemma one_le_n (h1 : 1 ≤ (n : ℝ) * q.p) : (1 : ℝ) ≤ n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [q.le_half, q.pos]

/-- **The rectangles through the queried edge** (`𝒜`, paper's (a) for `C ∋ e`):
`∑_{C∈𝒜} ‖g_C‖² ≤ (15000nR/p + 1300n²/R + 14000n²/R²)‖f‖² + 320000n⁶b‖f‖∞²`. -/
theorem sum_rectThrough_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {b : ℝ} (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ rectThrough e,
        jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
          (fun x : (negDist n q).Supp => x.1) (fiveMap n q C * rectAvg n q R C) e * f)
      ≤ (15000 * n * R / q.p + 1300 * (n : ℝ) ^ 2 / R + 14000 * (n : ℝ) ^ 2 / R ^ 2)
          * jNormSq f
        + 320000 * (n : ℝ) ^ 6 * b * (negDist n q).infNormSq f := by
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  refine (Finset.sum_le_sum fun C hCm =>
    g_A_le h1 h2 hR C (mem_rectThrough.mp hCm) f).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  exact scalar_A_sum q.pos hR (one_le_n h1) h1 hb0 (jNormSq_nonneg f)
    ((negDist n q).infNormSq_nonneg f) (card_rectThrough_le e)
    (rectangle_sums_through_le h1 h2 hb e hR f)

/-- **The rectangles through the row endpoint only** (`𝓑_u`, paper's (b)):
`∑_{C∈𝓑_u} ‖g_C‖² ≤ (70000n²/R + 12000n³p/R²)‖f‖² + 3·10⁶ n⁶b‖f‖∞²`. -/
theorem sum_oneEndRow_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {b : ℝ} (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (u v : Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndRow u v,
        jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
          (fun x : (negDist n q).Supp => x.1) (fiveMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ (70000 * (n : ℝ) ^ 2 / R + 12000 * (n : ℝ) ^ 3 * q.p / R ^ 2) * jNormSq f
        + 3000000 * (n : ℝ) ^ 6 * b * (negDist n q).infNormSq f := by
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  refine (Finset.sum_le_sum fun C hCm => g_B_le h1 h2 hb hR C
    (notMem_edges_of_mem_oneEndRow hCm) (hC_eq_one_of_mem_oneEndRow hCm) f).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    ← Finset.mul_sum, nsmul_eq_mul, nsmul_eq_mul]
  exact scalar_B_sum q.pos (by linarith [q.le_half]) hR (one_le_n h1) hb0 (jNormSq_nonneg f)
    ((negDist n q).infNormSq_nonneg f) (card_oneEndRow_le u v)
    (rectangle_sums_oneEndRow_le h1 h2 hb u v hR f)

/-- **The rectangles through the column endpoint only** (`𝓑_v`, paper's (b)):
`∑_{C∈𝓑_v} ‖g_C‖² ≤ (70000n²/R + 12000n³p/R²)‖f‖² + 3·10⁶ n⁶b‖f‖∞²`. -/
theorem sum_oneEndCol_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {b : ℝ} (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (u v : Fin n) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndCol u v,
        jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
          (fun x : (negDist n q).Supp => x.1) (fiveMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ (70000 * (n : ℝ) ^ 2 / R + 12000 * (n : ℝ) ^ 3 * q.p / R ^ 2) * jNormSq f
        + 3000000 * (n : ℝ) ^ 6 * b * (negDist n q).infNormSq f := by
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  refine (Finset.sum_le_sum fun C hCm => g_B_le h1 h2 hb hR C
    (notMem_edges_of_mem_oneEndCol hCm) (hC_eq_one_of_mem_oneEndCol hCm) f).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    ← Finset.mul_sum, nsmul_eq_mul, nsmul_eq_mul]
  exact scalar_B_sum q.pos (by linarith [q.le_half]) hR (one_le_n h1) hb0 (jNormSq_nonneg f)
    ((negDist n q).infNormSq_nonneg f) (card_oneEndCol_le u v)
    (rectangle_sums_oneEndCol_le h1 h2 hb u v hR f)

end Families

/-! ### The query bound -/

variable (n : ℕ) (q : Density)

/-- **The query bound (one queried edge).** Assume `np ≥ 1`, `1000n²p³ ≤ 1`,
`μ(max degree > D) ≤ b` and `R ≥ 1`. On every finite workspace `W`, the comparison map `Υ`
satisfies the comparison criterion with `αₑ = alphaShape qbK₁ n q R` and
`βₑ = betaShape qbK₂ n b` for every queried edge `e`:
`‖(Q⁺ₑΥ − ΥQₑ) f‖² ≤ α‖f‖² + β‖f‖∞²`. -/
theorem queryBound [Nonempty (Rect (Fin n) (Fin n))] (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {R : ℝ} (hR : 1 ≤ R)
    (W : Type) [Fintype W] [DecidableEq W] :
    CompBound (negDist n q) (fun cy : (posMix n q).Supp => cy.1.2) (fun x => x)
      (upsilon n q R) (fun _ => alphaShape qbK₁ n q R) (fun _ => betaShape qbK₂ n b) W := by
  intro e f
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  obtain ⟨u, v⟩ := e
  have hsplit := sum_le_three (fun C : Rect (Fin n) (Fin n) => jNormSq (phaseComm
      (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
      (fiveMap n q C * rectAvg n q R C) (u, v) * f))
    (fun C => jNormSq_nonneg _) (rectThrough (u, v)) (oneEndRow u v) (oneEndCol u v)
    fun C h₁ h₂ h₃ => by
      rw [phaseComm_fiveMap_rectAvg_eq_zero n q hR0 C (u, v) (hC_eq_zero_of_notMem h₁ h₂ h₃),
        Matrix.zero_mul, jNormSq_zero_qb]
  have hA := sum_rectThrough_le h1 h2 hb hR (u, v) f
  have hBu := sum_oneEndRow_le h1 h2 hb hR u v f
  have hBv := sum_oneEndCol_le h1 h2 hb hR u v f
  refine (jNormSq_phaseComm_upsilon n q R (u, v) f).trans_le ?_
  change _ ≤ alphaShape qbK₁ n q R * jNormSq f + betaShape qbK₂ n b * (negDist n q).infNormSq f
  unfold alphaShape betaShape qbK₁ qbK₂
  exact scalar_final (Nat.cast_pos.mpr Fintype.card_pos) q.pos hR0 (Nat.cast_nonneg _) hb0
    (jNormSq_nonneg f) ((negDist n q).infNormSq_nonneg f) hsplit hA hBu hBv

end QuantumQueryProblems.FourCycle
