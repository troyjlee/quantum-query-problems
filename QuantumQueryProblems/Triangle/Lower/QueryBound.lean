import QuantumQueryProblems.Triangle.Lower.QueryError

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# One queried edge (Lemma 5.6)

The bound on the query error of the comparison map, CGZ Lemma 5.6.  Throughout, `e = uv` is the
queried host edge, `g_T = (Q⁺ₑT_TF_T − T_TF_TQ⁻ₑ) f`, Δ is the maximum degree, `M` the number of
candidates, `b ≥ μ₋(d* > d₀)`, and `τ² = 144p²Δ²b`.  We assume `Δp ≥ 1`, `100Δp² ≤ 1` and
`R ≥ 1`.

* **`T ∈ A_e`** (`T` contains `e`).  The first term of (5.26) is bounded by (5.13) and (5.21).
  The second by (5.11), (5.30) with `h_T(e) = 2`, and the library's (4.15)
  (`CondBern.phaseOp_comm_resolvent_sq_le`).  This gives **(5.31)**, `sum_A_le`.
* **`T ∈ B_{u,v}`** (`u ∈ T`, `v ∉ T`).  Only `T_T q_T` remains, with
  `q_T = [Q⁻ₑ, F_T] f = R⁻¹ F_T Kₑ F_T f`.  We use the sharper local bound (5.10), not (5.11),
  which would lose a factor of `p`.  `‖Dᵢ q_T‖²` is bounded via (5.19), with `Dᵢ Kₑ = Kₑ Dᵢ +
  [Dᵢ, Kₑ]` and the library's (4.14) and (5.33).  Then (5.22) gives **(5.36)**, `sum_B_le`.
* **Lemma 5.6**: adding `A_e`, `B_{u,v}` and `B_{v,u}` and dividing by `M` gives the bound (4.1)
  for `Υ` with `α` and `β` of the shapes (5.28)–(5.29), on every finite workspace.  The constant
  is the explicit `10⁵` (`alphaQ`, `betaQ`).

The explicit coefficients come from:
* `r_T ≤ 9` (`rT_le`);
* the constants of Lemma 5.3, (5.21) and (5.22);
* `‖Kₑ‖² ≤ 4p`, `‖Kₑ f‖∞² ≤ 4‖f‖∞²`, `‖[Dᵢ, Kₑ]‖² ≤ 4p²` and `‖[Q⁻ₑ, F_T]‖² ≤ 4h_T(e)²p/R²`;
* at most `Δ` candidates in `A_e`, at most `Δ²/2` in `B_{u,v}`, and at most `2Δ²` pairs
  `(T, i)` with `T ∈ B_{u,v}`, `i ∈ T`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-- **The coefficient `α`** of Lemma 5.6 (5.28), with the explicit constant `10⁵`:
`α = (10⁵/M)(R/p + Δ/R + Δ/R² + Δ²p/R²)`. -/
noncomputable def alphaQ (R : ℝ) : ℝ :=
  100000 / (Fintype.card (Tri G) : ℝ)
    * (R / q.p + G.maxDegree / R + G.maxDegree / R ^ 2 + (G.maxDegree : ℝ) ^ 2 * q.p / R ^ 2)

/-- **The coefficient `β`** of Lemma 5.6 (5.29), with the explicit constant `10⁵` and
`τ² = 144p²Δ²b`: `β = (10⁵/M)(Δb/p + Δτ²/(pR²) + Δ²b/R² + Δ²τ²/(pR⁴))`. -/
noncomputable def betaQ (R b : ℝ) : ℝ :=
  100000 / (Fintype.card (Tri G) : ℝ)
    * (G.maxDegree * b / q.p
      + G.maxDegree * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / (q.p * R ^ 2)
      + (G.maxDegree : ℝ) ^ 2 * b / R ^ 2
      + (G.maxDegree : ℝ) ^ 2 * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / (q.p * R ^ 4))

variable {R : ℝ}

/-! ### Private helpers -/

section Helpers

variable {X : Type} [Fintype X]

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

private lemma scalar_A_term {p R r h S N a c k : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hr : r ≤ 9) (hh0 : 0 ≤ h) (hh : h ≤ 2) (hS : 0 ≤ S) (hN : 0 ≤ N) (hk0 : 0 ≤ k)
    (ha : a ≤ 8 * r / p * S) (hc : c ≤ 16 * r / p * k) (hk : k ≤ 4 * h ^ 2 * p / R ^ 2 * N) :
    2 * a + 2 * c ≤ 144 / p * S + 4608 / R ^ 2 * N := by
  have e1 : 8 * r / p * S ≤ 72 / p * S :=
    mul_le_mul_of_nonneg_right (by gcongr; linarith) hS
  have e2 : 16 * r / p * k ≤ 144 / p * k := mul_le_mul_of_nonneg_right (by gcongr; linarith) hk0
  have e3 : 144 / p * k ≤ 144 / p * (4 * h ^ 2 * p / R ^ 2 * N) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have e4 : 144 / p * (4 * h ^ 2 * p / R ^ 2 * N) = 576 * h ^ 2 * (N / R ^ 2) := by
    field_simp
    ring
  have e5 : 576 * h ^ 2 * (N / R ^ 2) ≤ 576 * 4 * (N / R ^ 2) := by gcongr; nlinarith
  have e6 : 4608 / R ^ 2 * N = 4608 * (N / R ^ 2) := by ring
  have e7 : 144 / p * S = 2 * (72 / p * S) := by ring
  linarith

private lemma scalar_A_sum {p R D b N I S c : ℝ} (hp : 0 < p) (hR : 0 < R) (hD : 0 ≤ D)
    (hb : 0 ≤ b) (hN : 0 ≤ N) (hI : 0 ≤ I) (hc : c ≤ D)
    (hS : S ≤ (24 * R + 2 * D * p / R) * N
        + (8 * D * b + 8 * D * (144 * p ^ 2 * D ^ 2 * b) / R ^ 2) * I) :
    144 / p * S + c * (4608 / R ^ 2 * N)
      ≤ (4000 * R / p + 300 * D / R + 5000 * D / R ^ 2) * N
        + (1200 * D * b / p + 1200 * D * (144 * p ^ 2 * D ^ 2 * b) / (p * R ^ 2)) * I := by
  set t := 144 * p ^ 2 * D ^ 2 * b with ht
  have ht0 : 0 ≤ t := by positivity
  calc 144 / p * S + c * (4608 / R ^ 2 * N)
      ≤ 144 / p * ((24 * R + 2 * D * p / R) * N + (8 * D * b + 8 * D * t / R ^ 2) * I)
        + D * (4608 / R ^ 2 * N) := by gcongr
    _ = 3456 * (R / p * N) + 288 * (D / R * N) + 4608 * (D / R ^ 2 * N)
        + 1152 * (D * b / p * I) + 1152 * (D * t / (p * R ^ 2) * I) := by
      field_simp
      ring
    _ ≤ 4000 * (R / p * N) + 300 * (D / R * N) + 5000 * (D / R ^ 2 * N)
        + 1200 * (D * b / p * I) + 1200 * (D * t / (p * R ^ 2) * I) := by
      have n1 : 0 ≤ R / p * N := by positivity
      have n2 : 0 ≤ D / R * N := by positivity
      have n3 : 0 ≤ D / R ^ 2 * N := by positivity
      have n4 : 0 ≤ D * b / p * I := by positivity
      have n5 : 0 ≤ D * t / (p * R ^ 2) * I := by positivity
      linarith
    _ = _ := by ring

private lemma scalar_Di {p R h t N I X Y Z W H Hi M Mi : ℝ} (hp : 0 < p) (hR : 1 ≤ R)
    (hh0 : 0 ≤ h) (hh : h ≤ 1) (ht : 0 ≤ t) (hN : 0 ≤ N) (hI : 0 ≤ I) (hX : 0 ≤ X)
    (hY : Y ≤ 4 * Z + p / R * H + 4 * t / R ^ 2 * Hi)
    (hZ : Z ≤ W) (hW : W ≤ 2 * (4 * p * X) + 2 * (4 * p ^ 2 * M))
    (hH : H ≤ 4 * p * M) (hHi : Hi ≤ 4 * Mi) (hM : M ≤ N) (hMi : Mi ≤ I) :
    h / R * (h / R) * Y ≤ 32 * p / R ^ 2 * X + 36 * p ^ 2 / R ^ 2 * N + 16 * t / R ^ 4 * I := by
  have hR0 : 0 < R := by linarith
  have e1 : p / R * H ≤ p / R * (4 * p * N) :=
    mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul_of_nonneg_left hM (by positivity)))
      (by positivity)
  have e2 : p / R * (4 * p * N) ≤ 4 * p ^ 2 * N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg p) hN) (sub_nonneg.mpr hR)]
  have e3 : 4 * t / R ^ 2 * Hi ≤ 4 * t / R ^ 2 * (4 * I) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e4 : p ^ 2 * M ≤ p ^ 2 * N := mul_le_mul_of_nonneg_left hM (sq_nonneg p)
  have e5 : 4 * t / R ^ 2 * (4 * I) = 16 * (t / R ^ 2 * I) := by ring
  have hYb : Y ≤ 32 * (p * X) + 36 * (p ^ 2 * N) + 16 * (t / R ^ 2 * I) := by linarith
  have hB0 : 0 ≤ 32 * (p * X) + 36 * (p ^ 2 * N) + 16 * (t / R ^ 2 * I) := by positivity
  have hc : h / R * (h / R) ≤ 1 / R ^ 2 := by
    have e : h / R * (h / R) = h ^ 2 * (1 / R ^ 2) := by ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (by nlinarith)
  calc h / R * (h / R) * Y
      ≤ h / R * (h / R) * (32 * (p * X) + 36 * (p ^ 2 * N) + 16 * (t / R ^ 2 * I)) :=
        mul_le_mul_of_nonneg_left hYb (by positivity)
    _ ≤ 1 / R ^ 2 * (32 * (p * X) + 36 * (p ^ 2 * N) + 16 * (t / R ^ 2 * I)) :=
        mul_le_mul_of_nonneg_right hc hB0
    _ = _ := by ring

private lemma scalar_B_term {p R r h t N I X g Q s : ℝ} (hp : 0 < p) (hR : 0 < R) (hr0 : 0 < r)
    (hr : r ≤ 9) (hh0 : 0 ≤ h) (hh : h ≤ 1) (hN : 0 ≤ N) (hI : 0 ≤ I) (hX : 0 ≤ X)
    (ht : 0 ≤ t) (hg : g ≤ 4 * r * (Q + 1 / p * s)) (hQ : Q ≤ 4 * h ^ 2 * p / R ^ 2 * N)
    (hs : s ≤ 32 * p / R ^ 2 * X + 36 * p ^ 2 / R ^ 2 * (3 * N) + 16 * t / R ^ 4 * (3 * I)) :
    g ≤ 4032 * p / R ^ 2 * N + 1152 / R ^ 2 * X + 1728 * t / (p * R ^ 4) * I := by
  have e1 : Q ≤ 4 * p / R ^ 2 * N := hQ.trans (by gcongr; nlinarith)
  have e2 : 1 / p * s
      ≤ 1 / p * (32 * p / R ^ 2 * X + 36 * p ^ 2 / R ^ 2 * (3 * N) + 16 * t / R ^ 4 * (3 * I)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have e3 : 1 / p * (32 * p / R ^ 2 * X + 36 * p ^ 2 / R ^ 2 * (3 * N)
      + 16 * t / R ^ 4 * (3 * I))
      = 32 * (X / R ^ 2) + 108 * (p * N / R ^ 2) + 48 * (t * I / (p * R ^ 4)) := by
    field_simp
    ring
  have e4 : 4 * p / R ^ 2 * N = 4 * (p * N / R ^ 2) := by ring
  have hB : Q + 1 / p * s
      ≤ 112 * (p * N / R ^ 2) + 32 * (X / R ^ 2) + 48 * (t * I / (p * R ^ 4)) := by linarith
  have hB0 : 0 ≤ 112 * (p * N / R ^ 2) + 32 * (X / R ^ 2) + 48 * (t * I / (p * R ^ 4)) := by
    positivity
  calc g ≤ 4 * r * (Q + 1 / p * s) := hg
    _ ≤ 4 * r * (112 * (p * N / R ^ 2) + 32 * (X / R ^ 2) + 48 * (t * I / (p * R ^ 4))) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ 36 * (112 * (p * N / R ^ 2) + 32 * (X / R ^ 2) + 48 * (t * I / (p * R ^ 4))) :=
        mul_le_mul_of_nonneg_right (by linarith) hB0
    _ = _ := by ring

private lemma scalar_B_sum {p R D b c N I X : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hR : 1 ≤ R)
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hN : 0 ≤ N) (hI : 0 ≤ I) (hc : c ≤ D ^ 2 / 2)
    (hX : X ≤ (24 * D * R + 2 * D ^ 2 * p / R) * N
        + (8 * D ^ 2 * b + 8 * D ^ 2 * (144 * p ^ 2 * D ^ 2 * b) / R ^ 2) * I) :
    c * (4032 * p / R ^ 2 * N) + 1152 / R ^ 2 * X
        + c * (1728 * (144 * p ^ 2 * D ^ 2 * b) / (p * R ^ 4) * I)
      ≤ (28000 * D / R + 5000 * D ^ 2 * p / R ^ 2) * N
        + (10000 * D ^ 2 * b / R ^ 2 + 11000 * D ^ 2 * (144 * p ^ 2 * D ^ 2 * b) / (p * R ^ 4))
          * I := by
  have hR0 : 0 < R := by linarith
  set t := 144 * p ^ 2 * D ^ 2 * b with ht
  have ht0 : 0 ≤ t := by positivity
  have k1 : D ^ 2 * p / R ^ 3 * N ≤ D ^ 2 * p / R ^ 2 * N := by
    gcongr
    all_goals first | exact hR | norm_num
  have k2 : D ^ 2 * t / R ^ 4 * I ≤ D ^ 2 * t / (p * R ^ 4) * I := by
    gcongr
    exact mul_le_of_le_one_left (by positivity) hp1
  calc c * (4032 * p / R ^ 2 * N) + 1152 / R ^ 2 * X + c * (1728 * t / (p * R ^ 4) * I)
      ≤ D ^ 2 / 2 * (4032 * p / R ^ 2 * N)
        + 1152 / R ^ 2 * ((24 * D * R + 2 * D ^ 2 * p / R) * N
          + (8 * D ^ 2 * b + 8 * D ^ 2 * t / R ^ 2) * I)
        + D ^ 2 / 2 * (1728 * t / (p * R ^ 4) * I) := by gcongr
    _ = 27648 * (D / R * N) + 2016 * (D ^ 2 * p / R ^ 2 * N) + 2304 * (D ^ 2 * p / R ^ 3 * N)
        + 9216 * (D ^ 2 * b / R ^ 2 * I) + 864 * (D ^ 2 * t / (p * R ^ 4) * I)
        + 9216 * (D ^ 2 * t / R ^ 4 * I) := by
      field_simp
      ring
    _ ≤ 28000 * (D / R * N) + 5000 * (D ^ 2 * p / R ^ 2 * N)
        + 10000 * (D ^ 2 * b / R ^ 2 * I) + 11000 * (D ^ 2 * t / (p * R ^ 4) * I) := by
      have n1 : 0 ≤ D / R * N := by positivity
      have n2 : 0 ≤ D ^ 2 * p / R ^ 2 * N := by positivity
      have n3 : 0 ≤ D ^ 2 * b / R ^ 2 * I := by positivity
      have n4 : 0 ≤ D ^ 2 * t / (p * R ^ 4) * I := by positivity
      linarith
    _ = _ := by ring

private lemma scalar_final {M p R D b N I S SA SB SC : ℝ} (hM : 0 < M) (hp : 0 < p)
    (hR : 0 < R) (hD : 0 ≤ D) (hb : 0 ≤ b) (hN : 0 ≤ N) (hI : 0 ≤ I)
    (hS : S ≤ SA + SB + SC)
    (hA : SA ≤ (4000 * R / p + 300 * D / R + 5000 * D / R ^ 2) * N
        + (1200 * D * b / p + 1200 * D * (144 * p ^ 2 * D ^ 2 * b) / (p * R ^ 2)) * I)
    (hB : SB ≤ (28000 * D / R + 5000 * D ^ 2 * p / R ^ 2) * N
        + (10000 * D ^ 2 * b / R ^ 2 + 11000 * D ^ 2 * (144 * p ^ 2 * D ^ 2 * b) / (p * R ^ 4))
          * I)
    (hC : SC ≤ (28000 * D / R + 5000 * D ^ 2 * p / R ^ 2) * N
        + (10000 * D ^ 2 * b / R ^ 2 + 11000 * D ^ 2 * (144 * p ^ 2 * D ^ 2 * b) / (p * R ^ 4))
          * I) :
    M⁻¹ * S ≤ 100000 / M * (R / p + D / R + D / R ^ 2 + D ^ 2 * p / R ^ 2) * N
      + 100000 / M * (D * b / p + D * (144 * p ^ 2 * D ^ 2 * b) / (p * R ^ 2)
        + D ^ 2 * b / R ^ 2 + D ^ 2 * (144 * p ^ 2 * D ^ 2 * b) / (p * R ^ 4)) * I := by
  set t := 144 * p ^ 2 * D ^ 2 * b with ht
  have ht0 : 0 ≤ t := by positivity
  have n1 : 0 ≤ R / p * N := by positivity
  have n2 : 0 ≤ D / R * N := by positivity
  have n3 : 0 ≤ D / R ^ 2 * N := by positivity
  have n4 : 0 ≤ D ^ 2 * p / R ^ 2 * N := by positivity
  have m1 : 0 ≤ D * b / p * I := by positivity
  have m2 : 0 ≤ D * t / (p * R ^ 2) * I := by positivity
  have m3 : 0 ≤ D ^ 2 * b / R ^ 2 * I := by positivity
  have m4 : 0 ≤ D ^ 2 * t / (p * R ^ 4) * I := by positivity
  have eA : (4000 * R / p + 300 * D / R + 5000 * D / R ^ 2) * N
      + (1200 * D * b / p + 1200 * D * t / (p * R ^ 2)) * I
      = 4000 * (R / p * N) + 300 * (D / R * N) + 5000 * (D / R ^ 2 * N)
        + 1200 * (D * b / p * I) + 1200 * (D * t / (p * R ^ 2) * I) := by ring
  have eB : (28000 * D / R + 5000 * D ^ 2 * p / R ^ 2) * N
      + (10000 * D ^ 2 * b / R ^ 2 + 11000 * D ^ 2 * t / (p * R ^ 4)) * I
      = 28000 * (D / R * N) + 5000 * (D ^ 2 * p / R ^ 2 * N)
        + 10000 * (D ^ 2 * b / R ^ 2 * I) + 11000 * (D ^ 2 * t / (p * R ^ 4) * I) := by ring
  have key : S ≤ 100000 * (R / p * N) + 100000 * (D / R * N) + 100000 * (D / R ^ 2 * N)
      + 100000 * (D ^ 2 * p / R ^ 2 * N) + 100000 * (D * b / p * I)
      + 100000 * (D * t / (p * R ^ 2) * I) + 100000 * (D ^ 2 * b / R ^ 2 * I)
      + 100000 * (D ^ 2 * t / (p * R ^ 4) * I) := by
    rw [eA] at hA
    rw [eB] at hB hC
    linarith
  calc M⁻¹ * S
      ≤ M⁻¹ * (100000 * (R / p * N) + 100000 * (D / R * N) + 100000 * (D / R ^ 2 * N)
      + 100000 * (D ^ 2 * p / R ^ 2 * N) + 100000 * (D * b / p * I)
      + 100000 * (D * t / (p * R ^ 2) * I) + 100000 * (D ^ 2 * b / R ^ 2 * I)
      + 100000 * (D ^ 2 * t / (p * R ^ 4) * I)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hM.le)
    _ = _ := by ring

/-! ### Operator bounds -/

private lemma jNormSq_triAvg_le (hR : 0 < R) (T : Tri G) (f : JVec (negDist G q).Supp A) :
    jNormSq (triAvg G q R T * f) ≤ jNormSq f :=
  FinDist.jNormSq_resolvent_mul_le hR (hT_nonneg G T) f

private lemma infNormSq_triAvg_le (hR : 0 < R) (T : Tri G) (f : JVec (negDist G q).Supp A) :
    (negDist G q).infNormSq (triAvg G q R T * f) ≤ (negDist G q).infNormSq f :=
  FinDist.infNormSq_resolvent_mul_le hR (hT_nonneg G T) f

private lemma jNormSq_recordComm_le (e : Coord G) (f : JVec (negDist G q).Supp A) :
    jNormSq ((negDist G q).recordComm e * f) ≤ 4 * q.p * jNormSq f :=
  jNormSq_mul_le_smul ((negCB G q).recordComm_sq_le e) f

private lemma infNormSq_recordComm_le (e : Coord G) (f : JVec (negDist G q).Supp A) :
    (negDist G q).infNormSq ((negDist G q).recordComm e * f)
      ≤ 4 * (negDist G q).infNormSq f :=
  (negCB G q).infNormSq_recordComm_mul_le e f

private lemma jNormSq_condDiff_recordComm_le {i e : Coord G} (hie : i ≠ e)
    (f : JVec (negDist G q).Supp A) :
    jNormSq (((negDist G q).condDiff i * (negDist G q).recordComm e
        - (negDist G q).recordComm e * (negDist G q).condDiff i) * f)
      ≤ 4 * q.p ^ 2 * jNormSq f :=
  jNormSq_mul_le_smul ((negCB G q).condDiff_comm_recordComm_sq_le hie) f

private lemma jNormSq_phase_triAvg_le (hR : 0 < R) (T : Tri G) (e : Coord G)
    (f : JVec (negDist G q).Supp A) :
    jNormSq ((readPhase (fun x : (negDist G q).Supp => x.1) e * triAvg G q R T
        - triAvg G q R T * readPhase (fun x : (negDist G q).Supp => x.1) e) * f)
      ≤ 4 * hT G T e ^ 2 * q.p / R ^ 2 * jNormSq f :=
  jNormSq_mul_le_smul ((negCB G q).phaseOp_comm_resolvent_sq_le hR (hT_nonneg G T) e) f

/-! ### Weights of the queried edge -/

private lemma hT_le_one_of_mem_triAt {e : Coord G} {u v : V} (he : (e.1 : Sym2 V) = s(u, v))
    {T : Tri G} (hTm : T ∈ triAt G u v) : hT G T e ≤ 1 := by
  have hv := (Finset.mem_filter.mp hTm).2.2
  have hsub : (T.1.filter fun w => w ∈ (e.1 : Sym2 V)) ⊆ {u} := by
    intro w hw
    rw [Finset.mem_filter, he, Sym2.mem_iff] at hw
    rw [Finset.mem_singleton]
    rcases hw with ⟨hw, rfl | rfl⟩
    · rfl
    · exact absurd hw hv
  unfold hT
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_singleton u).le

private lemma hT_eq_zero_of_not_mem {e : Coord G} {u v : V} (he : (e.1 : Sym2 V) = s(u, v))
    {T : Tri G} (hu : u ∉ T.1) (hv : v ∉ T.1) : hT G T e = 0 := by
  unfold hT
  rw [Finset.filter_eq_empty_iff.mpr ?_, Finset.card_empty, Nat.cast_zero]
  intro w hw hwe
  rw [he, Sym2.mem_iff] at hwe
  rcases hwe with rfl | rfl
  exacts [hu hw, hv hw]

private lemma not_mem_triEdges_of_mem_triAt {e : Coord G} {u v : V}
    (he : (e.1 : Sym2 V) = s(u, v)) {T : Tri G} (hTm : T ∈ triAt G u v) :
    e ∉ triEdges G T := fun h =>
  (Finset.mem_filter.mp hTm).2.2
    ((Finset.mem_filter.mp h).2 v (by rw [he]; exact Sym2.mem_mk_right u v))

private lemma mem_triEdges_of_mem {e : Coord G} {u v : V} (he : (e.1 : Sym2 V) = s(u, v))
    {T : Tri G} (hu : u ∈ T.1) (hv : v ∈ T.1) : e ∈ triEdges G T :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
    rw [he, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> assumption⟩

/-! ### One candidate -/

/-- One candidate of `A_e`: `‖g_T‖² ≤ (144/p) ∑_{i∈T∖e} ‖DᵢF_Tf‖² + (4608/R²)‖f‖²`. -/
private lemma g_A_le (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) (hR : 1 ≤ R) (T : Tri G)
    {e : Coord G} (he : e ∈ triEdges G T) (f : JVec (negDist G q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist G q T).Supp => y.1)
        (fun x : (negDist G q).Supp => x.1) (fourMap G q T * triAvg G q R T) e * f)
      ≤ 144 / q.p * ∑ i ∈ (triEdges G T).erase e,
          jNormSq ((negDist G q).condDiff i * (triAvg G q R T * f))
        + 4608 / R ^ 2 * jNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  rw [phaseComm_fourMap_triAvg, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  refine (jNormSq_add_le_two_qb _ _).trans ?_
  have ha := jNormSq_phaseComm_fourMap_mul_le G q T he (triAvg G q R T * f)
  have hc := jNormSq_fourMap_mul_le_div G q T
    ((readPhase (fun x : (negDist G q).Supp => x.1) e * triAvg G q R T
      - triAvg G q R T * readPhase (fun x : (negDist G q).Supp => x.1) e) * f)
  have hk := jNormSq_phase_triAvg_le G q hR0 T e f
  exact scalar_A_term q.pos hR0 (rT_le G q T h2) (hT_nonneg G T e)
    (hT_le_two G T e) (Finset.sum_nonneg fun i _ => jNormSq_nonneg _) (jNormSq_nonneg f)
    (jNormSq_nonneg _) ha hc hk

/-- For `T ∈ B_{u,v}` and `i ∈ T`: `‖Dᵢ q_T‖² ≤ (32p/R²)‖DᵢF_Tf‖² + (36p²/R²)‖f‖²
+ (16τ²/R⁴)‖f‖∞²`. -/
private lemma jNormSq_condDiff_q_le (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b) (hR : 1 ≤ R)
    (T : Tri G) {e i : Coord G} (hie : i ≠ e) (hh : hT G T e ≤ 1)
    (f : JVec (negDist G q).Supp A) :
    jNormSq ((negDist G q).condDiff i
        * ((readPhase (fun x : (negDist G q).Supp => x.1) e * triAvg G q R T
          - triAvg G q R T * readPhase (fun x : (negDist G q).Supp => x.1) e) * f))
      ≤ 32 * q.p / R ^ 2 * jNormSq ((negDist G q).condDiff i * (triAvg G q R T * f))
        + 36 * q.p ^ 2 / R ^ 2 * jNormSq f
        + 16 * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / R ^ 4
          * (negDist G q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist G q).probOf_nonneg _).trans hb
  have hp := q.pos
  rw [triAvg_phase_comm G q hR0 T e, Matrix.smul_mul, Matrix.mul_smul, jNormSq_smul_qb,
    Complex.normSq_ofReal, Matrix.mul_assoc, Matrix.mul_assoc]
  have hsplit : (negDist G q).condDiff i * ((negDist G q).recordComm e * (triAvg G q R T * f))
      = (negDist G q).recordComm e * ((negDist G q).condDiff i * (triAvg G q R T * f))
        + ((negDist G q).condDiff i * (negDist G q).recordComm e
          - (negDist G q).recordComm e * (negDist G q).condDiff i) * (triAvg G q R T * f) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  have hmove := lemma_5_4_move G q h1 h2 hb T i hR
    ((negDist G q).recordComm e * (triAvg G q R T * f))
  have hZ := jNormSq_triAvg_le G q hR0 T
    ((negDist G q).condDiff i * ((negDist G q).recordComm e * (triAvg G q R T * f)))
  have hW : jNormSq ((negDist G q).condDiff i
        * ((negDist G q).recordComm e * (triAvg G q R T * f)))
      ≤ 2 * (4 * q.p * jNormSq ((negDist G q).condDiff i * (triAvg G q R T * f)))
        + 2 * (4 * q.p ^ 2 * jNormSq (triAvg G q R T * f)) := by
    rw [hsplit]
    refine (jNormSq_add_le_two_qb _ _).trans ?_
    have h3 := jNormSq_recordComm_le G q e ((negDist G q).condDiff i * (triAvg G q R T * f))
    have h4 := jNormSq_condDiff_recordComm_le G q hie (triAvg G q R T * f)
    linarith
  have hH := jNormSq_recordComm_le G q e (triAvg G q R T * f)
  have hHi := infNormSq_recordComm_le G q e (triAvg G q R T * f)
  have hM := jNormSq_triAvg_le G q hR0 T f
  have hMi := infNormSq_triAvg_le G q hR0 T f
  exact scalar_Di hp hR (hT_nonneg G T e) hh
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) hb0)
    (jNormSq_nonneg f)
    ((negDist G q).infNormSq_nonneg f) (jNormSq_nonneg _) hmove hZ hW hH hHi hM hMi

/-- One candidate of `B_{u,v}`: `‖g_T‖² ≤ (4032p/R²)‖f‖² + (1152/R²) ∑_{i∈T} ‖DᵢF_Tf‖²
+ (1728τ²/(pR⁴))‖f‖∞²`. -/
private lemma g_B_le (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b) (hR : 1 ≤ R)
    {e : Coord G} {u v : V} (he : (e.1 : Sym2 V) = s(u, v)) {T : Tri G}
    (hTm : T ∈ triAt G u v) (f : JVec (negDist G q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist G q T).Supp => y.1)
        (fun x : (negDist G q).Supp => x.1) (fourMap G q T * triAvg G q R T) e * f)
      ≤ 4032 * q.p / R ^ 2 * jNormSq f
        + 1152 / R ^ 2 * ∑ i ∈ triEdges G T,
            jNormSq ((negDist G q).condDiff i * (triAvg G q R T * f))
        + 1728 * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / (q.p * R ^ 4)
          * (negDist G q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist G q).probOf_nonneg _).trans hb
  have hp := q.pos
  have heT := not_mem_triEdges_of_mem_triAt G he hTm
  have hh := hT_le_one_of_mem_triAt G he hTm
  rw [phaseComm_fourMap_triAvg, phaseComm_fourMap_of_not_mem G q T heT, Matrix.zero_mul,
    zero_add, Matrix.mul_assoc]
  have h510 := jNormSq_fourMap_mul_le G q T
    ((readPhase (fun x : (negDist G q).Supp => x.1) e * triAvg G q R T
      - triAvg G q R T * readPhase (fun x : (negDist G q).Supp => x.1) e) * f)
  have hq := jNormSq_phase_triAvg_le G q hR0 T e f
  have hDi := Finset.sum_le_sum fun i (hi : i ∈ triEdges G T) =>
    jNormSq_condDiff_q_le G q h1 h2 hb hR T (ne_of_mem_of_not_mem hi heT) hh f
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_triEdges,
    nsmul_eq_mul, Nat.cast_ofNat] at hDi
  exact scalar_B_term hp hR0 (rT_pos G q T) (rT_le G q T h2) (hT_nonneg G T e) hh
    (jNormSq_nonneg f) ((negDist G q).infNormSq_nonneg f)
    (Finset.sum_nonneg fun i _ => jNormSq_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) hb0)
    h510 hq hDi

/-- **(5.31)**: the candidates containing the queried edge.
`∑_{T∈A_e} ‖g_T‖² ≤ (4000R/p + 300Δ/R + 5000Δ/R²)‖f‖² + (1200Δb/p + 1200Δτ²/(pR²))‖f‖∞²`. -/
theorem sum_A_le (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b) (hR : 1 ≤ R)
    (e : Coord G) (f : JVec (negDist G q).Supp A) :
    ∑ T ∈ triThrough G e,
        jNormSq (phaseComm (fun y : (posDist G q T).Supp => y.1)
          (fun x : (negDist G q).Supp => x.1) (fourMap G q T * triAvg G q R T) e * f)
      ≤ (4000 * R / q.p + 300 * G.maxDegree / R + 5000 * G.maxDegree / R ^ 2) * jNormSq f
        + (1200 * G.maxDegree * b / q.p
            + 1200 * G.maxDegree * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / (q.p * R ^ 2))
          * (negDist G q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist G q).probOf_nonneg _).trans hb
  refine (Finset.sum_le_sum fun T hTm =>
    g_A_le G q h2 hR T (Finset.mem_filter.mp hTm).2 f).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hS := lemma_5_5_through G q h1 h2 hb e hR f
  have hc : ((triThrough G e).card : ℝ) ≤ G.maxDegree := by
    exact_mod_cast card_triThrough_le G e
  exact scalar_A_sum q.pos hR0 (Nat.cast_nonneg _) hb0 (jNormSq_nonneg f)
    ((negDist G q).infNormSq_nonneg f) hc hS

/-- **(5.36)**: the candidates through exactly the endpoint `u` of the queried edge `e = uv`.
`∑_{T∈B_{u,v}} ‖g_T‖² ≤ (28000Δ/R + 5000Δ²p/R²)‖f‖²`
`+ (10000Δ²b/R² + 11000Δ²τ²/(pR⁴))‖f‖∞²`. -/
theorem sum_B_le (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b) (hR : 1 ≤ R)
    (e : Coord G) {u v : V} (he : (e.1 : Sym2 V) = s(u, v)) (f : JVec (negDist G q).Supp A) :
    ∑ T ∈ triAt G u v,
        jNormSq (phaseComm (fun y : (posDist G q T).Supp => y.1)
          (fun x : (negDist G q).Supp => x.1) (fourMap G q T * triAvg G q R T) e * f)
      ≤ (28000 * G.maxDegree / R + 5000 * (G.maxDegree : ℝ) ^ 2 * q.p / R ^ 2) * jNormSq f
        + (10000 * (G.maxDegree : ℝ) ^ 2 * b / R ^ 2
            + 11000 * (G.maxDegree : ℝ) ^ 2 * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b)
              / (q.p * R ^ 4))
          * (negDist G q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist G q).probOf_nonneg _).trans hb
  refine (Finset.sum_le_sum fun T hTm => g_B_le G q h1 h2 hb hR he hTm f).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    ← Finset.mul_sum, nsmul_eq_mul, nsmul_eq_mul]
  have hX := lemma_5_5_at G q h1 h2 hb u v hR f
  have hc : ((triAt G u v).card : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 / 2 := by
    have hsub : triAt G u v ⊆ Finset.univ.filter fun T : Tri G => u ∈ T.1 := fun T hTm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hTm).2.1⟩
    refine le_trans ?_ (card_tri_vertex_le G u)
    exact_mod_cast Finset.card_le_card hsub
  exact scalar_B_sum q.pos (by linarith [q.le_half]) hR (Nat.cast_nonneg _) hb0
    (jNormSq_nonneg f) ((negDist G q).infNormSq_nonneg f) hc hX

/-- **Lemma 5.6 (one queried edge).**  Assume `Δp ≥ 1`, `100Δp² ≤ 1`, `μ₋(d* > d₀) ≤ b` and
`R ≥ 1`.  On every finite workspace `W`, the comparison map `Υ` satisfies (4.1) with the
coefficients `αₑ = alphaQ G q R` and `βₑ = betaQ G q R b` for every queried coordinate `e`:
`‖(Q⁺ₑΥ − ΥQ⁻ₑ) f‖² ≤ α‖f‖² + β‖f‖∞²`. -/
theorem lemma_5_6 [Nonempty (Tri G)] (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b) (hR : 1 ≤ R)
    (W : Type) [Fintype W] [DecidableEq W] :
    CompBound (negDist G q) (fun ty : (posMix G q).Supp => ty.1.2) (fun x => x)
      (upsilon G q R) (fun _ => alphaQ G q R) (fun _ => betaQ G q R b) W := by
  intro e f
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist G q).probOf_nonneg _).trans hb
  obtain ⟨u, v, he⟩ : ∃ u v, (e.1 : Sym2 V) = s(u, v) :=
    Sym2.ind (f := fun z => ∃ u v, z = s(u, v)) (fun a b => ⟨a, b, rfl⟩) e.1
  have hsplit := sum_le_three (fun T : Tri G => jNormSq (phaseComm
      (fun y : (posDist G q T).Supp => y.1) (fun x : (negDist G q).Supp => x.1)
      (fourMap G q T * triAvg G q R T) e * f))
    (fun T => jNormSq_nonneg _) (triThrough G e) (triAt G u v) (triAt G v u)
    fun T h₁ h₂ h₃ => by
      have hA : e ∉ triEdges G T := fun h => h₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hu : u ∉ T.1 := fun hu => by
        by_cases hv : v ∈ T.1
        · exact hA (mem_triEdges_of_mem G he hu hv)
        · exact h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩)
      have hv : v ∉ T.1 := fun hv => h₃ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu⟩)
      rw [phaseComm_fourMap_triAvg_eq_zero G q hR0 T e (hT_eq_zero_of_not_mem G he hu hv),
        Matrix.zero_mul, jNormSq_zero_qb]
  have hA := sum_A_le G q h1 h2 hb hR e f
  have hB := sum_B_le G q h1 h2 hb hR e he f
  have hC := sum_B_le G q h1 h2 hb hR e (he.trans Sym2.eq_swap) f
  refine (jNormSq_phaseComm_upsilon G q R e f).trans_le ?_
  change _ ≤ alphaQ G q R * jNormSq f + betaQ G q R b * (negDist G q).infNormSq f
  unfold alphaQ betaQ
  exact scalar_final (Nat.cast_pos.mpr Fintype.card_pos) q.pos hR0 (Nat.cast_nonneg _) hb0
    (jNormSq_nonneg f) ((negDist G q).infNormSq_nonneg f) hsplit hA hB hC

end QuantumQueryProblems.Triangle.Lower
