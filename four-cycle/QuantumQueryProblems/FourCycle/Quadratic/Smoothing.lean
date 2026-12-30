import QuantumQueryProblems.FourCycle.Quadratic.Families
import QuantumQueryProblems.FourCycle.Quadratic.RectHypotheses
import QuantumQueryProblems.FourCycle.Quadratic.Resolvents

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The smoothed state ([Ta, Lemma 15, Proposition 16], Route R)

[Ta] is The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle Detection*
(29 December 2026). This is milestone Q5 of `four-cycle/LOWER_BOUND_13_12_PLAN.md`. Under
Route R (Decision D1) the heat operator `S_C(T) = e^{−T H_C}` of [Ta] is replaced by the
four-star average `F_C = (I + H_C/R)⁻¹` (`rectAvg n q R C`), the resolvent at `t = 1/R`; Ta's
`0 < t ≤ 1` is `R ≥ 1`, and Ta's final time `T = n^{−1/4}` is `R = n^{1/4}` (milestone Q8).

**Notation.** `μ = negCB n q`, `Dᵢ = (negDist n q).condDiff i`, `H_C = ∑ₖ h_C(k) Dₖ`,
`E_{H_C}(g) = energy (negDist n q) (hC C) g = Re⟨g, H_C g⟩`, `N = ‖f‖²`, `I = ‖f‖∞²`. For an
admissible family `𝒥` (`AdmFamily`, [Ta, Definition 14]: first slots in the star `B_u`, second
slots paired with `i` in `B_{v(i)}`, and `(C, i, j) ↦ (i, j)` injective) and vectors `y_C`
indexed by rectangles, the sums of [Ta, §7.1] over the arrays `D₀y`, `D₁y`, `D₂y` are
* `P₀(y)² = ∑_𝒥 ‖y_C‖²` (`famNormSq`), `P₁(y)² = ∑_𝒥 (‖Dᵢ y_C‖² + ‖Dⱼ y_C‖²)` (`famDiffSq`),
  `P₂(y)² = ∑_𝒥 ‖Dⱼ Dᵢ y_C‖²` (`famMixSq`, with `Dᵢ` applied first);
* `E₀(y) = ∑_𝒥 E_{H_C}(y_C)` (`famEnergy`) and
  `E₁(y) = ∑_𝒥 (E_{H_C}(Dᵢ y_C) + E_{H_C}(Dⱼ y_C))` (`famDiffEnergy`).

A rectangle occurring in several triples is counted once per triple, as in [Ta].

**Hypotheses.** The density hypotheses of the existing modules, `np ≥ 1` and `1000 n² p³ ≤ 1`
(so `n ≥ 2`); `b` bounds `μ(max_w deg_x(w) > D)` with `D = dThr n q`; and, where used,
`1 ≤ R ≤ n`, `R² ≥ 12` and `(np)² ≤ R³` (which gives `np ≤ R²`). The last two reduce the raw
bounds to the powers of [Ta]; `R ≤ n` keeps the exceptional terms polynomial in `n`. Ta's
remainders `ρ²‖f‖∞²` and `ξ` are explicit terms `c n⁴ b X`, where `X` bounds `‖z_C‖∞²` for every
rectangle (`X = I` for the smoothed state). There is no normalization (28).

## Main results

* **Partial sums of stars.** `vertWeight V` (`#{w ∈ V : k ∈ B_w}`, so that
  `varOp (vertWeight V) = ∑_{w ∈ V} L_w`, `varOp_vertWeight`; for `V = V(C)` it is `h_C`),
  `vertAvg n q R V = F_L` its resolvent, `vertAvg_le_starAvg` (`F_L ⪯ F_w` for `w ∈ V`) and
  `interactionBound_vertWeight` (the hypotheses `InteractionBound` of `Quadratic.SecondOrder`
  for every `V` with `|V| ≤ 4`, with the constants of `interactionBound_hC`).
* **The summed moving rule**, for inputs `z_C` that may depend on the rectangle, `y_C = F_C z_C`
  and `B₁ = ∑_𝒥 (⟨Dᵢz_C, F_C Dᵢz_C⟩ + ⟨Dⱼz_C, F_C Dⱼz_C⟩)`, `B₂ = ∑_𝒥 ‖F_C DⱼDᵢ z_C‖²`:
  `famNormSq_rectAvg_le` (`P₀(y)² ≤ P₀(z)²`), `famEnergy_rectAvg_le` (`E₀(y) ≤ (R/4) P₀(z)²`),
  `famDiffSq_rectAvg_le` (`P₁(y)² ≤ 4B₁ + (2p/R) P₀(z)² + 512 n⁴ b X`),
  `famDiffEnergy_rectAvg_le`
  (`E₁(y) ≤ 2R B₁ + (1/(2R)) (P₁(y)²/4 + 2p E₀(y)) + 64 n⁴ b X`) and `famMixSq_rectAvg_le`
  (`P₂(y)² ≤ 4B₂ + (4/R²)(3p E₁(y) + 9p P₁(y)² + 36p² E₀(y) + 140p² P₀(z)²) + 60000 n⁴ b X`,
  for `R² ≥ 12`). These sum the per-vector estimates `rectAvg_move` (Lower) and, of
  `Quadratic.Resolvents`, (21), the first-difference energy and moving two differences. The rule
  is used here with `z_C = f`, and in Q6 with the inputs `Kₑ F_C f`.
* **[Ta, (27)]** `sum_re_jInner_rectAvg_condDiff_le`:
  `∑_𝒥 (⟨Dᵢf, F_C Dᵢf⟩ + ⟨Dⱼf, F_C Dⱼf⟩) ≤ 6nR N + 2n² b I`, and in Ta's form
  `sum_jNormSq_rectAvg_condDiff_le`: `∑_𝒥 (‖F_C Dᵢf‖² + ‖F_C Dⱼf‖²) ≤ 6nR N + 2n² b I`.
* **[Ta, (26)]** `sum_jNormSq_rectAvg_condDiff_condDiff_le`:
  `∑_𝒥 ‖F_C DⱼDᵢ f‖² ≤ 45 R² N + 11000 n⁴ b I`.
* **[Ta, Proposition 16] at `t = T`**, for the smoothed state `h_C = F_C f`:
  `famNormSq_smoothed_le` (`P₀(h)² ≤ n² N`, the mass bound of [Ta, (37)]);
  `famEnergy_smoothed_le` (`E₀(h) ≤ (R/4) n² N`); `famDiffSq_smoothed_le`
  (`P₁(h)² ≤ 26 nR N + 520 n⁴ b I`, [Ta, (35)]); `famDiffEnergy_smoothed_le`
  (`E₁(h) ≤ 16 nR² N + 200 n⁴ b I`); `famMixSq_smoothed_le`
  (`P₂(h)² ≤ 2000 R² N + 120000 n⁴ b I`, [Ta, (36)]). The two energy bounds hold at the final
  time: they replace the time-integrated estimates of [Ta], `∫₀ᵗ E₀(h) ds ≤ n²/2` in (37) and the
  bound (38) on `∫₀ᵀ √(p E₁(h)) dt`. At `R = n^{1/4}` the main terms of the bounds on `P₁(h)²`
  and `P₂(h)²` are `O(n^{5/4})` and `O(n^{1/2})` times `N`, as in (35) and (36) at `T`, and that
  of `E₁(h)` is `O(n^{3/2})` times `N`; the exceptional terms `c n⁴ b I` stay separate.

## Proofs

(27): `F_C ⪯ F_u` and `F_C ⪯ F_{v(i)}` (`rectAvg_le_starAvg`; `u`, `v(i)` are vertices of `C`),
then the star estimate `starAvg_block` once over `B_u` for the first slots (each occurs at most
`n` times, `AdmFamily.sum_fst_le`) and once over `B_{v(i)}` for the second slots of each first
slot (`AdmFamily.sum_le_sum_star`). (26), [Ta, proof of Lemma 15]: for the first slot `i` let
`L` be the sum of the stars of the distinct vertices in `{u, v(i)}` (`vertWeight {u, v(i)}`), a
partial sum of every `H_C` with that first slot. Lemma 13′ (`jNormSq_resolvent_le_partial`)
gives `‖F_C DⱼDᵢf‖² ≤ 5‖F_L DⱼDᵢf‖² + …`; (22) for `L`, whose weights are at least one on
`B_{v(i)}`, gives `∑_{j ∈ B_{v(i)}} ‖F_L Dⱼ(Dᵢf)‖² ≤ 3 E_L(F_L Dᵢf) + …`; then
`E_L(F_L g) ≤ R⟨g, F_L g⟩ ≤ R⟨g, F_u g⟩` ((21), `F_L ⪯ F_u`) and `starAvg_block` over `B_u`.
Proposition 16′ is the moving rule at `z_C = f` with `P₀(f)² ≤ n² N`, (27) and (26); the
conditions `np ≤ R²` and `(np)² ≤ R³` bound `p n²/R ≤ nR`, `pn ≤ R²`, `p²n²/R ≤ R²`.
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A] {R b : ℝ}

/-! ## Partial sums of stars -/

section PartialStars

/-- **The weights of a partial sum of stars** `L_V = ∑_{w ∈ V} L_w` (`varOp_vertWeight`):
`vertWeight V k = #{w ∈ V : k ∈ B_w}`, the number of endpoints of the slot `k` in `V`. For the
four vertices of a rectangle it is `h_C` (`hC_eq_vertWeight`). -/
noncomputable def vertWeight (V : Finset (Vert n)) (k : Fin n × Fin n) : ℝ :=
  #(V.filter fun w => k ∈ star w)

/-- `h_C` is the weight of the four stars of `C`. -/
theorem hC_eq_vertWeight (C : Rect (Fin n) (Fin n)) : hC C = vertWeight (rectVerts C) := rfl

theorem vertWeight_nonneg (V : Finset (Vert n)) (k : Fin n × Fin n) : 0 ≤ vertWeight V k :=
  Nat.cast_nonneg _

/-- A slot has at most two endpoints in `V`. -/
theorem vertWeight_le_two (V : Finset (Vert n)) (k : Fin n × Fin n) : vertWeight V k ≤ 2 := by
  have h : V.filter (fun w => k ∈ star w) ⊆ {.inl k.1, .inr k.2} := by
    intro w hw
    rw [mem_filter] at hw
    rcases w with a | c
    · rw [mem_star_inl] at hw
      rw [hw.2]
      exact mem_insert_self _ _
    · rw [mem_star_inr] at hw
      rw [hw.2]
      exact mem_insert_of_mem (mem_singleton_self _)
  unfold vertWeight
  exact_mod_cast (card_le_card h).trans card_le_two

theorem vertWeight_mono {V V' : Finset (Vert n)} (h : V ⊆ V') (k : Fin n × Fin n) :
    vertWeight V k ≤ vertWeight V' k := by
  unfold vertWeight
  exact_mod_cast card_le_card (filter_subset_filter _ h)

/-- A slot of the star of a vertex of `V` has weight at least one. -/
theorem one_le_vertWeight {V : Finset (Vert n)} {w : Vert n} (hw : w ∈ V)
    {k : Fin n × Fin n} (hk : k ∈ star w) : 1 ≤ vertWeight V k := by
  unfold vertWeight
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hk⟩⟩)

/-- `∑ₖ vertWeight V k = |V| n`: each star has `n` slots. -/
theorem sum_vertWeight (V : Finset (Vert n)) : ∑ k, vertWeight V k = #V * n := by
  have h : ∀ k, vertWeight V k = ∑ w ∈ V, if k ∈ star w then (1 : ℝ) else 0 := fun k => by
    rw [vertWeight, sum_boole]
  simp_rw [h]
  rw [sum_comm]
  have h2 : ∀ w : Vert n, ∑ k : Fin n × Fin n, (if k ∈ star w then (1 : ℝ) else 0) = n :=
    fun w => by rw [sum_boole, filter_mem_eq_inter, univ_inter, card_star]
  simp_rw [h2]
  rw [sum_const, nsmul_eq_mul]

variable (n q) in
/-- **The resolvent of a partial sum of stars**, `F_L = (I + L_V/R)⁻¹` for
`L_V = ∑_{w ∈ V} L_w`. -/
noncomputable def vertAvg (R : ℝ) (V : Finset (Vert n)) :
    Matrix (negDist n q).Supp (negDist n q).Supp ℂ :=
  resolvent R ((negDist n q).varOp (vertWeight V))

/-- `L_V = ∑_{w ∈ V} L_w`. -/
theorem varOp_vertWeight (V : Finset (Vert n)) :
    (negDist n q).varOp (vertWeight V) = ∑ w ∈ V, starOp n q w := by
  have h : ∀ w, starOp n q w = ∑ k, if k ∈ star w then (negDist n q).condDiff k else 0 :=
    fun w => by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rfl
  simp_rw [h]
  rw [sum_comm]
  unfold FinDist.varOp
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, vertWeight, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]

private lemma starOp_nonneg' (w : Vert n) : 0 ≤ starOp n q w :=
  (negCB n q).blockOp_nonneg (star w)

/-- `F_L ⪯ F_w` for every vertex `w ∈ V`, since `L_V ⪰ L_w`. -/
theorem vertAvg_le_starAvg (hR : 0 < R) {V : Finset (Vert n)} {w : Vert n} (hw : w ∈ V) :
    vertAvg n q R V ≤ starAvg n q R w := by
  unfold vertAvg starAvg
  refine resolvent_le_resolvent hR (Matrix.nonneg_iff_posSemidef.mp (starOp_nonneg' w)) ?_
  rw [varOp_vertWeight, ← add_sum_erase _ _ hw]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => starOp_nonneg' v)

/-- **The hypotheses of [Ta, §5] for a partial sum of stars.** If `np ≥ 1`, `1000 n² p³ ≤ 1` and
`μ(max_w deg_x(w) > D) ≤ b`, then for every set `V` of at most four vertices the weights
`vertWeight V` satisfy `InteractionBound` with the constants of `interactionBound_hC`:
`wmax = 4n`, the event "every degree is at most `D`", the bound `b` and `d = 6D²`. -/
theorem interactionBound_vertWeight (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) {V : Finset (Vert n)}
    (hV : #V ≤ 4) :
    InteractionBound (negCB n q) (vertWeight V) (4 * n) (fun x => maxDegIn x ≤ dThr n q) b
      (6 * (dThr n q : ℝ) ^ 2) where
  weight_nonneg := vertWeight_nonneg V
  sum_weight_le := by
    rw [sum_vertWeight]
    have h4 : (#V : ℝ) ≤ 4 := by exact_mod_cast hV
    exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg n)
  prob_le := by
    rw [FinDist.prob_filter_eq_probOf _ (fun x => ¬ maxDegIn x ≤ dThr n q)]
    refine le_of_eq_of_le ?_ hb
    unfold FinDist.probOf
    simp only [not_le]
    rfl
  interact_le i x hx := by
    calc ∑ j ∈ univ.erase i, vertWeight V j * (if (negCB n q).Interact i j x.1 then 1 else 0)
        ≤ ∑ j ∈ univ.erase i, 2 * (if (negCB n q).Interact i j x.1 then (1 : ℝ) else 0) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (vertWeight_le_two V j)
            (by split_ifs <;> norm_num)
      _ = 2 * (#((univ.erase i).filter fun j => (negCB n q).Interact i j x.1) : ℝ) := by
          rw [← mul_sum, sum_boole]
      _ ≤ 2 * ((3 * dThr n q ^ 2 : ℕ) : ℝ) := by
          gcongr
          exact_mod_cast card_interact_le q hx i
      _ = 6 * (dThr n q : ℝ) ^ 2 := by
          push_cast
          ring
  d_nonneg := by positivity
  d_le := six_mul_dThr_sq_le h1 h2
  p_mul_d_le := by
    have := six_mul_p_mul_dThr_sq_le h1 h2
    change q.p * (6 * (dThr n q : ℝ) ^ 2) ≤ 2 / 5
    linarith

end PartialStars

/-! ## Sums over an admissible family -/

section FamilySums

variable (q)

/-- **`P₀(y)²`** ([Ta, §7.1]): `∑_{(C, i, j) ∈ 𝒥} ‖y_C‖²`, for vectors `y_C` indexed by
rectangles. A rectangle occurring in several triples is counted once per triple. -/
noncomputable def famNormSq (J : AdmFamily n)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) : ℝ :=
  ∑ t ∈ J.triples, jNormSq (y t.1)

/-- **`P₁(y)²`**: `∑_𝒥 (‖Dᵢ y_C‖² + ‖Dⱼ y_C‖²)`. -/
noncomputable def famDiffSq (J : AdmFamily n)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) : ℝ :=
  ∑ t ∈ J.triples, (jNormSq ((negDist n q).condDiff t.2.1 * y t.1)
    + jNormSq ((negDist n q).condDiff t.2.2 * y t.1))

/-- **`P₂(y)²`**: `∑_𝒥 ‖Dⱼ Dᵢ y_C‖²`, with `Dᵢ` applied first. -/
noncomputable def famMixSq (J : AdmFamily n)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) : ℝ :=
  ∑ t ∈ J.triples,
    jNormSq ((negDist n q).condDiff t.2.2 * ((negDist n q).condDiff t.2.1 * y t.1))

/-- **`E₀(y)`**: `∑_𝒥 E_{H_C}(y_C)`, where `E_{H_C}(g) = ∑ₖ h_C(k) ‖Dₖ g‖² = Re⟨g, H_C g⟩`. -/
noncomputable def famEnergy (J : AdmFamily n)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) : ℝ :=
  ∑ t ∈ J.triples, energy (negDist n q) (hC t.1) (y t.1)

/-- **`E₁(y)`**: `∑_𝒥 (E_{H_C}(Dᵢ y_C) + E_{H_C}(Dⱼ y_C))`. -/
noncomputable def famDiffEnergy (J : AdmFamily n)
    (y : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) : ℝ :=
  ∑ t ∈ J.triples, (energy (negDist n q) (hC t.1) ((negDist n q).condDiff t.2.1 * y t.1)
    + energy (negDist n q) (hC t.1) ((negDist n q).condDiff t.2.2 * y t.1))

end FamilySums

/-! ## Helpers -/

section Helpers

/-- `n ≥ 2` when `np ≥ 1`, since `p ≤ 1/2`. -/
private lemma two_le_cast (h1 : 1 ≤ (n : ℝ) * q.p) : (2 : ℝ) ≤ n := by
  have := q.le_half
  have := q.pos
  nlinarith

/-- A bound on the infinity norms of the inputs is nonnegative: rectangles exist for `n ≥ 2`. -/
private lemma nonneg_of_bound (h1 : 1 ≤ (n : ℝ) * q.p)
    {z : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A} {X : ℝ}
    (hX : ∀ C, (negDist n q).infNormSq (z C) ≤ X) : 0 ≤ X := by
  have hn : 2 ≤ n := by exact_mod_cast two_le_cast h1
  have : Nonempty (Rect (Fin n) (Fin n)) := by
    refine Fintype.card_pos_iff.mp ?_
    rw [card_rect_fin]
    exact pow_pos (Nat.choose_pos hn) 2
  obtain ⟨C⟩ := this
  exact ((negDist n q).infNormSq_nonneg _).trans (hX C)

/-- Summing a per-triple bound with a constant term, by `|𝒥| ≤ n²`. -/
private lemma sum_le_sum_add {J : AdmFamily n} {a c : Triple n → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ t ∈ J.triples, a t ≤ c t + e) :
    ∑ t ∈ J.triples, a t ≤ ∑ t ∈ J.triples, c t + n ^ 2 * e := by
  calc ∑ t ∈ J.triples, a t ≤ ∑ t ∈ J.triples, (c t + e) := sum_le_sum h
    _ = ∑ t ∈ J.triples, c t + #J.triples * e := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ J.triples, c t + n ^ 2 * e := by
        have : (#J.triples : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast J.card_le
        nlinarith

/-- Dropping a denominator `D ≥ 1` and bounding the numerator: `a/D · I ≤ c · Y` for
`0 ≤ a ≤ c` and `0 ≤ I ≤ Y`. -/
private lemma div_mul_le_mul {a c D I Y : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hD : 1 ≤ D)
    (hI : 0 ≤ I) (hIY : I ≤ Y) : a / D * I ≤ c * Y :=
  (mul_le_mul_of_nonneg_right (div_le_self ha hD) hI).trans
    (mul_le_mul hac hIY hI (ha.trans hac))

/-- `P₀(f)² = |𝒥| ‖f‖² ≤ n² ‖f‖²` for the constant input. -/
private lemma famNormSq_const_le (J : AdmFamily n) (f : JVec (negDist n q).Supp A) :
    famNormSq q J (fun _ => f) ≤ n ^ 2 * jNormSq f := by
  simp only [famNormSq, sum_const, nsmul_eq_mul]
  have : (#J.triples : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast J.card_le
  exact mul_le_mul_of_nonneg_right this (jNormSq_nonneg f)

/-- `np ≤ R²` from `(np)² ≤ R³` and `R ≥ 1`. -/
private lemma np_le_sq (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) :
    (n : ℝ) * q.p ≤ R ^ 2 := by
  have h0 : 0 ≤ (n : ℝ) * q.p := mul_nonneg (Nat.cast_nonneg n) q.pos.le
  have h3 : R ^ 3 ≤ (R ^ 2) ^ 2 := by nlinarith
  nlinarith

end Helpers

/-! ## The per-vector estimates for `F_C`

The estimates of `Lower.StarAverages` and `Quadratic.Resolvents` for `H_C`, restated for
`rectAvg n q R C` and `energy (negDist n q) (hC C)`. -/

section Bridge

/-- `‖F_C g‖² ≤ Re⟨g, F_C g⟩`. -/
private lemma jNormSq_rectAvg_le_re (hR : 0 < R) (C : Rect (Fin n) (Fin n))
    (g : JVec (negDist n q).Supp A) :
    jNormSq (rectAvg n q R C * g) ≤ (jInner g (rectAvg n q R C * g)).re :=
  jNormSq_resolvent_mul_le_re_jInner (hC_nonneg C) hR g

/-- The first-difference energy for `F_C`, `energy_condDiff_resolvent_le'`. -/
private lemma energy_condDiff_rectAvg_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 0 < R)
    (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n) (g : JVec (negDist n q).Supp A) :
    energy (negDist n q) (hC C) ((negDist n q).condDiff i * (rectAvg n q R C * g))
      ≤ 2 * R * (jInner ((negDist n q).condDiff i * g)
          (rectAvg n q R C * ((negDist n q).condDiff i * g))).re
        + 1 / (2 * R) * (jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * g)) / 4
          + q.p * energy (negDist n q) (hC C) (rectAvg n q R C * g)
          + 16 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b * (negDist n q).infNormSq g) :=
  energy_condDiff_resolvent_le' (interactionBound_hC h1 h2 hb C) hR i g

/-- Moving two differences through `F_C`, `jNormSq_condDiff_condDiff_resolvent_le`. -/
private lemma mix_rectAvg_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 0 < R)
    (hR12 : 12 ≤ R ^ 2) (C : Rect (Fin n) (Fin n)) {i j : Fin n × Fin n} (hij : i ≠ j)
    (g : JVec (negDist n q).Supp A) :
    jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * (rectAvg n q R C * g)))
      ≤ 4 * jNormSq (rectAvg n q R C * ((negDist n q).condDiff j * ((negDist n q).condDiff i * g)))
        + 4 / R ^ 2 * (3 * q.p * (energy (negDist n q) (hC C)
              ((negDist n q).condDiff i * (rectAvg n q R C * g))
            + energy (negDist n q) (hC C) ((negDist n q).condDiff j * (rectAvg n q R C * g)))
          + 9 * q.p * jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * g))
          + 36 * q.p ^ 2 * energy (negDist n q) (hC C) (rectAvg n q R C * g)
          + 140 * q.p ^ 2 * jNormSq (rectAvg n q R C * g)
          + 2400 * q.p ^ 2 * (4 * (n : ℝ) + 1) ^ 2 * b * (negDist n q).infNormSq g) :=
  jNormSq_condDiff_condDiff_resolvent_le (interactionBound_hC h1 h2 hb C) hij (hC_le_two C j) hR
    hR12 g

/-- Lemma 13′ for `F_C` and a partial sum of its stars. -/
private lemma jNormSq_rectAvg_le_vertAvg (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (C : Rect (Fin n) (Fin n)) {V : Finset (Vert n)} (hV : V ⊆ rectVerts C)
    (v : JVec (negDist n q).Supp A) :
    jNormSq (rectAvg n q R C * v)
      ≤ 5 * jNormSq (vertAvg n q R V * v)
        + 4 * q.p * (4 * (n : ℝ)) ^ 2 * b / R ^ 2 * (negDist n q).infNormSq v :=
  jNormSq_resolvent_le_partial (interactionBound_hC h1 h2 hb C) (vertWeight_nonneg V)
    (fun k => vertWeight_mono hV k) hR v

/-- (22) for a partial sum of stars. -/
private lemma sum_jNormSq_vertAvg_condDiff_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    {V : Finset (Vert n)} (hV : #V ≤ 4) (g : JVec (negDist n q).Supp A) :
    ∑ k, vertWeight V k * jNormSq (vertAvg n q R V * ((negDist n q).condDiff k * g))
      ≤ 3 * energy (negDist n q) (vertWeight V) (vertAvg n q R V * g)
        + 32 * q.p ^ 2 * (4 * (n : ℝ)) ^ 3 * b / R ^ 2 * (negDist n q).infNormSq g :=
  sum_jNormSq_resolvent_condDiff_le (interactionBound_vertWeight h1 h2 hb hV) hR g

/-- (21) for a partial sum of stars: `E_L(F_L g) ≤ R⟨g, F_L g⟩`. -/
private lemma energy_vertAvg_le (hR : 0 < R) (V : Finset (Vert n))
    (g : JVec (negDist n q).Supp A) :
    energy (negDist n q) (vertWeight V) (vertAvg n q R V * g)
      ≤ R * (jInner g (vertAvg n q R V * g)).re :=
  energy_resolvent_le_re_jInner (vertWeight_nonneg V) hR g

end Bridge

/-! ## The summed moving rule -/

section Moving

/-- **The moving rule, order zero**: `P₀(F z)² ≤ P₀(z)²` (contraction). -/
theorem famNormSq_rectAvg_le (hR : 0 < R) (J : AdmFamily n)
    (z : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) :
    famNormSq q J (fun C => rectAvg n q R C * z C) ≤ famNormSq q J z :=
  sum_le_sum fun t _ => jNormSq_rectAvg_mul_le hR t.1 (z t.1)

/-- **The moving rule, energy of order zero**: `E₀(F z) ≤ (R/4) P₀(z)²`
([CGZ, (4.10)], `energy_resolvent_le`). -/
theorem famEnergy_rectAvg_le (hR : 0 < R) (J : AdmFamily n)
    (z : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) :
    famEnergy q J (fun C => rectAvg n q R C * z C) ≤ R / 4 * famNormSq q J z := by
  unfold famEnergy famNormSq
  rw [mul_sum]
  exact sum_le_sum fun t _ => energy_resolvent_le (hC_nonneg t.1) hR (z t.1)

/-- **The moving rule, first differences.** Under the density hypotheses, for `R ≥ 1`, inputs
`z_C` with `‖z_C‖∞² ≤ X` and `y_C = F_C z_C`,
`P₁(y)² ≤ 4 ∑_𝒥 (⟨Dᵢz_C, F_C Dᵢz_C⟩ + ⟨Dⱼz_C, F_C Dⱼz_C⟩) + (2p/R) P₀(z)² + 512 n⁴ b X`,
from (move) (`rectAvg_move`) and `‖F_C g‖² ≤ ⟨g, F_C g⟩`. -/
theorem famDiffSq_rectAvg_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (J : AdmFamily n) (z : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) {X : ℝ}
    (hX : ∀ C, (negDist n q).infNormSq (z C) ≤ X) :
    famDiffSq q J (fun C => rectAvg n q R C * z C)
      ≤ 4 * ∑ t ∈ J.triples, ((jInner ((negDist n q).condDiff t.2.1 * z t.1)
            (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.1 * z t.1))).re
          + (jInner ((negDist n q).condDiff t.2.2 * z t.1)
            (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.2 * z t.1))).re)
        + 2 * q.p / R * famNormSq q J z + 512 * n ^ 4 * b * X := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hX0 : 0 ≤ X := nonneg_of_bound h1 hX
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by nlinarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hK : 0 ≤ (n : ℝ) ^ 2 * b := mul_nonneg (sq_nonneg _) hb0
  -- the exceptional coefficient of `rectAvg_move`, for one slot
  have hexc : ∀ C, 64 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b / R ^ 2 * (negDist n q).infNormSq (z C)
      ≤ 256 * n ^ 2 * b * X := fun C =>
    div_mul_le_mul (by positivity) (by nlinarith) hR2 ((negDist n q).infNormSq_nonneg _) (hX C)
  have key : ∀ t ∈ J.triples,
      jNormSq ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1))
        + jNormSq ((negDist n q).condDiff t.2.2 * (rectAvg n q R t.1 * z t.1))
      ≤ (4 * ((jInner ((negDist n q).condDiff t.2.1 * z t.1)
            (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.1 * z t.1))).re
          + (jInner ((negDist n q).condDiff t.2.2 * z t.1)
            (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.2 * z t.1))).re)
        + 2 * q.p / R * jNormSq (z t.1)) + 512 * n ^ 2 * b * X := by
    intro t _
    have hi := rectAvg_move h1 h2 hb t.1 t.2.1 hR (z t.1)
    have hj := rectAvg_move h1 h2 hb t.1 t.2.2 hR (z t.1)
    have hi' := jNormSq_rectAvg_le_re hR0 t.1 ((negDist n q).condDiff t.2.1 * z t.1)
    have hj' := jNormSq_rectAvg_le_re hR0 t.1 ((negDist n q).condDiff t.2.2 * z t.1)
    have he := hexc t.1
    have e : q.p / R * jNormSq (z t.1) + q.p / R * jNormSq (z t.1)
        = 2 * q.p / R * jNormSq (z t.1) := by ring
    linarith
  refine (sum_le_sum_add (by positivity) key).trans_eq ?_
  unfold famNormSq
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

/-- **The moving rule, energy of first differences.** Under the density hypotheses, for `R ≥ 1`,
inputs `z_C` with `‖z_C‖∞² ≤ X` and `y_C = F_C z_C`,
`E₁(y) ≤ 2R ∑_𝒥 (⟨Dᵢz_C, F_C Dᵢz_C⟩ + ⟨Dⱼz_C, F_C Dⱼz_C⟩) + (1/(2R)) (P₁(y)²/4 + 2p E₀(y))
+ 64 n⁴ b X`, from the first-difference energy (`energy_condDiff_resolvent_le'`). -/
theorem famDiffEnergy_rectAvg_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (J : AdmFamily n) (z : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) {X : ℝ}
    (hX : ∀ C, (negDist n q).infNormSq (z C) ≤ X) :
    famDiffEnergy q J (fun C => rectAvg n q R C * z C)
      ≤ 2 * R * ∑ t ∈ J.triples, ((jInner ((negDist n q).condDiff t.2.1 * z t.1)
            (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.1 * z t.1))).re
          + (jInner ((negDist n q).condDiff t.2.2 * z t.1)
            (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.2 * z t.1))).re)
        + 1 / (2 * R) * (famDiffSq q J (fun C => rectAvg n q R C * z C) / 4
          + 2 * q.p * famEnergy q J (fun C => rectAvg n q R C * z C))
        + 64 * n ^ 4 * b * X := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hX0 : 0 ≤ X := nonneg_of_bound h1 hX
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by nlinarith
  have hK : 0 ≤ (n : ℝ) ^ 2 * b := mul_nonneg (sq_nonneg _) hb0
  have h2R : 1 ≤ 2 * R := by linarith
  -- the exceptional term of one slot
  have hexc : ∀ C, 1 / (2 * R) * (16 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b
      * (negDist n q).infNormSq (z C)) ≤ 32 * n ^ 2 * b * X := fun C => by
    have hI0 := (negDist n q).infNormSq_nonneg (z C)
    have hhalf : 1 / (2 * R) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hE0 : 0 ≤ 16 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b * (negDist n q).infNormSq (z C) :=
      mul_nonneg (by positivity) hI0
    have hE : 16 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b * (negDist n q).infNormSq (z C)
        ≤ 64 * n ^ 2 * b * X := by
      have := mul_le_mul_of_nonneg_left (hX C) hK
      have := mul_le_mul_of_nonneg_right hpp (mul_nonneg hK hI0)
      nlinarith
    calc 1 / (2 * R) * (16 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b * (negDist n q).infNormSq (z C))
        ≤ 1 / 2 * (64 * n ^ 2 * b * X) := mul_le_mul hhalf hE hE0 (by norm_num)
      _ = 32 * n ^ 2 * b * X := by ring
  have key : ∀ t ∈ J.triples,
      energy (negDist n q) (hC t.1) ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1))
        + energy (negDist n q) (hC t.1)
          ((negDist n q).condDiff t.2.2 * (rectAvg n q R t.1 * z t.1))
      ≤ (2 * R * ((jInner ((negDist n q).condDiff t.2.1 * z t.1)
            (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.1 * z t.1))).re
          + (jInner ((negDist n q).condDiff t.2.2 * z t.1)
            (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.2 * z t.1))).re)
        + 1 / (2 * R) / 4
          * (jNormSq ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1))
            + jNormSq ((negDist n q).condDiff t.2.2 * (rectAvg n q R t.1 * z t.1)))
        + 1 / (2 * R) * (2 * q.p) * energy (negDist n q) (hC t.1) (rectAvg n q R t.1 * z t.1))
        + 64 * n ^ 2 * b * X := by
    intro t _
    have hi := energy_condDiff_rectAvg_le h1 h2 hb hR0 t.1 t.2.1 (z t.1)
    have hj := energy_condDiff_rectAvg_le h1 h2 hb hR0 t.1 t.2.2 (z t.1)
    have he := hexc t.1
    linarith
  refine (sum_le_sum_add (by positivity) key).trans_eq ?_
  simp only [famDiffSq, famEnergy, sum_add_distrib, ← mul_sum]
  ring

/-- **The moving rule, mixed differences.** Under the density hypotheses, for `R ≥ 1`,
`R² ≥ 12`, inputs `z_C` with `‖z_C‖∞² ≤ X` and `y_C = F_C z_C`,
`P₂(y)² ≤ 4 ∑_𝒥 ‖F_C DⱼDᵢ z_C‖² + (4/R²) (3p E₁(y) + 9p P₁(y)² + 36p² E₀(y) + 140p² P₀(z)²)
+ 60000 n⁴ b X`, from moving two differences (`jNormSq_condDiff_condDiff_resolvent_le`, which
uses `i ≠ j` and `h_C(j) ≤ 2`). -/
theorem famMixSq_rectAvg_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hR12 : 12 ≤ R ^ 2) (J : AdmFamily n)
    (z : Rect (Fin n) (Fin n) → JVec (negDist n q).Supp A) {X : ℝ}
    (hX : ∀ C, (negDist n q).infNormSq (z C) ≤ X) :
    famMixSq q J (fun C => rectAvg n q R C * z C)
      ≤ 4 * ∑ t ∈ J.triples, jNormSq (rectAvg n q R t.1
            * ((negDist n q).condDiff t.2.2 * ((negDist n q).condDiff t.2.1 * z t.1)))
        + 4 / R ^ 2 * (3 * q.p * famDiffEnergy q J (fun C => rectAvg n q R C * z C)
          + 9 * q.p * famDiffSq q J (fun C => rectAvg n q R C * z C)
          + 36 * q.p ^ 2 * famEnergy q J (fun C => rectAvg n q R C * z C)
          + 140 * q.p ^ 2 * famNormSq q J z)
        + 60000 * n ^ 4 * b * X := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hX0 : 0 ≤ X := nonneg_of_bound h1 hX
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by nlinarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hn1 : (1 : ℝ) ≤ n := by linarith [two_le_cast h1]
  have hK : 0 ≤ (n : ℝ) ^ 2 * b := mul_nonneg (sq_nonneg _) hb0
  -- the exceptional term of one triple
  have hexc : ∀ C, 4 / R ^ 2 * (2400 * q.p ^ 2 * (4 * (n : ℝ) + 1) ^ 2 * b
      * (negDist n q).infNormSq (z C)) ≤ 60000 * n ^ 2 * b * X := fun C => by
    have hI0 := (negDist n q).infNormSq_nonneg (z C)
    have h4 : 4 / R ^ 2 ≤ 4 := div_le_self (by norm_num) hR2
    have hn5 : (4 * (n : ℝ) + 1) ^ 2 ≤ 25 * n ^ 2 := by nlinarith
    have hE0 : 0 ≤ 2400 * q.p ^ 2 * (4 * (n : ℝ) + 1) ^ 2 * b * (negDist n q).infNormSq (z C) :=
      by positivity
    have hE : 2400 * q.p ^ 2 * (4 * (n : ℝ) + 1) ^ 2 * b * (negDist n q).infNormSq (z C)
        ≤ 15000 * n ^ 2 * b * X := by
      calc 2400 * q.p ^ 2 * (4 * (n : ℝ) + 1) ^ 2 * b * (negDist n q).infNormSq (z C)
          ≤ 2400 * (1 / 4) * (25 * n ^ 2) * b * X := by gcongr; exact hX C
        _ = 15000 * n ^ 2 * b * X := by ring
    calc 4 / R ^ 2 * (2400 * q.p ^ 2 * (4 * (n : ℝ) + 1) ^ 2 * b
          * (negDist n q).infNormSq (z C))
        ≤ 4 * (15000 * n ^ 2 * b * X) := mul_le_mul h4 hE hE0 (by norm_num)
      _ = 60000 * n ^ 2 * b * X := by ring
  have key : ∀ t ∈ J.triples,
      jNormSq ((negDist n q).condDiff t.2.2
          * ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1)))
      ≤ (4 * jNormSq (rectAvg n q R t.1
            * ((negDist n q).condDiff t.2.2 * ((negDist n q).condDiff t.2.1 * z t.1)))
        + 4 / R ^ 2 * (3 * q.p * (energy (negDist n q) (hC t.1)
              ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1))
            + energy (negDist n q) (hC t.1)
              ((negDist n q).condDiff t.2.2 * (rectAvg n q R t.1 * z t.1)))
          + 9 * q.p * (jNormSq ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1))
            + jNormSq ((negDist n q).condDiff t.2.2 * (rectAvg n q R t.1 * z t.1)))
          + 36 * q.p ^ 2 * energy (negDist n q) (hC t.1) (rectAvg n q R t.1 * z t.1)
          + 140 * q.p ^ 2 * jNormSq (z t.1)))
        + 60000 * n ^ 2 * b * X := by
    intro t ht
    have hm := mix_rectAvg_le h1 h2 hb hR0 hR12 t.1 (J.fst_ne_snd t ht) (z t.1)
    have he := hexc t.1
    have hPj := jNormSq_nonneg ((negDist n q).condDiff t.2.2 * (rectAvg n q R t.1 * z t.1))
    have hc := jNormSq_rectAvg_mul_le hR0 t.1 (z t.1)
    have hmono : 4 / R ^ 2 * (3 * q.p * (energy (negDist n q) (hC t.1)
              ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1))
            + energy (negDist n q) (hC t.1)
              ((negDist n q).condDiff t.2.2 * (rectAvg n q R t.1 * z t.1)))
          + 9 * q.p * jNormSq ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1))
          + 36 * q.p ^ 2 * energy (negDist n q) (hC t.1) (rectAvg n q R t.1 * z t.1)
          + 140 * q.p ^ 2 * jNormSq (rectAvg n q R t.1 * z t.1))
        ≤ 4 / R ^ 2 * (3 * q.p * (energy (negDist n q) (hC t.1)
              ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1))
            + energy (negDist n q) (hC t.1)
              ((negDist n q).condDiff t.2.2 * (rectAvg n q R t.1 * z t.1)))
          + 9 * q.p * (jNormSq ((negDist n q).condDiff t.2.1 * (rectAvg n q R t.1 * z t.1))
            + jNormSq ((negDist n q).condDiff t.2.2 * (rectAvg n q R t.1 * z t.1)))
          + 36 * q.p ^ 2 * energy (negDist n q) (hC t.1) (rectAvg n q R t.1 * z t.1)
          + 140 * q.p ^ 2 * jNormSq (z t.1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_nonneg hp.le hPj, mul_le_mul_of_nonneg_left hc (sq_nonneg q.p)]
    linarith
  refine (sum_le_sum_add (by positivity) key).trans_eq ?_
  simp only [famDiffEnergy, famDiffSq, famEnergy, famNormSq, sum_add_distrib, ← mul_sum]
  ring

end Moving

/-! ## Joint smoothing before commuting ([Ta, Lemma 15]) -/

section Smoothing

/-- **[Ta, (27)], quadratic forms.** Under the density hypotheses and for `R > 0`,
`∑_𝒥 (⟨Dᵢf, F_C Dᵢf⟩ + ⟨Dⱼf, F_C Dⱼf⟩) ≤ 6nR ‖f‖² + 2n² b ‖f‖∞²`: `F_C ⪯ F_u` and
`F_C ⪯ F_{v(i)}`, then `starAvg_block` once over `B_u` (each first slot occurs at most `n`
times) and once over `B_{v(i)}` for each first slot (the second slots are distinct). -/
theorem sum_re_jInner_rectAvg_condDiff_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 0 < R)
    (J : AdmFamily n) (f : JVec (negDist n q).Supp A) :
    ∑ t ∈ J.triples, ((jInner ((negDist n q).condDiff t.2.1 * f)
          (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.1 * f))).re
        + (jInner ((negDist n q).condDiff t.2.2 * f)
          (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.2 * f))).re)
      ≤ 6 * n * R * jNormSq f + 2 * n ^ 2 * b * (negDist n q).infNormSq f := by
  have blk := fun w => starAvg_block h1 h2 hb w hR f
  rw [sum_add_distrib]
  have hA : ∑ t ∈ J.triples, (jInner ((negDist n q).condDiff t.2.1 * f)
          (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.1 * f))).re
      ≤ n * (3 * R * jNormSq f + n * b * (negDist n q).infNormSq f) := by
    calc _ ≤ ∑ t ∈ J.triples, (jInner ((negDist n q).condDiff t.2.1 * f)
            (starAvg n q R J.u * ((negDist n q).condDiff t.2.1 * f))).re :=
          sum_le_sum fun t ht =>
            jInner_le_of_le (rectAvg_le_starAvg hR t.1 (J.u_mem_rectVerts ht)) _
      _ ≤ n * ∑ i ∈ star J.u, (jInner ((negDist n q).condDiff i * f)
            (starAvg n q R J.u * ((negDist n q).condDiff i * f))).re :=
          J.sum_fst_le (fun i => (jInner ((negDist n q).condDiff i * f)
            (starAvg n q R J.u * ((negDist n q).condDiff i * f))).re)
            fun i _ => jInner_starAvg_nonneg hR J.u _
      _ ≤ n * (3 * R * jNormSq f + n * b * (negDist n q).infNormSq f) :=
          mul_le_mul_of_nonneg_left (blk J.u) (Nat.cast_nonneg n)
  have hB : ∑ t ∈ J.triples, (jInner ((negDist n q).condDiff t.2.2 * f)
          (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.2 * f))).re
      ≤ n * (3 * R * jNormSq f + n * b * (negDist n q).infNormSq f) := by
    calc _ ≤ ∑ t ∈ J.triples, (jInner ((negDist n q).condDiff t.2.2 * f)
            (starAvg n q R (J.v t.2.1) * ((negDist n q).condDiff t.2.2 * f))).re :=
          sum_le_sum fun t ht =>
            jInner_le_of_le (rectAvg_le_starAvg hR t.1 (J.v_mem_rectVerts ht)) _
      _ ≤ ∑ i ∈ star J.u, ∑ j ∈ star (J.v i), (jInner ((negDist n q).condDiff j * f)
            (starAvg n q R (J.v i) * ((negDist n q).condDiff j * f))).re :=
          J.sum_le_sum_star (fun i j => (jInner ((negDist n q).condDiff j * f)
            (starAvg n q R (J.v i) * ((negDist n q).condDiff j * f))).re)
            fun i _ _ _ => jInner_starAvg_nonneg hR (J.v i) _
      _ ≤ ∑ _i ∈ star J.u, (3 * R * jNormSq f + n * b * (negDist n q).infNormSq f) :=
          sum_le_sum fun i _ => blk (J.v i)
      _ = n * (3 * R * jNormSq f + n * b * (negDist n q).infNormSq f) := by
          rw [sum_const, card_star, nsmul_eq_mul]
  linarith

/-- **[Ta, (27)]**: under the density hypotheses and for `R > 0`,
`∑_𝒥 (‖F_C Dᵢf‖² + ‖F_C Dⱼf‖²) ≤ 6nR ‖f‖² + 2n² b ‖f‖∞²`, since `‖F_C g‖² ≤ ⟨g, F_C g⟩`. -/
theorem sum_jNormSq_rectAvg_condDiff_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 0 < R)
    (J : AdmFamily n) (f : JVec (negDist n q).Supp A) :
    ∑ t ∈ J.triples, (jNormSq (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.1 * f))
        + jNormSq (rectAvg n q R t.1 * ((negDist n q).condDiff t.2.2 * f)))
      ≤ 6 * n * R * jNormSq f + 2 * n ^ 2 * b * (negDist n q).infNormSq f :=
  (sum_le_sum fun t _ => add_le_add (jNormSq_rectAvg_le_re hR t.1 _)
    (jNormSq_rectAvg_le_re hR t.1 _)).trans (sum_re_jInner_rectAvg_condDiff_le h1 h2 hb hR J f)

/-- **[Ta, (26)]**: under the density hypotheses and for `1 ≤ R ≤ n`,
`∑_𝒥 ‖F_C DⱼDᵢ f‖² ≤ 45 R² ‖f‖² + 11000 n⁴ b ‖f‖∞²`. [Ta, proof of Lemma 15]: for the first
slot `i`, `L` is the sum of the stars of the distinct vertices in `{u, v(i)}`; Lemma 13′ moves
from `F_C` to `F_L`, (22) for `L` sums over the second slots in `B_{v(i)}`, and
`E_L(F_L g) ≤ R⟨g, F_L g⟩ ≤ R⟨g, F_u g⟩` and `starAvg_block` sum over the first slots. -/
theorem sum_jNormSq_rectAvg_condDiff_condDiff_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (J : AdmFamily n) (f : JVec (negDist n q).Supp A) :
    ∑ t ∈ J.triples, jNormSq (rectAvg n q R t.1
        * ((negDist n q).condDiff t.2.2 * ((negDist n q).condDiff t.2.1 * f)))
      ≤ 45 * R ^ 2 * jNormSq f + 11000 * n ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by nlinarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hn2 := two_le_cast h1
  have hX0 := (negDist n q).infNormSq_nonneg f
  have hN0 := jNormSq_nonneg f
  -- the vertex set of the first slot `i`
  set V : Fin n × Fin n → Finset (Vert n) := fun i => {J.u, J.v i}
  have hV : ∀ i, #(V i) ≤ 4 := fun i => card_le_two.trans (by norm_num)
  -- Lemma 13′, triple by triple
  have s1 : ∀ t ∈ J.triples, jNormSq (rectAvg n q R t.1
        * ((negDist n q).condDiff t.2.2 * ((negDist n q).condDiff t.2.1 * f)))
      ≤ 5 * jNormSq (vertAvg n q R (V t.2.1)
          * ((negDist n q).condDiff t.2.2 * ((negDist n q).condDiff t.2.1 * f)))
        + 512 * n ^ 2 * b * (negDist n q).infNormSq f := by
    intro t ht
    have hsub : V t.2.1 ⊆ rectVerts t.1 := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact J.u_mem_rectVerts ht
      · rw [mem_singleton.mp hw]
        exact J.v_mem_rectVerts ht
    have h := jNormSq_rectAvg_le_vertAvg h1 h2 hb hR t.1 hsub
      ((negDist n q).condDiff t.2.2 * ((negDist n q).condDiff t.2.1 * f))
    have hI : (negDist n q).infNormSq
        ((negDist n q).condDiff t.2.2 * ((negDist n q).condDiff t.2.1 * f))
        ≤ 16 * (negDist n q).infNormSq f := by
      have a1 := (negDist n q).infNormSq_condDiff_mul_le t.2.2
        ((negDist n q).condDiff t.2.1 * f)
      have a2 := (negDist n q).infNormSq_condDiff_mul_le t.2.1 f
      linarith
    have hexc := div_mul_le_mul (a := 4 * q.p * (4 * (n : ℝ)) ^ 2 * b) (c := 32 * n ^ 2 * b)
      (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right hp2 (mul_nonneg (sq_nonneg (n : ℝ)) hb0)])
      hR2 ((negDist n q).infNormSq_nonneg _) hI
    linarith
  -- the second slots of one first slot: (22) for `L`, then (21) and `F_L ⪯ F_u`
  have s3 : ∀ i ∈ star J.u, ∑ j ∈ star (J.v i), jNormSq (vertAvg n q R (V i)
        * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
      ≤ 3 * R * (jInner ((negDist n q).condDiff i * f)
          (starAvg n q R J.u * ((negDist n q).condDiff i * f))).re
        + 2048 * n ^ 3 * b * (negDist n q).infNormSq f := by
    intro i _
    have a1 : ∑ j ∈ star (J.v i), jNormSq (vertAvg n q R (V i)
          * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
        ≤ ∑ k, vertWeight (V i) k * jNormSq (vertAvg n q R (V i)
          * ((negDist n q).condDiff k * ((negDist n q).condDiff i * f))) := by
      calc _ ≤ ∑ j ∈ star (J.v i), vertWeight (V i) j * jNormSq (vertAvg n q R (V i)
            * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f))) :=
            sum_le_sum fun j hj => le_mul_of_one_le_left (jNormSq_nonneg _)
              (one_le_vertWeight (mem_insert_of_mem (mem_singleton_self _)) hj)
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun k =>
            mul_nonneg (vertWeight_nonneg _ k) (jNormSq_nonneg _)
    have a2 := sum_jNormSq_vertAvg_condDiff_le h1 h2 hb hR (hV i) ((negDist n q).condDiff i * f)
    have a3 := energy_vertAvg_le hR0 (V i) ((negDist n q).condDiff i * f)
    have a4 := jInner_le_of_le (vertAvg_le_starAvg hR0 (mem_insert_self J.u {J.v i}))
      ((negDist n q).condDiff i * f)
    have a5 := (negDist n q).infNormSq_condDiff_mul_le i f
    have hc3 := mul_le_mul_of_nonneg_right hpp (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 3) hb0)
    have hexc := div_mul_le_mul (a := 32 * q.p ^ 2 * (4 * (n : ℝ)) ^ 3 * b)
      (c := 512 * n ^ 3 * b) (by positivity) (by nlinarith [hc3]) hR2
      ((negDist n q).infNormSq_nonneg _) a5
    have a6 := mul_le_mul_of_nonneg_left a4 hR0.le
    linarith
  have s4 := starAvg_block h1 h2 hb J.u hR0 f
  have c1 := sum_le_sum_add (by positivity) s1
  have c2 := J.sum_le_sum_star (fun i j => jNormSq (vertAvg n q R (V i)
    * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f))))
    fun _ _ _ _ => jNormSq_nonneg _
  have c3 := sum_le_sum s3
  rw [sum_add_distrib, ← mul_sum, sum_const, card_star, nsmul_eq_mul] at c3
  rw [← mul_sum] at c1
  have c4 := mul_le_mul_of_nonneg_left s4 (by positivity : (0 : ℝ) ≤ 3 * R)
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn24 : (n : ℝ) ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have hRn2 : R * n ≤ n ^ 4 := by
    have := mul_le_mul_of_nonneg_right hRn (Nat.cast_nonneg n)
    nlinarith
  have hbX : 0 ≤ b * (negDist n q).infNormSq f := mul_nonneg hb0 hX0
  have c5 := mul_le_mul_of_nonneg_right hRn2 hbX
  have hn34 : (n : ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have c6 := mul_le_mul_of_nonneg_right hn34 hbX
  have c7 : 0 ≤ (n : ℝ) ^ 4 * (b * (negDist n q).infNormSq f) := mul_nonneg (by positivity) hbX
  linarith

end Smoothing

/-! ## The smoothed state ([Ta, Proposition 16]) -/

section Smoothed

/-- **[Ta, (37)], mass**: `P₀(h)² ≤ n² ‖f‖²` for the smoothed state `h_C = F_C f`. -/
theorem famNormSq_smoothed_le (hR : 0 < R) (J : AdmFamily n) (f : JVec (negDist n q).Supp A) :
    famNormSq q J (fun C => rectAvg n q R C * f) ≤ n ^ 2 * jNormSq f :=
  (famNormSq_rectAvg_le hR J fun _ => f).trans (famNormSq_const_le J f)

/-- **The energy of the smoothed state** at the final time: `E₀(h) ≤ (R/4) n² ‖f‖²`. This
replaces the time-integrated energy bound of [Ta, (37)]. -/
theorem famEnergy_smoothed_le (hR : 0 < R) (J : AdmFamily n) (f : JVec (negDist n q).Supp A) :
    famEnergy q J (fun C => rectAvg n q R C * f) ≤ R / 4 * n ^ 2 * jNormSq f := by
  have h := (famEnergy_rectAvg_le hR J fun _ => f).trans
    (mul_le_mul_of_nonneg_left (famNormSq_const_le J f) (by positivity : (0 : ℝ) ≤ R / 4))
  linarith

/-- **[Ta, (35)] at `t = T`**: under the density hypotheses, `R ≥ 1` and `(np)² ≤ R³`, the first
differences of the smoothed state satisfy `P₁(h)² ≤ 26 nR ‖f‖² + 520 n⁴ b ‖f‖∞²`. -/
theorem famDiffSq_smoothed_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n) (f : JVec (negDist n q).Supp A) :
    famDiffSq q J (fun C => rectAvg n q R C * f)
      ≤ 26 * n * R * jNormSq f + 520 * n ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hn1 : (1 : ℝ) ≤ n := by linarith [two_le_cast h1]
  have hX0 := (negDist n q).infNormSq_nonneg f
  have hN0 := jNormSq_nonneg f
  have hr := famDiffSq_rectAvg_le h1 h2 hb hR J (fun _ => f)
    (X := (negDist n q).infNormSq f) fun _ => le_rfl
  beta_reduce at hr
  have h27 := sum_re_jInner_rectAvg_condDiff_le h1 h2 hb hR0 J f
  have hnpR := np_le_sq hR hnp
  have e1 : 2 * q.p / R * famNormSq q J (fun _ => f) ≤ 2 * q.p / R * (n ^ 2 * jNormSq f) :=
    mul_le_mul_of_nonneg_left (famNormSq_const_le J f) (by positivity)
  have e2 : 2 * q.p / R * (n ^ 2 * jNormSq f) ≤ 2 * n * R * jNormSq f := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
    have := mul_le_mul_of_nonneg_left hnpR
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * n) hN0)
    linarith
  have e3 : (n : ℝ) ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have e4 := mul_le_mul_of_nonneg_right e3 (mul_nonneg hb0 hX0)
  linarith

/-- **The first-difference energy of the smoothed state** at the final time: under the density
hypotheses, `1 ≤ R ≤ n` and `(np)² ≤ R³`, `E₁(h) ≤ 16 nR² ‖f‖² + 200 n⁴ b ‖f‖∞²`. This
replaces [Ta, (38)], a bound on the time integral of `√(p E₁(h))`. -/
theorem famDiffEnergy_smoothed_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n)
    (f : JVec (negDist n q).Supp A) :
    famDiffEnergy q J (fun C => rectAvg n q R C * f)
      ≤ 16 * n * R ^ 2 * jNormSq f + 200 * n ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hn1 : (1 : ℝ) ≤ n := by linarith [two_le_cast h1]
  have hX0 := (negDist n q).infNormSq_nonneg f
  have hN0 := jNormSq_nonneg f
  have hbX : 0 ≤ b * (negDist n q).infNormSq f := mul_nonneg hb0 hX0
  have hr := famDiffEnergy_rectAvg_le h1 h2 hb hR J (fun _ => f)
    (X := (negDist n q).infNormSq f) fun _ => le_rfl
  beta_reduce at hr
  have h27 := sum_re_jInner_rectAvg_condDiff_le h1 h2 hb hR0 J f
  have hP1 := famDiffSq_smoothed_le h1 h2 hb hR hnp J f
  have hE0 := famEnergy_smoothed_le hR0 J f
  have hnpR := np_le_sq hR hnp
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  -- the first part: `2R B₁`
  have e1 := mul_le_mul_of_nonneg_left h27 (by positivity : (0 : ℝ) ≤ 2 * R)
  -- the second part: `(1/(2R)) (P₁²/4 + 2p E₀)`
  have e2 : 1 / (2 * R) * (famDiffSq q J (fun C => rectAvg n q R C * f) / 4
        + 2 * q.p * famEnergy q J (fun C => rectAvg n q R C * f))
      ≤ 1 / (2 * R) * ((26 * n * R * jNormSq f + 520 * n ^ 4 * b * (negDist n q).infNormSq f) / 4
        + 2 * q.p * (R / 4 * n ^ 2 * jNormSq f)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hE0 (by positivity : (0 : ℝ) ≤ 2 * q.p)
    linarith
  have e3 : 1 / (2 * R) * ((26 * n * R * jNormSq f + 520 * n ^ 4 * b * (negDist n q).infNormSq f)
        / 4 + 2 * q.p * (R / 4 * n ^ 2 * jNormSq f))
      = 13 / 4 * (n * jNormSq f) + 65 * n ^ 4 * b * (negDist n q).infNormSq f / R
        + 1 / 4 * ((n * q.p) * (n * jNormSq f)) := by
    field_simp
    ring
  have e4 : 65 * n ^ 4 * b * (negDist n q).infNormSq f / R
      ≤ 65 * n ^ 4 * b * (negDist n q).infNormSq f :=
    div_le_self (mul_nonneg (by positivity) hX0) hR
  have hnN : 0 ≤ (n : ℝ) * jNormSq f := mul_nonneg (Nat.cast_nonneg n) hN0
  have e5 := mul_le_mul_of_nonneg_right hR2 hnN
  have e6 := mul_le_mul_of_nonneg_right hnpR hnN
  have e7 : R * n ^ 2 ≤ n ^ 4 := by
    have a := mul_le_mul_of_nonneg_right hRn (sq_nonneg (n : ℝ))
    have b' : (n : ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    nlinarith
  have e8 := mul_le_mul_of_nonneg_right e7 hbX
  have e9 : (n : ℝ) ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have e10 := mul_le_mul_of_nonneg_right e9 hbX
  have e11 : 0 ≤ R ^ 2 * (n * jNormSq f) := mul_nonneg (by positivity) hnN
  have e12 : 0 ≤ (n : ℝ) ^ 4 * (b * (negDist n q).infNormSq f) := mul_nonneg (by positivity) hbX
  linarith

/-- **[Ta, (36)] at `t = T`**: under the density hypotheses, `1 ≤ R ≤ n`, `R² ≥ 12` and
`(np)² ≤ R³`, the mixed differences of the smoothed state satisfy
`P₂(h)² ≤ 2000 R² ‖f‖² + 120000 n⁴ b ‖f‖∞²`. -/
theorem famMixSq_smoothed_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (hRn : R ≤ n) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily n)
    (f : JVec (negDist n q).Supp A) :
    famMixSq q J (fun C => rectAvg n q R C * f)
      ≤ 2000 * R ^ 2 * jNormSq f + 120000 * n ^ 4 * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos
  have hp2 := q.le_half
  have hX0 := (negDist n q).infNormSq_nonneg f
  have hN0 := jNormSq_nonneg f
  have hbX : 0 ≤ b * (negDist n q).infNormSq f := mul_nonneg hb0 hX0
  have hr := famMixSq_rectAvg_le h1 h2 hb hR hR12 J (fun _ => f)
    (X := (negDist n q).infNormSq f) fun _ => le_rfl
  beta_reduce at hr
  have h26 := sum_jNormSq_rectAvg_condDiff_condDiff_le h1 h2 hb hR hRn J f
  have hE1 := famDiffEnergy_smoothed_le h1 h2 hb hR hRn hnp J f
  have hP1 := famDiffSq_smoothed_le h1 h2 hb hR hnp J f
  have hE0 := famEnergy_smoothed_le hR0 J f
  have hP0 := famNormSq_const_le (q := q) J f
  have hnpR := np_le_sq hR hnp
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  -- the bracket of the rule, with the bounds inserted
  have e1 : 4 / R ^ 2 * (3 * q.p * famDiffEnergy q J (fun C => rectAvg n q R C * f)
        + 9 * q.p * famDiffSq q J (fun C => rectAvg n q R C * f)
        + 36 * q.p ^ 2 * famEnergy q J (fun C => rectAvg n q R C * f)
        + 140 * q.p ^ 2 * famNormSq q J (fun _ => f))
      ≤ 4 / R ^ 2 * (3 * q.p * (16 * n * R ^ 2 * jNormSq f
          + 200 * n ^ 4 * b * (negDist n q).infNormSq f)
        + 9 * q.p * (26 * n * R * jNormSq f + 520 * n ^ 4 * b * (negDist n q).infNormSq f)
        + 36 * q.p ^ 2 * (R / 4 * n ^ 2 * jNormSq f)
        + 140 * q.p ^ 2 * (n ^ 2 * jNormSq f)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a1 := mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ 3 * q.p)
    have a2 := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 9 * q.p)
    have a3 := mul_le_mul_of_nonneg_left hE0 (by positivity : (0 : ℝ) ≤ 36 * q.p ^ 2)
    have a4 := mul_le_mul_of_nonneg_left hP0 (by positivity : (0 : ℝ) ≤ 140 * q.p ^ 2)
    linarith
  have e2 : 4 / R ^ 2 * (3 * q.p * (16 * n * R ^ 2 * jNormSq f
          + 200 * n ^ 4 * b * (negDist n q).infNormSq f)
        + 9 * q.p * (26 * n * R * jNormSq f + 520 * n ^ 4 * b * (negDist n q).infNormSq f)
        + 36 * q.p ^ 2 * (R / 4 * n ^ 2 * jNormSq f)
        + 140 * q.p ^ 2 * (n ^ 2 * jNormSq f))
      ≤ 1724 * R ^ 2 * jNormSq f + 10560 * n ^ 4 * b * (negDist n q).infNormSq f := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hR3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have hR23 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
    have hRN : 0 ≤ R * jNormSq f := mul_nonneg hR0.le hN0
    have hR2N : 0 ≤ R ^ 2 * jNormSq f := mul_nonneg (by positivity) hN0
    have hn4 : 0 ≤ (n : ℝ) ^ 4 * (b * (negDist n q).infNormSq f) :=
      mul_nonneg (by positivity) hbX
    have f1 := mul_le_mul_of_nonneg_right hnpR hR2N
    have f2 := mul_le_mul_of_nonneg_right (hnpR.trans hR23) hRN
    have f3 := mul_le_mul_of_nonneg_right hnp hRN
    have f4 := mul_le_mul_of_nonneg_right (hnp.trans hR3) hN0
    have f5 := mul_le_mul_of_nonneg_right hp2 hn4
    have f6 := mul_le_mul_of_nonneg_right hR2 hn4
    have f7 := mul_nonneg hp.le hn4
    linarith
  have e3 : 0 ≤ R ^ 2 * jNormSq f := mul_nonneg (by positivity) hN0
  have e4 : 0 ≤ (n : ℝ) ^ 4 * (b * (negDist n q).infNormSq f) := mul_nonneg (by positivity) hbX
  linarith

end Smoothed

end QuantumQueryProblems.FourCycle.Quadratic
