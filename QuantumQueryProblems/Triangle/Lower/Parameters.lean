import QuantumQueryProblems.Triangle.Lower.QueryBound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Choosing the amount of averaging

CGZ (5.37)–(5.39).  Take `R = (Δp)^{2/3}` (`paramR`), which balances `R/p` against `Δ²p/R²` in
(5.28).  Put `A₀ = Δ^{2/3}/(M p^{1/3})`.

* **(5.38):** if `Δp ≥ 1`, then `R ≥ 1` and `α ≤ 4·10⁵ A₀` (`alphaQ_paramR_le`).
* **(5.39):** if also `log(2m) ≤ Δp`, then `b = bExc` satisfies `mβ ≤ 4·10⁶ A₀`
  (`card_mul_betaQ_paramR_le`).  The computation below gives `3.625·10⁶`, rounded up to
  `4·10⁶`.  The four terms of `β/A₀` are at most `290·10⁵ bΔ²`, using `p ≥ 1/Δ`.
  Then `m bΔ² ≤ 2m⁴e^{−c_tail Δp} ≤ 2m⁴(2m)^{−c_tail} ≤ 1/8`, because
  `Δ ≤ m` and `c_tail = 8 log 8 − 7 ≥ 4`.  So the paper's `C₀` can be taken to be `1`.

Here `m = |E(G)|`, and the factor `m` is there because the exceptional terms of Theorem 4.1 sum
over the query coordinates.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density)

/-- **The amount of averaging** `R = (Δp)^{2/3}` (5.37). -/
noncomputable def paramR : ℝ := ((G.maxDegree : ℝ) * q.p) ^ ((2 : ℝ) / 3)

/-- Cube roots: a positive real is `a³` with `x^{2/3} = a²` and `x^{1/3} = a`. -/
private lemma exists_cube_root {x : ℝ} (hx : 0 < x) :
    ∃ a : ℝ, 0 < a ∧ x = a ^ 3 ∧ x ^ ((2 : ℝ) / 3) = a ^ 2 ∧ x ^ ((1 : ℝ) / 3) = a := by
  refine ⟨x ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hx _, ?_, ?_, rfl⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

private lemma one_le_of_one_le_cube {x : ℝ} (hx : 0 ≤ x) (h : 1 ≤ x ^ 3) : 1 ≤ x := by
  by_contra hlt
  have := pow_lt_one₀ hx (not_le.1 hlt) (by norm_num : (3 : ℕ) ≠ 0)
  linarith

/-- The algebraic core of (5.38), in the cube roots `a = Δ^{1/3}`, `c = p^{1/3}`. -/
private lemma alpha_core {a c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hM : 0 < M) (hac : 1 ≤ a * c) :
    100000 / M * (a ^ 2 * c ^ 2 / c ^ 3 + a ^ 3 / (a ^ 2 * c ^ 2) + a ^ 3 / (a ^ 2 * c ^ 2) ^ 2
      + (a ^ 3) ^ 2 * c ^ 3 / (a ^ 2 * c ^ 2) ^ 2) ≤ 400000 * (a ^ 2 / (M * c)) := by
  have he0 : 0 ≤ (a * c)⁻¹ := by positivity
  have he1 : (a * c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hac
  have he3 : ((a * c)⁻¹) ^ 3 ≤ 1 := pow_le_one₀ he0 he1
  have hsum : a ^ 2 * c ^ 2 / c ^ 3 + a ^ 3 / (a ^ 2 * c ^ 2) + a ^ 3 / (a ^ 2 * c ^ 2) ^ 2
      + (a ^ 3) ^ 2 * c ^ 3 / (a ^ 2 * c ^ 2) ^ 2
      = a ^ 2 / c * (2 + (a * c)⁻¹ + ((a * c)⁻¹) ^ 3) := by
    field_simp
    ring
  rw [hsum]
  calc 100000 / M * (a ^ 2 / c * (2 + (a * c)⁻¹ + ((a * c)⁻¹) ^ 3))
      ≤ 100000 / M * (a ^ 2 / c * 4) := by gcongr; linarith
    _ = 400000 * (a ^ 2 / (M * c)) := by field_simp; ring

/-- `R ≥ 1` when `Δp ≥ 1`. -/
theorem one_le_paramR (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p) : 1 ≤ paramR G q :=
  Real.one_le_rpow h1 (by norm_num)

/-- **(5.38)**: `α ≤ 4·10⁵ · Δ^{2/3}/(M p^{1/3})` for `R = (Δp)^{2/3}` and `Δp ≥ 1`. -/
theorem alphaQ_paramR_le [Nonempty (Tri G)] (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p) :
    alphaQ G q (paramR G q)
      ≤ 400000 * ((G.maxDegree : ℝ) ^ ((2 : ℝ) / 3)
          / ((Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 3))) := by
  have hM : 0 < (Fintype.card (Tri G) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hp := q.pos
  have hΔ : 0 < (G.maxDegree : ℝ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (by intro h; rw [← h, zero_mul] at h1; norm_num at h1)
  unfold alphaQ paramR
  rw [Real.mul_rpow hΔ.le hp.le]
  generalize (Fintype.card (Tri G) : ℝ) = M at *
  generalize (G.maxDegree : ℝ) = Δ at *
  generalize q.p = p at *
  obtain ⟨a, ha, rfl, ha2, -⟩ := exists_cube_root hΔ
  obtain ⟨c, hc, rfl, hc2, hc1⟩ := exists_cube_root hp
  rw [ha2, hc2, hc1]
  have hac : 1 ≤ a * c := one_le_of_one_le_cube (by positivity) (by rw [mul_pow]; exact h1)
  exact alpha_core ha hc hM hac

/-- `c_tail = 8 log 8 − 7 ≥ 4`. -/
private lemma four_le_cTail : 4 ≤ cTail := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h2
  unfold cTail
  rw [h8]
  linarith

/-- The algebraic core of (5.39), with `Δ, p, M, m, b` abstract. -/
private lemma beta_core {Δ p M m b : ℝ} (hΔ0 : 0 ≤ Δ) (hM : 0 < M) (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hm : 3 ≤ m) (hΔm : Δ ≤ m) (hb0 : 0 ≤ b)
    (hb : b ≤ 2 * m * Real.exp (-(cTail * Δ * p))) (hlog : Real.log (2 * m) ≤ Δ * p) :
    m * (100000 / M
      * (Δ * b / p + Δ * (144 * p ^ 2 * Δ ^ 2 * b) / (p * ((Δ * p) ^ ((2 : ℝ) / 3)) ^ 2)
        + Δ ^ 2 * b / ((Δ * p) ^ ((2 : ℝ) / 3)) ^ 2
        + Δ ^ 2 * (144 * p ^ 2 * Δ ^ 2 * b) / (p * ((Δ * p) ^ ((2 : ℝ) / 3)) ^ 4)))
      ≤ 4000000 * (Δ ^ ((2 : ℝ) / 3) / (M * p ^ ((1 : ℝ) / 3))) := by
  have hm0 : 0 < m := by linarith
  have hlog0 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  have hlog1 : 1 ≤ Real.log (2 * m) := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h2
    calc (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
      _ = Real.log (2 ^ 2) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (2 * m) := Real.log_le_log (by norm_num) (by linarith)
  have h1 : 1 ≤ Δ * p := hlog1.trans hlog
  have hΔ : 0 < Δ :=
    lt_of_le_of_ne hΔ0 (by intro h; rw [← h, zero_mul] at h1; norm_num at h1)
  have hΔ1 : 1 ≤ Δ := by nlinarith [mul_le_mul_of_nonneg_left hp2 hΔ.le]
  -- `m Δ² b ≤ 1/8`
  have hkey : m * Δ ^ 2 * b ≤ 1 / 8 := by
    have h4 : 4 * Real.log (2 * m) ≤ cTail * Δ * p := by
      calc 4 * Real.log (2 * m) ≤ 4 * (Δ * p) := by linarith
        _ ≤ cTail * (Δ * p) := mul_le_mul_of_nonneg_right four_le_cTail (by linarith)
        _ = cTail * Δ * p := by ring
    have hE : Real.exp (-(cTail * Δ * p)) ≤ ((2 * m) ^ 4)⁻¹ := by
      have hl : 4 * Real.log (2 * m) = Real.log ((2 * m) ^ 4) := by
        rw [Real.log_pow]; norm_num
      calc Real.exp (-(cTail * Δ * p)) ≤ Real.exp (-(4 * Real.log (2 * m))) :=
            Real.exp_le_exp.2 (by linarith)
        _ = ((2 * m) ^ 4)⁻¹ := by
          rw [Real.exp_neg, hl, Real.exp_log (by positivity)]
    have hb' : b ≤ 2 * m * ((2 * m) ^ 4)⁻¹ :=
      hb.trans (mul_le_mul_of_nonneg_left hE (by linarith))
    have hΔ2 : Δ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hΔ0 hΔm 2
    calc m * Δ ^ 2 * b ≤ m * m ^ 2 * (2 * m * ((2 * m) ^ 4)⁻¹) := by gcongr
      _ = 1 / 8 := by field_simp; ring
  rw [Real.mul_rpow hΔ.le hp.le]
  obtain ⟨a, ha, rfl, ha2, -⟩ := exists_cube_root hΔ
  obtain ⟨c, hc, rfl, hc2, hc1⟩ := exists_cube_root hp
  rw [ha2, hc2, hc1]
  have hac : 1 ≤ a * c := one_le_of_one_le_cube (by positivity) (by rw [mul_pow]; exact h1)
  have ha1 : 1 ≤ a := one_le_of_one_le_cube ha.le hΔ1
  have he0 : 0 ≤ (a * c)⁻¹ := by positivity
  have he1 : (a * c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hac
  have he2 : ((a * c)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ he0 he1
  have he3 : ((a * c)⁻¹) ^ 3 ≤ 1 := pow_le_one₀ he0 he1
  have he4 : ((a * c)⁻¹) ^ 4 ≤ 1 := pow_le_one₀ he0 he1
  have ha36 : a ^ 3 ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
  have hin : a ^ 3 * ((a * c)⁻¹) ^ 2 + 144 * a ^ 3 + a ^ 3 * ((a * c)⁻¹) ^ 3
      + 144 * a ^ 6 * ((a * c)⁻¹) ^ 4 ≤ 290 * a ^ 6 := by
    have t1 : a ^ 3 * ((a * c)⁻¹) ^ 2 ≤ a ^ 3 := mul_le_of_le_one_right (by positivity) he2
    have t3 : a ^ 3 * ((a * c)⁻¹) ^ 3 ≤ a ^ 3 := mul_le_of_le_one_right (by positivity) he3
    have t4 : 144 * a ^ 6 * ((a * c)⁻¹) ^ 4 ≤ 144 * a ^ 6 :=
      mul_le_of_le_one_right (by positivity) he4
    linarith
  have hsum : a ^ 3 * b / c ^ 3
      + a ^ 3 * (144 * (c ^ 3) ^ 2 * (a ^ 3) ^ 2 * b) / (c ^ 3 * (a ^ 2 * c ^ 2) ^ 2)
      + (a ^ 3) ^ 2 * b / (a ^ 2 * c ^ 2) ^ 2
      + (a ^ 3) ^ 2 * (144 * (c ^ 3) ^ 2 * (a ^ 3) ^ 2 * b) / (c ^ 3 * (a ^ 2 * c ^ 2) ^ 4)
      = a ^ 2 / c * b * (a ^ 3 * ((a * c)⁻¹) ^ 2 + 144 * a ^ 3 + a ^ 3 * ((a * c)⁻¹) ^ 3
        + 144 * a ^ 6 * ((a * c)⁻¹) ^ 4) := by
    field_simp
  rw [hsum]
  calc m * (100000 / M * (a ^ 2 / c * b * (a ^ 3 * ((a * c)⁻¹) ^ 2 + 144 * a ^ 3
        + a ^ 3 * ((a * c)⁻¹) ^ 3 + 144 * a ^ 6 * ((a * c)⁻¹) ^ 4)))
      ≤ m * (100000 / M * (a ^ 2 / c * b * (290 * a ^ 6))) := by gcongr
    _ = 29000000 * (m * (a ^ 3) ^ 2 * b) * (a ^ 2 / (M * c)) := by field_simp; ring
    _ ≤ 29000000 * (1 / 8) * (a ^ 2 / (M * c)) := by gcongr
    _ ≤ 4000000 * (a ^ 2 / (M * c)) := by gcongr; norm_num

/-- **(5.39)**: `m β ≤ 4·10⁶ · Δ^{2/3}/(M p^{1/3})` for `R = (Δp)^{2/3}` and `b = bExc`,
when `log(2m) ≤ Δp`. -/
theorem card_mul_betaQ_paramR_le [Nonempty (Tri G)]
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p) :
    (G.edgeFinset.card : ℝ) * betaQ G q (paramR G q) (bExc G q)
      ≤ 4000000 * ((G.maxDegree : ℝ) ^ ((2 : ℝ) / 3)
          / ((Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 3))) := by
  have hM : 0 < (Fintype.card (Tri G) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨T⟩ := (inferInstance : Nonempty (Tri G))
  have hm3 : 3 ≤ G.edgeFinset.card :=
    calc 3 = (triEdges G T).card := (card_triEdges G T).symm
      _ ≤ Fintype.card (Coord G) := Finset.card_le_univ _
      _ = G.edgeFinset.card := Fintype.card_coe _
  have hΔm : G.maxDegree ≤ G.edgeFinset.card :=
    G.maxDegree_le_of_forall_degree_le _ fun v => by
      rw [← G.card_incidenceFinset_eq_degree]
      exact Finset.card_le_card (G.incidenceFinset_subset v)
  unfold betaQ paramR
  exact beta_core (Nat.cast_nonneg _) hM q.pos q.le_half (by exact_mod_cast hm3)
    (by exact_mod_cast hΔm) (bExc_nonneg G q) (min_le_right _ _) hlog

end QuantumQueryProblems.Triangle.Lower
