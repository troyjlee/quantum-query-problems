import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesStep

/-!
# Structural theorem for graph collision at exponent 5 / 8

This proves the graph reduction of Theorem 1 in graph-collision-structure.tex.
The plan is a list of at most L² families of rectangles, each with the
budget for an average-mark test. It has at most |A|/P ^ J exceptional rows.
No mark bits enter the choice of rectangles. The residual graph satisfies
the energy bound and the tail bound at every real threshold h ≥ 2C.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {d d' P C q c : ℝ} {J L : ℕ}

/-- Halve the row count threshold until it is below the test cutoff. -/
private theorem prune_one_scale (param : RectangleParams A B P d d' C q J L)
    (fr : RectangleFrame G A B P d d') (hc : C ≤ c) (n : ℕ)
    (bound : ∀ u ∈ A, ((rectangleRows G A u c).card : ℝ) < 2 ^ n) :
    ∃ H : SimpleGraph V,
      RectanglePlan G H A B P q (rectangleBudget A P d C J)
        (n * (A.card / P ^ (J + 2))) n ∧
      ∀ [DecidableRel H.Adj], ∀ u ∈ A,
        ((rectangleRows H A u c).card : ℝ) ≤ 2 * rectangleCut d C q c := by
  classical
  have hP : 0 < P := by linarith [param.large]
  have hd : 1 ≤ d := param.row_degree
  have hc' : 0 < c := by linarith [param.scale]
  induction n generalizing G with
  | zero =>
    refine ⟨G, RectanglePlan.skip (by positivity), ?_⟩
    intro inst u hu
    have h := bound u hu
    rw [pow_zero, Nat.cast_lt_one] at h
    have hq := param.density
    have hC := param.scale
    have hsmall : ∀ [i : DecidableRel G.Adj], (rectangleRows G A u c).card = 0 := by
      intro i
      convert h using 1
      congr
    rw [hsmall, Nat.cast_zero]
    unfold rectangleCut
    positivity
  | succ n ih =>
    by_cases hstop : 2 ^ n < rectangleCut d C q c
    · refine ⟨G, RectanglePlan.skip (by positivity), ?_⟩
      intro inst u hu
      have h := bound u hu
      rw [pow_succ'] at h
      convert h.le.trans (mul_le_mul_of_nonneg_left hstop.le (by norm_num : (0 : ℝ) ≤ 2)) using 1
      congr
    have hr : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hstep : ∃ H : SimpleGraph V,
        RectanglePlan G H A B P q (rectangleBudget A P d C J) (A.card / P ^ (J + 2)) 1 ∧
        ∀ [DecidableRel H.Adj], ∀ u ∈ A, ((rectangleRows H A u c).card : ℝ) < 2 ^ n := by
      by_cases hne : ∃ u ∈ A, 2 ^ n ≤ ((rectangleRows G A u c).card : ℝ)
      · apply param.step fr hr hc (le_of_not_gt hstop) _ hne
        intro u hu
        simpa only [pow_succ'] using bound u hu
      · refine ⟨G, RectanglePlan.skip (by positivity), ?_⟩
        intro inst u hu
        by_contra! h
        exact hne ⟨u, hu, by convert h using 1; congr⟩
    obtain ⟨H, hplan, hbound⟩ := hstep
    obtain ⟨K, hnext, hfinal⟩ := ih (fr.mono hplan.sub) hbound
    refine ⟨K, ?_, hfinal⟩
    convert hplan.trans hnext using 1
    · push_cast; ring
    · omega

/-- Process the dyadic codegree scales in increasing order. A later
deletion cannot invalidate the cumulative caps at an earlier scale. -/
private theorem prune_scales (param : RectangleParams A B P d d' C q J L)
    (fr : RectangleFrame G A B P d d') (k : ℕ) :
    ∃ H : SimpleGraph V,
      RectanglePlan G H A B P q (rectangleBudget A P d C J)
        (k * (L * (A.card / P ^ (J + 2)))) (k * L) ∧
      ∀ [DecidableRel H.Adj], RectangleCaps H A d C q k := by
  classical
  have hP : 0 < P := by linarith [param.large]
  induction k with
  | zero =>
    refine ⟨G, RectanglePlan.skip (by positivity), ?_⟩
    intro _ k hk
    omega
  | succ k ih =>
    obtain ⟨H, hplan, hcaps⟩ := ih
    have hC := param.scale
    have hc : C ≤ C * 2 ^ k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have hbound (u : V) (_ : u ∈ A) :
        ((rectangleRows H A u (C * 2 ^ k)).card : ℝ) < 2 ^ L :=
      lt_of_le_of_lt (by exact_mod_cast card_le_univ (rectangleRows H A u (C * 2 ^ k))) param.levels
    obtain ⟨K, hnext, hfinal⟩ := prune_one_scale param (fr.mono hplan.sub) hc L hbound
    refine ⟨K, ?_, ?_⟩
    · convert hplan.trans hnext using 1
      · push_cast; ring
      · rw [Nat.succ_mul]
    · intro inst i hi u hu
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact (RectangleCaps.mono hcaps hnext.sub) i hlt u hu
      · subst i
        exact hfinal u hu

/-- The full deterministic pruning plan. Its set of exceptional rows and
the covered collisions are exposed by RectanglePlan.collision_cover. -/
theorem exists_rectanglePruning (param : RectangleParams A B P d d' C q J L)
    (fr : RectangleFrame G A B P d d') :
    ∃ H : SimpleGraph V,
      RectanglePlan G H A B P q (rectangleBudget A P d C J)
        (A.card / P ^ J) (L ^ 2) ∧
      ∀ [DecidableRel H.Adj], RectangleCaps H A d C q L := by
  classical
  obtain ⟨H, hplan, hcaps⟩ := prune_scales param fr L
  refine ⟨H, hplan.weaken ?_ (by rw [sq]), hcaps⟩
  have hp : 0 < P := by linarith [param.large]
  have hl := param.logarithm
  calc
    _ ≤ P * (P * (A.card / P ^ (J + 2))) := by gcongr
    _ = _ := by field_simp; ring

/-- Both conclusions in Theorem 1 and a trace of the tests and exceptional
rows accounting for every removed edge. The sum of squares bound includes
the diagonal, and the tail conclusion holds simultaneously for every h. -/
theorem exists_rectanglePruning_bounds (param : RectangleParams A B P d d' C q J L)
    (fr : RectangleFrame G A B P d d') :
    ∃ H : SimpleGraph V,
      RectanglePlan G H A B P q (rectangleBudget A P d C J)
        (A.card / P ^ J) (L ^ 2) ∧
      ∀ [DecidableRel H.Adj], ∀ u ∈ A,
        (∑ v ∈ A, rowCodegree H u v ^ 2 ≤
          P ^ 6 * (d * d' * C + d ^ 2 * C + Real.sqrt (d ^ 3 * d' * q * C ^ 3))) ∧
        ∀ h : ℝ, 2 * C ≤ h →
          ∑ v ∈ A with h ≤ rowCodegree H u v, rowCodegree H u v ≤
            P ^ 3 * (d * C + d ^ 2 * q * C ^ 3 / h ^ 2) := by
  obtain ⟨H, hplan, hcaps⟩ := exists_rectanglePruning param fr
  have hc := param.scale
  have hl : (Fintype.card V : ℝ) < C * 2 ^ L :=
    param.levels.trans_le (le_mul_of_one_le_left (by positivity) hc)
  have hd := param.row_degree
  have hd' := param.col_degree
  refine ⟨H, hplan, ?_⟩
  intro inst u hu
  exact ⟨RectangleCaps.energy hcaps (fr.mono hplan.sub) (by linarith) (by linarith)
    (by linarith) param.density param.large param.logarithm hl hu,
    fun _ hh => RectangleCaps.tail hcaps (by linarith) (by linarith)
      param.density param.large param.logarithm hl hu hh⟩

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
