import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesPrograms
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesCost
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Average

/-!
# Operational rectangle deletion

The theorem combines the average-mark quantum search with the deterministic
pruning plan. Every deleted collision is either detected by the procedure
or has an endpoint among the specified exceptional rows.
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
variable {A B : Finset V} {P d d' C q t : ℝ} {J L s : ℕ}

/-- The rectangle pruning procedure has a fixed query cap independent of the
marks. Its failure probability is bounded by the number of batches times
the amplified failure probability per batch. -/
theorem exists_rectangleProcedure (param : RectangleParams A B P d d' C q J L)
    (fr : RectangleFrame G A B P d d') (hs : 1 ≤ s) :
    ∃ (H : SimpleGraph V) (X : Finset V),
      H ≤ G ∧ X ⊆ A ∧ (X.card : ℝ) ≤ A.card / P ^ J ∧
      (∀ [DecidableRel H.Adj], RectangleCaps H A d C q L) ∧
      Procedure (rectangleTestBudget (Fintype.card V) L s (rectangleBudget A P d C J))
        ((L : ℝ) ^ 2 * (1 / 2) ^ s) (rectanglePre G B P q) (rectanglePost G H X) := by
  classical
  obtain ⟨H, hplan, hcaps⟩ := exists_rectanglePruning param fr
  obtain ⟨X, hx, hX, prog⟩ := hplan.procedure (by positivity : (0 : ℝ) ≤ (1 / 2) ^ s)
    (fun F hF => hF.exists_averageTest_amplified G param.budget_nonneg hs)
  refine ⟨H, X, hplan.sub, hx, hX, @hcaps, ?_⟩
  rw [Nat.cast_pow] at prog
  exact prog

/-- Theorem 1 of graph-collision-structure.tex, with explicit logarithmic
overheads. The cost excludes further tests of H and the exceptional rows. -/
theorem exists_rectangleReduction (param : RectangleParams A B P d d' C q J L)
    (fr : RectangleFrame G A B P d d') (hs : 1 ≤ s)
    {m : ℝ} (hm : 0 < m) (ht : 1 ≤ t)
    (mass : (A.card : ℝ) * d = m) (scale : C = m / t ^ 2) :
    ∃ (H : SimpleGraph V) (X : Finset V),
      H ≤ G ∧ X ⊆ A ∧ (X.card : ℝ) ≤ A.card / P ^ J ∧
      (∀ [DecidableRel H.Adj], ∀ u ∈ A,
        (∑ v ∈ A, rowCodegree H u v ^ 2 ≤
          P ^ 6 * (d * d' * C + d ^ 2 * C + Real.sqrt (d ^ 3 * d' * q * C ^ 3))) ∧
        ∀ h : ℝ, 2 * C ≤ h →
          ∑ v ∈ A with h ≤ rowCodegree H u v, rowCodegree H u v ≤
            P ^ 3 * (d * C + d ^ 2 * q * C ^ 3 / h ^ 2)) ∧
      Procedure ⌊10 ^ 22 * (s : ℝ) * P ^ (J + 7) * t⌋₊
        ((L : ℝ) ^ 2 * (1 / 2) ^ s)
        (fun x => ¬HasCollision G x → ((B ∩ marked x).card : ℝ) ≤ P * B.card * q)
        (fun x (o : Bool) => if o then HasCollision G x else
          HasCollision G x → HasCollision H x ∨
            ∃ u ∈ X, ∃ v, G.Adj u v ∧ x u = true ∧ x v = true) := by
  obtain ⟨H, X, hsub, hx, hX, hcaps, prog⟩ := exists_rectangleProcedure param fr hs
  refine ⟨H, X, hsub, hx, hX, ?_, ?_⟩
  · intro inst u hu
    have hc := param.scale
    have hl : (Fintype.card V : ℝ) < C * 2 ^ L :=
      param.levels.trans_le (le_mul_of_one_le_left (by positivity) hc)
    have hd := param.row_degree
    have hd' := param.col_degree
    exact ⟨RectangleCaps.energy hcaps (fr.mono hsub) (by linarith) (by linarith)
      (by linarith) param.density param.large param.logarithm hl hu,
      fun _ hh => RectangleCaps.tail hcaps (by linarith) (by linarith)
        param.density param.large param.logarithm hl hu hh⟩
  · refine prog.weaken (fun _ => id) (fun _ _ _ => id) ?_ le_rfl
    exact Nat.le_floor (param.testBudget_le hm ht mass scale)

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
