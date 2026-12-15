import QuantumQueryProblems.GraphCollision.Lower.Tree.Levels

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Queries away from the planted endpoint and deleted points

For a point we charge one prefix for each of its selected paths. For a label
there is just one path to charge. The prefix norms already include all the
edges below a single prefix. The only other charge is the query on the
uncut maps followed by the full product of cutoffs.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ}

/-- Rows on which the point survives, or the label is different. -/
def away (v : A ⊕ (Path X × Y)) (e : D.edges) : Prop :=
  match v with
  | .inl a => ¬ D.Hit a e.1.2
  | .inr y => e.1.2 ≠ y

def queryPaths : A ⊕ (Path X × Y) → Finset (Path X)
  | .inl a => D.paths a
  | .inr y => {y.1}

theorem queryPaths_le (hr : D.Regular z d) (hz : 1 ≤ z) (v : A ⊕ (Path X × Y)) :
    (D.queryPaths v).card ≤ z ^ k := by
  cases v with
  | inl a => exact (hr.card_paths a).le
  | inr y => exact (card_singleton _).trans_le (one_le_pow₀ hz)

def bare (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y)) :=
  onlyOn (D.away v) (D.block p r s (D.partialWeight h ∅))

def moving (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y)) :=
  cutError (D.readOp v) (D.levelOp p r s h) (D.bare p r s h v)

def direct (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y)) :=
  applyCuts (D.levelOp p r s h)
    (blockDiff (D.readOp v) (D.negMarks.P v) (D.bare p r s h v)) (stages k)

/-- The remaining local estimates for queries on surviving vertices.
The commutator bound concerns just one prefix at a single level. -/
structure AwayEstimates (p r s : ℝ) (h : Fin (k + 1) → ℝ) (z : ℕ)
    (v : A ⊕ (Path X × Y)) : Prop where
  support : ∀ i l e, D.moving p r s h v i l e ≠ 0 →
    ∃ t ∈ D.queryPaths v, Shared i t e.1.2.1
  prefixNorm : ∀ i l, ∀ t ∈ D.queryPaths v,
    ‖stack (onlyOn (fun e : D.edges => Shared i t e.1.2.1)
      (D.moving p r s h v i l))‖ ≤ 1 / (((k : ℝ) + 1) * (z : ℝ) ^ k)
  directNorm : ‖stack (D.direct p r s h v)‖ ≤ 3

variable {D}

theorem AwayEstimates.level {h : Fin (k + 1) → ℝ} {v : A ⊕ (Path X × Y)}
    (he : D.AwayEstimates p r s h z v) (reg : D.Regular z d) (hz : 1 ≤ z)
    (i : Fin (k + 1)) (l : List (Fin (k + 1))) :
    ‖stack (D.moving p r s h v i l)‖ ≤ 1 / ((k : ℝ) + 1) := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  refine (stack_cover _ _ _ (he.support i l) (by positivity) (he.prefixNorm i l)).trans ?_
  have ht : ((D.queryPaths v).card : ℝ) ≤ (z : ℝ) ^ k := by
    exact_mod_cast D.queryPaths_le reg hz v
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem AwayEstimates.bound {h : Fin (k + 1) → ℝ} {v : A ⊕ (Path X × Y)}
    (he : D.AwayEstimates p r s h z v) (reg : D.Regular z d) (hz : 1 ≤ z)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖queryDiff D.posMarks D.negMarks
      (stack (onlyOn (D.away v) (D.block p r s (D.weights h)))) v‖ ≤ 4 := by
  rw [D.split_diff, ← D.apply_levels hp hp' hr hr' hs hs' h]
  refine (telescope_bound (D.readOp v) (D.negMarks.P v) (D.levelOp p r s h)
    (D.bare p r s h v) (D.levelOp_norm hp hp' hr hr' hs hs' h)
    (he.level reg hz) _ he.directNorm).trans ?_
  simp only [stages, length_toList, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  field_simp
  linarith

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
