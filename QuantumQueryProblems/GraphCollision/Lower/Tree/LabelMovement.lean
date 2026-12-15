import QuantumQueryProblems.GraphCollision.Lower.Tree.Compression
import QuantumQueryProblems.GraphCollision.Lower.Tree.Prefix

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Cost of a label query at a level of the tree

The path has k + 1 bits, hence at most 4^(k + 1) pairs of bit strings.
Each pair gives a partial matching. A nonzero change in the cutoff
forces at least one unmarked terminal, contributing the factor √s.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges} {x : Path X × Y}

theorem label_movement (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (i : Fin (k + 1))
    (hi : 0 < h i) (ha : D.away (.inr x) e) :
    ‖D.weightedMovement p r s h (.inr x) i e‖ ≤
      (4 : ℝ) ^ (k + 1) * (5 * ((k : ℝ) + 1) * √s / h i) := by
  let w (j : D.Row e) := (D.count e j i : ℝ)
  let Q := D.queryMatrix p r s (.inr x) e
  let M := (Q * cut w (h i) - cut w (h i) * Q) * rise w (h i)
  have he (j l : D.Row e) : M j l =
      (phi (w l / h i) - phi (w j / h i)) * (1 + w l / h i) * Q j l := by
    unfold M cut rise
    rw [ mul_diagonal, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    ring
  have haux (j l : D.Row e) (hn : M j l ≠ 0) : D.Along x j l :=
    D.query_along hp hp' hr hr' hs hs' ha (by rw [he] at hn; exact right_ne_zero_of_mul hn)
  refine (physical_commutator (D.readOp (.inr x) e) (D.positiveMat p r s e) Q (cut w (h i))
    (rise w (h i)) (D.positiveMat_iso hp hp' hr hr' hs hs' e)
    (D.query_invariant hp hp' hr hr' hs hs' _ ha)).trans ?_
  have hc : (Fintype.card (Bool × (Fin k → Bool)) : ℝ) ^ 2 = 4 ^ (k + 1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, prod_const, card_univ,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, pow_succ, pow_zero, one_mul]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
    ring
  rw [← hc]
  refine colored_bound M (D.pathTag x) (by positivity) ?_
    (fun u j l hj hl => D.tag_inj (haux u j hj).symm (haux u l hl).symm)
    (fun u j l hj hl => D.tag_inj (haux j u hj) (haux l u hl))
  intro j l
  by_cases hz : M j l = 0
  · rw [hz,abs_zero]; positivity
  have hj := D.label_change (haux j l hz) i
  have hl := D.label_change (haux j l hz).symm i
  have hw : |w l - w j| ≤ (k : ℝ) + 1 := by
    unfold w
    rw [abs_sub_le_iff]
    constructor
    · exact sub_le_iff_le_add'.mpr (by exact_mod_cast hl.1)
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast hj.1)
  have hq : |Q j l| ≤ √s := by
    have hu : j.1.2 (.inr x) = false ∨ l.1.2 (.inr x) = false := by
      rcases lt_trichotomy (D.count e l i) (D.count e j i) with h'|h'|h'
      · exact hj.2 h'
      · exact (hz (by simp [he,w,h'])).elim
      exact (hl.2 h').symm
    rcases hu with hu|hu
    · exact D.label_discount hp hp' hr hr' hs hs' ha hu _
    have heq : Q j l = Q l j := congrFun (congrFun (D.query_symm p r s (.inr x) e) l) j
    rw [heq]
    exact D.label_discount hp hp' hr hr' hs hs' ha hu _
  have hv := phi_weighted (x := w j / h i)
    (div_nonneg (show 0 ≤ w l by unfold w; positivity) hi.le)
  rw [abs_mul, abs_sub_comm, ← sub_div, abs_div, abs_of_pos hi, abs_sub_comm (w j)] at hv
  rw [he,abs_mul,abs_mul]
  refine (mul_le_mul hv hq (by positivity) (by positivity)).trans ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  gcongr

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
