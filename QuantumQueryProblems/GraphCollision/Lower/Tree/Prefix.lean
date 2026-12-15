import QuantumQueryProblems.GraphCollision.Lower.Tree.Charge

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The commutator cost at one prefix

The contribution of the default point sector is bounded using the number
of edges in the prefix. The two other contributions are charged to the
marker they add. The theorem keeps the untruncated, weighted movement
bound for one physical edge as its only operator hypothesis.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s H b : ℝ} {e : D.edges} {i : Fin (k + 1)} {t : Path X}

def descendants (i : Fin (k + 1)) (t : Path X) (Y : Type) [Fintype Y] :=
  (Fintype.piFinset (fun j => if j.val < i.val then {t j} else univ)) ×ˢ (univ : Finset Y)

theorem mem_descendants (i : Fin (k + 1)) (t : Path X) (y : Path X × Y) :
    y ∈ descendants i t Y ↔ Shared i t y.1 := by
  rw [descendants, mem_product, Fintype.mem_piFinset, and_iff_left (mem_univ _)]
  constructor
  · intro h j hj
    simpa [hj, eq_comm] using h j
  · intro h j
    split
    · exact mem_singleton.mpr (h j ‹_›).symm
    exact mem_univ _

theorem LeftBound.default {D : Design A X Y} {F : D.LeftFamily}
    (L : D.LeftBound F t i H b) (hh : 1 ≤ H) (sp : D.Sparse z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖stack (fun e => F e * (D.plantZero p r s e)ᵀ)‖ ≤
      √(2 * ((z : ℝ) ^ k * d) * (descendants i t Y).card * (b ^ 2 * p)) := by
  let S := D.incident (descendants i t Y)
  refine stack_norm _ (by positivity) ?_
  rw [Real.sq_sqrt (by positivity), ← sum_subset (subset_univ S) (fun e _ he => ?_)]
  · have ht := D.incident_le sp (descendants i t Y)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro e he
    have hU := norm_le_one_of_transpose_mul (D.positiveMat_iso hp hp' hr hr' hs hs' e)
    have hu : ‖(D.plantZero p r s e)ᵀ‖ ≤ √p := by
      rw [transpose_norm, plantZero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) hU
    have h := (l2_opNorm_mul _ _).trans (mul_le_mul (L.norm hh e) hu (norm_nonneg _)
      ((norm_nonneg _).trans (L.norm hh e)))
    simpa only [mul_pow, Real.sq_sqrt hp] using pow_le_pow_left₀ (norm_nonneg _) h 2
  · have hn : ¬Shared i t e.1.2.1 := fun a => he
      (mem_filter.mpr ⟨mem_univ _, (mem_descendants _ _ _).mpr a⟩)
    simp [L.zero e hn]

def commuteAt (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (i : Fin (k + 1)) (e : D.edges) :=
  (D.readOp v e * D.levelOp p r s h i e - D.levelOp p r s h i e * D.readOp v e) *
    D.positiveMat p r s e

def weightedMovement (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (i : Fin (k + 1)) (e : D.edges) :=
  D.commuteAt p r s h v i e * diagonal (fun j => 1 + (D.count e j i : ℝ) / h i)

/-- Products in the telescope may repeat levels. -/
def rightWeight (h : Fin (k + 1) → ℝ) (e : D.edges) (l : List (Fin (k + 1))) (j : D.Row e) :=
  (l.map (fun u => phi (D.count e j u / h u))).prod * D.partialWeight h ∅ e j

lemma rightWeight_le (h : Fin (k + 1) → ℝ) (e : D.edges) (l : List (Fin (k + 1))) (j : D.Row e) :
    |D.rightWeight h e l j| ≤ 1 := by
  induction l with
  | nil =>
    simp only [rightWeight, List.map_nil, List.prod_nil, one_mul, partialWeight, prod_empty]
    split <;> simp
  | cons i l ih =>
    rw [rightWeight, List.map_cons, List.prod_cons, mul_assoc, abs_mul,
      abs_of_nonneg (phi_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (phi_le_one _)).trans ih

theorem right_levels (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (l : List (Fin (k + 1))) (e : D.edges) :
    applyCuts (D.levelOp p r s h) (D.block p r s (D.partialWeight h ∅)) l e =
      D.positiveMat p r s e * diagonal (D.rightWeight h e l) *
        ((D.plant p r s e)ᵀ + (D.correction p r s e)ᵀ) := by
  induction l with
  | nil =>
    rw [applyCuts_nil, block]
    have he : D.rightWeight h e [] = D.partialWeight h ∅ e := by ext; simp [rightWeight]
    rw [he]
  | cons i l ih =>
    rw [applyCuts_cons, ih, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      D.level_mul_basis hp hp' hr hr' hs hs', Matrix.mul_assoc (D.positiveMat _ _ _ _),
      cut, diagonal_mul_diagonal]
    have he : (fun j => phi (D.count e j i / h i) * D.rightWeight h e l j) =
        D.rightWeight h e (i :: l) := by ext; simp [rightWeight, mul_assoc]
    rw [he]

open Classical in
def charged (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (i : Fin (k + 1)) (t : Path X) (l : List (Fin (k + 1))) : D.LeftFamily :=
  fun e => if Shared i t e.1.2.1 ∧ D.away v e then
    D.commuteAt p r s h v i e * diagonal (D.rightWeight h e l) else 0

theorem charged_bound (p r s : ℝ) (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y))
    (i : Fin (k + 1)) (t : Path X) (l : List (Fin (k + 1))) (hb : 0 ≤ b)
    (hm : ∀ e, D.away v e → ‖D.weightedMovement p r s h v i e‖ ≤ b) :
    D.LeftBound (D.charged p r s h v i t l) t i (h i) b := by
  classical
  refine ⟨fun e hn => by simp [charged, hn], fun e => ?_⟩
  rw [charged]
  split
  next he =>
    have heq : diagonal (D.rightWeight h e l) *
        diagonal (fun j => 1 + (D.count e j i : ℝ) / h i) =
        diagonal (fun j => 1 + (D.count e j i : ℝ) / h i) * diagonal (D.rightWeight h e l) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun _ => mul_comm _ _)
    rw [Matrix.mul_assoc, heq, ← Matrix.mul_assoc]
    refine (l2_opNorm_mul (D.weightedMovement p r s h v i e)
      (diagonal (D.rightWeight h e l))).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_diag_le (D.rightWeight_le _ _ _))).trans
      (hm e he.2)
  rw [Matrix.zero_mul, norm_zero]
  exact hb


def prefixCost (d Δ H p b n : ℝ) :=
  √(2 * Δ * n * (b ^ 2 * p)) + √(d * H * b ^ 2) + √(2 * Δ * H * b ^ 2)

theorem prefix_bound (reg : D.Regular z d) (sp : D.Sparse z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : Fin (k + 1) → ℝ) (v : A ⊕ (Path X × Y)) (i : Fin (k + 1)) (hh : 1 ≤ h i)
    (t : Path X) (l : List (Fin (k + 1))) (hb : 0 ≤ b)
    (hm : ∀ e, D.away v e → ‖D.weightedMovement p r s h v i e‖ ≤ b) :
    ‖stack (onlyOn (fun e : D.edges => Shared i t e.1.2.1) (D.moving p r s h v i l))‖ ≤
      prefixCost d ((z : ℝ) ^ k * d) (h i) p b (descendants i t Y).card := by
  classical
  let F := D.charged p r s h v i t l
  have L := D.charged_bound p r s h v i t l hb hm
  have he (e : D.edges) :
      onlyOn (fun e : D.edges => Shared i t e.1.2.1) (D.moving p r s h v i l) e =
        F e * (D.plantZero p r s e)ᵀ + F e * (D.plantOne p r s e)ᵀ +
        F e * (D.correction p r s e)ᵀ := by
    unfold F charged moving cutError bare
    rw [applyCuts_onlyOn]
    by_cases ht : Shared i t e.1.2.1
    · by_cases ha : D.away v e
      · simp only [onlyOn, ite_eq_left ht, ite_eq_left ha, ite_eq_left (And.intro ht ha),
          D.right_levels hp hp' hr hr' hs hs', D.plant_eq hp hp', transpose_add, Matrix.mul_add,
          commuteAt, Matrix.mul_assoc]
      simp [onlyOn, ha]
    simp [onlyOn, ht]
  rw [funext he, stack_add, stack_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (L.marked hh sp hp hp' hr hr' hs hs'))
  exact (norm_add_le _ _).trans (add_le_add (L.default hh sp hp hp' hr hr' hs hs')
    (L.assigned hh reg hp hp' hr hr' hs hs'))

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
