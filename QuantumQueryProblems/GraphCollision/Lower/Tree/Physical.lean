import QuantumQueryProblems.GraphCollision.Lower.Tree.Planting

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Concrete tree adversary in physical input coordinates

The matrix is specified on finite bit strings. The only norm premise of the
resulting finite reduction is the denominator. Its positive and negative
supports, the orthogonality of the product tests and the exact vacuum
coefficient are proved directly.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {I V J E : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

/-- Physical marks are diagonal. -/
def physical (read : I → V → Bool) : Marks V I where
  P := bitDiag read
  symm := fun _ => by simp [bitDiag]
  idem := fun v => by
    rw [bitDiag, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by split <;> simp)
  comm := fun v w => by
    rw [bitDiag, bitDiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => mul_comm _ _)

theorem physical_negative {G : SimpleGraph V} {read : I → V → Bool}
    (h : ∀ i, ¬ HasCollision G (read i)) : (physical read).Negative G := by
  intro u v huv
  simp only [physical, bitDiag, diagonal_mul_diagonal]
  rw [← diagonal_zero]
  refine congrArg diagonal (funext fun i => ?_)
  by_cases hu : read i u = true
  · have hv : read i v ≠ true := fun hv => h i ⟨u,v,huv,hu,hv⟩
    simp [hv]
  simp [hu]

theorem physical_positive {G : SimpleGraph V} {read : I → V → Bool}
    (h : ∀ i, HasCollision G (read i)) : (physical read).Positive G := by
  intro i
  obtain ⟨u,v,huv,hu,hv⟩ := h i
  refine ⟨u,v,huv,?_,?_⟩
  all_goals
    intro j
    by_cases he : j = i
    · subst j
      simp [physical, bitDiag, *]
    simp [physical, bitDiag, he, one_apply_ne he]

/-- The orthogonal test selecting one unit direction per edge. -/
def rowTests (f : E → I → ℝ) : Matrix E (E × I) ℝ :=
  of fun e w => if e = w.1 then f e w.2 else 0

theorem rowTests_norm_le {f : E → I → ℝ} (hf : ∀ e, ∑ i, f e i * f e i = 1) :
    ‖rowTests f‖ ≤ 1 := by
  rw [← transpose_norm]
  apply norm_le_one_of_transpose_mul
  ext e d
  rw [transpose_transpose, mul_apply, Fintype.sum_prod_type]
  by_cases he : e = d
  · subst d
    simp [rowTests, hf]
  simp [rowTests, one_apply_ne he, he]

theorem rowTests_apply (f : E → I → ℝ) (A : E → Matrix I J ℝ) (e : E) (j : J) :
    (rowTests f * (of fun (w : E × I) i => A w.1 w.2 i)) e j = ∑ x, f e x * A e x j := by
  simp [mul_apply, rowTests, Fintype.sum_prod_type]

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

scoped instance stringDecEq : DecidableEq (StringIdx A X Y) := inferInstance

namespace Design

variable (D : Design A X Y)

scoped instance edgeDecEq : DecidableEq D.edges := inferInstance

/-- The mark oracle on the physical columns. -/
def negMarks : Marks (A ⊕ (Path X × Y)) (StringIdx A X Y) :=
  physical fun x => D.negRead (raw x)

/-- The mark oracle on the physical rows. -/
def posMarks : Marks (A ⊕ (Path X × Y)) (D.edges × StringIdx A X Y) :=
  physical fun w => D.posRead w.1 (raw w.2)

theorem negMarks_negative : D.negMarks.Negative D.graph :=
  physical_negative fun _ => D.no_collision _

theorem posMarks_positive : D.posMarks.Positive D.graph :=
  physical_positive fun w => (graphCollision_eq_true_iff _).mp (D.pos_graph w.1 _)

/-- A weight on positive indices. -/
abbrev Weight := ∀ e : D.edges, D.Row e → ℝ

/-- The planted block, including both the correction and the cutoffs. -/
def block (p r s : ℝ) (w : D.Weight) (e : D.edges) :
    Matrix (StringIdx A X Y) (StringIdx A X Y) ℝ :=
  D.positiveMat p r s e * diagonal (w e) *
    ((D.plant p r s e)ᵀ + (D.correction p r s e)ᵀ)

/-- The full rectangular matrix. -/
def gamma (p r s : ℝ) (w : D.Weight) :
    Matrix (D.edges × StringIdx A X Y) (StringIdx A X Y) ℝ :=
  of fun y x => D.block p r s w y.1 y.2 x

def vacTests (p r s : ℝ) (e : D.edges) (x : StringIdx A X Y) :=
  D.positiveMat p r s e x (D.emptyPos e)

theorem vacTests_unit {p r s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    ∑ x, D.vacTests p r s e x * D.vacTests p r s e x = 1 := by
  have h := D.positiveMat_iso hp hp' hr hr' hs hs' e
  simpa only [vacTests, mul_apply, transpose_apply, one_apply_eq] using
    congrFun (congrFun h (D.emptyPos e)) (D.emptyPos e)

theorem test_rows {p r s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (w : D.Weight) (hw : ∀ e, w e (D.emptyPos e) = 1)
    (e : D.edges) (x : StringIdx A X Y) :
    (rowTests (D.vacTests p r s) * D.gamma p r s w) e x =
      ((D.plant p r s e)ᵀ + (D.correction p r s e)ᵀ) (D.emptyPos e) x := by
  rw [gamma, rowTests_apply]
  change ((D.positiveMat p r s e)ᵀ * D.block p r s w e) (D.emptyPos e) x = _
  rw [block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.positiveMat_iso hp hp' hr hr' hs hs',
    Matrix.one_mul, diagonal_mul, hw, one_mul]

theorem gamma_witness (h : D.Regular z d) {p r s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (w : D.Weight) (hw : ∀ e, w e (D.emptyPos e) = 1) :
    Witness (D.gamma p r s w) D.edges (vacuum p r s z k d) := by
  let R := prodMat (defaultFactor (A := A) (X := X) (Y := Y) p r s)
  refine ⟨rowTests (D.vacTests p r s), R, rowTests_norm_le (D.vacTests_unit hp hp' hr hr' hs hs'),
    norm_le_one_of_transpose_mul (default_iso hp hp' hr hr' hs hs'), ?_⟩
  intro e
  calc
    _ = (((D.plant p r s e)ᵀ + (D.correction p r s e)ᵀ) * R) (D.emptyPos e) () := by
      rw [mul_apply, mul_apply]
      exact sum_congr rfl fun x _ => by rw [D.test_rows hp hp' hr hr' hs hs' w hw]
    _ = _ := by
      unfold R
      rw [Matrix.add_mul, D.correction_empty hs hs', add_zero, D.plant_empty h hp hp' hr hr' hs hs']

/-- Uniform denominator estimate for a specified design and specified weights. -/
def Denominator (p r s : ℝ) (w : D.Weight) : Prop :=
  ∀ v, ‖queryDiff D.posMarks D.negMarks (D.gamma p r s w) v‖ ≤ 16

/-- All conditions other than the norm estimate are scalar or degree identities. -/
theorem certificate (h : D.Regular z d) {p r s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (hd : 1 ≤ d)
    (hzr : z * r = Real.log z / 10) (hds : d * s = Real.log z / 10)
    (hbal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s)
    (w : D.Weight) (hw : ∀ e, w e (D.emptyPos e) = 1) (hb : D.Denominator p r s w) :
    Certificate D.graph (Fintype.card A) z k := by
  refine ⟨_, _, _, _, _, _, _, _, _, D.posMarks, D.negMarks, D.gamma p r s w, p, r, s, d,
    D.posMarks_positive, D.negMarks_negative, ?_, hp, hr, hr', hs, hs', hd, hzr, hds, hbal,
    D.gamma_witness h hp hp' hr hr' hs (by linarith) w hw, hb⟩
  rw [Fintype.card_coe, h.card_edges]

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
