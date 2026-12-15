import QuantumQueryProblems.GraphCollision.Lower.Tree.Families
import QuantumQueryProblems.GraphCollision.Lower.Tree.PlantOne

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The planted endpoint terms of the denominator

On a block planting a at the queried point, B is supported on negative inputs
where a is marked and is killed by the query mask. The surviving correction
is a stack of orthogonal directions. For a planted label, the term removing
the planted point has the same bound by orthogonality at that point register.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges}

theorem plant_support {x : StringIdx A X Y} {i : D.Row e} (hx : D.plant p r s e x i ≠ 0) :
    D.negRead (raw x) (.inl e.1.1) = true := by
  have hprod (v : A ⊕ Register X Y) : D.plantFactor p r s e i v (x v) ≠ 0 :=
    fun hv => hx (prod_eq_zero (mem_univ v) hv)
  have hf (h : Register X Y) (b : Bool) (hb : D.req e.1.1 e.1.2.1 h b) :
      x (.inr h) = b := by
    have hh : (D.positive e).forced i.1.1 h b := .inl hb
    by_contra hne
    exact hprod (.inr h) (by simp [plantFactor, (D.positive e).hidden_forced _ hh, hne])
  have hbit : x (.inl e.1.1) = true := by
    by_contra hn
    exact hprod _ (by simp [plantFactor, hn] : D.plantFactor p r s e i (.inl e.1.1) _ = 0)
  have hsib (l : Fin k) (g : X l) (hg : g ∈ D.pick l e.1.1) :
      x (.inr (.inl (child e.1.2.1 l g))) = decide (g = e.1.2.1 l) :=
    hf _ _ ⟨rfl,hg,rfl⟩
  have he := D.edge_hit e
  refine (D.neg_point _ _).mpr ⟨by simp [raw,hbit],e.1.2.1,(D.mem_paths _ _).mpr he.1,?_,?_,?_⟩
  · intro l
    simp [raw, hsib l _ (he.1 l)]
  · intro l g hg hm
    simpa [raw,hsib l g hg] using hm
  intro g hg
  have h := hf (.inr (e.1.2.1,g)) false ⟨rfl,hg,rfl⟩
  simp [raw,h]

theorem plant_point (p r s : ℝ) (e : D.edges) :
    (D.plant p r s e)ᵀ * D.negMarks.P (.inl e.1.1) = (D.plant p r s e)ᵀ := by
  ext i x
  by_cases hx : D.plant p r s e x i = 0
  · simp [negMarks, physical, bitDiag, mul_diagonal, hx]
  simp [negMarks, physical, bitDiag, mul_diagonal, D.plant_support hx]

def blockC (p r s : ℝ) (w : D.Weight) (e : D.edges) :=
  D.positiveMat p r s e * diagonal (w e) * (D.correction p r s e)ᵀ

theorem corr_stack_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (a : A) :
    ‖stack (onlyOn (fun e : D.edges => e.1.1 = a) (D.blockC p r s (D.weights h)))‖ ≤ 1 := by
  refine stack_orthogonal (fun e : D.edges => e.1.1 = a) (D.positiveMat p r s)
    (D.correction p r s) (D.weights h)
    (fun e => norm_le_one_of_transpose_mul (D.positiveMat_iso hp hp' hr hr' hs hs' e))
    (D.correction_iso hp hp' hr hr' hs hs') ?_ ?_
  · intro e f he hf hef i j hw
    exact D.corr_cross hp hp' r hs hs' (he.trans hf.symm) hef i j (D.clean_of_weight hw)
  intro e i
  rw [abs_of_nonneg (D.weights_nonneg _ _ _)]
  exact D.weights_le_one _ _ _

theorem one_stack_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (y : Path X × Y) :
    ‖stack (onlyOn (fun e : D.edges => e.1.2 = y) (D.blockOne p r s (D.weights h)))‖ ≤ 1 := by
  let P (e : D.edges) := e.1.2 = y
  let L := D.positiveMat p r s
  let R := D.excited p r s
  let B := onlyOn P (fun e => L e * diagonal (D.weights h e) * (R e)ᵀ)
  have hb : ‖stack B‖ ≤ 1 := by
    refine stack_orthogonal P L R (D.weights h)
      (fun e => norm_le_one_of_transpose_mul (D.positiveMat_iso hp hp' hr hr' hs hs' e))
      (D.excited_iso hp hp' hr hr' hs hs') ?_ ?_
    · intro e f he hf hef i j _
      exact D.excited_cross hp hp' r s (he.trans hf.symm) hef i j
    intro e i
    rw [abs_of_nonneg (D.weights_nonneg _ _ _)]
    exact D.weights_le_one _ _ _
  have heq : stack (onlyOn P (D.blockOne p r s (D.weights h))) = √(1-p) • stack B := by
    ext ⟨e,i⟩ j
    by_cases he : P e
    · simp [stack, onlyOn, he, blockOne, plantOne, B, L, R, Matrix.mul_smul]
    simp [stack, onlyOn, he, B]
  rw [heq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.sqrt_le_iff]; constructor <;>
    nlinarith)).trans hb

theorem diff_fixed (P : D.edges → Prop) (v : A ⊕ (Path X × Y))
    (A : D.edges → Matrix (StringIdx A X Y) (StringIdx A X Y) ℝ)
    (h : ∀ e, P e → ∀ x, D.posRead e (raw x) v = true) :
    queryDiff D.posMarks D.negMarks (stack (onlyOn P A)) v =
      stack (onlyOn P A) * (1 - D.negMarks.P v) := by
  have hpos : D.posMarks.P v * stack (onlyOn P A) = stack (onlyOn P A) := by
    ext ⟨e,x⟩ y
    by_cases he : P e
    · simp [posMarks, physical, bitDiag, diagonal_mul, h e he x]
    simp [posMarks, physical, bitDiag, diagonal_mul, stack, onlyOn, he]
  rw [queryDiff, hpos, Matrix.mul_sub, Matrix.mul_one]

theorem norm_complement (v : A ⊕ (Path X × Y)) : ‖1 - D.negMarks.P v‖ ≤ 1 := by
  have he : 1 - D.negMarks.P v =
      diagonal (fun x => if D.negRead (raw x) v then (0 : ℝ) else 1) := by
    ext x y
    by_cases h : x = y
    · subst y
      simp [negMarks, physical, bitDiag]
      split <;> norm_num
    simp [negMarks, physical, bitDiag, h]
  rw [he, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
  split <;> norm_num

theorem plantedPoint_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (a : A) :
    ‖queryDiff D.posMarks D.negMarks
      (stack (onlyOn (fun e : D.edges => e.1.1 = a) (D.block p r s (D.weights h))))
      (.inl a)‖ ≤ 1 := by
  rw [D.diff_fixed _ _ _ (fun e he x => by rw [← he]; exact (D.planted e _).1)]
  let P (e : D.edges) := e.1.1 = a
  have heq : stack (onlyOn P (D.block p r s (D.weights h))) * (1 - D.negMarks.P (.inl a)) =
      stack (onlyOn P (D.blockC p r s (D.weights h))) * (1 - D.negMarks.P (.inl a)) := by
    rw [stack_mul, stack_mul]
    apply congrArg stack
    funext e
    by_cases he : e.1.1 = a
    · have he' : P e := he
      simp only [onlyOn, ite_eq_left he', block, blockC, Matrix.mul_assoc, Matrix.add_mul,
        Matrix.mul_sub (D.plant p r s e)ᵀ, Matrix.mul_one]
      rw [← he, D.plant_point, sub_self, zero_add]
    simp [onlyOn, P, he]
  rw [heq]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (D.norm_complement _)).trans (D.corr_stack_le hp hp' hr hr' hs hs' h a))

theorem plantedLabel_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : Fin (k + 1) → ℝ) (y : Path X × Y) :
    ‖queryDiff D.posMarks D.negMarks
      (stack (onlyOn (fun e : D.edges => e.1.2 = y) (D.blockOne p r s (D.weights h))))
      (.inr y)‖ ≤ 1 := by
  rw [D.diff_fixed _ _ _ (fun e he x => by rw [← he]; exact (D.planted e _).2)]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (D.norm_complement _)).trans (D.one_stack_le hp hp' hr hr' hs hs' h y))

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
