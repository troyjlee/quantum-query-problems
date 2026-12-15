import QuantumQueryProblems.GraphCollision.Lower.Adversary
import QuantumQueryProblems.GraphCollision.Padding
import Mathlib.Data.Matrix.ColumnRowPartitioned

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Graph collision adversaries in a basis of hidden indices

On either side of the adversary, each vertex is read by an orthogonal projection.
Refining one projection at a time gives an isometry to a space of ordinary Boolean
inputs, possibly repeated. The masked norm is then bounded by the norm of the
difference between applying the query on the left and applying it on the right.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {V W I J Y X : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- The mark projections in an arbitrary basis of the input space. -/
structure Marks (V I : Type) [Fintype I] where
  P : V → Matrix I I ℝ
  symm : ∀ v, (P v)ᵀ = P v
  idem : ∀ v, P v * P v = P v
  comm : ∀ v w, P v * P w = P w * P v

/-- A diagonal query of a Boolean vertex mark. -/
def bitDiag (read : Y → V → Bool) (v : V) : Matrix Y Y ℝ :=
  diagonal fun y => if read y v then 1 else 0

private theorem split_step (U : Matrix Y I ℝ) (P : Matrix I I ℝ)
    (hU : Uᵀ * U = 1) (hs : Pᵀ = P) (hp : P * P = P) :
    let B := fromRows (U * P) (U * (1 - P))
    Bᵀ * B = 1 := by
  dsimp only
  rw [transpose_fromRows, fromCols_mul_fromRows, transpose_mul, transpose_mul, hs,
    transpose_sub, transpose_one, hs, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, Matrix.one_mul, hp, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, hp]
  abel

private theorem refine_step (M : Marks V I) (v : V) (R : Matrix Y I ℝ)
    (read : Y → V → Bool) (x : V)
    (hx : x = v ∨ R * M.P x = bitDiag read x * R) :
    let B := fromRows (R * M.P v) (R * (1 - M.P v))
    let read' : Y ⊕ Y → V → Bool := Sum.elim
      (fun y w => if w = v then true else read y w)
      (fun y w => if w = v then false else read y w)
    B * M.P x = bitDiag read' x * B := by
  dsimp only
  rw [fromRows_mul]
  by_cases h : x = v
  · subst x
    rw [Matrix.mul_assoc, M.idem, Matrix.mul_assoc R (1 - _), Matrix.sub_mul,
      Matrix.one_mul, M.idem, sub_self, Matrix.mul_zero]
    ext (y | y) i <;> simp [bitDiag]
  have h1 := hx.resolve_left h
  have h2 : M.P v * M.P x = M.P x * M.P v := M.comm _ _
  have h3 : (1 - M.P v) * M.P x = M.P x * (1 - M.P v) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, h2, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc R, h1, Matrix.mul_assoc,
      Matrix.mul_assoc R, h3, ← Matrix.mul_assoc R, h1, Matrix.mul_assoc (bitDiag read x) R]
  ext (y | y) i <;> simp [bitDiag,h]

private theorem Marks.refine (M : Marks V I) (s : Finset V) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (R : Matrix A I ℝ) (read : A → V → Bool), Rᵀ * R = 1 ∧
      ∀ v ∈ s, R * M.P v = bitDiag read v * R := by
  induction s using Finset.induction_on with
  | empty => exact ⟨I, inferInstance, inferInstance, 1, fun _ _ => false, by simp, by simp⟩
  | @insert v s _ ih =>
    obtain ⟨A, fA, dA, R, read, hR, hread⟩ := ih
    refine ⟨A ⊕ A, inferInstance, inferInstance,
      fromRows (R * M.P v) (R * (1 - M.P v)), Sum.elim
        (fun a w => if w = v then true else read a w)
        (fun a w => if w = v then false else read a w),
      split_step _ _ hR (M.symm _) (M.idem _), ?_⟩
    intro x hx
    exact refine_step M v R read x ((mem_insert.mp hx).imp_right (hread x))

/-- An isometric representation by physical inputs. Different rows can have the same input. -/
structure Readout (M : Marks V I) (A : Type) [Fintype A] [DecidableEq A] where
  R : Matrix A I ℝ
  read : A → V → Bool
  iso : Rᵀ * R = 1
  eig : ∀ v, R * M.P v = bitDiag read v * R
  active : ∀ a, ∃ i, R a i ≠ 0

/-- Resolve all commuting queries, and discard identically zero rows. -/
theorem Marks.readout (M : Marks V I) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A), Nonempty (Readout M A) := by
  classical
  obtain ⟨A, fA, dA, R, read, hR, hread⟩ := M.refine univ
  let good (a : A) := ∃ i, R a i ≠ 0
  let R' : Matrix (Subtype good) I ℝ := of fun a i => R a.1 i
  refine ⟨Subtype good, inferInstance, inferInstance,
    ⟨⟨R', fun a => read a.1, ?_, ?_, fun a => a.2⟩⟩⟩
  · ext i j
    have hsum := Fintype.sum_subtype_add_sum_subtype good (fun a => R a i * R a j)
    have hzero : ∑ a : {a // ¬ good a}, R a.1 i * R a.1 j = 0 := by
      apply sum_eq_zero
      intro a _
      exact mul_eq_zero_of_left (by_contra fun h => a.2 ⟨i, h⟩) _
    rw [hzero, add_zero] at hsum
    exact hsum.trans (congrFun (congrFun hR i) j)
  · intro v
    ext a i
    rw [bitDiag, diagonal_mul]
    have h := congrFun (congrFun (hread v (mem_univ _)) a.1) i
    rw [bitDiag, diagonal_mul] at h
    exact h

variable {G : SimpleGraph V} [DecidableRel G.Adj] {M : Marks V I} {N : Marks V J}

/-- In a negative block, adjacent mark projections have zero product. -/
def Marks.Negative (G : SimpleGraph V) (M : Marks V I) : Prop :=
  ∀ u v, G.Adj u v → M.P u * M.P v = 0

/-- Every positive basis coordinate has an edge with both marks fixed to one. -/
def Marks.Positive (G : SimpleGraph V) (M : Marks V I) : Prop :=
  ∀ i, ∃ u v, G.Adj u v ∧ (∀ j, M.P u j i = (1 : Matrix I I ℝ) j i) ∧
    (∀ j, M.P v j i = (1 : Matrix I I ℝ) j i)

theorem Readout.negative (r : Readout M X) (h : Marks.Negative G M) (x : X) :
    graphCollision G (r.read x) = false := by
  refine Bool.eq_false_iff.mpr fun hx => ?_
  obtain ⟨u,v,huv,hu,hv⟩ := (graphCollision_eq_true_iff _).mp hx
  obtain ⟨i,hi⟩ := r.active x
  have he : bitDiag r.read u * (bitDiag r.read v * r.R) = 0 := by
    rw [← r.eig v, ← Matrix.mul_assoc, ← r.eig u, Matrix.mul_assoc, h u v huv, Matrix.mul_zero]
  apply hi
  simpa [bitDiag, diagonal_mul, hu, hv] using congrFun (congrFun he x) i

theorem Readout.positive (r : Readout M Y) (h : Marks.Positive G M) (y : Y) :
    graphCollision G (r.read y) = true := by
  obtain ⟨i,hi⟩ := r.active y
  obtain ⟨u,v,huv,hu,hv⟩ := h i
  have mark (w : V) (hw : ∀ j, M.P w j i = (1 : Matrix I I ℝ) j i) :
      r.read y w = true := by
    have e : (r.R * M.P w) y i = (r.R * (1 : Matrix I I ℝ)) y i := by simp only [mul_apply, hw]
    rw [r.eig w, Matrix.mul_one, bitDiag, diagonal_mul] at e
    by_contra hfalse
    exact hi (by simpa [hfalse] using e.symm)
  exact (graphCollision_eq_true_iff _).mpr ⟨u,v,huv,mark _ hu,mark _ hv⟩

/-- Applying a query on the positive side minus applying it on the negative side. -/
def queryDiff (M : Marks V I) (N : Marks V J) (A : Matrix I J ℝ) (v : V) :=
  M.P v * A - A * N.P v

private theorem norm_transpose_eq (B : Matrix I J ℝ) : ‖Bᵀ‖ = ‖B‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose B

theorem Readout.norm_transfer (r : Readout M Y) (s : Readout N X) (A : Matrix I J ℝ) :
    ‖r.R * A * s.Rᵀ‖ = ‖A‖ := by
  have hr := norm_le_one_of_transpose_mul r.iso
  have hs := norm_le_one_of_transpose_mul s.iso
  have hrt := (norm_transpose_eq r.R).le.trans hr
  have hst := (norm_transpose_eq s.R).le.trans hs
  refine le_antisymm (norm_mul_mul_le hr hst) ?_
  have hh := norm_mul_mul_le (M := r.R * A * s.Rᵀ) hrt hs
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, r.iso, Matrix.one_mul,
    Matrix.mul_assoc, s.iso, Matrix.mul_one] at hh

theorem Readout.mask_le (r : Readout M Y) (s : Readout N X) (A : Matrix I J ℝ) (v : V) :
    ‖(r.R * A * s.Rᵀ) ⊙ rectDOn r.read s.read v‖ ≤ ‖queryDiff M N A v‖ := by
  let D : Matrix X X ℝ := diagonal fun x => if s.read x v then -1 else 1
  have hD : ‖D‖ ≤ 1 := by
    unfold D
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => by
      split <;> norm_num
  have ht : N.P v * s.Rᵀ = s.Rᵀ * bitDiag s.read v := by
    have h := congrArg Matrix.transpose (s.eig v)
    simpa [bitDiag, transpose_mul, N.symm] using h
  have eq : (r.R * A * s.Rᵀ) ⊙ rectDOn r.read s.read v =
      (r.R * queryDiff M N A v * s.Rᵀ) * D := by
    rw [queryDiff, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc r.R (M.P v), r.eig,
      Matrix.mul_assoc (bitDiag r.read v), Matrix.mul_assoc (bitDiag r.read v),
      ← Matrix.mul_assoc r.R A (N.P v), Matrix.mul_assoc (r.R * A) (N.P v), ht,
      ← Matrix.mul_assoc (r.R * A) _ (bitDiag s.read v)]
    ext y x
    cases hp : r.read y v <;> cases hn : s.read x v <;>
      simp [D, bitDiag, diagonal_mul, mul_diagonal, rectDOn, hp, hn]
  rw [eq]
  apply (l2_opNorm_mul _ _).trans
  rw [r.norm_transfer s]
  exact mul_le_of_le_one_right (norm_nonneg _) hD

/-- A graph collision adversary directly in hidden coordinates, with no choice of eigenbasis
in its statement. -/
theorem query_bound (hM : Marks.Positive G M) (hN : Marks.Negative G N)
    (A : Matrix I J ℝ) {c : ℝ} (hc : 0 < c) (h : ∀ v, ‖queryDiff M N A v‖ ≤ c) :
    (1 / 36 : ℝ) * (‖A‖ / c) ≤ boundedErrorQQuery (graphCollision G) := by
  obtain ⟨Y, fY, dY, ⟨r⟩⟩ := M.readout
  obtain ⟨X, fX, dX, ⟨s⟩⟩ := N.readout
  have b := le_boundedErrorQQuery_rect (graphCollision G) r.read s.read
    (r.positive hM) (s.negative hN) _ hc (fun v => (r.mask_le s A v).trans (h v))
  rwa [r.norm_transfer s] at b

/-- The same adversary under a relabelling with any number of isolated extra vertices. -/
theorem query_bound_map (hM : Marks.Positive G M) (hN : Marks.Negative G N)
    (A : Matrix I J ℝ) {c : ℝ} (hc : 0 < c) (h : ∀ v, ‖queryDiff M N A v‖ ≤ c)
    (e : V ↪ W) :
    (1 / 36 : ℝ) * (‖A‖ / c) ≤ boundedErrorQQuery (graphCollision (G.map e)) := by
  obtain ⟨Y, fY, dY, ⟨r⟩⟩ := M.readout
  obtain ⟨X, fX, dX, ⟨s⟩⟩ := N.readout
  have hmask : ∀ w, ‖(r.R * A * s.Rᵀ) ⊙ rectDOn (fun y => padInput e (r.read y))
      (fun x => padInput e (s.read x)) w‖ ≤ c := by
    intro w
    by_cases hw : ∃ v, e v = w
    · obtain ⟨v, rfl⟩ := hw
      rw [rectDOn_padInput_apply]
      exact (r.mask_le s A v).trans (h v)
    push Not at hw
    rw [rectDOn_padInput_of_forall_ne _ _ e hw, hadamard_zero, norm_zero]
    exact hc.le
  have b := le_boundedErrorQQuery_rect (graphCollision (G.map e))
    (fun y => padInput e (r.read y)) (fun x => padInput e (s.read x))
    (fun y => by rw [graphCollision_map_padInput]; exact r.positive hM y)
    (fun x => by rw [graphCollision_map_padInput]; exact s.negative hN x) _ hc hmask
  rwa [r.norm_transfer s] at b

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
