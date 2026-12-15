import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedFactor
import QuantumQueryComplexity.Quantum.Amplitude.LabelSearch

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The equality mask for signed graph collision

A three-coordinate vector at each row encodes the outcomes of independently sampling
that row and recording its mark when sampled. Taking the tensor product gives the Gram
matrix of agreement on the sample. A modified tensor factor at one marked row inserts
the corresponding bit of the other input, with squared norm cost exactly the inverse
sampling rate. The complement of the Gram matrix is paid for by the first disagreement.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Signed

open QuantumQueryComplexity Finset

variable {V X Y : Type} [Fintype V] [DecidableEq V]

noncomputable section

/-- Agreement probability at rate `p` on the rows in `A`. -/
def mask (p : ℝ) (A : Finset V) (x y : V → Bool) : ℝ :=
  ∏ i ∈ A, if x i = y i then 1 else 1 - p

lemma mask_comm (p : ℝ) (A : Finset V) (x y : V → Bool) :
    mask p A x y = mask p A y x := by simp only [mask, eq_comm]

private def localVec (p : ℝ) (x : Bool) : Option Bool → ℝ
  | none => Real.sqrt (1 - p)
  | some b => if x = b then Real.sqrt p else 0

private lemma localVec_dot {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x y : Bool) :
    dot (localVec p x) (localVec p y) = if x = y then 1 else 1 - p := by
  cases x <;> cases y <;>
    simp [dot, Fintype.sum_option, localVec, Real.mul_self_sqrt h0,
      Real.mul_self_sqrt (sub_nonneg.mpr h1)]

private def pinVec (p : ℝ) : Option Bool → ℝ
  | some true => (Real.sqrt p)⁻¹
  | _ => 0

private lemma localVec_dot_pinVec {p : ℝ} (hp : 0 < p) (x : Bool) :
    dot (localVec p x) (pinVec p) = if x = true then 1 else 0 := by
  cases x <;> simp [dot, Fintype.sum_option, localVec,
    pinVec, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne']

private lemma pinVec_mass {p : ℝ} (hp : 0 < p) :
    dot (pinVec p) (pinVec p) = 1 / p := by
  simp [dot, Fintype.sum_option, pinVec, ← mul_inv,
    Real.mul_self_sqrt hp.le]

private def tensor (f : V → Option Bool → ℝ) (j : V → Option Bool) : ℝ :=
  ∏ i, f i (j i)

private lemma tensor_dot (f g : V → Option Bool → ℝ) :
    dot (tensor f) (tensor g) = ∏ i, dot (f i) (g i) := by
  simp only [dot, tensor, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => f i k * g i k)).symm

private def coord (p : ℝ) (A : Finset V) (x : V → Bool) (i : V) : Option Bool → ℝ :=
  localVec (if i ∈ A then p else 0) (x i)

/-- The unit tensor for the agreement mask. -/
def vec (p : ℝ) (A : Finset V) (x : V → Bool) : (V → Option Bool) → ℝ :=
  tensor (coord p A x)

/-- Pin a particular row to the sampled, marked outcome. -/
def pin (p : ℝ) (A : Finset V) (y : V → Bool) (v : V) : (V → Option Bool) → ℝ :=
  tensor (fun i => if i = v then pinVec p else coord p A y i)

variable {p : ℝ}

private lemma coord_dot (h0 : 0 < p) (h1 : p ≤ 1) (A : Finset V) (x y : V → Bool) (i : V) :
    dot (coord p A x i) (coord p A y i) =
      if i ∈ A then (if x i = y i then 1 else 1 - p) else 1 := by
  by_cases hi : i ∈ A
  · simp only [coord, ite_eq_left hi, localVec_dot h0.le h1]
  · simp [coord, hi, localVec_dot (p := 0) (by norm_num) (by norm_num)]

lemma vec_dot (h0 : 0 < p) (h1 : p ≤ 1) (A : Finset V) (x y : V → Bool) :
    dot (vec p A x) (vec p A y) = mask p A x y := by
  simp only [vec, tensor_dot, coord_dot h0 h1, prod_ite_mem, univ_inter, mask]

lemma vec_mass (h0 : 0 < p) (h1 : p ≤ 1) (A : Finset V) (x : V → Bool) :
    dot (vec p A x) (vec p A x) = 1 := by simp [vec_dot h0 h1, mask]

lemma pin_mass (h0 : 0 < p) (h1 : p ≤ 1) (A : Finset V) (y : V → Bool) (v : V) :
    dot (pin p A y v) (pin p A y v) = 1 / p := by
  rw [pin, tensor_dot, prod_eq_single v]
  · simp [pinVec_mass h0]
  · intro i _ hi
    simp [hi, coord_dot h0 h1]
  · simp

lemma vec_pin (h0 : 0 < p) (h1 : p ≤ 1) (A : Finset V) (x y : V → Bool) {v : V}
    (hv : v ∈ A) (hy : y v = true) :
    dot (vec p A x) (pin p A y v) = if x v = true then mask p A x y else 0 := by
  rw [vec, pin, tensor_dot]
  by_cases hx : x v = true
  · rw [ite_eq_left hx, ← vec_dot h0 h1, vec, vec, tensor_dot]
    apply prod_congr rfl
    intro i _
    by_cases hi : i = v
    · subst i
      rw [ite_eq_left rfl, coord_dot h0 h1, coord, ite_eq_left hv, localVec_dot_pinVec h0]
      simp [hx, hy, hv]
    · rw [ite_eq_right hi]
  · rw [ite_eq_right hx]
    exact prod_eq_zero (mem_univ v) (by simp [coord, hv, localVec_dot_pinVec h0, hx])

/-- Order the rows by insertion. The product before a particular row telescopes. -/
private lemma exists_before (A : Finset V) :
    ∃ before : V → Finset V, ∀ f : V → ℝ,
      ∑ i ∈ A, (1 - f i) * ∏ j ∈ before i, f j = 1 - ∏ i ∈ A, f i := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert v S hv ih =>
    obtain ⟨before, hb⟩ := ih
    refine ⟨fun i => if i = v then S else before i, fun f => ?_⟩
    dsimp only
    rw [sum_insert hv, prod_insert hv, ite_eq_left rfl]
    have heq : (∑ i ∈ S, (1 - f i) * ∏ j ∈ (if i = v then S else before i), f j)
        = 1 - ∏ j ∈ S, f j := by
      rw [← hb f]
      exact sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_of_not_mem hi hv)]
    rw [heq]
    ring

private def firstPart (p : ℝ) (A : Finset V) (before : V → Finset V) (x y : V → Bool) : ℝ :=
  ∑ i ∈ markedIn A x, if x i = y i then 0 else p * mask p (before i) x y

private lemma firstPart_factor (h0 : 0 < p) (h1 : p ≤ 1) (A : Finset V)
    (before : V → Finset V) (l : X → V → Bool) (r : Y → V → Bool) {R : ℝ}
    (hR : 0 ≤ R) (hl : ∀ x, ((markedIn A (l x)).card : ℝ) ≤ R) :
    Factor l r (fun x y => firstPart p A before (l x) (r y))
      (p * Real.sqrt (A.card * R)) := by
  rw [show p * Real.sqrt (A.card * R) = Real.sqrt (R * (A.card * p ^ 2)) by
    rw [show R * (A.card * p ^ 2) = p ^ 2 * (A.card * R) by ring,
      Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq h0.le]]
  refine Factor.support (fun x => markedIn A (l x)) (fun _ => A)
    (fun x i => vec p (before i) (l x)) (fun y i k => p * vec p (before i) (r y) k)
    ?_ hR (by positivity) ?_ ?_
  · intro x y
    have hsub : markedIn A (l x) ⊆ A := filter_subset _ _
    rw [inter_eq_left.mpr hsub]
    unfold firstPart
    apply sum_congr rfl
    intro i _
    have heq : dot (vec p (before i) (l x)) (fun k => p * vec p (before i) (r y) k)
        = p * mask p (before i) (l x) (r y) := by
      rw [← vec_dot h0 h1, dot, dot, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [heq]
  · intro x
    simpa only [vec_mass h0 h1, sum_const, nsmul_eq_mul, mul_one] using hl x
  · intro y
    simp only [dot_mul, vec_mass h0 h1, mul_one, sum_const, nsmul_eq_mul, sq, le_refl]

/-- First sampled disagreement, charging a mark to the input on which it occurs. -/
lemma complement_factor (h0 : 0 < p) (h1 : p ≤ 1) (A : Finset V)
    (l : X → V → Bool) (r : Y → V → Bool) {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ x, ((markedIn A (l x)).card : ℝ) ≤ R)
    (hr : ∀ y, ((markedIn A (r y)).card : ℝ) ≤ R) :
    Factor l r (fun x y => 1 - mask p A (l x) (r y))
      (2 * p * Real.sqrt (A.card * R)) := by
  obtain ⟨before, hb⟩ := exists_before A
  have g := (firstPart_factor h0 h1 A before l r hR hl).add
    (firstPart_factor h0 h1 A before r l hR hr).transpose
  rw [show 2 * p * Real.sqrt (A.card * R) =
    p * Real.sqrt (A.card * R) + p * Real.sqrt (A.card * R) by ring]
  refine g.congr fun x y => ?_
  dsimp only [firstPart, markedIn]
  rw [sum_filter, sum_filter, ← sum_add_distrib, mask,
    ← hb (fun i => if l x i = r y i then 1 else 1 - p)]
  apply sum_congr rfl
  intro i _
  rw [mask_comm p (before i) (r y) (l x)]
  cases hxi : l x i <;> cases hyi : r y i <;> simp [mask]

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Signed
