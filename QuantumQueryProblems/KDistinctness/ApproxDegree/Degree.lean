import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-! # Degree in an arbitrary family of coordinates

Finite differences control growth outside the simplex of feasible counts.
The Chebyshev extremal inequality then bounds how fast the average of a
low-degree polynomial can change near zero.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

lemma eval_one_U : ∀ m : ℕ, (Chebyshev.U ℝ (m : ℤ)).eval 1 = (m : ℝ) + 1 := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simp [Chebyshev.U_zero]
  | one =>
    simp [Chebyshev.U_one]
    norm_num
  | more m ih1 ih2 =>
    have hc2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    rw [hc2, Chebyshev.U_add_two]
    have hc1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hc1]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    rw [ih1, ih2]
    push_cast
    ring

lemma eval_one_derivative_T (d : ℕ) (hd : 1 ≤ d) :
    (Chebyshev.T ℝ (d : ℤ)).derivative.eval 1 = (d : ℝ) ^ 2 := by
  rw [Chebyshev.T_derivative_eq_U]
  rw [Polynomial.eval_mul, Polynomial.eval_intCast]
  rw [show ((d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) from by omega]
  rw [eval_one_U (d - 1)]
  have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    push_cast [Nat.cast_sub hd]
    ring
  rw [h1]
  push_cast
  ring

/-- Degree at most d in the coordinates v. -/
inductive Low {ι α : Type} (v : ι → α → ℝ) : ℕ → (α → ℝ) → Prop
  | const (d : ℕ) (r : ℝ) : Low v d (fun _ => r)
  | add {d f g} : Low v d f → Low v d g → Low v d (fun x => f x + g x)
  | step {d f} (i : ι) : Low v d f → Low v (d + 1) (fun x => v i x * f x)

namespace Low
variable {ι α κ β : Type} {v : ι → α → ℝ} {w : κ → β → ℝ}
  {d e : ℕ} {f g : α → ℝ}

theorem mono (h : Low v d f) (he : d ≤ e) : Low v e f := by
  induction h generalizing e with
  | const => exact .const ..
  | add _ _ ih ih' => exact .add (ih he) (ih' he)
  | step i _ ih =>
    cases e with
    | zero => omega
    | succ e => exact .step i (ih (by omega))

theorem coord (v : ι → α → ℝ) (i) : Low v 1 (v i) := by
  simpa using (step i (const (v := v) 0 1))

theorem scale (h : Low v d f) (c : ℝ) : Low v d (fun x => c * f x) := by
  induction h with
  | const => exact .const ..
  | add _ _ ih ih' => simpa only [mul_add] using ih.add ih'
  | step i _ ih => simpa only [mul_left_comm c] using ih.step i

theorem sub (h : Low v d f) (h' : Low v d g) : Low v d (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add (h'.scale (-1))

theorem mul (h : Low v d f) (h' : Low v e g) : Low v (d + e) (fun x => f x * g x) := by
  induction h with
  | const d c => exact (h'.scale c).mono (by omega)
  | add _ _ ih ih' => simpa only [add_mul] using ih.add ih'
  | @step d f i _ ih =>
    rw [show d + 1 + e = d + e + 1 by omega]
    simpa only [mul_assoc] using ih.step i

theorem sum {s : Finset κ} {p : κ → α → ℝ} (h : ∀ i ∈ s, Low v d (p i)) :
    Low v d (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (const (v := v) d 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem comp (h : Low v d f) (t : β → α) (hv : ∀ i, Low w 1 (fun y => v i (t y))) :
    Low w d (fun y => f (t y)) := by
  induction h with
  | const => exact .const ..
  | add _ _ ih ih' => exact ih.add ih'
  | @step d f i _ ih => rw [Nat.add_comm]; exact (hv i).mul ih

end Low

def coord {ι : Type} (i : ι) (x : ι → ℕ) : ℝ := x i

variable {ι : Type}

theorem translate_low {d : ℕ} {f : (ι → ℕ) → ℝ} (hf : Low coord d f) (y : ι → ℕ) :
    Low coord d (fun x => f (x + y)) := by
  apply hf.comp (fun x => x + y)
  intro i
  simpa [coord] using (Low.coord (coord (ι := ι)) i).add (.const 1 (y i))

theorem diff_low {d : ℕ} {f : (ι → ℕ) → ℝ} (hf : Low coord d f) (y : ι → ℕ) :
    Low coord (d - 1) (fun x => f (x + y) - f x) ∧
      (d = 0 → ∀ x, f (x + y) = f x) := by
  induction hf with
  | const d c => exact ⟨.const .., fun _ _ => rfl⟩
  | add _ _ ih ih' =>
    constructor
    · simp_rw [add_sub_add_comm]
      exact ih.1.add ih'.1
    · intro h x
      simp only [ih.2 h x, ih'.2 h x]
  | @step d f i hf ih =>
    refine ⟨?_, by omega⟩
    have h : Low coord d (fun x => coord i x * (f (x + y) - f x)) := by
      cases d with
      | zero => simpa [ih.2 rfl] using (Low.const (v := coord (ι := ι)) 0 0)
      | succ d => exact .step i ih.1
    rw [Nat.add_sub_cancel]
    convert h.add ((translate_low hf y).scale (y i)) using 1
    ext x
    simp [coord]
    ring

variable [Fintype ι]

def size (x : ι → ℕ) := ∑ i, x i

theorem split_size (x : ι → ℕ) (k : ℕ) (hk : k ≤ size x) :
    ∃ a b : ι → ℕ, a + b = x ∧ size b = k ∧ size a + k = size x := by
  classical
  induction k with
  | zero => exact ⟨x, 0, by simp [size]⟩
  | succ k ih =>
    obtain ⟨a, b, rfl, hb, ha⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
      by_contra! hu
      have hz : size a = 0 := sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hu j)
      omega
    let u : ι → ℕ := fun j => if j = i then 1 else 0
    have hu : size u = 1 := by simp [size, u]
    have he : (a - u) + u = a := by
      funext j
      simp only [Pi.add_apply, Pi.sub_apply, u]
      split <;> subst_vars <;> omega
    have hh : ∀ (p q : ι → ℕ), size (p + q) = size p + size q := by
      intro p q
      simp [size, sum_add_distrib]
    have he' := hh (a - u) u
    rw [he] at he'
    refine ⟨a - u, u + b, by rw [← add_assoc, he], ?_, ?_⟩
    · rw [hh, hu, hb, add_comm]
    · omega

/-- For a bound at x it suffices to control the part of the simplex below x.
This keeps all finite differences inside a promised multiplicity bound. -/
theorem extrapolate_box {B : ℕ} (hB : 0 < B) {t : ℝ} (ht : 0 ≤ t)
    (hr : 3 ≤ exp (t * B)) (x : ι → ℕ) {d : ℕ} {f : (ι → ℕ) → ℝ}
    (hf : Low coord d f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, y ≤ x → size y ≤ d * B → |f y| ≤ M) :
    |f x| ≤ M * exp (t * size x) := by
  induction x using WellFounded.induction (measure (size (ι := ι))).wf generalizing f d M with
  | h x ih =>
    by_cases hn : size x ≤ d * B
    · exact (hb x le_rfl hn).trans (le_mul_of_one_le_right hM (Real.one_le_exp (by positivity)))
    cases d with
    | zero =>
      rw [← zero_add x, (diff_low hf x).2 rfl]
      exact (hb 0 (fun i => Nat.zero_le _) (by simp [size])).trans
        (le_mul_of_one_le_right hM (one_le_exp (by positivity)))
    | succ d =>
      rw [Nat.succ_mul] at hn
      obtain ⟨a, b, hab, hb', ha⟩ := split_size x B (by omega)
      have hlt : size a < size x := by omega
      have hax : a ≤ x := by rw [← hab]; exact fun i => Nat.le_add_right ..
      have h₁ := ih a hlt hf hM (fun y hy => hb y (hy.trans hax))
      have h₂ := ih a hlt (diff_low hf b).1 (M := M + M) (by positivity)
        (by
          intro y hya hy
          have hsize : size (y + b) = size y + size b := by simp [size, sum_add_distrib]
          rw [Nat.add_sub_cancel] at hy
          rw [Nat.succ_mul] at hb
          have hle : y + b ≤ x := by rw [← hab]; exact add_le_add_left hya _
          exact (abs_sub _ _).trans
            (add_le_add (hb _ hle (by omega)) (hb _ (hya.trans hax) (by omega))))
      rw [hab] at h₂
      rw [← ha, Nat.cast_add, mul_add, exp_add]
      calc
        _ ≤ |f x - f a| + |f a| := by simpa using abs_add_le (f x - f a) (f a)
        _ ≤ _ := add_le_add h₂ h₁
        _ = M * (exp (t * size a) * 3) := by ring
        _ ≤ _ := by gcongr

/-- A polynomial bounded on the integer simplex of radius dB grows by
at most a factor three per additional block of B entries. -/
theorem extrapolate {B : ℕ} (hB : 0 < B) {t : ℝ} (ht : 0 ≤ t)
    (hr : 3 ≤ exp (t * B)) (x : ι → ℕ) {d : ℕ} {f : (ι → ℕ) → ℝ}
    (hf : Low coord d f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, size y ≤ d * B → |f y| ≤ M) :
    |f x| ≤ M * exp (t * size x) :=
  extrapolate_box hB ht hr x hf hM (fun y _ => hb y)

/-- A one-sided derivative bound by applying the Chebyshev extremal
property to the affine image of [y, 1]. -/
theorem endpoint {p : ℝ[X]} {d : ℕ} (hd : 1 ≤ d) (hp : p.natDegree ≤ d)
    (hbound : ∀ y ∈ Set.Icc (0 : ℝ) 1, |p.eval y| ≤ 2)
    {z : ℝ} (hz : 0 < z) (hs : z ≤ 1 / 2) (hgap : 1 / 2 ≤ p.eval 0 - p.eval z) :
    1 ≤ 16 * (d : ℝ) ^ 2 * z := by
  obtain ⟨y, ⟨hy, hy'⟩, he⟩ := exists_hasDerivAt_eq_slope (fun x => p.eval x)
    (fun x => p.derivative.eval x) hz p.continuous.continuousOn (fun x _ => p.hasDerivAt x)
  let a := (1 - y) / 2
  let g : ℝ[X] := C y + C a * (1 - X)
  let q : ℝ[X] := C (1 / 2) * p.comp g
  have hq : q.natDegree ≤ d := by
    apply (natDegree_C_mul_le ..).trans
    have hg : g.natDegree ≤ 1 := (natDegree_add_le ..).trans (max_le (by simp)
      ((natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (by simp))))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hp hg).trans (by simp))
  have hq' : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ 1 := by
    rintro x ⟨hx, hx'⟩
    have hx'' : g.eval x ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [g, eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_X, a, Set.mem_Icc]
      constructor <;> nlinarith
    simp only [q, eval_mul, eval_C, eval_comp, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hbound _ hx'']
  have hh := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1)
    (x := 1) le_rfl (degree_le_of_natDegree_le hq) hq'
  rw [Function.iterate_one, eval_one_derivative_T d hd] at hh
  simp only [one_div, derivative_mul, derivative_C, zero_mul, derivative_comp, derivative_add,
    derivative_sub, derivative_one, derivative_X, zero_sub, mul_neg, mul_one, zero_add, neg_mul,
    eval_neg, eval_mul, eval_C, eval_comp, eval_add, eval_sub, eval_one, eval_X, sub_self, mul_zero,
    add_zero, q, g] at hh
  rw [sub_zero, eq_div_iff hz.ne'] at he
  have ha : 1 / 4 ≤ a := by unfold a; linarith
  have hs' : 1 / 8 ≤ a * (p.eval 0 - p.eval z) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hh hz.le, congrArg (a * ·) he]

variable {d : ℕ}

theorem low_zero_eq {α J : Type} {v : J → α → ℝ} {f : α → ℝ}
    (h : Low v d f) (hd : d = 0) (x y : α) : f x = f y := by
  induction h with
  | const => rfl
  | add _ _ ih ih' => exact congrArg₂ (· + ·) (ih hd) (ih' hd)
  | step => omega

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
