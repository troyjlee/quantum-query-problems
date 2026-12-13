import QuantumQueryProblems.KDistinctness.ApproxDegree.Binomial

set_option linter.style.header false

/-! # A binomial law for element distinctness

Draw Y from Bin(b,z). Keep 1+Y with probability 1/(1+Y), returning zero otherwise.
This reduces the degree of the j-th moment to j−1 for j > 0. At z = 0 the law
is concentrated at one. Its first variation changes one count to zero or two
with equal weights.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {b n : ℕ} {z t U V : ℝ}

def pairTest (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  f 0 + (f (y + 1) - f 0) / ((y : ℝ) + 1)

/-- The multiplicity law of one label, written as a linear functional. -/
def pairLaw (b : ℕ) (z : ℝ) : NL where
  toFun f := bin z b (pairTest f)
  map_add' f g := by
    rw [← eadd]; congr 1; ext y; simp only [pairTest, Pi.add_apply]; ring
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul, ← escale]
    congr 1; ext y; simp only [pairTest, Pi.smul_apply, smul_eq_mul]; ring

theorem pair_apply (b : ℕ) (z : ℝ) (f : ℕ → ℝ) :
    pairLaw b z f = bin z b (pairTest f) := rfl

theorem pair_mono (hz : z ∈ Set.Icc (0 : ℝ) 1) {f g : ℕ → ℝ}
    (h : ∀ x, x ≤ b + 1 → f x ≤ g x) : pairLaw b z f ≤ pairLaw b z g := by
  apply bin_mono hz b
  intro y hy
  unfold pairTest
  field_simp
  linarith [mul_le_mul_of_nonneg_right (h 0 (by omega)) (Nat.cast_nonneg (α := ℝ) y),
    h (y + 1) (by omega)]

theorem pair_mass (b : ℕ) (z : ℝ) : pairLaw b z 1 = 1 := by
  rw [pair_apply, show pairTest 1 = 1 by ext; simp [pairTest], bin_mass]

theorem pair_power (b j : ℕ) (z : ℝ) :
    pairLaw b z (fun x => (x : ℝ) ^ (j + 1)) =
      bin z b (fun y => ((y : ℝ) + 1) ^ j) := by
  rw [pair_apply]
  congr 1
  ext y
  simp only [pairTest, Nat.cast_zero, zero_pow (Nat.succ_ne_zero j), sub_zero,
    zero_add, Nat.cast_add, Nat.cast_one, pow_succ]
  exact mul_div_cancel_right₀ _ (by positivity)

/-- The (j + 1)-st ordinary moment has degree at most j, saving one degree. -/
theorem pair_moment_succ (b j : ℕ) :
    Poly j (fun z => pairLaw b z (fun x => (x : ℝ) ^ (j + 1))) := by
  simp only [pair_power, add_pow, one_pow, mul_one, mul_comm _ (Nat.cast _), esum, escale]
  refine Poly.sum _ (fun i z => (j.choose i : ℝ) * bin z b (fun y => (y : ℝ) ^ i)) ?_
  exact fun i hi => (((bin_moments b) i).mono (by have := mem_range.mp hi; omega)).scale _

theorem pair_moments (b : ℕ) : Moments (pairLaw b) := by
  intro j
  cases j with
  | zero =>
    simp only [pow_zero, show (fun _ : ℕ => (1 : ℝ)) = 1 by rfl, pair_mass]
    exact Poly.const ..
  | succ j => exact (pair_moment_succ b j).mono (Nat.le_succ j)

private theorem bin_factorial (b j : ℕ) (z : ℝ) :
    bin z b (fun x => (x.descFactorial j : ℝ)) = b.descFactorial j * z ^ j := by
  induction j generalizing b with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, mul_one]
    exact bin_mass _ _
  | succ j ih =>
    cases b with
    | zero => simp [bin]
    | succ b =>
      have he (x : ℕ) : (x.descFactorial (j + 1) : ℝ) =
          x * ((x - 1).descFactorial j : ℝ) := by
        cases x with
        | zero => simp
        | succ x => rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      simp only [he, bin_identity, Nat.add_sub_cancel, ih, pow_succ]
      ring

/-- The (j + 1)-st falling factorial moment is exactly (b)_j z^j. -/
theorem pair_factorial (b j : ℕ) (z : ℝ) :
    pairLaw b z (fun x => (x.descFactorial (j + 1) : ℝ)) = b.descFactorial j * z ^ j := by
  rw [pair_apply, ← bin_factorial]
  congr 1
  ext y
  simp only [pairTest, Nat.zero_descFactorial_succ, Nat.cast_zero, sub_zero,
    zero_add, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem pair_exp (hz : z ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t)
    (hb : t * ((b : ℝ) + 1) ≤ 1) :
    pairLaw b z (growth t) ≤ exp (2 * t) := by
  rw [pair_apply]
  apply bin_upper hz
  intro y hy
  have h : t * ((y : ℝ) + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by gcongr) ht.le).trans hb
  simp only [pairTest, growth, Nat.cast_zero, mul_zero, exp_zero, Nat.cast_add, Nat.cast_one]
  have hw : (exp (t * ((y : ℝ) + 1)) - 1) / ((y : ℝ) + 1) ≤ 2 * t := by
    rw [div_le_iff₀ (by positivity)]
    have hg := Real.exp_bound' (by positivity) h (by decide : 0 < 1)
    norm_num at hg
    linarith
  linarith [add_one_le_exp (2 * t)]

private theorem bin_zero (b : ℕ) (f : ℕ → ℝ) : bin 0 b f = f 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [bin_succ, ih]

private theorem bin_deriv (b : ℕ) {f : ℕ → ℝ → ℝ} {D : ℕ → ℝ}
    (h : ∀ y, HasDerivAt (f y) (D y) 0) :
    HasDerivAt (fun z => bin z b (fun y => f y z))
      (D 0 + b * (f 1 0 - f 0 0)) 0 := by
  induction b generalizing f D with
  | zero => simpa [bin] using h 0
  | succ b ih =>
    simp only [bin_succ]
    have h' := ((hasDerivAt_id' (0 : ℝ)).const_sub 1).fun_mul (ih h)
    have h'' := (hasDerivAt_id' (0 : ℝ)).fun_mul
      (ih (f := fun y => f (y + 1)) (D := fun y => D (y + 1)) (fun y => h (y + 1)))
    convert h'.fun_add h'' using 1
    simp only [bin_zero, Nat.cast_succ]
    ring

theorem pair_deriv (b : ℕ) {f : ℕ → ℝ → ℝ} {D : ℕ → ℝ}
    (h : ∀ x, HasDerivAt (f x) (D x) 0) :
    HasDerivAt (fun z => pairLaw b z (fun x => f x z))
      (D 1 + (b : ℝ) / 2 * (f 0 0 + f 2 0 - 2 * f 1 0)) 0 := by
  have hd : ∀ y, HasDerivAt (fun z => pairTest (fun x => f x z) y) (pairTest D y) 0 :=
    fun y => (h 0).fun_add (((h (y + 1)).sub (h 0)).div_const _)
  convert bin_deriv b hd using 1
  · rfl
  norm_num [pairTest]
  ring

theorem iid_pair_zero (b n : ℕ) (f : (Fin n → ℕ) → ℝ) :
    iid (pairLaw b 0) n f = f (fun _ => 1) := by
  induction n with
  | zero =>
    have he : (fun _ : Fin 0 => 0 : Fin 0 → ℕ) = fun _ => 1 := by ext i; exact i.elim0
    simp [iid, he]
  | succ n ih =>
    change pairLaw b 0 (fun x => iid _ n (fun y => f (Fin.cons x y))) = _
    rw [pair_apply, bin_zero]
    simp only [pairTest, Nat.cast_zero, zero_add, div_one, add_sub_cancel]
    simp only [ih]
    congr 1
    ext i
    cases i using Fin.cases <;> simp

/-- U and V are the values on injections and on the orbit with a single
doubleton. The excess power sums ignore all singleton padding. -/
def PairValues (f : (Fin n → ℕ) → ℝ) (U V : ℝ) : Prop :=
  (∀ x, (∀ j : ℕ, 0 < j → ∑ i, ((x i : ℝ) ^ j - x i) = 0) → f x = U) ∧
  (∀ x, (∀ j : ℕ, 0 < j → ∑ i, ((x i : ℝ) ^ j - x i) = 2 ^ j - 2) → f x = V)

private theorem pair_deriv_aux (b n : ℕ) (f : (Fin n → ℕ) → ℝ) :
    ∃ D, HasDerivAt (fun z => iid (pairLaw b z) n f) D 0 ∧
      ∀ U V, PairValues f U V → D = (n : ℝ) * b / 2 * (V - U) := by
  induction n with
  | zero =>
    exact ⟨0, hasDerivAt_const _ _, by simp⟩
  | succ n ih =>
    let g := fun (x : ℕ) (y : Fin n → ℕ) => f (Fin.cons x y)
    choose D hd hv using fun x => ih (g x)
    refine ⟨_, pair_deriv b (f := fun x z => iid (pairLaw b z) n (g x)) hd, ?_⟩
    intro U V h
    have hg : PairValues (g 1) U V := by
      constructor
      · intro y hy; exact h.1 _ fun j hj => by simpa [Fin.sum_univ_succ] using hy j hj
      · intro y hy; exact h.2 _ fun j hj => by simpa [Fin.sum_univ_succ] using hy j hj
    have h0 : g 0 (fun _ => 1) = U :=
      h.1 _ fun j hj => by simp [Fin.sum_univ_succ, hj.ne']
    have h1 : g 1 (fun _ => 1) = U := hg.1 _ fun _ _ => by simp
    have h2 : g 2 (fun _ => 1) = V :=
      h.2 _ fun j _ => by simp [Fin.sum_univ_succ]
    simp only [iid_pair_zero, hv 1 U V hg, h0, h1, h2, Nat.cast_succ]
    ring

/-- The derivative sees only one altered slot. A zero leaves the list
injective after completion, whereas a two creates exactly one pair. -/
theorem iid_pair_deriv (b : ℕ) {f : (Fin n → ℕ) → ℝ} (h : PairValues f U V) :
    HasDerivAt (fun z => iid (pairLaw b z) n f) ((n : ℝ) * b / 2 * (V - U)) 0 := by
  obtain ⟨D, hd, hv⟩ := pair_deriv_aux b n f
  rwa [← hv U V h]

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
