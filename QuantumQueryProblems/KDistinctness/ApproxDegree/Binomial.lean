import QuantumQueryProblems.KDistinctness.ApproxDegree.Moments

set_option linter.style.header false

/-! # The independent binomial shift

Positivity above a cutoff allows comparison against reciprocal and
exponential weights. The binomial recursion preserves polynomial moments.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

def Above (a : ℕ) (E : NL) := ∀ f : ℕ → ℝ, (∀ x, a ≤ x → 0 ≤ f x) → 0 ≤ E f
def atom (a : ℕ) : NL := LinearMap.proj a

@[simp] theorem atom_eval (a : ℕ) (f : ℕ → ℝ) : atom a f = f a := rfl

namespace Above
variable {a b : ℕ} {E : NL}
theorem weaken (h : Above a E) (hab : b ≤ a) : Above b E :=
  fun f hf => h f fun x hx => hf x (hab.trans hx)
theorem pos (h : Above a E) : Positive E := fun f hf => h f fun x _ => hf x
theorem mono (h : Above a E) {f g : ℕ → ℝ} (hfg : ∀ x, a ≤ x → f x ≤ g x) : E f ≤ E g := by
  have := h (fun x => g x - f x) (fun x hx => sub_nonneg.mpr (hfg x hx))
  rwa [esub, sub_nonneg] at this
theorem abs (h : Above a E) {f g : ℕ → ℝ} (hfg : ∀ x, a ≤ x → |f x| ≤ g x) :
    |E f| ≤ E g := by
  rw [abs_le]
  refine ⟨?_, h.mono fun x hx => (le_abs_self _).trans (hfg x hx)⟩
  rw [neg_le, ← map_neg]
  exact h.mono fun x hx => (neg_le_abs _).trans (hfg x hx)
theorem eq (h : Above a E) {f g : ℕ → ℝ} (hfg : ∀ x, a ≤ x → f x = g x) : E f = E g :=
  le_antisymm (h.mono fun x hx => (hfg x hx).le) (h.mono fun x hx => (hfg x hx).ge)
end Above

def bin (z : ℝ) : ℕ → NL
  | 0 => atom 0
  | n + 1 =>
    { toFun := fun f => (1 - z) * bin z n f + z * bin z n (fun y => f (y + 1))
      map_add' := by intros; simp [eadd]; ring
      map_smul' := by intros; simp [escale]; ring }

theorem bin_succ (z : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bin z (n + 1) f = (1 - z) * bin z n f + z * bin z n (fun y => f (y + 1)) := by
  rw [bin]; rfl
theorem bin_mass (n : ℕ) (z : ℝ) : bin z n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bin_succ, ih]
    change (1 - z) * 1 + z * bin z n 1 = 1
    rw [ih]; ring

variable {z t : ℝ}

theorem bin_pos (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (f : ℕ → ℝ)
    (h : ∀ k, k ≤ n → 0 ≤ f k) : 0 ≤ bin z n f := by
  induction n generalizing f with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [bin_succ]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (ih _ fun i hi => h i (by omega)))
      (mul_nonneg hz.1 (ih _ fun i hi => h (i + 1) (by omega)))

theorem bin_mono (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k, k ≤ n → f k ≤ g k) : bin z n f ≤ bin z n g := by
  have := bin_pos hz n (fun x => g x - f x) (fun x hx => sub_nonneg.mpr (h x hx))
  rwa [esub, sub_nonneg] at this

theorem bin_upper (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) {f : ℕ → ℝ} {M : ℝ}
    (h : ∀ k, k ≤ n → f k ≤ M) : bin z n f ≤ M := by
  apply (bin_mono hz n (g := fun _ => M) h).trans
  rw [econst, bin_mass, mul_one]

theorem bin_lower (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) : (1 - (n : ℝ) * z) * f 0 ≤ bin z n f := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin_succ]
    have h := mul_nonneg hz.1 (bin_pos hz n (fun k => f (k + 1)) fun k _ => hf _)
    push_cast
    nlinarith only [h, mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hz.2),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg z)) (hf 0)]

theorem bin_identity (z : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bin z (n + 1) (fun y => y * f y) = (n + 1 : ℕ) * z * bin z n (fun y => f (y + 1)) := by
  induction n generalizing f with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin_succ z (n + 1)]
    simp only [Nat.cast_add, Nat.cast_one, add_mul _ 1 (f _), one_mul, eadd]
    rw [ih, ih (fun y => f (y + 1)), bin_succ z n (fun y => f (y + 1))]
    push_cast
    ring

theorem bin_recip (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (n + 1 : ℝ) * z * bin z n (fun y => 1 / ((y : ℝ) + 1)) ≤ 1 := by
  have h := bin_upper hz (n + 1) (f := fun y => (y : ℝ) * (1 / (y : ℝ))) (M := 1)
    (by intro k _; by_cases h : k = 0 <;> simp [h])
  rw [bin_identity] at h
  push_cast at h
  exact h

theorem bin_moments (n : ℕ) : Moments (fun z => bin z n) := by
  induction n with
  | zero => intro j; exact Poly.const j ((↑(0 : ℕ) : ℝ) ^ j)
  | succ n ih =>
    intro j
    cases j with
    | zero =>
      simp only [pow_zero, show (fun _ : ℕ => (1 : ℝ)) = 1 by rfl, bin_mass]
      exact Poly.const ..
    | succ j =>
      have hh : Poly (j + 1) (fun z => z * bin z n (fun y => ((y : ℝ) + 1) ^ j)) := by
        rw [Nat.add_comm]
        refine Poly.id.mul ?_
        simp only [add_pow, one_pow, mul_one, mul_comm _ (Nat.cast _), esum, escale]
        refine Poly.sum _ (fun i z => (j.choose i : ℝ) * bin z n (fun y => (y : ℝ) ^ i)) ?_
        exact fun i hi => ((ih i).mono (by have := mem_range.mp hi; omega)).scale _
      convert hh.scale (n + 1) using 1
      ext z
      simp only [pow_succ', bin_identity, Nat.cast_add, Nat.cast_one, mul_assoc]

def growth (t : ℝ) (x : ℕ) := exp (t * x)
def recip (t : ℝ) (x : ℕ) := growth t x / x

theorem exp_half {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) : exp x ≤ 2 := by
  apply (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans
  rw [div_le_iff₀ (by linarith : 0 < 1 - x)]; linarith

theorem exp_cost (x : ℝ) : exp x ≤ 1 + x * exp x := by
  have h := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg x) (exp_pos x).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

theorem growth_ge (ht : 0 ≤ t) (x : ℕ) : 1 ≤ growth t x := one_le_exp (by positivity)

theorem growth_shift (ht : 0 ≤ t) {b : ℕ} (hb : t * b ≤ 1 / 2) (x y : ℕ) (hy : y ≤ b) :
    growth t (x + y) ≤ 2 * growth t x := by
  unfold growth
  rw [Nat.cast_add, mul_add, exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_right (exp_half (by positivity)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) ht).trans hb)) (exp_pos _).le

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
