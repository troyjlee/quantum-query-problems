import QuantumQueryProblems.Surjectivity.Lower.Counts
import QuantumQueryProblems.Surjectivity.Lower.PairedDeletion

set_option linter.style.header false

/-! # Controlling samples with too few deletions

The event that the completed list overflows is rare once the expected
number of deletions is large compared to the first block's total.
All estimates use finite linear functionals.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open Finset Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {n m N d B : ℕ} {t r : ℝ}

private theorem coin_mono (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {f g : ℕ → ℝ} (h : ∀ x, x ≤ 1 → f x ≤ g x) : coin r f ≤ coin r g := by
  rw [coin_apply, coin_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (h 0 (by decide)) (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left (h 1 le_rfl) hr.1)

private theorem iid_coin_mono (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin n → ℕ) → ℝ} (h : ∀ y, size y ≤ n → f y ≤ g y) :
    iid (coin r) n f ≤ iid (coin r) n g := by
  induction n with
  | zero => exact h _ (by simp [size])
  | succ n ih =>
    apply coin_mono hr
    intro x hx
    apply ih
    intro y hy
    apply h
    simpa [size, Fin.sum_univ_succ, Nat.add_comm] using Nat.add_le_add hx hy

private theorem iid_coin_abs (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin n → ℕ) → ℝ} (h : ∀ y, size y ≤ n → |f y| ≤ g y) :
    |iid (coin r) n f| ≤ iid (coin r) n g := by
  rw [abs_le]
  refine ⟨?_, iid_coin_mono hr (fun y hy => (le_abs_self _).trans (h y hy))⟩
  rw [neg_le, ← map_neg]
  exact iid_coin_mono hr (f := -f) (fun y hy => (neg_le_abs _).trans (h y hy))

/-- The probability that every singleton survives is the nth power of r. -/
theorem iid_coin_full (n : ℕ) (r : ℝ) :
    iid (coin r) n full = r ^ n := by
  unfold full
  rw [iid_prod (coin r) (fun _ : Fin n => present)]
  simp [coin_apply, present]

/-- The exponential moment of a retention bit. Subtracting the expected
deletion cost in the exponent will pay for the overflow. -/
private theorem coin_exp (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    coin r (fun i => exp (1 * (i : ℝ))) ≤ exp (1 - (1 - r) / 2) := by
  rw [coin_apply, sub_eq_add_neg (1 : ℝ) ((1 - r) / 2), exp_add]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, exp_zero, mul_one]
  have h₁ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have h₂ := Real.add_one_le_exp (-((1 - r) / 2))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (exp_pos 1).le
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hr.2)]

/-- Quantitative conditions on the retention parameter for the first block
of size T. Either the entire second block fits, or it has enough slack in
expectation to dominate extrapolation. -/
def Fits (N n T : ℕ) (t r : ℝ) : Prop :=
  r ∈ Set.Icc (0 : ℝ) 1 ∧
  (T + n < N ∨ (80 ≤ T ∧ t * (T + (n : ℝ)) ≤ (T : ℝ) / 2 ∧
    4 * (T : ℝ) ≤ n * (1 - r)))

private theorem exp_tail {u : ℝ} (hu : u ≤ -40) : 3 * exp u ≤ 1 / 40 := by
  have h := exp_small (show u / 2 ≤ -20 by linarith)
  rw [show u = u / 2 + u / 2 by ring, exp_add]
  nlinarith [mul_self_le_mul_self (exp_pos _).le h]

private theorem overflow_cost {T : ℕ} (hT : 80 ≤ T) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hmean : 4 * (T : ℝ) ≤ n * (1 - r)) :
    (3 * exp (3 * (T : ℝ) / 2 - n)) * (coin r fun i => exp (1 * (i : ℝ))) ^ n ≤
      1 / 40 := by
  have h0 : 0 ≤ coin r (fun i => exp (1 * (i : ℝ))) := by
    rw [coin_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) (exp_pos _).le)
      (mul_nonneg hr.1 (exp_pos _).le)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (coin_exp hr) n)
    (by positivity : 0 ≤ 3 * exp (3 * (T : ℝ) / 2 - n)))
  rw [← exp_nat_mul, mul_assoc, ← exp_add]
  apply exp_tail
  have hT' : (80 : ℝ) ≤ T := by exact_mod_cast hT
  linarith

variable {f : (Fin m ⊕ Fin n → ℕ) → ℝ}

/-- A degree bound on the simplex gives exponential control at every total. -/
theorem count_growth (hf : Low coord d f)
    (ha : ∀ z, size z < N → |f z - full z| ≤ 1 / 40)
    (hd : d * B < N) (hB : 0 < B) (ht : 0 ≤ t) (hr : 2 ≤ t * B)
    (z : Fin m ⊕ Fin n → ℕ) : |f z| ≤ 2 * exp (t * size z) := by
  apply extrapolate hB ht (by linarith [Real.add_one_le_exp (t * B)]) z hf (by norm_num)
  intro y hy
  rw [abs_le]
  obtain ⟨hl, hu⟩ := abs_le.mp (ha y (lt_of_le_of_lt hy hd))
  constructor <;> linarith [(full_mem y).1, (full_mem y).2]

/-- Section 4, first tail. The averaged approximant is close to the
probability that all counts are positive and all singleton labels survive. -/
theorem thin_close (hn : n ≤ N)
    (ha : ∀ z, size z < N → |f z - full z| ≤ 1 / 40)
    (hg : ∀ z, |f z| ≤ 2 * exp (t * size z)) (ht : 0 ≤ t)
    (x : Fin m → ℕ) (hfit : Fits N n (size x) t r) :
    |thin f x r - full x * r ^ n| ≤ 1 / 20 := by
  obtain ⟨hr, hcase⟩ := hfit
  let e := fun y : Fin n → ℕ => f (Sum.elim x y) - full (Sum.elim x y)
  have hs (y : Fin n → ℕ) : size (Sum.elim x y) = size x + size y := by
    simp [size, Fintype.sum_sum_type]
  have he : thin f x r - full x * r ^ n = iid (coin r) n e := by
    simp only [e, thin, esub, full_sum, escale, iid_coin_full]
  rw [he]
  rcases hcase with h | ⟨hT, ht', hmean⟩
  · have h₁ (y : Fin n → ℕ) (hy : size y ≤ n) : |e y| ≤ 1 / 40 :=
      ha _ (by rw [hs]; omega)
    apply (iid_coin_abs hr (g := fun _ => 1 / 40) h₁).trans
    rw [econst, iid_one (coin_mass r)]
    norm_num
  have hpoint (y : Fin n → ℕ) (hy : size y ≤ n) :
      |e y| ≤ 1 / 40 + (3 * exp (3 * (size x : ℝ) / 2 - n)) * exp (1 * size y) := by
    by_cases hv : size (Sum.elim x y) < N
    · exact (ha _ hv).trans (le_add_of_nonneg_right (by positivity))
    rw [hs] at hv
    have hs' : (n : ℝ) ≤ (size x : ℝ) + size y := by
      exact_mod_cast (show n ≤ size x + size y by omega)
    have hg' := hg (Sum.elim x y)
    rw [hs, Nat.cast_add] at hg'
    have he₁ : t * ((size x : ℝ) + size y) ≤ 3 * (size x : ℝ) / 2 - n + 1 * size y := by
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy : (size y : ℝ) ≤ n) ht]
    have hl := exp_le_exp.mpr he₁
    have h1 : 1 ≤ exp (t * ((size x : ℝ) + size y)) := one_le_exp (by positivity)
    have h2 := full_mem (Sum.elim x y)
    unfold e
    rw [mul_assoc, ← exp_add, abs_le]
    obtain ⟨hf₁, hf₂⟩ := abs_le.mp hg'
    constructor <;> linarith [h2.1, h2.2]
  apply (iid_coin_abs hr hpoint).trans
  rw [eadd, econst, iid_one (coin_mass r), escale, iid_exp]
  linarith [overflow_cost hT hr hmean]

end
end QuantumQueryProblems.Surjectivity.Lower
