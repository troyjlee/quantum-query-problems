import QuantumQueryProblems.Surjectivity.Lower.Separation

set_option linter.style.header false

/-! # One-coordinate assumptions for the surjectivity lower bound

All distributional hypotheses are on one natural count. The moment estimates
for the joint experiment follow by independence.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open Finset Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {μ ν E : NL} {b m L : ℕ} {t C z : ℝ}

/-- Exponentially weighted second moment at rate 2t. -/
def tilted (t : ℝ) (i : ℕ) : ℝ := (i : ℝ) ^ 2 * exp (2 * t * i)

/-- Input specification for the two laws. The first law has no missing label
and the second has missing-label probability at least q. -/
structure CountLaws (b : ℕ) (t C q : ℝ) (μ ν : NL) : Prop where
  posLeft : Positive μ
  posRight : Positive ν
  massLeft : μ 1 = 1
  massRight : ν 1 = 1
  matchesThrough : Matches b μ ν
  allLeft : μ present = 1
  missRight : q ≤ 1 - ν present
  boundLeft : μ (tilted t) ≤ C
  boundRight : ν (tilted t) ≤ C

/-- Expected size of one count. -/
def mean (E : NL) : ℝ := E (fun i => (i : ℝ))

private theorem exp_bound (hp : Positive E) (hm : E 1 = 1) (ht : 0 ≤ t)
    (hb : E (tilted t) ≤ C) :
    E (fun i => exp (2 * t * i)) ≤ exp (2 * t * C) := by
  have h (i : ℕ) : exp (2 * t * i) ≤ 1 + 2 * t * tilted t i := by
    let y := 2 * t * (i : ℝ)
    have hi : (i : ℝ) ≤ (i : ℝ) ^ 2 := by
      exact_mod_cast (show i ≤ i ^ 2 by cases i <;> nlinarith)
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (exp_pos y).le)
      (show 0 ≤ 2 * t by positivity)
    change exp y ≤ 1 + 2 * t * ((i : ℝ) ^ 2 * exp y)
    dsimp only [y] at *
    linarith
  apply (hp.mono h).trans
  rw [eadd, econst, hm, escale]
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * t by positivity),
    add_one_le_exp (2 * t * C)]

/-- A convex mixture inherits the exponential-moment bound and taking the
product multiplies the logarithmic cost by m. -/
theorem iid_mix_exp {q : ℝ} (h : CountLaws b t C q μ ν) (ht : 0 ≤ t)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hcost : m * (2 * t * C) ≤ t * L - 40) :
    iid (mix μ ν z) m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40) := by
  have hp := mix_positive h.posLeft h.posRight hz
  have hb : mix μ ν z (tilted t) ≤ C := by
    rw [mix_apply]
    linarith [mul_le_mul_of_nonneg_left h.boundLeft (sub_nonneg.mpr hz.2),
      mul_le_mul_of_nonneg_left h.boundRight hz.1]
  rw [iid_exp]
  apply (pow_le_pow_left₀ (hp _ fun _ => (exp_pos _).le)
    (exp_bound hp (mix_mass h.massLeft h.massRight z) ht hb) m).trans
  rw [← exp_nat_mul, exp_le_exp]
  exact hcost

/-- The variance of an independent sum is the sum of the variances. -/
theorem iid_variance (hp : E 1 = 1) (m : ℕ) :
    iid E m (fun x => ((size x : ℝ) - m * mean E) ^ 2) =
      m * E (fun i => ((i : ℝ) - mean E) ^ 2) := by
  have hzero : E (fun i => (i : ℝ) - mean E) = 0 := by
    rw [esub, econst, hp, mul_one]
    exact sub_self (mean E)
  induction m with
  | zero => simp [iid, size]
  | succ m ih =>
    let g := fun x : Fin m → ℕ => (size x : ℝ) - m * mean E
    have h (i : ℕ) (x : Fin m → ℕ) :
        ((size (Fin.cons i x) : ℝ) - ((m + 1 : ℕ) : ℝ) * mean E) ^ 2 =
          (i - mean E) ^ 2 + g x ^ 2 + (i - mean E) * (2 * g x) := by
      simp [size, Fin.sum_univ_succ, g]
      ring
    change E (fun i => iid E m (fun x =>
      ((size (Fin.cons i x) : ℝ) - ((m + 1 : ℕ) : ℝ) * mean E) ^ 2)) = _
    simp only [h, eadd, econst, iid_one hp, hp, mul_one, escale]
    have hcross (k : ℝ) : E (fun i => ((i : ℝ) - mean E) * k) = 0 := by
      simp_rw [mul_comm _ k, escale, hzero, mul_zero]
    rw [hcross, show iid E m (fun x => g x ^ 2) = _ from ih]
    push_cast
    ring

/-- The tilted second moment dominates the variance of each coordinate. -/
theorem iid_variance_le (hp : Positive E) (hm : E 1 = 1) (ht : 0 ≤ t)
    (hb : E (tilted t) ≤ C) (m : ℕ) :
    iid E m (fun x => ((size x : ℝ) - m * mean E) ^ 2) ≤ m * C := by
  rw [iid_variance hm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  have hsq : E (fun i => (i : ℝ) ^ 2) ≤ C := by
    apply le_trans _ hb
    apply hp.mono
    intro i
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (by positivity))
  have h (i : ℕ) : ((i : ℝ) - mean E) ^ 2 =
      (i : ℝ) ^ 2 - (2 * mean E) * i + mean E ^ 2 := by ring
  simp only [h, eadd, esub, econst, hm, escale]
  unfold mean
  nlinarith [sq_nonneg (E fun i => (i : ℝ))]

end
end QuantumQueryProblems.Surjectivity.Lower
