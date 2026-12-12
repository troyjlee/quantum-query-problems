import QuantumQueryProblems.KDistinctness.ApproxDegree.Moments

set_option linter.style.header false

/-! # Dyadic Fejér kernels

The mixing weights decrease with the scale. Equal low-order moments
cancel the terms whose kernel degree would be too large.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

/-- Cosine of twice the current dyadic multiple of the angle, with z = sin² θ. -/
def wave : ℕ → ℝ[X]
  | 0 => 1 - C 2 * X
  | i + 1 => C 2 * wave i ^ 2 - 1

def kernel : ℕ → ℝ[X]
  | 0 => 1
  | i + 1 => C (1 / 2) * (kernel i * (1 + wave i))

theorem wave_degree (i : ℕ) : (wave i).natDegree ≤ 2 ^ i := by
  induction i with
  | zero =>
    rw [wave]
    refine (natDegree_sub_le ..).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le ..).trans (by simp)
  | succ i ih =>
    rw [wave, pow_succ (2 : ℕ) i]
    refine (natDegree_sub_le ..).trans (max_le ?_ (by simp))
    refine (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_pow]
    omega

theorem kernel_degree (i : ℕ) : (kernel i).natDegree < 2 ^ i := by
  induction i with
  | zero => simp [kernel]
  | succ i ih =>
    rw [kernel, pow_succ]
    refine lt_of_le_of_lt ((natDegree_C_mul_le ..).trans (natDegree_mul_le ..)) ?_
    have h : (1 + wave i).natDegree ≤ 2 ^ i :=
      (natDegree_add_le ..).trans (max_le (by simp) (wave_degree _))
    omega

theorem wave_range {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    (wave i).eval z ∈ Set.Icc (-1 : ℝ) 1 := by
  induction i with
  | zero =>
    obtain ⟨h₀, h₁⟩ := hz
    simp only [wave, eval_sub, eval_one, eval_mul, eval_C, eval_X, Set.mem_Icc]
    constructor <;> linarith
  | succ i ih =>
    obtain ⟨hm, hp⟩ := ih
    rw [wave, eval_sub, eval_mul, eval_C, eval_pow, eval_one]
    constructor <;> nlinarith [sq_nonneg ((wave i).eval z)]

theorem kernel_at_zero (i : ℕ) : (kernel i).eval 0 = 1 ∧ (wave i).eval 0 = 1 := by
  induction i with
  | zero => simp [kernel, wave]
  | succ i ih => norm_num [kernel, wave, ih.1, ih.2]

theorem kernel_nonneg {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    0 ≤ (kernel i).eval z := by
  induction i with
  | zero => simp [kernel]
  | succ i ih =>
    rw [kernel, eval_mul, eval_C, eval_mul, eval_add, eval_one]
    exact mul_nonneg (by norm_num) (mul_nonneg ih (by linarith [(wave_range hz i).1]))

theorem kernel_antitone {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (fun i ↦ (kernel i).eval z) := by
  apply antitone_nat_of_succ_le
  intro i
  simp only [kernel, eval_mul, eval_C, eval_add, eval_one]
  nlinarith [mul_le_mul_of_nonneg_left (wave_range hz i).2 (kernel_nonneg hz i)]

theorem kernel_identity (z : ℝ) (i : ℕ) :
    z * 4 ^ i * (kernel i).eval z = (1 - (wave i).eval z) / 2 := by
  induction i with
  | zero => simp [wave, kernel]
  | succ i ih =>
    rw [kernel, wave, pow_succ]
    simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_one]
    linear_combination 2 * (1 + (wave i).eval z) * ih

theorem kernel_decay {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    z * (kernel i).eval z ≤ 1 / (2 ^ i : ℝ) ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num
  linarith [kernel_identity z i, (wave_range hz i).1]

theorem kernel_le_one {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : (kernel k).eval z ≤ 1 :=
  by simpa [kernel] using kernel_antitone hz (Nat.zero_le k)

theorem kernel_near {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - 4 ^ k * z ≤ (kernel k).eval z := by
  induction k with
  | zero => simp [kernel, hz.1]
  | succ k ih =>
    have h := kernel_identity z k
    have h₁ := mul_nonneg (show 0 ≤ z * 4 ^ k from mul_nonneg hz.1 (by positivity))
      (show 0 ≤ 1 - ((kernel k).eval z) ^ 2 by nlinarith [kernel_nonneg hz k, kernel_le_one hz k])
    rw [kernel, pow_succ]
    simp only [eval_mul, eval_C, eval_add, eval_one]
    nlinarith only [ih, h₁, mul_nonneg hz.1 (by positivity : (0 : ℝ) ≤ 4 ^ k),
      congrArg (fun y => (kernel k).eval z * y) h]

variable {A B D : NL} {M : ℝ → NL}

def nextLaw (w : ℕ) (B A D : NL) (M : ℝ → NL) (z : ℝ) :=
  M z + D + (1 - (kernel w).eval z) • (A - D - B)

theorem next_eval (w : ℕ) (B A D : NL) (M : ℝ → NL) (z : ℝ) (f : ℕ → ℝ) :
    nextLaw w B A D M z f =
      M z f + D f + (1 - (kernel w).eval z) * (A f - D f - B f) := by simp [nextLaw]

theorem next_moments {w : ℕ} (hm : Moments M)
    (he : ∀ j ≤ 2 ^ w, A (fun x => (x : ℝ) ^ j) = B (fun x => (x : ℝ) ^ j) +
      D (fun x => (x : ℝ) ^ j)) : Moments (nextLaw w B A D M) := by
  intro j
  simp only [next_eval]
  apply Poly.add ((hm j).add (Poly.const _ _))
  by_cases hj : j ≤ 2 ^ w
  · simp only [he j hj, add_sub_cancel_right, sub_self, mul_zero]
    exact Poly.const ..
  · have hh : Poly j (fun z => (kernel w).eval z) :=
      ⟨kernel w, (kernel_degree w).le.trans (by omega), fun _ => rfl⟩
    simpa using ((Poly.const j 1).sub hh).mul
      (Poly.const 0 (A (fun x => (x : ℝ) ^ j) - D (fun x => (x : ℝ) ^ j) -
        B (fun x => (x : ℝ) ^ j)))

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
