import QuantumQueryProblems.KDistinctness.ApproxDegree.PairLaw

set_option linter.style.header false

/-! # The endpoint estimate for element distinctness

The exponential moment controls the contribution of outcomes too large for a
list of length N. Since every individual count is at most b + 1, it suffices to
bound the test on the simplex intersected with that box. Markov's inequality
at zero then bounds the derivative in terms of the degree.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {n b d N : ℕ} {M U V z : ℝ}

theorem iid_pair_mono (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin n → ℕ) → ℝ} (hle : ∀ x, (∀ i, x i ≤ b + 1) → f x ≤ g x) :
    iid (pairLaw b z) n f ≤ iid (pairLaw b z) n g := by
  induction n with
  | zero => exact hle _ (fun i => i.elim0)
  | succ n ih =>
    apply pair_mono hz
    intro x hx
    apply ih
    intro y hy
    apply hle
    intro i
    cases i using Fin.cases
    · simpa using hx
    · simpa using hy _

theorem iid_pair_bound (hn : 8 * n ≤ N) (hd : d * (4 * (b + 1)) ≤ N)
    {f : (Fin n → ℕ) → ℝ} (hf : Low coord d f) (hM : 0 ≤ M)
    (hb : ∀ x, size x ≤ N → (∀ i, x i ≤ b + 1) → |f x| ≤ M)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |iid (pairLaw b z) n f| ≤ 2 * M := by
  let t := 1 / ((b : ℝ) + 1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * ((b : ℝ) + 1) = 1 := by unfold t; field_simp
  have he : 3 ≤ exp (t / 2 * ((4 * (b + 1) : ℕ) : ℝ)) := by
    push_cast
    apply le_trans _ (add_one_le_exp _)
    linarith
  let g := fun x : Fin n → ℕ => M + (M * exp (-(t * N) / 2)) * exp (t * size x)
  have hfg (x) (hx : ∀ i, x i ≤ b + 1) : |f x| ≤ g x := by
    unfold g
    by_cases h : size x ≤ N
    · exact (hb x h hx).trans (le_add_of_nonneg_right (by positivity))
    have h' := extrapolate_box (by positivity : 0 < 4 * (b + 1)) (by positivity) he x hf hM
      (fun y hy hs => hb y (hs.trans hd) (fun i => (hy i).trans (hx i)))
    apply h'.trans
    apply le_add_of_nonneg_of_le hM
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hM
    exact exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (le_of_not_ge h) : (N : ℝ) ≤ size x) ht.le])
  let E := iid (pairLaw b z) n
  have hu : E g ≤ 2 * M := by
    have hg : (pairLaw b z (growth t)) ^ n ≤ exp (2 * t) ^ n := by
      have ha := pair_mono hz (b := b) (f := 0) (g := growth t)
        (fun x _ => (exp_pos _).le)
      rw [map_zero] at ha
      exact pow_le_pow_left₀ ha (pair_exp hz ht ht'.le) n
    have hp : exp (-(t * N) / 2) * exp (2 * t) ^ n ≤ 1 := by
      rw [← exp_nat_mul, ← exp_add, exp_le_one_iff]
      have hh : 8 * (n : ℝ) ≤ N := by exact_mod_cast hn
      linarith [mul_le_mul_of_nonneg_left hh ht.le, show 0 ≤ t * n by positivity]
    unfold E g
    rw [eadd, econst, iid_one (pair_mass ..), mul_one, escale, iid_exp, mul_assoc M]
    have hh := (mul_le_mul_of_nonneg_left hg (exp_pos (-(t * N) / 2)).le).trans hp
    change M + M * (_ * (pairLaw b z (growth t)) ^ n) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hh hM]
  refine abs_le.mpr ⟨?_, (iid_pair_mono hz fun x hx => (le_abs_self _).trans (hfg x hx)).trans hu⟩
  rw [neg_le, ← map_neg]
  exact (iid_pair_mono hz (f := -f) fun x hx => (neg_le_abs _).trans (hfg x hx)).trans hu

/-- Markov's inequality at the endpoint 0 of the unit interval. A polynomial of degree
at most d that is bounded by 2M on [0, 1] has a derivative of absolute value at most
4Md² at 0. -/
theorem markov_zero (p : ℝ[X]) (hd : p.natDegree ≤ d) (hM : 0 < M)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, |p.eval z| ≤ 2 * M) :
    |p.derivative.eval 0| ≤ 4 * M * (d : ℝ)^2 := by
  let g : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)
  let q := C (2 * M)⁻¹ * p.comp g
  have hg : g.natDegree ≤ 1 := by
    apply (natDegree_C_mul_le ..).trans
    exact (natDegree_sub_le ..).trans (by simp)
  have hq : q.natDegree ≤ d :=
    (natDegree_C_mul_le ..).trans ((natDegree_comp_le ..).trans
      ((Nat.mul_le_mul hd hg).trans (by simp)))
  have hu (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |q.eval x| ≤ 1 := by
    have h : g.eval x ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [g, eval_mul, eval_C, eval_sub, eval_one, eval_X]
      constructor <;> linarith [hx.1, hx.2]
    have hpos : 0 < 2 * M := by positivity
    unfold q
    rw [eval_mul, eval_C, eval_comp, abs_mul,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
    exact hb _ h
  have h : |q.derivative.eval 1| ≤ (Chebyshev.T ℝ (d : ℤ)).derivative.eval 1 := by
    refine abs_le'.mpr ⟨Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (k := 1) le_rfl (degree_le_of_natDegree_le hq) hu, ?_⟩
    have h₁ := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1)
      (x := 1) (n := d) (P := -q) le_rfl (by rw [degree_neg]; exact degree_le_of_natDegree_le hq)
      (fun x hx => by simpa only [eval_neg, abs_neg] using hu x hx)
    simpa only [Function.iterate_one, map_neg, eval_neg] using h₁
  have hd' : (Chebyshev.T ℝ (d : ℤ)).derivative.eval 1 = (d : ℝ)^2 := by
    by_cases h : 1 ≤ d
    · exact eval_one_derivative_T d h
    · simp [show d = 0 by omega]
  simp only [hd', q, g, derivative_mul, derivative_comp, derivative_C,
    derivative_sub, derivative_one, derivative_X, zero_mul, zero_add, zero_sub, eval_mul,
    eval_comp, eval_C, eval_sub, eval_one, eval_X, eval_neg, sub_self, mul_zero, mul_neg,
    mul_one, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (2 * M)⁻¹),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  field_simp at h
  linarith

/-- Finite form of the derivative argument. The approximation hypotheses used
here are a bound M on legal vectors and a gap between the two orbits. -/
theorem pair_estimate (hn : 8 * n ≤ N) (hd : d * (4 * (b + 1)) ≤ N)
    {f : (Fin n → ℕ) → ℝ} (hf : Low coord d f) (hM : 0 < M)
    (hb : ∀ x, size x ≤ N → (∀ i, x i ≤ b + 1) → |f x| ≤ M) (hv : PairValues f U V) :
    (n : ℝ) * b * |V - U| ≤ 8 * M * (d : ℝ)^2 := by
  obtain ⟨p, hp, he⟩ := iid_poly (pair_moments b) hf
  have hder : p.derivative.eval 0 = (n : ℝ) * b / 2 * (V - U) := by
    have h := p.hasDerivAt (0 : ℝ)
    simp only [he] at h
    exact h.unique (iid_pair_deriv b hv)
  have hm := markov_zero p hp hM (fun z hz => he z ▸ iid_pair_bound hn hd hf hM.le hb hz)
  rw [hder, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * b / 2)] at hm
  linarith

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
