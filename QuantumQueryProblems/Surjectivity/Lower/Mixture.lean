import QuantumQueryProblems.Surjectivity.Lower.PairedDeletion

set_option linter.style.header false

/-! # Degree reduction by moment matching

A coordinate of exponent at most b contributes a constant to the expectation.
Every factor that actually depends on the mixture parameter costs at least b+1
units of the original degree.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open Polynomial Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {b m n d : ℕ} {μ ν : NL}

/-- Equality of ordinary moments through order b, including the total mass. -/
def Matches (b : ℕ) (μ ν : NL) : Prop :=
  ∀ j ≤ b, μ (fun x => (x : ℝ) ^ j) = ν (fun x => (x : ℝ) ^ j)

/-- Affine interpolation of two count laws. -/
def mix (μ ν : NL) (z : ℝ) : NL := (1 - z) • μ + z • ν

/-- Evaluate the mixture on a single test function. -/
theorem mix_apply (μ ν : NL) (z : ℝ) (f : ℕ → ℝ) :
    mix μ ν z f = (1 - z) * μ f + z * ν f := rfl

/-- Mixing two unit masses preserves total mass. -/
theorem mix_mass (hμ : μ 1 = 1) (hν : ν 1 = 1) (z : ℝ) : mix μ ν z 1 = 1 := by
  rw [mix_apply, hμ, hν]
  ring

/-- Convex mixtures preserve positivity. -/
theorem mix_positive (hμ : Positive μ) (hν : Positive ν)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : Positive (mix μ ν z) := by
  intro f hf
  rw [mix_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (hμ f hf)) (mul_nonneg hz.1 (hν f hf))

/-- In a matched mixture the j-th moment has degree at most j/(b+1),
rounded down. -/
theorem mix_moment (h : Matches b μ ν) (j : ℕ) :
    Poly (j / (b + 1)) (fun z => mix μ ν z (fun x => (x : ℝ) ^ j)) := by
  let f : ℕ → ℝ := fun x => (x : ℝ) ^ j
  by_cases hj : j ≤ b
  · refine ⟨C (ν f), by simp, ?_⟩
    intro z
    simp only [eval_C, mix_apply, h j hj, f]
    ring
  refine ⟨C (μ f) + X * C (ν f - μ f), ?_, ?_⟩
  · have hdiv : 1 ≤ j / (b + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    refine (natDegree_add_le ..).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_mul_le ..).trans (by simpa using hdiv)
  · intro z
    simp only [eval_add, eval_C, eval_mul, eval_X, mix_apply, f]
    ring

/-- Independent sampling from matched laws compresses the degree by b+1.
This is a polynomial identity for every real mixture parameter. -/
theorem iid_mix_poly (h : Matches b μ ν) {g : (Fin m → ℕ) → ℝ} (hg : Low coord d g) :
    Poly (d / (b + 1)) (fun z => iid (mix μ ν z) m g) := by
  refine onMonomials coord
    (fun e f => Poly (e / (b + 1)) (fun z => iid (mix μ ν z) m f)) ?_ ?_ hg
  · intro e f g hf hg'
    simp only [eadd]
    exact hf.add hg'
  · intro e c j hj
    choose p hp he using mix_moment h
    refine ⟨C c * ∏ i, p (j i), ?_, ?_⟩
    · refine (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans ?_)
      apply (Nat.le_div_iff_mul_le (by omega : 0 < b + 1)).mpr
      rw [Finset.sum_mul]
      refine (sum_le_sum fun i _ => ?_).trans hj
      exact (Nat.le_div_iff_mul_le (by omega : 0 < b + 1)).mp (hp (j i))
    · intro z
      simp only [coord, eval_mul, eval_C, eval_prod, escale]
      rw [iid_prod (mix μ ν z) (fun i x => (x : ℝ) ^ j i)]
      simp_rw [he]

/-- The combined deletion and mixture experiment in Sections 3 and 4
has degree at most the original budget divided by b+1. -/
theorem experiment_poly (h : Matches b μ ν) {a M : ℝ} (ha : 0 ≤ a)
    (hM : 0 ≤ M) (c : ℝ) {f : (Fin m ⊕ Fin n → ℕ) → ℝ} (hf : Low coord d f) :
    Poly (d / (b + 1)) (fun z => iid (mix μ ν z) m (deleted a M c f)) :=
  iid_mix_poly h (deleted_low ha hM c hf)

end
end QuantumQueryProblems.Surjectivity.Lower
