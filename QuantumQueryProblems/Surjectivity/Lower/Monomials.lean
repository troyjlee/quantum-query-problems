import QuantumQueryProblems.KDistinctness.ApproxDegree.Moments

set_option linter.style.header false

/-! # Checking a linear transformation on coordinate monomials -/

namespace QuantumQueryProblems.Surjectivity.Lower

open Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

/-- Prove a property stable under addition by checking scalar multiples of monomials.
The sum of the exponents is bounded by the original degree budget. -/
theorem onMonomials {ι α : Type} [Fintype ι] (v : ι → α → ℝ)
    (P : ℕ → (α → ℝ) → Prop)
    (add : ∀ d f g, P d f → P d g → P d (fun x => f x + g x))
    (base : ∀ d (c : ℝ) (j : ι → ℕ), (∑ i, j i) ≤ d →
      P d (fun x => c * ∏ i, v i x ^ j i))
    {d : ℕ} {f : α → ℝ} (hf : Low v d f) : P d f := by
  classical
  suffices ∀ j : ι → ℕ, P (d + ∑ i, j i) (fun x => f x * ∏ i, v i x ^ j i) by
    simpa using this (fun _ => 0)
  induction hf with
  | const d c => exact fun j => base _ c j (Nat.le_add_left ..)
  | add _ _ h g =>
    intro j
    simp only [add_mul]
    exact add _ _ _ (h j) (g j)
  | @step d f i _ ih =>
    intro j
    let k := fun t => j t + if t = i then 1 else 0
    have hk : ∑ t, k t = (∑ t, j t) + 1 := by simp [k, sum_add_distrib]
    have hh (x : α) : ∏ t, v t x ^ k t = (∏ t, v t x ^ j t) * v i x := by
      simp only [k, pow_add, prod_mul_distrib]
      congr 1
      rw [prod_eq_single i] <;> simp_all
    have H := ih k
    rw [hk, show d + ((∑ t, j t) + 1) = d + 1 + ∑ t, j t by omega] at H
    simp_rw [hh] at H
    convert H using 1
    funext x
    ring

end QuantumQueryProblems.Surjectivity.Lower
