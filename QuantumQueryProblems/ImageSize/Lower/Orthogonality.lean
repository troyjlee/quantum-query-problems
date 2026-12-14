import QuantumQueryProblems.KDistinctness.ApproxDegree.Moments
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

/-! # Averaging the sites of a centered signed measure

Write a signed count law as a density `w` with respect to a positive law `E`.
Averaging over equally sized subsets gives a factor of the inverse square root
of the number of subsets. This proof uses the count-law API from k-distinctness.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

/-- Cauchy–Schwarz for positive laws on arbitrary test functions. -/
theorem law_cauchy_schwarz {α : Type} {E : Law α} (hE : Positive E)
    (f g : α → ℝ) :
    (E (fun x => f x * g x)) ^ 2 ≤ E (fun x => f x ^ 2) * E (fun x => g x ^ 2) := by
  have h : ∀ t : ℝ, 0 ≤ E (fun x => f x ^ 2) * (t * t) +
      2 * E (fun x => f x * g x) * t + E (fun x => g x ^ 2) := by
    intro t
    have hx := hE (fun x => (t * f x + g x) ^ 2) (fun _ => sq_nonneg _)
    have expand : (fun x => (t * f x + g x) ^ 2) =
        (fun x => t ^ 2 * (f x ^ 2) + (2 * t) * (f x * g x) + g x ^ 2) := by
      funext x
      ring
    rw [expand, eadd, eadd, escale, escale] at hx
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

variable {m j : ℕ} {E : NL} {w : ℕ → ℝ}

/-- The product density obtained by replacing the law on exactly the sites `S`. -/
def siteDensity (w : ℕ → ℝ) (S : Finset (Fin m)) (x : Fin m → ℕ) : ℝ :=
  ∏ i, if i ∈ S then w (x i) else 1

/-- Products at distinct sets of sites are orthogonal. The diagonal is the
single-site second moment raised to the size of the set. -/
theorem iid_siteDensity_mul (hE : E 1 = 1) (hw : E w = 0)
    (S T : Finset (Fin m)) :
    iid E m (fun x => siteDensity w S x * siteDensity w T x) =
      if S = T then (E (fun x => w x ^ 2)) ^ S.card else 0 := by
  unfold siteDensity
  simp_rw [← prod_mul_distrib]
  rw [iid_prod E (fun i a => (if i ∈ S then w a else 1) * (if i ∈ T then w a else 1))]
  by_cases he : S = T
  · subst T
    rw [ite_eq_left rfl]
    calc
      _ = ∏ i : Fin m, if i ∈ S then E (fun x => w x ^ 2) else 1 := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [hi, sq]
        · simp [hi, econst, hE]
      _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]
  rw [ite_eq_right he]
  by_cases hs : S ⊆ T
  · obtain ⟨i, hi, hi'⟩ := not_subset.mp (show ¬T ⊆ S from fun ht => he (Subset.antisymm hs ht))
    exact prod_eq_zero (mem_univ i) (by simp [hi, hi', hw])
  obtain ⟨i, hi, hi'⟩ := not_subset.mp hs
  exact prod_eq_zero (mem_univ i) (by simp [hi, hi', hw])

/-- Sum of the product densities over all `j`-subsets. -/
def densitySum (w : ℕ → ℝ) (j : ℕ) (x : Fin m → ℕ) : ℝ :=
  ∑ S ∈ powersetCard j univ, siteDensity w S x

/-- Exact second moment of the sum of the product densities. -/
theorem iid_densitySum_sq (hE : E 1 = 1) (hw : E w = 0) (m j : ℕ) :
    iid E m (fun x => densitySum w j x ^ 2) =
      (m.choose j : ℝ) * (E (fun x => w x ^ 2)) ^ j := by
  let U : Finset (Finset (Fin m)) := powersetCard j univ
  let c := E (fun x => w x ^ 2)
  unfold densitySum
  simp_rw [sq (∑ _ ∈ _, _), sum_mul_sum]
  rw [esum _ U (fun S x => ∑ T ∈ U, siteDensity w S x * siteDensity w T x)]
  calc
    _ = ∑ _S ∈ U, c ^ j := by
      apply sum_congr rfl
      intro S hS
      rw [esum _ U (fun T x => siteDensity w S x * siteDensity w T x)]
      simp_rw [iid_siteDensity_mul hE hw S]
      rw [sum_ite_eq_of_mem _ _ _ hS, (mem_powersetCard.mp hS).2]
    _ = _ := by simp [U, c]

/-- The signed pairing averaged uniformly over the sites of the signed factors. -/
def signedAverage (E : NL) (w : ℕ → ℝ) (j : ℕ) (F : (Fin m → ℕ) → ℝ) : ℝ :=
  iid E m (fun x => F x * densitySum w j x) / (m.choose j : ℝ)

/-- Squared form of (7), keeping the exact second moments of both test and density. -/
theorem signedAverage_sq_le (hp : Positive E) (hE : E 1 = 1)
    (hw : E w = 0) (hj : j ≤ m) (F : (Fin m → ℕ) → ℝ) :
    signedAverage E w j F ^ 2 ≤
      iid E m (fun x => F x ^ 2) * (E (fun x => w x ^ 2)) ^ j / (m.choose j : ℝ) := by
  have hc : 0 < (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have cs := law_cauchy_schwarz (iid_pos hp m) F (densitySum w j)
  rw [iid_densitySum_sq hE hw] at cs
  unfold signedAverage
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  exact (mul_le_mul_of_nonneg_right cs hc.le).trans_eq (by ring)

/-- Equation (7) in the form used for the error and norm estimates. -/
theorem abs_signedAverage_le (hp : Positive E) (hE : E 1 = 1)
    (hw : E w = 0) (hj : j ≤ m) {F : (Fin m → ℕ) → ℝ} {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hF : iid E m (fun x => F x ^ 2) ≤ A ^ 2)
    (hw₂ : E (fun x => w x ^ 2) ≤ C ^ 2) :
    |signedAverage E w j F| ≤ A * C ^ j / Real.sqrt (m.choose j : ℝ) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, pow_right_comm C]
  have hnn := hp (fun x => w x ^ 2) (fun _ => sq_nonneg _)
  refine (signedAverage_sq_le hp hE hw hj F).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul hF (pow_le_pow_left₀ hnn hw₂ j) (by positivity) (sq_nonneg _))
    (Nat.cast_nonneg _)

end
end QuantumQueryProblems.ImageSize.Lower
