import QuantumQueryProblems.Surjectivity.Lower.Laws
import QuantumQueryProblems.KDistinctness.ApproxDegree.Transport

set_option linter.style.header false

/-! # A correction at counts one and two

Start with the KDistinctness transport of a unit mass at zero to counts
at least three. Split the mass at each x between x and 1 on one side and
put it at 2 on the other. These kernels have equal mass and first moment.
Their difference applied to (X-1)(X-2)f is precisely 2f(x). The coefficient
on the large count x decays quadratically.
-/

namespace QuantumQueryProblems.Surjectivity.Lower.Correction

open Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

/-- On counts x ≥ 3 use the two endpoints of the interval [1,x]. -/
def spread (x : ℕ) : NL :=
  (2 / (((x : ℝ) - 1) * (x - 2))) • atom x + (2 / ((x : ℝ) - 1)) • atom 1

/-- Same mass and barycenter as spread, supported at the single point 2. -/
def fixed (x : ℕ) : NL := (2 / ((x : ℝ) - 2)) • atom 2

/-- Unnormalized measure on strictly positive counts. -/
def left (P D : NL) : NL := (2 : ℝ) • atom 1 + bindLaw P spread + bindLaw D fixed

/-- Measure with a unit atom at zero, before the common normalization. -/
def right (P D : NL) : NL := atom 0 + atom 2 + bindLaw P fixed + bindLaw D spread

/-- Evaluate the two-point kernel at a test function. -/
theorem spread_apply (x : ℕ) (f : ℕ → ℝ) :
    spread x f = 2 / (((x : ℝ) - 1) * (x - 2)) * f x + 2 / ((x : ℝ) - 1) * f 1 := rfl

/-- Evaluate the kernel supported at count two. -/
theorem fixed_apply (x : ℕ) (f : ℕ → ℝ) :
    fixed x f = 2 / ((x : ℝ) - 2) * f 2 := rfl

/-- Separate the fixed atom from the two contributions to the left law. -/
theorem left_apply (P D : NL) (f : ℕ → ℝ) :
    left P D f = 2 * f 1 + P (fun x => spread x f) + D (fun x => fixed x f) := rfl

/-- Separate the atoms at zero and two from the two transported terms. -/
theorem right_apply (P D : NL) (f : ℕ → ℝ) :
    right P D f = f 0 + f 2 + P (fun x => fixed x f) + D (fun x => spread x f) := rfl

variable {P D : NL} {b : ℕ}

private theorem spread_above {x : ℕ} (hx : 3 ≤ x) : Above 1 (spread x) := by
  have h : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ : 0 < (x : ℝ) - 1 := by linarith
  have h₂ : 0 < (x : ℝ) - 2 := by linarith
  intro f hf
  rw [spread_apply]
  exact add_nonneg (mul_nonneg (by positivity) (hf _ (by omega)))
    (mul_nonneg (by positivity) (hf _ le_rfl))

private theorem fixed_above {x : ℕ} (hx : 3 ≤ x) : Above 1 (fixed x) := by
  have h : (3 : ℝ) ≤ x := by exact_mod_cast hx
  intro f hf
  rw [fixed_apply]
  exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (hf _ (by decide))

/-- The left law is positive and supported on positive counts. -/
theorem left_above (hP : Above 3 P) (hD : Above 3 D) : Above 1 (left P D) := by
  intro f hf
  rw [left_apply]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hf 1 le_rfl))
    (hP _ fun _ hx => spread_above hx f hf)) (hD _ fun _ hx => fixed_above hx f hf)

/-- Both transported terms in the right law preserve positivity. -/
theorem right_pos (hP : Above 3 P) (hD : Above 3 D) : Positive (right P D) := by
  intro f hf
  rw [right_apply]
  exact add_nonneg (add_nonneg (add_nonneg (hf 0) (hf 2))
    (hP _ fun _ hx => (fixed_above hx).pos f hf))
    (hD _ fun _ hx => (spread_above hx).pos f hf)

/-- The unnormalized right law puts exactly one unit of mass at zero. -/
theorem right_present (hP : Above 3 P) (hD : Above 3 D) :
    right P D present = right P D 1 - 1 := by
  have he {E : NL} (h : Above 1 E) : E present = E 1 := by
    apply h.eq
    intro x hx
    simp [present, show 0 < x by omega]
  have hf := hP.eq (f := fun x => fixed x present) (g := fun x => fixed x 1)
    (fun _ hx => he (fixed_above hx))
  have hs := hD.eq (f := fun x => spread x present) (g := fun x => spread x 1)
    (fun _ hx => he (spread_above hx))
  rw [right_apply, right_apply, hf, hs]
  norm_num [present]
  ring

private theorem moments_start (hP : Above 3 P) (hD : Above 3 D)
    (k : ℕ) (hk : k ≤ 1) :
    left P D (fun x => (x : ℝ) ^ k) = right P D (fun x => (x : ℝ) ^ k) := by
  let f := fun x : ℕ => (x : ℝ) ^ k
  have he (x : ℕ) (hx : 3 ≤ x) : spread x f = fixed x f := by
    have h : (3 : ℝ) ≤ x := by exact_mod_cast hx
    have h₁ : (x : ℝ) - 1 ≠ 0 := by linarith
    have h₂ : (x : ℝ) - 2 ≠ 0 := by linarith
    rw [spread_apply, fixed_apply]
    dsimp only [f]
    interval_cases k <;> norm_num <;> field_simp <;> ring
  change left P D f = right P D f
  rw [left_apply, right_apply, hP.eq he, hD.eq he]
  have h : 2 * f 1 = f 0 + f 2 := by
    dsimp only [f]
    interval_cases k <;> norm_num
  rw [h]

private theorem annihilate (hP : Above 3 P) (hD : Above 3 D)
    (f : ℕ → ℝ) (hf : P f = f 0 + D f) :
    let g := fun x : ℕ => ((x : ℝ) - 1) * (x - 2) * f x
    left P D g = right P D g := by
  intro g
  have hs (x : ℕ) (hx : 3 ≤ x) : spread x g = 2 * f x := by
    have h : (3 : ℝ) ≤ x := by exact_mod_cast hx
    have h₁ : (x : ℝ) - 1 ≠ 0 := by linarith
    have h₂ : (x : ℝ) - 2 ≠ 0 := by linarith
    rw [spread_apply]
    norm_num [g]
    field_simp
  have hz (x : ℕ) : fixed x g = 0 := by simp [fixed_apply, g]
  rw [left_apply, right_apply, hP.eq hs, hD.eq hs, escale, escale, hf]
  simp only [hz, show (fun _ : ℕ => (0 : ℝ)) = 0 by rfl, map_zero]
  norm_num [g]
  ring

/-- Correcting at one and two gains two moments while suppressing the large counts. -/
theorem matched (hP : Above 3 P) (hD : Above 3 D)
    (h : ∀ k ≤ b, P (fun x => (x : ℝ) ^ k) =
      atom 0 (fun x => (x : ℝ) ^ k) + D (fun x => (x : ℝ) ^ k)) :
    Matches (b + 2) (left P D) (right P D) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact fun _ => moments_start hP hD _ (by decide)
  | one => exact fun _ => moments_start hP hD _ (by decide)
  | more k ih0 ih1 =>
    intro hk
    have he := annihilate hP hD (fun x => (x : ℝ) ^ k) (h k (by omega))
    have hr (x : ℕ) : ((x : ℝ) - 1) * (x - 2) * x ^ k =
        (x : ℝ) ^ (k + 2) - 3 * (x : ℝ) ^ (k + 1) + 2 * (x : ℝ) ^ k := by ring
    simp only [hr, eadd, esub, escale, ih0 (by omega), ih1 (by omega)] at he
    linarith

end
end QuantumQueryProblems.Surjectivity.Lower.Correction
