import QuantumQueryProblems.KDistinctness.ApproxDegree.Tight

set_option linter.style.header false

/-! # Approximate degree at small thresholds

The exponents for k = 2, 3, 4, 5 and 6 are 2/3, 5/7, 11/15, 23/31 and 47/63.
All statements quantify over every alphabet of size at least the list length.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree

open Finset

variable {ε : ℝ}

/-! ## 2-distinctness -/

private theorem exponent_2 :
    (1 - 2 ^ (2 - 2 : ℕ) / (2 ^ (2 : ℕ) - 1) : ℝ) = 2 / 3 := by norm_num

/-- Every signed 2-distinctness approximant has degree Ω(N^(2 / 3)). -/
theorem two_distinctness_lower (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ R : ℕ, N ≤ R →
      ∀ p : MvPolynomial (Fin N × Fin R) ℝ,
      (∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, #{i | x i = a} < 2 then 1 else -1)| ≤ ε) →
      c * (N : ℝ) ^ (2 / 3 : ℝ) ≤ p.totalDegree := by
  have h := k_distinctness_lower (by decide : 2 ≤ 2) he he'
  rw [exponent_2] at h
  exact h

/-- The minimum signed degree has the same lower bound, uniformly in R. -/
theorem two_distinctness_approxDegree (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (2 / 3 : ℝ) ≤ approxDegreeK 2 N R ε := by
  have h := k_distinctness_approxDegree (by decide : 2 ≤ 2) he he'
  rw [exponent_2] at h
  exact h

/-- A normalized witness exists for each degree below the 2-distinctness bound. -/
theorem two_distinctness_dual (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ R : ℕ, N ≤ R → ∀ d : ℕ,
      (d : ℝ) < c * (N : ℝ) ^ (2 / 3 : ℝ) →
      ∃ w : (Fin N → Fin R) → ℝ, (∑ x, |w x|) = 1 ∧
        ε < ∑ x, w x * (if ∀ a, #{i | x i = a} < 2 then 1 else -1) ∧
        ∀ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ d →
          ∑ x, w x * MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p = 0 := by
  have h := k_distinctness_dual (by decide : 2 ≤ 2) he he'
  rw [exponent_2] at h
  exact h

/-- The tight exponent for 2-distinctness at every positive fixed signed error below one. -/
theorem two_distinctness_tight (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (2 / 3 : ℝ) ≤ approxDegreeK 2 N R ε ∧
      (approxDegreeK 2 N R ε : ℝ) ≤ C * (N : ℝ) ^ (2 / 3 : ℝ) := by
  have h := k_distinctness_tight (by decide : 2 ≤ 2) he he'
  rw [exponent_2] at h
  exact h

/-! ## 3-distinctness -/

private theorem exponent_3 :
    (1 - 2 ^ (3 - 2 : ℕ) / (2 ^ (3 : ℕ) - 1) : ℝ) = 5 / 7 := by norm_num

/-- Every signed 3-distinctness approximant has degree Ω(N^(5 / 7)). -/
theorem three_distinctness_lower (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 3 ≤ N → ∀ R : ℕ, N ≤ R →
      ∀ p : MvPolynomial (Fin N × Fin R) ℝ,
      (∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, #{i | x i = a} < 3 then 1 else -1)| ≤ ε) →
      c * (N : ℝ) ^ (5 / 7 : ℝ) ≤ p.totalDegree := by
  have h := k_distinctness_lower (by decide : 2 ≤ 3) he he'
  rw [exponent_3] at h
  exact h

/-- The minimum signed degree has the same lower bound, uniformly in R. -/
theorem three_distinctness_approxDegree (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 3 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (5 / 7 : ℝ) ≤ approxDegreeK 3 N R ε := by
  have h := k_distinctness_approxDegree (by decide : 2 ≤ 3) he he'
  rw [exponent_3] at h
  exact h

/-- A normalized witness exists for each degree below the 3-distinctness bound. -/
theorem three_distinctness_dual (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 3 ≤ N → ∀ R : ℕ, N ≤ R → ∀ d : ℕ,
      (d : ℝ) < c * (N : ℝ) ^ (5 / 7 : ℝ) →
      ∃ w : (Fin N → Fin R) → ℝ, (∑ x, |w x|) = 1 ∧
        ε < ∑ x, w x * (if ∀ a, #{i | x i = a} < 3 then 1 else -1) ∧
        ∀ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ d →
          ∑ x, w x * MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p = 0 := by
  have h := k_distinctness_dual (by decide : 2 ≤ 3) he he'
  rw [exponent_3] at h
  exact h

/-- The tight exponent for 3-distinctness at every positive fixed signed error below one. -/
theorem three_distinctness_tight (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (5 / 7 : ℝ) ≤ approxDegreeK 3 N R ε ∧
      (approxDegreeK 3 N R ε : ℝ) ≤ C * (N : ℝ) ^ (5 / 7 : ℝ) := by
  have h := k_distinctness_tight (by decide : 2 ≤ 3) he he'
  rw [exponent_3] at h
  exact h

/-! ## 4-distinctness -/

private theorem exponent_4 :
    (1 - 2 ^ (4 - 2 : ℕ) / (2 ^ (4 : ℕ) - 1) : ℝ) = 11 / 15 := by norm_num

/-- Every signed 4-distinctness approximant has degree Ω(N^(11 / 15)). -/
theorem four_distinctness_lower (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 4 ≤ N → ∀ R : ℕ, N ≤ R →
      ∀ p : MvPolynomial (Fin N × Fin R) ℝ,
      (∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, #{i | x i = a} < 4 then 1 else -1)| ≤ ε) →
      c * (N : ℝ) ^ (11 / 15 : ℝ) ≤ p.totalDegree := by
  have h := k_distinctness_lower (by decide : 2 ≤ 4) he he'
  rw [exponent_4] at h
  exact h

/-- The minimum signed degree has the same lower bound, uniformly in R. -/
theorem four_distinctness_approxDegree (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 4 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (11 / 15 : ℝ) ≤ approxDegreeK 4 N R ε := by
  have h := k_distinctness_approxDegree (by decide : 2 ≤ 4) he he'
  rw [exponent_4] at h
  exact h

/-- A normalized witness exists for each degree below the 4-distinctness bound. -/
theorem four_distinctness_dual (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 4 ≤ N → ∀ R : ℕ, N ≤ R → ∀ d : ℕ,
      (d : ℝ) < c * (N : ℝ) ^ (11 / 15 : ℝ) →
      ∃ w : (Fin N → Fin R) → ℝ, (∑ x, |w x|) = 1 ∧
        ε < ∑ x, w x * (if ∀ a, #{i | x i = a} < 4 then 1 else -1) ∧
        ∀ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ d →
          ∑ x, w x * MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p = 0 := by
  have h := k_distinctness_dual (by decide : 2 ≤ 4) he he'
  rw [exponent_4] at h
  exact h

/-- The tight exponent for 4-distinctness at every positive fixed signed error below one. -/
theorem four_distinctness_tight (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 4 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (11 / 15 : ℝ) ≤ approxDegreeK 4 N R ε ∧
      (approxDegreeK 4 N R ε : ℝ) ≤ C * (N : ℝ) ^ (11 / 15 : ℝ) := by
  have h := k_distinctness_tight (by decide : 2 ≤ 4) he he'
  rw [exponent_4] at h
  exact h

/-! ## 5-distinctness -/

private theorem exponent_5 :
    (1 - 2 ^ (5 - 2 : ℕ) / (2 ^ (5 : ℕ) - 1) : ℝ) = 23 / 31 := by norm_num

/-- Every signed 5-distinctness approximant has degree Ω(N^(23 / 31)). -/
theorem five_distinctness_lower (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 5 ≤ N → ∀ R : ℕ, N ≤ R →
      ∀ p : MvPolynomial (Fin N × Fin R) ℝ,
      (∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, #{i | x i = a} < 5 then 1 else -1)| ≤ ε) →
      c * (N : ℝ) ^ (23 / 31 : ℝ) ≤ p.totalDegree := by
  have h := k_distinctness_lower (by decide : 2 ≤ 5) he he'
  rw [exponent_5] at h
  exact h

/-- The minimum signed degree has the same lower bound, uniformly in R. -/
theorem five_distinctness_approxDegree (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 5 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (23 / 31 : ℝ) ≤ approxDegreeK 5 N R ε := by
  have h := k_distinctness_approxDegree (by decide : 2 ≤ 5) he he'
  rw [exponent_5] at h
  exact h

/-- A normalized witness exists for each degree below the 5-distinctness bound. -/
theorem five_distinctness_dual (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 5 ≤ N → ∀ R : ℕ, N ≤ R → ∀ d : ℕ,
      (d : ℝ) < c * (N : ℝ) ^ (23 / 31 : ℝ) →
      ∃ w : (Fin N → Fin R) → ℝ, (∑ x, |w x|) = 1 ∧
        ε < ∑ x, w x * (if ∀ a, #{i | x i = a} < 5 then 1 else -1) ∧
        ∀ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ d →
          ∑ x, w x * MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p = 0 := by
  have h := k_distinctness_dual (by decide : 2 ≤ 5) he he'
  rw [exponent_5] at h
  exact h

/-- The tight exponent for 5-distinctness at every positive fixed signed error below one. -/
theorem five_distinctness_tight (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 5 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (23 / 31 : ℝ) ≤ approxDegreeK 5 N R ε ∧
      (approxDegreeK 5 N R ε : ℝ) ≤ C * (N : ℝ) ^ (23 / 31 : ℝ) := by
  have h := k_distinctness_tight (by decide : 2 ≤ 5) he he'
  rw [exponent_5] at h
  exact h

/-! ## 6-distinctness -/

private theorem exponent_6 :
    (1 - 2 ^ (6 - 2 : ℕ) / (2 ^ (6 : ℕ) - 1) : ℝ) = 47 / 63 := by norm_num

/-- Every signed 6-distinctness approximant has degree Ω(N^(47 / 63)). -/
theorem six_distinctness_lower (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 6 ≤ N → ∀ R : ℕ, N ≤ R →
      ∀ p : MvPolynomial (Fin N × Fin R) ℝ,
      (∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, #{i | x i = a} < 6 then 1 else -1)| ≤ ε) →
      c * (N : ℝ) ^ (47 / 63 : ℝ) ≤ p.totalDegree := by
  have h := k_distinctness_lower (by decide : 2 ≤ 6) he he'
  rw [exponent_6] at h
  exact h

/-- The minimum signed degree has the same lower bound, uniformly in R. -/
theorem six_distinctness_approxDegree (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 6 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (47 / 63 : ℝ) ≤ approxDegreeK 6 N R ε := by
  have h := k_distinctness_approxDegree (by decide : 2 ≤ 6) he he'
  rw [exponent_6] at h
  exact h

/-- A normalized witness exists for each degree below the 6-distinctness bound. -/
theorem six_distinctness_dual (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 6 ≤ N → ∀ R : ℕ, N ≤ R → ∀ d : ℕ,
      (d : ℝ) < c * (N : ℝ) ^ (47 / 63 : ℝ) →
      ∃ w : (Fin N → Fin R) → ℝ, (∑ x, |w x|) = 1 ∧
        ε < ∑ x, w x * (if ∀ a, #{i | x i = a} < 6 then 1 else -1) ∧
        ∀ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ d →
          ∑ x, w x * MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p = 0 := by
  have h := k_distinctness_dual (by decide : 2 ≤ 6) he he'
  rw [exponent_6] at h
  exact h

/-- The tight exponent for 6-distinctness at every positive fixed signed error below one. -/
theorem six_distinctness_tight (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 6 ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (47 / 63 : ℝ) ≤ approxDegreeK 6 N R ε ∧
      (approxDegreeK 6 N R ε : ℝ) ≤ C * (N : ℝ) ^ (47 / 63 : ℝ) := by
  have h := k_distinctness_tight (by decide : 2 ≤ 6) he he'
  rw [exponent_6] at h
  exact h

end QuantumQueryProblems.KDistinctness.ApproxDegree
