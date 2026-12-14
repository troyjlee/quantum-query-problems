import QuantumQueryProblems.Surjectivity

/-! # Endpoint statements for the approximate degree of surjectivity -/

open QuantumQueryComplexity QuantumQueryProblems.Surjectivity
open QuantumQueryProblems.Surjectivity.Lower
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R : ℕ} {ε : ℝ}

/-- The target is the Boolean surjectivity bit on all lists. -/
example (x : Fin N → Fin R) : surjFun x = true ↔ ∀ a, ∃ i, x i = a :=
  surjFun_eq_true x

/-- The original approximation problem, with no condition off the input domain. -/
example (N R : ℕ) (he : 0 ≤ ε) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ approxDegree N R ε ∧
      ∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, ∃ i, x i = a then 1 else 0)| ≤ ε := by
  obtain ⟨p, hd, ha⟩ := approxDegree_attained N R he
  refine ⟨p, hd, fun x => ?_⟩
  simpa [evalBool, oneHot, QuantumQueryComplexity.bit, surjFun] using ha x

example (hR : 3 ≤ R) (hN : R ≤ N) (he : 0 ≤ ε) (he' : ε < 1 / 2) :
    Real.sqrt (1 - 2 * ε) / 16 * ((R - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤
      approxDegree N R ε :=
  element_lower hR hN he he'

example (hR : 2 ≤ R) (hN : R ≤ N) :
    ((N - R : ℕ) + 1 : ℝ) / 32 ≤ (approxDegree N R (1 / 3) : ℝ) ^ 2 :=
  or_lower hR hN

/-- Degree after averaging over both branches and then over the independent counts. -/
example {m n b d : ℕ} {μ ν : NL} (h : ∀ j ≤ b,
    μ (fun x => (x : ℝ) ^ j) = ν (fun x => (x : ℝ) ^ j))
    {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (c : ℝ)
    {f : (Fin m ⊕ Fin n → ℕ) → ℝ} (hf : Low coord d f) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d / (b + 1) ∧
      ∀ z, p.eval z = iid (mix μ ν z) m (deleted a M c f) :=
  experiment_poly h ha hM c hf

/-- Constant-error lower bound stated independently of the scale definition. -/
example (hR : 2 ≤ R) (hN : R ≤ N) :
    ((R : ℝ) ^ (2 / 3 : ℝ) +
       Real.sqrt N * ((min (N - R) R : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / 2 ^ 46 ≤
      (approxDegree N R (1 / 3) : ℝ) :=
  approxDegree_lower hR hN

/-- Every approximant on valid lists satisfies the lower bound. The only
hypothesis about the polynomial is its accuracy on those lists. -/
example (hR : 2 ≤ R) (hN : R ≤ N) (p : MvPolynomial (Fin N × Fin R) ℝ)
    (ha : ∀ x : Fin N → Fin R,
      |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
        (if ∀ a, ∃ i, x i = a then 1 else 0)| ≤ 1 / 3) :
    ((R : ℝ) ^ (2 / 3 : ℝ) +
       Real.sqrt N * ((min (N - R) R : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / 2 ^ 46 ≤
      (p.totalDegree : ℝ) := by
  apply polynomial_lower hR hN
  intro x
  simpa [evalBool, oneHot, QuantumQueryComplexity.bit, surjFun] using ha x

/-- The slack term vanishes for square lists. -/
example (hN : 2 ≤ N) :
    (N : ℝ) ^ (2 / 3 : ℝ) / 2 ^ 46 ≤ (approxDegree N N (1 / 3) : ℝ) := by
  simpa [scale, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
    approxDegree_lower hN le_rfl

/-- If the alphabet uses at most half the list, the slack term uses R. -/
example (hR : 2 ≤ R) (hN : 2 * R ≤ N) :
    Real.sqrt N * (R : ℝ) ^ (1 / 4 : ℝ) / 2 ^ 46 ≤
      (approxDegree N R (1 / 3) : ℝ) := by
  apply le_trans _ (approxDegree_lower hR (show R ≤ N by omega))
  unfold scale
  rw [min_eq_right (show R ≤ N - R by omega)]
  gcongr
  exact le_add_of_nonneg_left (by positivity)

/-- The upper witness in exactly the same list coordinates as the lower bound. -/
example (hR : 2 ≤ R) (hN : R ≤ N) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ,
      (p.totalDegree : ℝ) ≤ 2 ^ 11 * ((R : ℝ) ^ (2 / 3 : ℝ) +
        Real.sqrt N * ((min (N - R) R : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ∧
      ∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, ∃ i, x i = a then 1 else 0)| ≤ 1 / 3 := by
  obtain ⟨p, hp, ha⟩ := polynomial_upper hR hN
  refine ⟨p, hp, fun x => ?_⟩
  simpa [evalBool, oneHot, QuantumQueryComplexity.bit, surjFun] using ha x

/-- The explicit two-sided estimate. -/
example (hR : 2 ≤ R) (hN : R ≤ N) :
    ((R : ℝ) ^ (2 / 3 : ℝ) + Real.sqrt N *
      ((min (N - R) R : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / 2 ^ 46 ≤
        (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 11 * ((R : ℝ) ^ (2 / 3 : ℝ) +
      Real.sqrt N * ((min (N - R) R : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
  approxDegree_tight hR hN

/-- The constants work simultaneously for all lengths and alphabet sizes. -/
example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N R : ℕ, 2 ≤ R → R ≤ N →
    c * scale N R ≤ (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ C * scale N R := by
  refine ⟨1 / 2 ^ 46, 2 ^ 11, by positivity, by positivity, fun N R hR hN => ?_⟩
  rw [one_div, inv_mul_eq_div]
  exact approxDegree_tight hR hN

/-- Both bounds in the small alphabet regime. -/
example (hR : 2 ≤ R) (hN : 2 * R ≤ N) :
    Real.sqrt N * (R : ℝ) ^ (1 / 4 : ℝ) / 2 ^ 47 ≤ (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 12 * (Real.sqrt N * (R : ℝ) ^ (1 / 4 : ℝ)) :=
  small_alphabet hR hN

/-- The near-square interval, including R = N. -/
example (hR : 2 ≤ R) (hN : R ≤ N) (hr : N ≤ 2 * R)
    (hs : ((N - R : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ)) :
    (N : ℝ) ^ (2 / 3 : ℝ) / 2 ^ 47 ≤ (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 12 * (N : ℝ) ^ (2 / 3 : ℝ) :=
  near_square hR hN hr hs

/-- Rounding the slack to an integer preserves the intermediate exponent. -/
example (hN : 64 ≤ N) :
    let R := N - ⌊(N : ℝ) ^ (5 / 6 : ℝ)⌋₊
    (N : ℝ) ^ (17 / 24 : ℝ) / 2 ^ 47 ≤ (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 12 * (N : ℝ) ^ (17 / 24 : ℝ) :=
  intermediate_range hN

/-- Equation (7) with the floor, cap and all three terms expanded. -/
example (hR : 2 ≤ R) (hN : R ≤ N) (he : 0 < ε) (he' : ε ≤ 1 / 3) :
    let k := min N ⌊Real.logb 3 (1 / ε)⌋₊
    let u := min (N - R) R
    let S := (R : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) +
      Real.sqrt N * ((u : ℝ) * k) ^ (1 / 4 : ℝ) + Real.sqrt ((N : ℝ) * k)
    S / 2 ^ 49 ≤ (approxDegree N R ε : ℝ) ∧
      (approxDegree N R ε : ℝ) ≤ 2 ^ 16 * S :=
  approxDegree_small_error hR hN he he'

/-- Both constants are independent of the exponent as well as the two sizes. -/
example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N R k : ℕ, 2 ≤ R → R ≤ N → 1 ≤ k → k ≤ N →
    c * errorScale N R k ≤ (approxDegree N R ((1 / 3 : ℝ) ^ k) : ℝ) ∧
    (approxDegree N R ((1 / 3 : ℝ) ^ k) : ℝ) ≤ C * errorScale N R k := by
  refine ⟨1 / 2 ^ 49, 2 ^ 15, by positivity, by positivity, fun N R k hR hN hk hkN => ?_⟩
  rw [one_div, inv_mul_eq_div]
  exact approxDegree_powers_tight hR hN hk hkN

/-- At a power of one third there is no loss from the logarithm or floor. -/
example {k : ℕ} (hk : 1 ≤ k) :
    min N ⌊Real.logb 3 (1 / ((1 / 3 : ℝ) ^ k))⌋₊ = min N k :=
  SmallError.index_power N hk

/-- The smaller-error lower bound holds without restrictions off the list domain. -/
example (hR : 2 ≤ R) (hN : R ≤ N) (he : 0 < ε) (he' : ε ≤ 1 / 3)
    (p : MvPolynomial (Fin N × Fin R) ℝ)
    (ha : ∀ x : Fin N → Fin R,
      |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
        (if ∀ a, ∃ i, x i = a then 1 else 0)| ≤ ε) :
    errorScale N R (min N ⌊Real.logb 3 (1 / ε)⌋₊) / 2 ^ 49 ≤ (p.totalDegree : ℝ) := by
  apply polynomial_small_error_lower hR hN he he'
  intro x
  simpa [evalBool, oneHot, QuantumQueryComplexity.bit, surjFun] using ha x

/-- The upper witness uses the same indicator variables and Boolean target. -/
example (hR : 2 ≤ R) (hN : R ≤ N) (he : 0 < ε) (he' : ε ≤ 1 / 3) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ,
      (p.totalDegree : ℝ) ≤ 2 ^ 16 * errorScale N R (min N ⌊Real.logb 3 (1 / ε)⌋₊) ∧
      ∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, ∃ i, x i = a then 1 else 0)| ≤ ε := by
  obtain ⟨p, hp, ha⟩ := polynomial_small_error_upper hR hN he he'
  refine ⟨p, hp, fun x => ?_⟩
  simpa [evalBool, oneHot, QuantumQueryComplexity.bit, surjFun] using ha x

/-- At and below the capped error, including zero. -/
example (hR : 2 ≤ R) (hN : R ≤ N) (he : 0 ≤ ε) (he' : ε ≤ (1 / 3 : ℝ) ^ N) :
    (N : ℝ) / 2 ^ 49 ≤ (approxDegree N R ε : ℝ) ∧ approxDegree N R ε ≤ N :=
  approxDegree_saturated hR hN he he'

/-- The geometric-grid estimate of equation (8), with ordinary coefficients. -/
example {B k : ℕ} (hk : 1 ≤ k) (hb : k ≤ B) :
    ∃ Q : Polynomial ℝ, Q.eval 1 = 1 ∧
      (∀ h : ℕ, 0 < h → |Q.eval (Real.exp (-((h : ℝ) / B)))| ≤ Real.exp (-2 * k)) ∧
      (Q.natDegree : ℝ) ≤ 25 * Real.sqrt ((B : ℝ) * k) ∧
      (∑ j ∈ Finset.range (Q.natDegree + 1), |Q.coeff j|) ≤
        Real.exp (175 * Real.sqrt ((B : ℝ) * k)) :=
  SmallError.outer_polynomial hk hb

/-- In the near-square regime the transition depends on the error index. -/
example (hR : 2 ≤ R) (hN : R ≤ N) (hr : N ≤ 2 * R) (he : 0 < ε) (he' : ε ≤ 1 / 3)
    (hs : ((N - R : ℕ) : ℝ) ≤
      (N : ℝ) ^ (2 / 3 : ℝ) * (errorIndex N ε : ℝ) ^ (1 / 3 : ℝ)) :
    let A := (N : ℝ) ^ (2 / 3 : ℝ) * (errorIndex N ε : ℝ) ^ (1 / 3 : ℝ)
    A / 2 ^ 50 ≤ (approxDegree N R ε : ℝ) ∧ (approxDegree N R ε : ℝ) ≤ 2 ^ 18 * A :=
  SmallError.near_square hR hN hr he he' hs

/-- Below half the list length it suffices to keep the last two terms. -/
example (h : 2 * R ≤ N) (k : ℕ) :
    let S := Real.sqrt N * ((R : ℝ) * k) ^ (1 / 4 : ℝ) + Real.sqrt ((N : ℝ) * k)
    S ≤ errorScale N R k ∧ errorScale N R k ≤ 2 * S :=
  SmallError.small_scale h k

end
