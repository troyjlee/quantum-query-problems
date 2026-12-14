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

end
