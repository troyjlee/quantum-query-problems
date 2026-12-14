import QuantumQueryComplexity.Quantum.AlphabetPolynomialMethod
import QuantumQueryProblems.KDistinctness.ApproxDegree.Symmetry

set_option linter.style.header false

/-! # Approximate degree of surjectivity

Every row of the indicator array encodes one entry of a list. The target is the
surjectivity bit, with no additional range condition on the approximant.
-/

namespace QuantumQueryProblems.Surjectivity

open QuantumQueryComplexity Finset
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

/-- Surjectivity on the entire set of length N lists over R labels. -/
def surjFun {N R : ℕ} (x : Fin N → Fin R) : Bool :=
  decide (∀ a : Fin R, ∃ i : Fin N, x i = a)

/-- Minimum degree on the valid one-hot encodings, with absolute error ε. -/
def approxDegree (N R : ℕ) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial (Fin N × Fin R) ℝ,
    p.totalDegree ≤ d ∧ OneHotApproximatesOn p id surjFun ε}

/-- Constant-error scale when 2 ≤ R ≤ N. -/
def scale (N R : ℕ) : ℝ :=
  (R : ℝ) ^ (2 / 3 : ℝ) +
    Real.sqrt N * ((min (N - R) R : ℕ) : ℝ) ^ (1 / 4 : ℝ)

variable {N R d : ℕ} {ε : ℝ}

/-- The decision bit is true exactly when every label has a preimage. -/
@[simp] theorem surjFun_eq_true (x : Fin N → Fin R) :
    surjFun x = true ↔ Function.Surjective x := by
  simp [surjFun, Function.Surjective]

/-- Evaluation on a list agrees with evaluation in the indicator coordinates. -/
theorem eval_ind (p : MvPolynomial (Fin N × Fin R) ℝ) (x : Fin N → Fin R) :
    MvPolynomial.eval (fun j => ind j x) p = evalBool p (oneHot x) := by
  simp [evalBool, oneHot, QuantumQueryComplexity.bit, ind,
    QuantumQueryProblems.KDistinctness.ApproxDegree.Internal.bit]

/-- A degree bound in abstract coordinates gives an explicit polynomial of that degree. -/
theorem represents {ι α : Type} {v : ι → α → ℝ} {f : α → ℝ} {d : ℕ}
    (hf : Low v d f) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧
      ∀ x, MvPolynomial.eval (fun i => v i x) p = f x := by
  induction hf with
  | const d r => exact ⟨MvPolynomial.C r, by simp, by simp⟩
  | add _ _ ih ik =>
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨q, hq, eq⟩ := ik
    exact ⟨p + q, (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq),
      by simp [ep, eq]⟩
  | step i _ ih =>
    obtain ⟨p, hp, ep⟩ := ih
    refine ⟨MvPolynomial.X i * p, (MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right hp _
    · simp [ep]

/-- A sum of full-list indicator monomials realizes surjectivity exactly. -/
theorem exact_polynomial (N R : ℕ) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ N ∧
      ∀ x, evalBool p (oneHot x) = QuantumQueryComplexity.bit (surjFun x) := by
  classical
  let term (y : Fin N → Fin R) : MvPolynomial (Fin N × Fin R) ℝ :=
    MvPolynomial.C (QuantumQueryComplexity.bit (surjFun y)) *
      ∏ i, MvPolynomial.X (i, y i)
  refine ⟨∑ y, term y, MvPolynomial.totalDegree_finsetSum_le ?_, ?_⟩
  · intro y _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    apply (Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) _).trans
    simp
  intro x
  rw [← eval_ind, map_sum, sum_eq_single x]
  · simp [term, map_prod, ind, QuantumQueryProblems.KDistinctness.ApproxDegree.Internal.bit]
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    unfold term
    rw [map_mul, map_prod, prod_eq_zero (mem_univ i), mul_zero]
    simp [ind, QuantumQueryProblems.KDistinctness.ApproxDegree.Internal.bit, Ne.symm hi]
  · simp

/-- A polynomial attains the minimum for every nonnegative error. -/
theorem approxDegree_attained (N R : ℕ) (he : 0 ≤ ε) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ approxDegree N R ε ∧
      OneHotApproximatesOn p id surjFun ε := by
  obtain ⟨p, hd, h⟩ := exact_polynomial N R
  have hn : {j : ℕ | ∃ q : MvPolynomial (Fin N × Fin R) ℝ, q.totalDegree ≤ j ∧
      OneHotApproximatesOn q id surjFun ε}.Nonempty :=
    ⟨N, p, hd, fun x => by simpa [h] using he⟩
  exact Nat.sInf_mem hn

/-- An indicator-degree certificate gives the same upper bound on the minimum. -/
theorem approxDegree_le {f : (Fin N → Fin R) → ℝ} (hf : Low ind d f)
    (ha : ∀ x, |f x - QuantumQueryComplexity.bit (surjFun x)| ≤ ε) :
    approxDegree N R ε ≤ d := by
  obtain ⟨p, hd, he⟩ := represents hf
  refine Nat.sInf_le ⟨p, hd, ?_⟩
  intro x
  rw [id_eq, ← eval_ind, he]
  exact ha x

/-- Any minimum-degree approximant can be used directly in degree inductions. -/
theorem approxDegree_low (N R : ℕ) (he : 0 ≤ ε) :
    ∃ f : (Fin N → Fin R) → ℝ, Low ind (approxDegree N R ε) f ∧
      ∀ x, |f x - QuantumQueryComplexity.bit (surjFun x)| ≤ ε := by
  obtain ⟨p, hp, ha⟩ := approxDegree_attained N R he
  refine ⟨_, (mv_low ind p).mono hp, ?_⟩
  intro x
  rw [eval_ind]
  exact ha x

/-- Increasing the allowed error cannot increase the minimum degree. -/
theorem approxDegree_antitone (N R : ℕ) {η : ℝ} (he : 0 ≤ ε) (h : ε ≤ η) :
    approxDegree N R η ≤ approxDegree N R ε := by
  obtain ⟨f, hf, ha⟩ := approxDegree_low N R he
  exact approxDegree_le hf (fun x => (ha x).trans h)

end
end QuantumQueryProblems.Surjectivity
