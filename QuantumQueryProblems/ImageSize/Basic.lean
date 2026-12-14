import QuantumQueryProblems.Surjectivity.Upper.SubsetDegree

set_option linter.style.header false

/-! # Boolean functions of the number of missing labels

The approximation domain consists of every list of N entries from R labels.
Values of the polynomial off the one-hot encodings are unrestricted.
-/

namespace QuantumQueryProblems.ImageSize

open Finset QuantumQueryComplexity Surjectivity.Upper
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

/-- A Boolean profile as a function of the number of missing labels.
Only indices below R can occur on a nonempty list. -/
def profile {N R : ℕ} (g : ℕ → Bool) (x : Fin N → Fin R) : Bool :=
  g (missing x)

/-- The indicator of at most t missing labels. -/
def threshold (t : ℕ) (h : ℕ) : Bool := decide (h ≤ t)

/-- A change between two consecutive attainable numbers of missing labels. -/
def Changes (R : ℕ) (g : ℕ → Bool) (t : ℕ) : Prop :=
  t + 1 < R ∧ g t ≠ g (t + 1)

/-- Minimum total degree of a polynomial in the list indicators at error ε. -/
def approxDegree (N R : ℕ) (g : ℕ → Bool) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial (Fin N × Fin R) ℝ,
    p.totalDegree ≤ d ∧ OneHotApproximatesOn p id (profile g) ε}

variable {N R d : ℕ} {ε : ℝ} {g : ℕ → Bool}

/-- Missing labels are the complement of the image. -/
theorem missing_add_image (x : Fin N → Fin R) :
    missing x + (univ.image x).card = R := by
  have h : univ.filter (fun a => occ x a = 0) = (univ.image x)ᶜ := by
    ext a
    simp [occ, Finset.filter_eq_empty_iff]
  unfold missing
  rw [h, card_compl_add_card, Fintype.card_fin]

/-- The image of a nonempty list contains at least one element. -/
theorem missing_lt (x : Fin N → Fin R) (hN : 0 < N) : missing x < R := by
  have hp : 0 < (univ.image x).card :=
    card_pos.mpr ⟨_, mem_image_of_mem x (mem_univ (⟨0, hN⟩ : Fin N))⟩
  have h := missing_add_image x
  omega

/-- The zero threshold is the surjectivity decision problem, at all errors. -/
@[simp] theorem threshold_zero (N R : ℕ) (ε : ℝ) :
    approxDegree N R (threshold 0) ε = Surjectivity.approxDegree N R ε := by
  have h : (profile (N := N) (R := R) (threshold 0)) = Surjectivity.surjFun := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [profile, threshold, decide_eq_true_eq, Nat.le_zero, missing_zero]
  rw [approxDegree, h]
  rfl

/-- A sum of full-list indicator monomials realizes any profile exactly. -/
theorem exact_polynomial (N R : ℕ) (g : ℕ → Bool) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ N ∧
      ∀ x, evalBool p (oneHot x) = QuantumQueryComplexity.bit (profile g x) := by
  classical
  let term (y : Fin N → Fin R) : MvPolynomial (Fin N × Fin R) ℝ :=
    MvPolynomial.C (QuantumQueryComplexity.bit (profile g y)) *
      ∏ i, MvPolynomial.X (i, y i)
  refine ⟨∑ y, term y, MvPolynomial.totalDegree_finsetSum_le ?_, ?_⟩
  · intro y _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    apply (Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) _).trans
    simp
  intro x
  rw [← Surjectivity.eval_ind, map_sum, sum_eq_single x]
  · simp [term, map_prod, ind, QuantumQueryProblems.KDistinctness.ApproxDegree.Internal.bit]
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    unfold term
    rw [map_mul, map_prod, prod_eq_zero (mem_univ i), mul_zero]
    simp [ind, QuantumQueryProblems.KDistinctness.ApproxDegree.Internal.bit, Ne.symm hi]
  · simp

/-- A polynomial attains the minimum for every nonnegative error. -/
theorem approxDegree_attained (N R : ℕ) (g : ℕ → Bool) (he : 0 ≤ ε) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ approxDegree N R g ε ∧
      OneHotApproximatesOn p id (profile g) ε := by
  obtain ⟨p, hd, h⟩ := exact_polynomial N R g
  have hn : {j : ℕ | ∃ q : MvPolynomial (Fin N × Fin R) ℝ, q.totalDegree ≤ j ∧
      OneHotApproximatesOn q id (profile g) ε}.Nonempty :=
    ⟨N, p, hd, fun x => by simpa [h] using he⟩
  exact Nat.sInf_mem hn

/-- An indicator-degree certificate gives the same upper bound on the minimum. -/
theorem approxDegree_le {f : (Fin N → Fin R) → ℝ} (hf : Low ind d f)
    (ha : ∀ x, |f x - QuantumQueryComplexity.bit (profile g x)| ≤ ε) :
    approxDegree N R g ε ≤ d := by
  obtain ⟨p, hd, he⟩ := Surjectivity.represents hf
  refine Nat.sInf_le ⟨p, hd, ?_⟩
  intro x
  rw [id_eq, ← Surjectivity.eval_ind, he]
  exact ha x

/-- Any minimum-degree approximant can be used directly in degree inductions. -/
theorem approxDegree_low (N R : ℕ) (g : ℕ → Bool) (he : 0 ≤ ε) :
    ∃ f : (Fin N → Fin R) → ℝ, Low ind (approxDegree N R g ε) f ∧
      ∀ x, |f x - QuantumQueryComplexity.bit (profile g x)| ≤ ε := by
  obtain ⟨p, hp, ha⟩ := approxDegree_attained N R g he
  refine ⟨_, (mv_low ind p).mono hp, ?_⟩
  intro x
  rw [Surjectivity.eval_ind]
  exact ha x


/-- Exact computation always uses degree at most the list length. -/
theorem exact_bound (N R : ℕ) (g : ℕ → Bool) (he : 0 ≤ ε) :
    approxDegree N R g ε ≤ N := by
  obtain ⟨p, hd, h⟩ := exact_polynomial N R g
  exact Nat.sInf_le ⟨p, hd, fun x => by simpa [h] using he⟩

/-- Increasing the permitted error can only decrease the minimum. -/
theorem approxDegree_antitone (N R : ℕ) (g : ℕ → Bool) {η : ℝ}
    (he : 0 ≤ ε) (h : ε ≤ η) :
    approxDegree N R g η ≤ approxDegree N R g ε := by
  obtain ⟨f, hf, ha⟩ := approxDegree_low N R g he
  exact approxDegree_le hf (fun x => (ha x).trans h)

end
end QuantumQueryProblems.ImageSize
