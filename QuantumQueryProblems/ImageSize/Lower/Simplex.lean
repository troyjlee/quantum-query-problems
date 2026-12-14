import QuantumQueryProblems.ImageSize.Counts
import QuantumQueryProblems.ImageSize.Lower.Expansion

set_option linter.style.header false

/-! # The signed experiment on an image-size approximant

The position average gives a polynomial in experimental counts. A second
average over the experimental labels makes the polynomial symmetric, which
allows direct use of the product-law Bernstein expansion.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Polynomial QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
  QuantumQueryProblems.Surjectivity.Lower

noncomputable section

variable {m d N R l t b : ℕ} {ε : ℝ} {F : (Fin m → ℕ) → ℝ}

/-- Average over permutations of the experimental labels. -/
def symmetrizeCounts (F : (Fin m → ℕ) → ℝ) (x : Fin m → ℕ) : ℝ :=
  average fun e : Equiv.Perm (Fin m) => F (x ∘ e)

/-- Permuting the input leaves the average unchanged. -/
theorem symmetrizeCounts_symmetric (F : (Fin m → ℕ) → ℝ) :
    CountSymmetric (symmetrizeCounts F) := by
  intro e x
  unfold symmetrizeCounts average
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft e)
  intro σ
  rfl

/-- Symmetrizing count variables preserves the degree budget. -/
theorem symmetrizeCounts_low (hF : Low coord d F) :
    Low coord d (symmetrizeCounts F) := by
  unfold symmetrizeCounts average
  apply Low.scale
  apply Low.sum
  intro σ _
  exact hF.comp (fun x => x ∘ σ) (fun i => Low.coord _ (σ i))

/-- The approximation guarantee survives symmetrization, including all
active counts at the boundary of the allowed simplex. -/
theorem symmetrizeCounts_error {G : ℕ → ℝ}
    (hF : ∀ x, size x + l < N → |F x - G (zeros x)| ≤ ε)
    (x : Fin m → ℕ) (hx : size x + l < N) :
    |symmetrizeCounts F x - G (zeros x)| ≤ ε := by
  apply average_error
  intro e
  have hs : size (x ∘ e) = size x := Equiv.sum_comp e x
  have hz : zeros (x ∘ e) = zeros x :=
    Equiv.sum_comp e (fun i => if x i = 0 then 1 else 0)
  simpa only [hz] using hF (x ∘ e) (by rwa [hs])

/-- A symmetric simplex polynomial obtained directly from the approximate
degree on lists. There are `m` active counts, `l` singleton labels, `t`
permanently missing labels and one positive padding label. -/
theorem symmetric_simplex (N m l t : ℕ) (hR : R = m + (l + t) + 1)
    (he : 0 ≤ ε) (g : ℕ → Bool) :
    ∃ F : (Fin m → ℕ) → ℝ, Low coord (approxDegree N R g ε) F ∧ CountSymmetric F ∧
      ∀ x, size x + l < N → |F x - QuantumQueryComplexity.bit (g (t + zeros x))| ≤ ε := by
  obtain ⟨F, hd, hF⟩ := simplex (ι := Fin m) N l t (by simpa using hR) he g
  refine ⟨symmetrizeCounts F, symmetrizeCounts_low hd, symmetrizeCounts_symmetric F, ?_⟩
  exact symmetrizeCounts_error (G := fun a => QuantumQueryComplexity.bit (g (t + a))) hF

/-- The compressed polynomial family for every signed experiment on a single
common count approximant. The rates are expressed directly in the list
approximate degree. -/
theorem simplex_mixture (N m l t : ℕ) (hR : R = m + (l + t) + 1)
    (he : 0 ≤ ε) (g : ℕ → Bool) :
    ∃ F : (Fin m → ℕ) → ℝ, Low coord (approxDegree N R g ε) F ∧ CountSymmetric F ∧
      (∀ x, size x + l < N → |F x - QuantumQueryComplexity.bit (g (t + zeros x))| ≤ ε) ∧
      ∀ (μ B D : NL) (b : ℕ), Matches b μ (D + B) → ∀ i ≤ m,
        (mixturePolynomial μ B D F i).natDegree ≤ approxDegree N R g ε / (b + 1) ∧
        ∀ z, (mixturePolynomial μ B D F i).eval z =
          averagedPairing (mix μ (D + B) z) B i F := by
  obtain ⟨F, hd, hs, hF⟩ := symmetric_simplex N m l t hR he g
  refine ⟨F, hd, hs, hF, fun μ B D b hb i hi => ?_⟩
  exact ⟨natDegree_mixturePolynomial_le hd hs hb hi,
    eval_mixturePolynomial hd hs μ B D hi⟩

end
end QuantumQueryProblems.ImageSize.Lower
