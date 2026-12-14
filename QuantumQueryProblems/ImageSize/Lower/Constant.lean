import QuantumQueryProblems.ImageSize.Amplify
import QuantumQueryProblems.ImageSize.Lower.LayerBounds

set_option linter.style.header false

/-! # The finite obstruction for the original constant-error problem -/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Real

noncomputable section

variable {m b K L : ℕ} {t : ℝ}

/-- If the degree at error 1/3 is small, the same polynomial family must satisfy
the dual inequalities for every admissible set of nodes. The uniform bounds
and the compressed degrees include the cost of reducing the error. -/
theorem constant_dual_obstruction {N R l a : ℕ} (g : ℕ → Bool)
    (hR : R = m + (l + a) + 1) (hL : L + l < N)
    (hd : (3 ^ 16 * approxDegree N R g (1 / 3)) * K ≤ L) (hK : 0 < K)
    (hb : 0 < b) (ht : 0 < t) (hbt : 132 * t * b ≤ 1) (htK : 4 ≤ t * K)
    (hc : m * (2 * t * 224) ≤ t * L - 40) :
    ∃ P : ℕ → Polynomial ℝ,
      (∀ i ≤ m, (P i).natDegree ≤ (3 ^ 16 * approxDegree N R g (1 / 3)) / (b + 1) ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), |(P i).eval z| ≤ 2 * 66 ^ i / √(m.choose i : ℝ)) ∧
      ∀ (k J q : ℕ) (nodes : Finset ℕ), J ≤ k → q + 1 ≤ nodes.card →
        0 < q → q ≤ m - J + 1 → (∀ h ∈ nodes, J ≤ h ∧ h ≤ m) →
        |∑ h ∈ nodes, dualWeight nodes k h * QuantumQueryComplexity.bit (g (a + h))| ≤
          ∑ h ∈ nodes, |dualWeight nodes k h| *
            (correctionBudget m k J h + taylorRemainder m k J q h P) := by
  have ha := amplify_degree N R g
  obtain ⟨P, hp, hw⟩ := list_dual_obstruction g hR hL
    ((Nat.mul_le_mul_right K ha).trans hd) hK hb ht hbt htK hc
  refine ⟨P, fun i hi => ?_, hw⟩
  exact ⟨(hp i hi).1.trans (Nat.div_le_div_right ha), (hp i hi).2⟩

end
end QuantumQueryProblems.ImageSize.Lower
