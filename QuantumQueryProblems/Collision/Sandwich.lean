import QuantumQueryProblems.Collision.Lower
import QuantumQueryProblems.Collision.Upper
import QuantumQueryComplexity.Quantum.OneHotTransport

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The `Θ(n^{1/3})` collision sandwich

Both bounds together (`qQuery_sandwich`), and the same in the library's one-hot oracle model
(`oneHotQQuery_lower`, `oneHotQQuery_upper`, `oneHotQQuery_sandwich`). The one-hot model and the
value oracle simulate each other at a factor two (`half_le_oneHotQQueryOn_of_le_qQueryOn`,
`oneHotQQueryOn_le_two_mul_of_qQueryOn_le`), as for element distinctness
(`ed_oneHotQQuery_sandwich`).
-/

namespace QuantumQueryProblems.Collision

open Finset QuantumQueryComplexity

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- **The `Θ(n^{1/3})` sandwich**: for `n ≥ 2` even and `|σ| ≥ n`,
`n^{1/3}/200 ≤ Q_{1/3}(Coll) ≤ 57344 n^{1/3}`. -/
theorem qQuery_sandwich (hn : 2 ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤
        (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ∧
      (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
        57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) :=
  ⟨qQuery_lower heven hσ, qQuery_upper hn⟩

/-- **The one-hot lower bound**: for `n` even and `|σ| ≥ n`,
`n^{1/3}/400 ≤ Q^{1-hot}_{1/3}(Coll)`. -/
theorem oneHotQQuery_lower (heven : Even (Fintype.card ι))
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 400 ≤
      (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) := by
  have h := half_le_oneHotQQueryOn_of_le_qQueryOn collFun_det (by norm_num)
    (qQuery_lower (σ := σ) heven hσ)
  calc (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 400
      = ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200) / 2 := by ring
    _ ≤ _ := h

/-- **The one-hot upper bound**: for `n ≥ 2`, `Q^{1-hot}_{1/3}(Coll) ≤ 114688 n^{1/3}`. -/
theorem oneHotQQuery_upper (hn : 2 ≤ Fintype.card ι) :
    (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
      114688 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) := by
  have h := oneHotQQueryOn_le_two_mul_of_qQueryOn_le collFun_det (by norm_num)
    (qQuery_upper (σ := σ) hn)
  linarith

/-- **The one-hot `Θ(n^{1/3})` sandwich**: for `n ≥ 2` even and `|σ| ≥ n`,
`n^{1/3}/400 ≤ Q^{1-hot}_{1/3}(Coll) ≤ 114688 n^{1/3}`. -/
theorem oneHotQQuery_sandwich (hn : 2 ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 400 ≤
        (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ∧
      (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
        114688 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) :=
  ⟨oneHotQQuery_lower heven hσ, oneHotQQuery_upper hn⟩

end QuantumQueryProblems.Collision
