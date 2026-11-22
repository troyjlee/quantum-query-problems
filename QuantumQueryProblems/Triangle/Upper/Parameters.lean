import QuantumQueryProblems.Triangle.Upper.PosCost
import QuantumQueryProblems.Triangle.Upper.NegCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The parameters and the dual certificate

CLM, Appendix A (the stage calculation). Take `n = L⁴`, `s = b = L²` and `a = L³` for an integer
`L ≥ 2` (`sizes_pow`); both subset stages then satisfy `2k ≤ m`. The negative bound of
`negCost_le` becomes `793 L¹⁰ + 16 L⁹ ≤ 1024 L¹⁰` (`negBound_pow_eq`, `negBound_pow_le`) and the
positive cost is at most one (`posCost_le_one`). Rescaling the amplitudes by `λ² = 32 L⁵`
balances the two: `hasDualOn_triDetect` gives a dual adversary solution of cost `32 L⁵` for
triangle detection on `L⁴` vertices, on all inputs (diagonal bits arbitrary).
-/

namespace QuantumQueryProblems.Triangle.Upper

open QuantumQueryComplexity Finset Lower

/-- The sizes `n = L⁴`, `s = L²`, `a = L³`, `b = L²` are admissible for `L ≥ 2`. -/
theorem sizes_pow {L : ℕ} (hL : 2 ≤ L) : Sizes (L ^ 4) (L ^ 2) (L ^ 3) (L ^ 2) := by
  refine ⟨Nat.one_le_pow _ _ (by omega), Nat.pow_le_pow_right (by omega) (by norm_num),
    by nlinarith, ?_, ?_⟩
  · rw [pow_succ L 2]
    exact Nat.mul_le_mul_left _ hL |>.trans_eq' (by ring)
  · rw [pow_succ L 3]
    exact Nat.mul_le_mul_left _ hL |>.trans_eq' (by ring)

/-- The negative bound at the chosen sizes is `793 L¹⁰ + 16 L⁹`. -/
theorem negBound_pow_eq {L : ℕ} (hL : 1 ≤ L) :
    9 * ((L ^ 2 : ℕ) : ℝ) * ((L ^ 4 : ℕ) : ℝ) ^ 2
        + 16 * ((((L ^ 3 : ℕ) : ℝ) * ((L ^ 2 : ℕ) : ℝ)) ^ 2
          + (((L ^ 4 : ℕ) : ℝ) / ((L ^ 3 : ℕ) : ℝ)) ^ 2 *
            (((L ^ 3 : ℕ) : ℝ) * ((L ^ 2 : ℕ) : ℝ) ^ 2 + 16 * ((L ^ 4 : ℕ) : ℝ) *
              (((L ^ 2 : ℕ) : ℝ) ^ 2 + (((L ^ 3 : ℕ) : ℝ) / ((L ^ 2 : ℕ) : ℝ)) ^ 2 *
                (((L ^ 2 : ℕ) : ℝ) + ((L ^ 2 : ℕ) : ℝ) ^ 2 / ((L ^ 2 : ℕ) : ℝ)))))
      = 793 * (L : ℝ) ^ 10 + 16 * (L : ℝ) ^ 9 := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- `793 L¹⁰ + 16 L⁹ ≤ 1024 L¹⁰` for `L ≥ 1`. -/
theorem negBound_pow_le {L : ℕ} (hL : 1 ≤ L) :
    793 * (L : ℝ) ^ 10 + 16 * (L : ℝ) ^ 9 ≤ 1024 * (L : ℝ) ^ 10 := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h9 : (0 : ℝ) ≤ (L : ℝ) ^ 9 := by positivity
  have h : (L : ℝ) ^ 9 ≤ (L : ℝ) ^ 10 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right h9 h1
  linarith

/-- **The dual certificate for triangle detection** on `L⁴` vertices (`L ≥ 2`): a dual adversary
solution of cost `32 L⁵` for `triDetect (L⁴)` on all pair-bit strings. -/
theorem hasDualOn_triDetect {L : ℕ} (hL : 2 ≤ L) :
    HasDualOn (id : (Sym2 (Fin (L ^ 4)) → Bool) → Sym2 (Fin (L ^ 4)) → Bool)
      (triDetect (L ^ 4)) (32 * (L : ℝ) ^ 5) := by
  have hS := sizes_pow hL
  have hL1 : 1 ≤ L := by omega
  have hN : (0 : ℝ) < 1024 * (L : ℝ) ^ 10 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL1
    positivity
  have h := hasDualOn_of_paths (triSys (L ^ 4) (L ^ 2) (L ^ 3) (L ^ 2)) id (triDetect (L ^ 4))
    (triMu (L ^ 2) (L ^ 3) (L ^ 2)) triPath (triSys_cond_nonneg _ _ _ _)
    triPath_nodup (fun _ hx => sum_triMu hS hx)
    (fun _ _ _ hx hy hp => triPath_telescope hx hy hp)
    (fun _ _ hx hm => condOf_pos_of_triMass hS hx hm) hN one_pos
    (fun y _ => (negCost_le hS y).trans
      ((negBound_pow_eq hL1).le.trans (negBound_pow_le hL1)))
    (fun _ hx => posCost_le_one hS hx)
  have hc : Real.sqrt (1024 * (L : ℝ) ^ 10 * 1) = 32 * (L : ℝ) ^ 5 := by
    rw [mul_one, show (1024 : ℝ) * (L : ℝ) ^ 10 = (32 * (L : ℝ) ^ 5) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rwa [hc] at h

end QuantumQueryProblems.Triangle.Upper
