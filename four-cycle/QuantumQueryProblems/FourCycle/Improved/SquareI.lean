import QuantumQueryProblems.FourCycle.Lower.MaskedFinder
import QuantumQueryProblems.FourCycle.Improved.FindingI

/-!
# The promised square instance (improved bound)

The distributional finding bound of `FindingI.lean` is turned into a lower bound for the promised
square instance, exactly as in `Lower.Main`: an XOR-oracle decider `A` for the inputs with at most
one rectangle (`Promised n`) yields the masked finder `maskedFinder A t`, which uses `672t` value
queries and finds the planted rectangle with probability at least `49/4096` on every input with
exactly one rectangle (`maskedFinder_successProbOn`); averaging over the labelled positive law
`μ⁺ = posMix` (`FinDist.le_avgSuccessProb_of_forall`, `mass_pos_posDist_iff`) and comparing with
the improved finding bound gives, for `n ≥ 10⁶`,

  `7/64 ≤ (1344t + 4)·√finalConstI·n^{-13/12}`

(`promised_square_boundI`) — the improved version of `Lower.promised_square_bound`, with the
exponent `13/12` of the four-cycle lower bound instead of Lee's `19/18`.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset

/-- **The promised square instance, improved bound.** For `n ≥ 10⁶`, an algorithm that decides
whether an `n × n` bipartite input contains a rectangle, with `t` XOR queries and error at most
`1/3` on every input with at most one rectangle, satisfies `7/64 ≤ (1344t + 4)√K n^{-13/12}`,
where `K = finalConstI`. -/
theorem promised_square_boundI {n : ℕ} (hn : 10 ^ 6 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1)
      (1 / 3)) :
    7 / 64 ≤ (1344 * (t : ℝ) + 4) * Real.sqrt finalConstI
      * (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
  have h := finding_boundI_params_std hn (maskedFinder A t) (672 * t)
  have : Nonempty (Rect (Fin n) (Fin n)) :=
    nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
  have havg : (49 / 4096 : ℝ) ≤ (posMix n (qOf n)).avgSuccessProb (maskedFinder A t) (672 * t)
      (fun ty => ty.2) (fun ty o => RectOut n ty.2 o) := by
    apply FinDist.le_avgSuccessProb_of_forall
    rintro ⟨C, y⟩ hmass
    have hu := (mass_pos_posDist_iff n (qOf n) C y).mp
      ((FinDist.mass_pos_mixture_iff _ _ C y).mp hmass).2
    have hcard : #(presentRects y) = 1 := by
      rw [card_eq_one]
      exact ⟨C, by ext C'; simp [presentRects, hu C']⟩
    exact maskedFinder_successProbOn A t hA hcard
  have hsq : (7 / 64 : ℝ) ≤ Real.sqrt ((posMix n (qOf n)).avgSuccessProb (maskedFinder A t)
      (672 * t) (fun ty => ty.2) (fun ty o => RectOut n ty.2 o)) := by
    have h764 : Real.sqrt (49 / 4096) = 7 / 64 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    rw [← h764]
    exact Real.sqrt_le_sqrt havg
  refine hsq.trans (h.trans (le_of_eq ?_))
  push_cast
  ring

end QuantumQueryProblems.FourCycle.Improved
