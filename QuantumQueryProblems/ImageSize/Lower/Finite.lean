import QuantumQueryProblems.ImageSize.Lower.Constant
import QuantumQueryProblems.ImageSize.Lower.Taylor
import Mathlib.Algebra.Order.Field.GeomSum

set_option linter.style.header false

/-! # A finite numerical test for the constant-error degree

A geometric bound on the Taylor tails eliminates the remaining unknown
polynomials in the dual obstruction. The loss exponential in the central
index is acceptable when the truncation order is proportional to that index.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Real

noncomputable section

variable {m k J q h d b K L : ℕ} {t ρ : ℝ}

/-- The ratio of the geometric upper bound on the Taylor tail at layer h. -/
def tailRatio (d m q h : ℕ) : ℝ :=
  1152 * (d : ℝ) ^ 2 / (q : ℝ) ^ 2 * ((h : ℝ) / m)

private theorem coeff_tail {p : Polynomial ℝ} {M : ℝ} (n : ℕ)
    (hd : p.natDegree ≤ d) (hM : 0 < M)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), |p.eval z| ≤ M)
    (hq : 0 < q) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hr : tailRatio d m q h ≤ ρ) :
    ∑ j ∈ Ico q n, |p.coeff j| * ((h : ℝ) / m) ^ j ≤ M * (ρ ^ q / (1 - ρ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (geom_sum_Ico_le_of_lt_one (m := q) (n := n) hρ hρ') hM.le)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hjq := (mem_Ico.mp hj).1
  refine le_trans (mul_le_mul_of_nonneg_right
    (coeff_interval hd hM hb (hq.trans_le hjq)) (by positivity : 0 ≤ ((h : ℝ) / m) ^ j)) ?_
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hM.le
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hr) j
  unfold tailRatio
  gcongr

/-- A single geometric bound for the combined tail of all corrected layers. -/
theorem remainder_le {P : ℕ → Polynomial ℝ}
    (hP : ∀ i ≤ m, (P i).natDegree ≤ d ∧
      ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), |(P i).eval z| ≤ 2 * 66 ^ i / √(m.choose i : ℝ))
    (hJ : J ≤ k) (hJm : J ≤ m) (hq : 0 < q)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hr : tailRatio d m q h ≤ ρ) :
    taylorRemainder m k J q h P ≤ 2 * 132 ^ k * (ρ ^ q / (1 - ρ)) := by
  let A := (2 : ℝ) * 66 ^ k * (ρ ^ q / (1 - ρ))
  have hA : 0 ≤ A := by
    have : 0 < 1 - ρ := sub_pos.mpr hρ'
    unfold A
    positivity
  calc
    _ ≤ ∑ i ∈ range (J + 1), (k.choose i : ℝ) * A := by
      refine sum_le_sum fun i hi => ?_
      have hiJ : i ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have him : i ≤ m := hiJ.trans hJm
      refine mul_le_mul_of_nonneg_left
        (coeff_tail _ (hP i him).1 (by positivity : 0 < (2 : ℝ) * 66 ^ k) ?_ hq hρ hρ' hr)
        (by positivity)
      intro z hz
      have hmin : (1 : ℝ) ≤ √(m.choose i : ℝ) := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        exact_mod_cast Nat.choose_pos him
      exact ((hP i him).2 z hz).trans
        ((div_le_self (by positivity) hmin).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hiJ.trans hJ))
            (by norm_num)))
    _ ≤ ∑ i ∈ range (k + 1), (k.choose i : ℝ) * A :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hJ))
        (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← sum_mul]
      have hs : ∑ i ∈ range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hs, show (132 : ℝ) = 2 * 66 by norm_num, mul_pow]
      unfold A
      ring

/-- A sufficient numerical condition for a strict lower bound at error 1/3.
The hypotheses involve only the profile, integer parameters, and real numbers.
The degree threshold D need not equal the actual approximate degree. -/
theorem finite_lower {N R l a D : ℕ} (g : ℕ → Bool) (nodes : Finset ℕ)
    (hR : R = m + (l + a) + 1) (hL : L + l < N)
    (hd : (3 ^ 16 * D) * K ≤ L) (hK : 0 < K)
    (hb : 0 < b) (ht : 0 < t) (hbt : 132 * t * b ≤ 1) (htK : 4 ≤ t * K)
    (hc : m * (2 * t * 224) ≤ t * L - 40)
    (hk : J ≤ k) (hcard : q + 1 ≤ nodes.card) (hq : 0 < q) (hqm : q ≤ m - J + 1)
    (hnode : ∀ h ∈ nodes, J ≤ h ∧ h ≤ m)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hr : ∀ h ∈ nodes, tailRatio (3 ^ 16 * D / (b + 1)) m q h ≤ ρ)
    (hsep : ∑ h ∈ nodes, |dualWeight nodes k h| *
        (correctionBudget m k J h + 2 * 132 ^ k * (ρ ^ q / (1 - ρ))) <
      |∑ h ∈ nodes, dualWeight nodes k h * QuantumQueryComplexity.bit (g (a + h))|) :
    D < approxDegree N R g (1 / 3) := by
  by_contra! hD
  have hmul := Nat.mul_le_mul_left (3 ^ 16) hD
  obtain ⟨P, hP, hw⟩ := constant_dual_obstruction g hR hL
    ((Nat.mul_le_mul_right K hmul).trans hd) hK hb ht hbt htK hc
  apply hsep.not_ge
  refine (hw k J q nodes hk hcard hq hqm hnode).trans (sum_le_sum fun h hh => ?_)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply add_le_add_right
  have hn := hnode h hh
  exact remainder_le (fun i hi =>
    ⟨(hP i hi).1.trans (Nat.div_le_div_right hmul), (hP i hi).2⟩)
    hk (hn.1.trans hn.2) hq hρ hρ' (hr h hh)

end
end QuantumQueryProblems.ImageSize.Lower
