import QuantumQueryProblems.ImageSize.Counts
import QuantumQueryProblems.Surjectivity.SmallError.Regimes

set_option linter.style.header false

/-! # Surjectivity as a restriction at a change of the profile -/

namespace QuantumQueryProblems.ImageSize

open Finset Surjectivity.Upper Surjectivity.SmallError
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R n l t q k : ℕ} {g : ℕ → Bool} {ε : ℝ}

/-- After fixing l singleton labels and t absent labels, approximating the
remaining problem cannot be more expensive than the original profile. -/
theorem freeze_le (hN : n + l = N) (hR : q + (l + t) = R) (hq : 0 < q)
    (he : 0 ≤ ε) (g : ℕ → Bool) :
    approxDegree n q (fun h => g (t + h)) ε ≤ approxDegree N R g ε := by
  let a := fun x : Fin n → Fin q => freeze l t (occ x)
  have hs (x : Fin n → Fin q) (_ : True) : size (a x) = N := by
    rw [show a x = freeze l t (occ x) from rfl, freeze_size]
    simpa only [size, sum_occ] using hN
  have hc (i : Fin q ⊕ Fin l ⊕ Fin t) :
      ∃ f, Low ind 1 f ∧ ∀ x, True → f x = (a x i : ℝ) := by
    rcases i with (i | i | i)
    · have h := Low.sum (v := ind) (s := univ) (p := fun j : Fin n => ind (j, i))
        (fun j _ => Low.coord _ _)
      refine ⟨_, h, fun x _ => ?_⟩
      simp [a, freeze, occ, ind, bit]
    · exact ⟨_, Low.const 1 ((1 : ℕ) : ℝ), fun _ _ => rfl⟩
    · exact ⟨_, Low.const 1 ((0 : ℕ) : ℝ), fun _ _ => rfl⟩
  obtain ⟨f, hf, ha⟩ := reduce_counts ind (fun _ => True) a (by simpa using hR)
    (by omega : 0 < R) hs hc he g
  apply approxDegree_le hf
  intro x
  simpa only [profile, a, freeze_zeros, zeros_occ, Nat.add_comm (missing x) t] using ha x trivial

/-- If the value at t differs from all of the next q−1 values, the
restriction yields surjectivity (possibly complemented) on q labels. -/
theorem surj_le (hN : n + l = N) (hR : q + (l + t) = R) (hn : 0 < n) (hq : 0 < q)
    (hchange : ∀ j, 0 < j → j < q → g t ≠ g (t + j)) (he : 0 ≤ ε) :
    Surjectivity.approxDegree n q ε ≤ approxDegree N R g ε := by
  apply le_trans _ (freeze_le hN hR hq he g)
  obtain ⟨p, hp, ha⟩ := approxDegree_low n q (fun h => g (t + h)) he
  have val (x : Fin n → Fin q) : g (t + missing x) =
      if Surjectivity.surjFun x then g t else !(g t) := by
    by_cases h : missing x = 0
    · simp [h, (missing_zero x).mp h]
    have hj := hchange (missing x) (Nat.pos_of_ne_zero h) (missing_lt x hn)
    have hno := Bool.eq_false_iff.mpr (mt (missing_zero x).mpr h)
    simp only [hno, Bool.false_eq_true, ↓reduceIte]
    cases ht : g t <;> cases hi : g (t + missing x) <;> simp_all only [ne_eq,
      not_true_eq_false, Bool.not_false, Bool.not_true]
  cases ht : g t with
  | true =>
    apply Surjectivity.approxDegree_le hp
    intro x
    have hh := ha x
    simp only [profile, val, ht] at hh
    cases hv : Surjectivity.surjFun x <;> simpa only [hv, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] using hh
  | false =>
    apply Surjectivity.approxDegree_le ((Low.const _ 1).sub hp)
    intro x
    have hh := ha x
    simp only [profile, val, ht] at hh
    cases hv : Surjectivity.surjFun x <;>
      simp [hv, QuantumQueryComplexity.bit, abs_le] at hh ⊢ <;> constructor <;> linarith

/-- Every change contains a two-label surjectivity subproblem.
The free list has length N − R + t + 2. -/
theorem two_labels_le (hN : R ≤ N) (hc : Changes R g t) (he : 0 ≤ ε) :
    Surjectivity.approxDegree (N - (R - (t + 2))) 2 ε ≤ approxDegree N R g ε := by
  obtain ⟨ht, hx⟩ := hc
  apply surj_le (l := R - (t + 2)) (t := t) (by omega) (by omega) (by omega) (by omega) _ he
  intro j hj hj'
  rwa [show j = 1 by omega]

/-- For a threshold we may fix t labels absent while retaining every
position. This keeps the complete smaller-error surjectivity lower bound. -/
theorem threshold_lower (hN : 0 < N) (ht : t < R) (he : 0 ≤ ε) :
    Surjectivity.approxDegree N (R - t) ε ≤ approxDegree N R (threshold t) ε := by
  apply surj_le (l := 0) (t := t) (by omega) (by omega) hN (by omega) _ he
  intro j hj _
  simp [threshold, Nat.not_le_of_lt (show t < t + j by omega)]

/-- At a change all errors down to zero inherit the accuracy term
√(Nk). Here k is any positive exponent with ε ≤ 3^(−k) and k ≤ N. -/
theorem accuracy_lower (hN : 2 * R ≤ N) (hc : Changes R g t)
    (he : 0 ≤ ε) (hek : ε ≤ err k) (hk : 1 ≤ k) (hkN : k ≤ N) :
    accuracyTerm N k / 2 ^ 50 ≤ (approxDegree N R g ε : ℝ) := by
  let n := N - (R - (t + 2))
  let j := min n k
  have ht := hc.1
  have hn : 2 ≤ n := by unfold n; omega
  have hnn : N ≤ 2 * n := by unfold n; omega
  have hj : 1 ≤ j := by unfold j; omega
  have hjj : k ≤ 2 * j := by unfold j; omega
  have hd := discrete_lower (show 2 ≤ 2 by omega) hn hj (min_le_left n k)
  have hm := Surjectivity.approxDegree_antitone n 2 he
    (hek.trans (err_anti (min_le_right n k)))
  have hl : Surjectivity.approxDegree n 2 ε ≤ approxDegree N R g ε :=
    two_labels_le (by omega) hc he
  have hs : accuracyTerm n j ≤ Surjectivity.errorScale n 2 j := by
    unfold Surjectivity.errorScale
    exact le_add_of_nonneg_left (by unfold alphabetTerm slackTerm; positivity)
  have ha : accuracyTerm N k ≤ 2 * accuracyTerm n j := by
    apply (pow_le_pow_iff_left₀ (by unfold accuracyTerm; positivity)
      (by unfold accuracyTerm; positivity) (by decide : 2 ≠ 0)).mp
    rw [accuracy_sq, mul_pow, accuracy_sq]
    have hmul : (N : ℝ) * k ≤ (2 * n : ℝ) * (2 * j : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hnn hjj
    linarith
  have hd' := hd.trans (Nat.cast_le.mpr (hm.trans hl))
  linarith

end
end QuantumQueryProblems.ImageSize
