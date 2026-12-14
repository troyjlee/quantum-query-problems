import QuantumQueryProblems.Surjectivity.Lower.Mixture
import QuantumQueryProblems.Surjectivity.Lower.Tails

set_option linter.style.header false

/-! # Separation of the reference probabilities and the degree bound

At zero the second branch almost always keeps every singleton. At a small
positive parameter the first block is very likely to miss a label.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open Finset Real Polynomial QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {b d m n N L B : ℕ} {μ ν E : NL} {t z : ℝ} {r s : (Fin m → ℕ) → ℝ}

/-- Probability that all independent labels occur. -/
theorem iid_full (E : NL) (m : ℕ) : iid E m full = E present ^ m := by
  unfold full
  rw [iid_prod E (fun _ : Fin m => present)]
  simp

private theorem loss_bound {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    1 - y ^ n ≤ n * (1 - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2 (n := n)))
      (sub_nonneg.mpr hy.2)]

private theorem ref_point (ht : 0 ≤ t) (hfit : FitsPair N n L t r s)
    (hs : ∀ x, s x ≤ 1) (x : Fin m → ℕ) :
    full x ≤ 2 * reference n L r s x + n * (1 - s x) +
      exp (-(2 * t * L)) * exp (2 * t * size x) := by
  have hl : 0 ≤ (n : ℝ) * (1 - s x) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hs x))
  by_cases hx : size x ≤ L
  · obtain ⟨⟨hr, _⟩, ⟨hy, _⟩⟩ := hfit x hx
    apply le_add_of_le_of_nonneg _ (by positivity)
    have h₁ := mul_nonneg (full_mem x).1 (pow_nonneg hr.1 n)
    have h₂ := mul_le_mul_of_nonneg_left (loss_bound hy n) (full_mem x).1
    have h₃ := mul_le_of_le_one_left hl (full_mem x).2
    simp only [reference, hx, ↓reduceIte]
    linarith
  · rw [← exp_add]
    have h₁ : 1 ≤ exp (-(2 * t * L) + 2 * t * size x) := by
      apply one_le_exp
      linarith [mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (le_of_not_ge hx) : (L : ℝ) ≤ size x) ht]
    linarith [(reference_bounds hfit x).1, (full_mem x).2]

/-- The positive input at the left endpoint. Only the second branch needs
a small expected number of deletions. -/
theorem reference_lower (ht : 0 ≤ t) (hfit : FitsPair N n L t r s)
    (hs : ∀ x, s x ≤ 1) (hp : Positive E) (h0 : E present = 1)
    (he : iid E m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40))
    (hloss : iid E m (fun x => n * (1 - s x)) ≤ 1 / 40) :
    19 / 40 ≤ iid E m (reference n L r s) := by
  have h := (iid_pos hp m).mono (ref_point ht hfit hs)
  rw [iid_full, h0, one_pow, eadd, eadd, escale, escale _ (exp _)] at h
  have htail := mul_le_mul_of_nonneg_left he (exp_pos (-(2 * t * L))).le
  rw [← exp_add] at htail
  have hsmall : exp (-(2 * t * L) + (t * L - 40)) ≤ 1 / 40 := by
    have h₁ := exp_small (le_refl (-20 : ℝ))
    apply le_trans (b := exp (-20 + -20))
    · rw [exp_le_exp]
      linarith [show 0 ≤ t * L by positivity]
    rw [exp_add]
    nlinarith [mul_self_le_mul_self (exp_pos _).le h₁]
  linarith

/-- Suppression when the expected number of missing labels is at least 20. -/
theorem reference_upper (hfit : FitsPair N n L t r s) (hp : Positive E)
    (hmiss : 20 ≤ (1 - E present) * m) :
    iid E m (reference n L r s) ≤ 1 / 20 := by
  apply ((iid_pos hp m).mono (fun x => (reference_bounds hfit x).2)).trans
  rw [iid_full]
  have h₀ : 0 ≤ E present := hp _ (fun x => by simp [present]; split <;> norm_num)
  apply (pow_le_pow_left₀ h₀ (show E present ≤ exp (E present - 1) by
    linarith [add_one_le_exp (E present - 1)]) m).trans
  rw [← exp_nat_mul]
  apply exp_small
  linarith

/-- A reference probability in [0,1] drops from at least 19/40 to at most
1/20. An approximating polynomial with error 3/40 must change fast enough
for the endpoint form of Markov's inequality. -/
theorem reference_jump {P J : ℝ → ℝ} (hp : Poly d P)
    (hb : ∀ u ∈ Set.Icc (0 : ℝ) 1, J u ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ u ∈ Set.Icc (0 : ℝ) 1, |P u - J u| ≤ 3 / 40)
    (hz : 0 < z) (hz' : z ≤ 1 / 2) (h₀ : 19 / 40 ≤ J 0) (h₁ : J z ≤ 1 / 20) :
    1 ≤ 16 * (d : ℝ) ^ 2 * z := by
  obtain ⟨p, hd, he⟩ := (hp.scale 2).sub (Poly.const d 1)
  have hgap : 1 / 2 ≤ p.eval 0 - p.eval z := by
    rw [he, he]
    linarith [(abs_le.mp (ha 0 (by constructor <;> norm_num))).1,
      (abs_le.mp (ha z ⟨hz.le, by linarith⟩)).2]
  have hpos : 1 ≤ d := by
    by_contra! h
    have hc := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
    rw [hc, eval_C, eval_C] at hgap
    norm_num at hgap
  refine endpoint hpos hd ?_ hz hz' hgap
  intro u hu
  rw [he, abs_le]
  obtain ⟨hl, hh⟩ := abs_le.mp (ha u hu)
  constructor <;> linarith [(hb u hu).1, (hb u hu).2]

/-- Finite lower bound for a count approximant. The hypotheses on the two
laws and on retention are separate from the degree statement. -/
theorem paired_lower {f : (Fin m ⊕ Fin n → ℕ) → ℝ} (hf : Low coord d f)
    (ha : ∀ x, size x < N → |f x - full x| ≤ 1 / 40)
    (hpair : ∀ j : ℕ, Low coord j (fun x => r x ^ j + s x ^ j))
    (hfit : FitsPair N n L t r s) (hs : ∀ x, s x ≤ 1) (hn : n ≤ N) (hL : L < N)
    (hd : d * B ≤ L) (hB : 0 < B) (ht : 0 ≤ t) (htB : 2 ≤ t * B)
    (h : Matches b μ ν) (hp : Positive μ) (hq : Positive ν)
    (hm : μ 1 = 1) (hn' : ν 1 = 1)
    (he : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      iid (mix μ ν u) m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40))
    (h0 : μ present = 1)
    (hloss : iid μ m (fun x => n * (1 - s x)) ≤ 1 / 40)
    (hz : 0 < z) (hz' : z ≤ 1 / 2) (hmiss : 20 ≤ (1 - mix μ ν z present) * m) :
    1 ≤ 16 * ((d / (b + 1) : ℕ) : ℝ) ^ 2 * z := by
  let J := fun u => iid (mix μ ν u) m (reference n L r s)
  have hpoly := iid_mix_poly h (paired_low hpair hf)
  refine reference_jump hpoly (J := J) ?_ ?_ hz hz' ?_ ?_
  · intro u hu
    have hm' := iid_one (mix_mass hm hn' u) m
    have hp' := iid_pos (mix_positive hp hq hu) m
    exact ⟨hp' _ fun x => (reference_bounds hfit x).1,
      (hp'.mono (g := 1) fun x =>
        (reference_bounds hfit x).2.trans (full_mem x).2).trans hm'.le⟩
  · intro u hu
    exact paired_close hf ha hpair hfit hn hL hd hB ht htB
      (mix_positive hp hq hu) (mix_mass hm hn' u) (he u hu)
  · have hzero : mix μ ν 0 = μ := by simp [mix]
    have he₀ := he 0 (by constructor <;> norm_num)
    rw [hzero] at he₀
    unfold J
    rw [hzero]
    exact reference_lower ht hfit hs hp h0 he₀ hloss
  · exact reference_upper hfit (mix_positive hp hq ⟨hz.le, by linarith⟩) hmiss

end
end QuantumQueryProblems.Surjectivity.Lower
