import QuantumQueryProblems.Surjectivity.Lower.Overflow

set_option linter.style.header false

/-! # Extrapolating the paired average

This is the second use of extrapolation in the lower bound. Only totals
up to L are assigned probabilities. Beyond L the degree bound on the
paired function suffices.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open Finset Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {m n N d B L : ℕ} {t : ℝ} {r s : (Fin m → ℕ) → ℝ}

/-- Probability of a positive count at every label, truncated to totals at most L.
It counts every surviving label even on configurations that do not fit. The
first tail bound already accounts for their contribution. -/
def reference (n L : ℕ) (r s : (Fin m → ℕ) → ℝ) (x : Fin m → ℕ) : ℝ :=
  if size x ≤ L then 1 / 2 * (full x * r x ^ n + full x * s x ^ n) else 0

/-- Both branches must lie in the probability interval only on the smaller simplex. -/
def FitsPair (N n L : ℕ) (t : ℝ) (r s : (Fin m → ℕ) → ℝ) : Prop :=
  ∀ x, size x ≤ L → Fits N n (size x) t (r x) ∧ Fits N n (size x) t (s x)

/-- The truncated reference is between zero and the active-label indicator. -/
theorem reference_bounds (h : FitsPair N n L t r s) (x : Fin m → ℕ) :
    0 ≤ reference n L r s x ∧ reference n L r s x ≤ full x := by
  unfold reference
  obtain ⟨h₀, h₁⟩ := full_mem x
  split
  next hx =>
    obtain ⟨⟨hr, _⟩, ⟨hs, _⟩⟩ := h x hx
    have hnr := pow_nonneg hr.1 n
    have hns := pow_nonneg hs.1 n
    have hhr := pow_le_one₀ hr.1 hr.2 (n := n)
    have hhs := pow_le_one₀ hs.1 hs.2 (n := n)
    constructor
    · positivity
    · linarith [mul_le_mul_of_nonneg_left hhr h₀, mul_le_mul_of_nonneg_left hhs h₀]
  next => exact ⟨le_rfl, h₀⟩

/-- Extend a bounded approximation from the smaller simplex to the expectation.
The linear functional need only be positive, normalized and have the given
exponential moment. -/
theorem tail_extend {G J : (Fin m → ℕ) → ℝ} (hg : Low coord d G)
    (hd : d * B ≤ L) (hB : 0 < B) (ht : 0 ≤ t) (htB : 2 ≤ t * B)
    (hj : ∀ x, J x ∈ Set.Icc (0 : ℝ) 1)
    (hon : ∀ x, size x ≤ L → |G x - J x| ≤ 1 / 20)
    (hoff : ∀ x, L < size x → J x = 0)
    {E : NL} (hp : Positive E) (hm : E 1 = 1)
    (he : iid E m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40)) :
    |iid E m G - iid E m J| ≤ 3 / 40 := by
  have hb (x : Fin m → ℕ) (hx : size x ≤ d * B) : |G x| ≤ 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hon x (hx.trans hd))
    rw [abs_le]
    constructor <;> linarith [(hj x).1, (hj x).2]
  have hpoint (x : Fin m → ℕ) :
      |G x - J x| ≤ 1 / 20 + (2 * exp (-(t * L))) * exp (2 * t * size x) := by
    by_cases hx : size x ≤ L
    · exact (hon x hx).trans (le_add_of_nonneg_right (by positivity))
    rw [hoff x (by omega), sub_zero]
    apply (extrapolate hB ht (by linarith [add_one_le_exp (t * B)]) x hg
      (by norm_num) hb).trans
    apply le_add_of_nonneg_of_le (by norm_num)
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (le_of_not_ge hx) : (L : ℝ) ≤ size x) ht]
  rw [← map_sub]
  apply ((iid_pos hp m).abs (f := G - J) hpoint).trans
  rw [eadd, econst, iid_one hm, escale]
  have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * exp (-(t * L)))
  rw [mul_assoc _ _ (exp (t * L - 40)), ← exp_add, show -(t * L) + (t * L - 40) = -20 + -20 by ring,
    exp_add] at h
  have hsmall := exp_small (le_refl (-20 : ℝ))
  nlinarith [mul_self_le_mul_self (exp_pos _).le hsmall]

/-- The paired polynomial and the reference experiment differ by at most
3/40 in expectation. No bound on either retention outside size L is needed. -/
theorem paired_close {f : (Fin m ⊕ Fin n → ℕ) → ℝ}
    (hf : Low coord d f) (ha : ∀ z, size z < N → |f z - full z| ≤ 1 / 40)
    (hpair : ∀ j : ℕ, Low coord j (fun x => r x ^ j + s x ^ j))
    (hfit : FitsPair N n L t r s) (hn : n ≤ N) (hL : L < N)
    (hd : d * B ≤ L) (hB : 0 < B) (ht : 0 ≤ t) (htB : 2 ≤ t * B)
    {E : NL} (hp : Positive E) (hm : E 1 = 1)
    (he : iid E m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40)) :
    |iid E m (paired r s f) - iid E m (reference n L r s)| ≤ 3 / 40 := by
  have hg := count_growth hf ha (lt_of_le_of_lt hd hL) hB ht htB
  refine tail_extend (paired_low hpair hf) hd hB ht htB ?_ ?_ ?_ hp hm he
  · intro x
    obtain ⟨hl, hu⟩ := reference_bounds hfit x
    exact ⟨hl, hu.trans (full_mem x).2⟩
  · intro x hx
    obtain ⟨hr, hs⟩ := hfit x hx
    obtain ⟨hl, hu⟩ := abs_le.mp (thin_close hn ha hg ht x hr)
    obtain ⟨hl', hu'⟩ := abs_le.mp (thin_close hn ha hg ht x hs)
    simp only [paired, reference, hx, ↓reduceIte, abs_le]
    constructor <;> linarith
  · intro x hx
    simp [reference, not_le.mpr hx]

end
end QuantumQueryProblems.Surjectivity.Lower
