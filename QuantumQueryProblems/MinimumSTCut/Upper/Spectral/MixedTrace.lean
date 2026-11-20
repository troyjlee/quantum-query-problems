import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.TraceMoment
import Mathlib.Tactic.Linarith

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-!
# A mixed trace inequality from Frobenius Gram convexity
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Matrix
open scoped Matrix

/-- A finite sequence with increasing first differences lies below its endpoint chord. -/
theorem discrete_chord (f : ℕ → ℝ) (D : ℕ)
    (hconv : ∀ j, j + 2 ≤ D → 2 * f (j + 1) ≤ f j + f (j + 2))
    (j : ℕ) (hj : j ≤ D) :
    (D : ℝ) * f j ≤ ((D - j : ℕ) : ℝ) * f 0 + (j : ℝ) * f D := by
  by_cases he : j = D
  · subst D
    simp
  have hleft : ∀ q, q < D → f q - f 0 ≤ (q : ℝ) * (f (q + 1) - f q) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro hq
      have hc := hconv q (by omega)
      push_cast
      calc
        f (q + 1) - f 0 ≤ ((q : ℝ) + 1) * (f (q + 1) - f q) := by
          linarith only [ih (by omega)]
        _ ≤ ((q : ℝ) + 1) * (f (q + 1 + 1) - f (q + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hc]) (by positivity)
  have hstep : ∀ q, j ≤ q → q < D → f (j + 1) - f j ≤ f (q + 1) - f q := by
    intro q
    induction q with
    | zero =>
      intro hq _
      have : j = 0 := by omega
      subst j
      rfl
    | succ q ih =>
      intro hq hD
      by_cases heq : q + 1 = j
      · rw [heq]
      · have hprev := ih (by omega) (by omega)
        have hc := hconv q (by omega)
        linarith only [hprev, hc]
  have hright : ∀ r, j + r ≤ D →
      (r : ℝ) * (f (j + 1) - f j) ≤ f (j + r) - f j := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hs := hstep (j + r) (by omega) (by omega)
      push_cast
      have hidx : j + (r + 1) = (j + r) + 1 := by omega
      rw [hidx]
      linarith only [hprev, hs]
  have hl := mul_le_mul_of_nonneg_left (hleft j (by omega))
    (show 0 ≤ ((D - j : ℕ) : ℝ) by positivity)
  have hr := hright (D - j) (by omega)
  rw [Nat.add_sub_of_le hj] at hr
  have hh : ((D - j : ℕ) : ℝ) * (f j - f 0) ≤ (j : ℝ) * (f D - f j) :=
    hl.trans (by simpa only [mul_left_comm] using
      mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ j by positivity))
  push_cast [Nat.cast_sub hj] at hh ⊢
  linarith only [hh]

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem trace_gram_nonneg (A : Matrix V V ℝ) : 0 ≤ trace (Aᵀ * A) := by
  classical
  simp only [trace, diag_apply, mul_apply, transpose_apply, ← pow_two]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem trace_gram_symm (A B : Matrix V V ℝ) :
    trace (Aᵀ * B) = trace (Bᵀ * A) := by
  rw [← trace_transpose (Aᵀ * B), transpose_mul, transpose_transpose]

private theorem trace_gram_abs (A B : Matrix V V ℝ) :
    2 * |trace (Aᵀ * B)| ≤ trace (Aᵀ * A) + trace (Bᵀ * B) := by
  have hsub := trace_gram_nonneg (A - B)
  have hadd := trace_gram_nonneg (A + B)
  simp only [transpose_sub, sub_mul, mul_sub, trace_sub, trace_gram_symm B A] at hsub
  simp only [transpose_add, add_mul, mul_add, trace_add, trace_gram_symm B A] at hadd
  rcases le_total 0 (trace (Aᵀ * B)) with hp | hn
  · rw [abs_of_nonneg hp]; linarith only [hsub]
  · rw [abs_of_nonpos hn]; linarith only [hadd]

private theorem trace_power_gram (X Y A : Matrix V V ℝ)
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (D i j : ℕ) (hi : i ≤ D) (hj : j ≤ D) :
    trace ((X ^ i * A * Y ^ (D - i))ᵀ * (X ^ j * A * Y ^ (D - j))) =
      trace (Aᵀ * X ^ (i + j) * A * Y ^ (2 * D - (i + j))) := by
  simp only [transpose_mul, transpose_pow, hX, hY]
  rw [show (Y ^ (D - i) * (Aᵀ * X ^ i)) * (X ^ j * A * Y ^ (D - j)) =
      Y ^ (D - i) * (Aᵀ * (X ^ i * X ^ j) * A * Y ^ (D - j)) by simp only [mul_assoc]]
  rw [← pow_add, trace_mul_comm (Y ^ (D - i)), mul_assoc
    (Aᵀ * X ^ (i + j) * A), ← pow_add]
  rw [show D - j + (D - i) = 2 * D - (i + j) by omega]

/-- Polynomial mixed-trace inequality for three real symmetric matrices.

The degree is even. The inequality is scaled by the total degree to avoid division. -/
theorem mixed_trace_abs_le (X Y A : Matrix V V ℝ)
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (hA : Aᵀ = A)
    (D k l : ℕ) (hkl : k + l = 2 * D) :
    ((2 * D : ℕ) : ℝ) * |trace (A * X ^ k * A * Y ^ l)| ≤
      (k : ℝ) * trace (A ^ 2 * X ^ (2 * D)) +
      (l : ℝ) * trace (A ^ 2 * Y ^ (2 * D)) := by
  let M (r : ℕ) := X ^ r * A * Y ^ (D - r)
  let G (r : ℕ) := trace ((M r)ᵀ * M r)
  have hgram (i j : ℕ) (hi : i ≤ D) (hj : j ≤ D) :
      trace ((M i)ᵀ * M j) = trace (A * X ^ (i + j) * A * Y ^ (2 * D - (i + j))) := by
    simpa only [M, hA] using trace_power_gram X Y A hX hY D i j hi hj
  have hconv (r : ℕ) (hr : r + 2 ≤ D) : 2 * G (r + 1) ≤ G r + G (r + 2) := by
    have hh : trace ((M r)ᵀ * M (r + 2)) = G (r + 1) := by
      unfold G
      rw [hgram r (r + 2) (by omega) hr, hgram (r + 1) (r + 1) (by omega) (by omega)]
      rw [show r + (r + 2) = r + 1 + (r + 1) by omega]
    have h := trace_gram_abs (M r) (M (r + 2))
    rw [hh] at h
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans h
  let i := min k D
  let j := k - i
  have hi : i ≤ D := min_le_right _ _
  have hij : i + j = k := Nat.add_sub_of_le (min_le_left _ _)
  have hj : j ≤ D := by dsimp [i, j]; omega
  have h1 := discrete_chord G D hconv i hi
  have h2 := discrete_chord G D hconv j hj
  have h3 := trace_gram_abs (M i) (M j)
  rw [hgram i j hi hj, hij, show 2 * D - k = l by omega] at h3
  change 2 * |trace (A * X ^ k * A * Y ^ l)| ≤ G i + G j at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (D : ℝ) by positivity)
  have h0 : G 0 = trace (A ^ 2 * Y ^ (2 * D)) := by
    unfold G
    rw [hgram 0 0 (by omega) (by omega)]
    simp [pow_two]
  have hD : G D = trace (A ^ 2 * X ^ (2 * D)) := by
    unfold G
    rw [hgram D D le_rfl le_rfl, show D + D = 2 * D by omega]
    simp only [Nat.sub_self, pow_zero, mul_one]
    rw [trace_mul_comm (A * X ^ (2 * D)) A, ← mul_assoc, ← pow_two]
  have hsum : D - i + (D - j) = l := by omega
  have hcast := congrArg (fun z : ℕ => (z : ℝ)) hsum
  have hcast' := congrArg (fun z : ℕ => (z : ℝ)) hij
  push_cast at hcast hcast' ⊢
  have w0 : (↑(D - i) : ℝ) * G 0 + (↑(D - j) : ℝ) * G 0 = (l : ℝ) * G 0 := by
    rw [← add_mul, hcast]
  have wD : (i : ℝ) * G D + (j : ℝ) * G D = (k : ℝ) * G D := by
    rw [← add_mul, hcast']
  rw [← hD, ← h0, ← wD, ← w0]
  linarith only [h1, h2, h4]

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
