import QuantumQueryProblems.ImageSize.Lower.Separation
import QuantumQueryProblems.ImageSize.Transfer

set_option linter.style.header false
set_option exponentiation.threshold 2048

/-! # Length and degree parameters for the image-size lower bound -/

namespace QuantumQueryProblems.ImageSize.Lower

open Real QuantumQueryProblems.Surjectivity.SmallError

noncomputable section

variable {N m k b D : ℕ}

private theorem enough_length (hm : 2 ^ 50 * (k + 1) ≤ m) (hN : 2048 * m ≤ N)
    (hb : b ^ 2 ≤ N) : 448 * m + 5280 * b ≤ N / 2 := by
  have hsize : 42240 ^ 2 ≤ N := by omega
  have h : 42240 * b ≤ N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, sq N]
    exact Nat.mul_le_mul hsize hb
  omega

private theorem compressed_degree {X Y : ℝ} (hY : 0 < Y)
    (hd : (D : ℝ) ≤ X * Y / 2 ^ 325) (hx : X ≤ (b : ℝ) + 1) :
    ((3 ^ 16 * D / (b + 1) : ℕ) : ℝ) ≤ Y / 2 ^ 299 := by
  have hprod : ((3 ^ 16 * D / (b + 1) : ℕ) : ℝ) * ((b : ℝ) + 1) ≤
      3 ^ 16 * (D : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (3 ^ 16 * D) (b + 1)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (b : ℝ) + 1)
  linarith only [hprod, hd, mul_le_mul_of_nonneg_right hx hY.le,
    Nat.cast_nonneg (α := ℝ) D]

private theorem degree_times_block {X Y : ℝ} (hY : 0 < Y) (hX : 0 < X)
    (he : X ^ 2 * Y = (N : ℝ)) (hd : (D : ℝ) ≤ X * Y / 2 ^ 325) (hb : (b : ℝ) ≤ X) :
    (3 ^ 16 * D) * (528 * b) ≤ N / 2 := by
  have h : (D : ℝ) * b ≤ X * Y / 2 ^ 325 * X :=
    mul_le_mul hd hb (by positivity) (by positivity)
  have h' : 2 * ((3 ^ 16 * (D : ℝ)) * (528 * (b : ℝ))) ≤ (N : ℝ) := by
    linarith only [he, h, show (0 : ℝ) ≤ D * (b : ℝ) by positivity]
  have h'' : 2 * ((3 ^ 16 * D) * (528 * b)) ≤ N := by exact_mod_cast h'
  omega

private theorem slack_product {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (he : X ^ 2 * Y = (N : ℝ)) (hs : Y ^ 2 = (m : ℝ) * (k + 1)) :
    slackTerm N m (k + 1) = X * Y := by
  have hpow : slackTerm N m (k + 1) ^ 4 = (X * Y) ^ 4 := by
    rw [slack_fourth, Nat.cast_add, Nat.cast_one, mul_assoc ((N : ℝ) ^ 2),
      ← hs, ← he]
    ring
  have hp := pow_le_pow_iff_left₀
    (show 0 ≤ slackTerm N m (k + 1) by unfold slackTerm; positivity)
    (show 0 ≤ X * Y by positivity) (by decide : 4 ≠ 0)
  exact le_antisymm (hp.mp hpow.le) ((pow_le_pow_iff_left₀ (by positivity)
    (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp hpow.ge)

/-- The block length is the integer part of the square root of N divided by
the square root of the geometric mean of m and k+1. The two degree
constraints in the numerical obstruction then hold simultaneously. -/
theorem block_parameters (hm : 2 ^ 50 * (k + 1) ≤ m) (hN : 2048 * m ≤ N)
    (hd : (D : ℝ) ≤ slackTerm N m (k + 1) / 2 ^ 325) :
    ∃ b : ℕ, 0 < b ∧ 448 * m + 5280 * b ≤ N / 2 ∧
      (3 ^ 16 * D) * (528 * b) ≤ N / 2 ∧
      ((3 ^ 16 * D / (b + 1) : ℕ) : ℝ) ≤ √((m : ℝ) * (k + 1)) / 2 ^ 299 := by
  let Y := √((m : ℝ) * (k + 1))
  let X := √((N : ℝ) / Y)
  have hm' : 0 < m := by omega
  have hN' : 0 < N := by omega
  have hY : 0 < Y := by unfold Y; positivity
  have hX : 0 < X := by unfold X; positivity
  have hs : Y ^ 2 = (m : ℝ) * (k + 1) := sq_sqrt (by positivity)
  have he : X ^ 2 * Y = (N : ℝ) := by
    rw [show X ^ 2 = N / Y from sq_sqrt (by positivity), div_mul_cancel₀ _ hY.ne']
  have hy : 1 ≤ Y := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (show 1 ≤ m * (k + 1) from Nat.succ_le_of_lt (by positivity))
  have hy' : Y ≤ N := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact_mod_cast (show m * (k + 1) ≤ N ^ 2 by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega))
  have hx : 1 ≤ X := Real.one_le_sqrt.mpr ((le_div_iff₀ hY).mpr (by simpa using hy'))
  let b := ⌊X⌋₊
  have hb : 1 ≤ b := (Nat.one_le_floor_iff X).mpr hx
  have hb' : (b : ℝ) ≤ X := Nat.floor_le hX.le
  have hb₂ : b ^ 2 ≤ N := by
    have hh : (b : ℝ) ^ 2 ≤ N := by
      rw [← he]
      exact (pow_le_pow_left₀ (by positivity) hb' 2).trans
        (le_mul_of_one_le_right (sq_nonneg X) hy)
    exact_mod_cast hh
  rw [slack_product hX hY he hs] at hd
  exact ⟨b, hb, enough_length hm hN hb₂, degree_times_block hY hX he hd hb',
    compressed_degree hY hd (Nat.lt_floor_add_one X).le⟩

end
end QuantumQueryProblems.ImageSize.Lower
