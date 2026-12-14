import QuantumQueryProblems.Surjectivity.Lower.Parameters
import Mathlib.Data.Nat.Sqrt

set_option linter.style.header false

/-! # Balancing the grid size and the compressed degree

Taking fourth powers lets us round the optimal grid size with two integer
square roots, including the rounding in the degree of the mixture.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

variable {N R s u d b : ℕ}

private theorem choose_size (hu : 2 ^ 40 ≤ u) (hun : u ≤ N) (hus : u ≤ s)
    (hs : N ^ 2 ≤ s ^ 3) :
    ∃ b : ℕ, 0 < b ∧ N ≤ 2 * b * s ∧ 2 ^ 24 * b ≤ N ∧
      b ^ 4 * u ≤ N ^ 2 ∧ N ^ 2 ≤ (b + 1) ^ 4 * u := by
  let b := Nat.sqrt (Nat.sqrt (N ^ 2 / u))
  have h₀ : 0 < u := by omega
  have h₁ : u ≤ N ^ 2 := hun.trans (by nlinarith)
  have sqrt_iff (i : ℕ) : i ≤ b ↔ i ^ 4 * u ≤ N ^ 2 := by
    unfold b
    rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul, Nat.le_div_iff_mul_le h₀]
  have hb : 1 ≤ b := (sqrt_iff 1).mpr (by simpa)
  have hlo := (sqrt_iff b).mp le_rfl
  have hhi : N ^ 2 ≤ (b + 1) ^ 4 * u :=
    le_of_not_ge (mt (sqrt_iff (b + 1)).mpr (by omega))
  refine ⟨b, hb, ?_, ?_, hlo, hhi⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      N ^ 4 = N ^ 2 * N ^ 2 := by ring
      _ ≤ ((b + 1) ^ 4 * u) * s ^ 3 := Nat.mul_le_mul hhi hs
      _ ≤ ((2 * b) ^ 4 * s) * s ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) hus)
      _ = (2 * b * s) ^ 4 := by ring
  · have hn : 2 ^ 40 ≤ N := hu.trans hun
    have hbig : (2 ^ 24) ^ 4 ≤ u * N ^ 2 := by
      exact le_trans (by decide : (2 ^ 24 : ℕ) ^ 4 ≤ 2 ^ 40 * (2 ^ 40) ^ 2)
        (Nat.mul_le_mul hu (Nat.pow_le_pow_left hn 2))
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      (2 ^ 24 * b) ^ 4 = b ^ 4 * (2 ^ 24) ^ 4 := by ring
      _ ≤ b ^ 4 * (u * N ^ 2) := Nat.mul_le_mul_left _ hbig
      _ = b ^ 4 * u * N ^ 2 := by ring
      _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_right _ hlo
      _ = N ^ 4 := by ring

private theorem from_cutoff (hn : 0 < N) (hlo : b ^ 4 * u ≤ N ^ 2)
    (h : N / 1024 < d * (264 * b)) : N ^ 2 * u ≤ (2 ^ 22 * d) ^ 4 := by
  have h' : N ≤ 2 ^ 22 * d * b := by
    have h₁ := (Nat.div_lt_iff_lt_mul (by decide : 0 < 1024)).mp h
    rw [show d * (264 * b) * 1024 = 270336 * (d * b) by ring] at h₁
    rw [mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_left (c := N ^ 2) _ (by positivity)
  calc
    N ^ 2 * (N ^ 2 * u) = N ^ 4 * u := by ring
    _ ≤ (2 ^ 22 * d * b) ^ 4 * u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h' 4)
    _ = b ^ 4 * u * (2 ^ 22 * d) ^ 4 := by ring
    _ ≤ N ^ 2 * (2 ^ 22 * d) ^ 4 := Nat.mul_le_mul_right _ hlo

private theorem from_compression (hu : 2 ^ 40 ≤ u) (hhi : N ^ 2 ≤ (b + 1) ^ 4 * u)
    (h : u / 2 ^ 30 ≤ 5120 * (d / (b + 1)) ^ 2) :
    N ^ 2 * u ≤ (2 ^ 22 * d) ^ 4 := by
  let k := d / (b + 1)
  have h₁ : u ≤ 2 ^ 44 * k ^ 2 := by unfold k; omega
  calc
    N ^ 2 * u ≤ (b + 1) ^ 4 * u * u := Nat.mul_le_mul_right _ hhi
    _ = (b + 1) ^ 4 * u ^ 2 := by ring
    _ ≤ (b + 1) ^ 4 * (2 ^ 44 * k ^ 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2)
    _ = (2 ^ 22 * (k * (b + 1))) ^ 4 := by ring
    _ ≤ (2 ^ 22 * d) ^ 4 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) 4

/-- Fourth-power form of the slack-dependent lower bound in the regime
where it can dominate the elementary restrictions. -/
theorem large_slack (hN : R ≤ N) (hu : 2 ^ 40 ≤ min (N - R) R)
    (hs : N ^ 2 ≤ (N - R) ^ 3) :
    N ^ 2 * min (N - R) R ≤ (2 ^ 45 * approxDegree N R (1 / 3)) ^ 4 := by
  obtain ⟨b, hb, hfit, hb', hlo, hhi⟩ := choose_size hu
    ((min_le_right _ _).trans hN) (min_le_left _ _) hs
  let D := approxDegree N R (1 / 3)
  have h : 2 ^ 22 * (3 ^ 14 * D) ≤ 2 ^ 45 * D := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  apply le_trans _ (Nat.pow_le_pow_left h 4)
  rcases integer_alternative hN hu hb hfit hb' with hbig | hsmall
  · exact from_cutoff (by omega) hlo hbig
  · exact from_compression hu hhi hsmall

end QuantumQueryProblems.Surjectivity.Lower
