import QuantumQueryProblems.Surjectivity.Lower.Finite
import QuantumQueryProblems.Surjectivity.Lower.Grid

set_option linter.style.header false

/-! # Parameter choices for the lower bound

We take one active label for every 2^30 labels of slack, up to the same
fraction of the alphabet. The grid size b will be chosen separately.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

noncomputable section

variable {N R b m n s : ℕ}

private theorem choose_window (hs : 80 ≤ s) (hn : n + s ≤ N) (hb : 0 < b)
    (hfit : N ≤ 2 * b * s) :
    ∃ c : ℝ, Window N n (N / 1024) (1 / (132 * b)) (s / 1024 : ℝ) c := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  by_cases h : N / 1024 + n < N
  · exact ⟨0, by positivity, by positivity, le_rfl, by simp, by simp, Or.inl h⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : (n : ℝ) * (16 / n) = 16 := by field_simp
  refine ⟨16 / n, by positivity, by positivity, by positivity, ?_, he.le,
    Or.inr ⟨by omega, ?_, ?_, he.ge⟩⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    have h₁ : (64 : ℝ) * ((N / 1024 : ℕ) : ℝ) + 2 * s ≤ n := by
      exact_mod_cast (show 64 * (N / 1024) + 2 * s ≤ n by omega)
    linarith
  · have h₁ : (n : ℝ) + s ≤ N := by exact_mod_cast hn
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 132 * b)]
    have hl : ((N / 1024 : ℕ) : ℝ) + n ≤ 2 * N := by
      exact_mod_cast (show N / 1024 + n ≤ 2 * N by omega)
    have h₁ : (n : ℝ) + s ≤ N := by exact_mod_cast hn
    have h₂ : (N : ℝ) ≤ 2 * b * s := by exact_mod_cast hfit
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) b)]

private theorem apply_grid (hR : R = m + n + 1) (hN : R ≤ N)
    (hb : 0 < b) (hfit : N ≤ 2 * b * s) (hn : n + s ≤ N)
    (hm : 640 ≤ m) (hs : 2 ^ 30 * m ≤ s) (hb' : 2 ^ 24 * b ≤ N) :
    let d := 3 ^ 14 * approxDegree N R (1 / 3)
    N / 1024 < d * (264 * b) ∨ m ≤ 5120 * (d / (b + 1)) ^ 2 := by
  intro d
  let t : ℝ := 1 / (132 * b)
  have ht : 0 < t := by unfold t; positivity
  have ht' : 132 * t * b = 1 := by unfold t; field_simp
  obtain ⟨μ, ν, h⟩ := exists_count_laws hb ht ht'.le
  obtain ⟨c, hw⟩ := choose_window (by omega : 80 ≤ s) hn hb hfit
  have hc : (m : ℝ) * 128 ≤ (s / 1024 : ℝ) / 640 := by
    have h₁ : (2 : ℝ) ^ 30 * m ≤ s := by exact_mod_cast hs
    linarith
  have he : (m : ℝ) * (2 * t * 128) ≤ t * ((N / 1024 : ℕ) : ℝ) - 40 := by
    have h₁ : (256 : ℝ) * m + 5280 * b ≤ ((N / 1024 : ℕ) : ℝ) := by
      exact_mod_cast (show 256 * m + 5280 * b ≤ N / 1024 by omega)
    linarith [mul_le_mul_of_nonneg_left h₁ ht.le]
  let z : ℝ := 320 / m
  have hm' : (640 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hz : z * m = 320 := div_mul_cancel₀ _ hm₀.ne'
  have hz' : z ≤ 1 / 2 := (div_le_iff₀ hm₀).mpr (by linarith)
  have htB : 2 ≤ t * ((264 * b : ℕ) : ℝ) := by push_cast; linarith
  rcases degree_alternative hR hN h hw (by omega) (by positivity) htB hc he
      (show 0 < z by unfold z; positivity) hz' (by linarith) with hbig | hsmall
  · exact Or.inl hbig
  · right
    let k := d / (b + 1)
    change 1 ≤ 16 * (k : ℝ) ^ 2 * z at hsmall
    have h₁ : (m : ℝ) ≤ 5120 * (k : ℝ) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hsmall hm₀.le,
        congrArg (fun x : ℝ => (k : ℝ) ^ 2 * x) hz]
    exact_mod_cast h₁

/-- A lower bound with only integer hypotheses. The first alternative
comes from the cutoff, the second from the degree in the mixture weight. -/
theorem integer_alternative (hN : R ≤ N) (hu : 2 ^ 40 ≤ min (N - R) R)
    (hb : 0 < b) (hfit : N ≤ 2 * b * (N - R)) (hb' : 2 ^ 24 * b ≤ N) :
    let d := 3 ^ 14 * approxDegree N R (1 / 3)
    N / 1024 < d * (264 * b) ∨ min (N - R) R / 2 ^ 30 ≤ 5120 * (d / (b + 1)) ^ 2 := by
  let m := min (N - R) R / 2 ^ 30
  exact apply_grid (m := m) (n := R - m - 1) (by omega) hN hb hfit
    (by omega) (by omega) (by omega) hb'

end
end QuantumQueryProblems.Surjectivity.Lower
