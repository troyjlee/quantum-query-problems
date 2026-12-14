import QuantumQueryProblems.Surjectivity.Lower.Amplify
import QuantumQueryProblems.Surjectivity.Lower.Window

set_option linter.style.header false

/-! # Finite surjectivity lower bound from a pair of moment-matched laws

The error is 1/3 on every list. The assumptions concern only the two laws
on a single count and numerical parameters. There is no hypothesis about
the polynomial outside the set of actual lists.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {μ ν : NL} {N R b m n B L : ℕ} {t C q a c z : ℝ}

private theorem mean_le (hp : Positive μ) (ht : 0 ≤ t) (hb : μ (tilted t) ≤ C) :
    mean μ ≤ C := by
  apply le_trans _ hb
  apply hp.mono
  intro i
  have h : (i : ℝ) ≤ (i : ℝ) ^ 2 := by
    exact_mod_cast (show i ≤ i ^ 2 by cases i <;> nlinarith)
  exact h.trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (by positivity)))

/-- Finite version of the endpoint argument in Sections 1–4. The first
alternative already forces large degree. In the second, the compressed
degree must be large enough to see the appearance of a missing label. -/
theorem degree_alternative (hR : R = m + n + 1) (hN : R ≤ N)
    (h : CountLaws b t C q μ ν) (hw : Window N n L t a c)
    (hL : L < N) (hB : 0 < B) (htB : 2 ≤ t * B)
    (hc : m * C ≤ a / 640) (he : m * (2 * t * C) ≤ t * L - 40)
    (hz : 0 < z) (hz' : z ≤ 1 / 2) (hmiss : 20 ≤ z * q * m) :
    let d := 3 ^ 14 * approxDegree N R (1 / 3)
    L < d * B ∨ 1 ≤ 16 * ((d / (b + 1) : ℕ) : ℝ) ^ 2 * z := by
  intro d
  by_cases hd : d * B ≤ L
  · right
    obtain ⟨f, hf, ha⟩ := amplified_counts (N := N) (ι := Fin m ⊕ Fin n)
      (show R = Fintype.card (Fin m ⊕ Fin n) + 1 by simpa using hR)
    let M := (m : ℝ) * mean μ
    have hM : 0 ≤ M :=
      mul_nonneg (Nat.cast_nonneg _) (h.posLeft _ fun i => Nat.cast_nonneg i)
    have hMa : M ≤ a := by
      have h' := mul_le_mul_of_nonneg_left (mean_le h.posLeft hw.nonneg h.boundLeft)
        (Nat.cast_nonneg (α := ℝ) m)
      unfold M
      linarith [hw.shift]
    have hfit := window_fits hw hM hMa m
    have ht : Low coord 1 (fun x : Fin m → ℕ => (size x : ℝ) + a) := by
      have hl := Low.sum (s := Finset.univ) (p := coord (ι := Fin m))
        (fun i _ => Low.coord _ i)
      simpa [size, coord] using hl.add (Low.const 1 a)
    have hp := retentionLow ht (fun _ => add_nonneg (Nat.cast_nonneg _) hw.shift.le)
      (add_nonneg hM hw.shift.le) c
    refine paired_lower hf ha hp hfit (minus_le_one hw.coeff) (by omega) hL hd hB
      hw.nonneg htB h.matchesThrough h.posLeft h.posRight h.massLeft h.massRight
      (fun _ hu => iid_mix_exp h hw.nonneg hu he) h.allLeft
      (expected_loss h.posLeft h.massLeft h.boundLeft hw hc) hz hz' ?_
    rw [mix_apply, h.allLeft]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.missRight hz.le)
      (Nat.cast_nonneg (α := ℝ) m)]
  · exact Or.inl (by omega)

end
end QuantumQueryProblems.Surjectivity.Lower
