import QuantumQueryProblems.Surjectivity.Upper.Outer

set_option linter.style.header false

/-! # Finite power expansions of the outer filter in Section 8 -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

open Upper

variable {m n : ℕ} {A B : ℝ} {f g : ℝ → ℝ}

/-- A real polynomial written as a finite sum of powers of degree at most n.
The absolute coefficient sum is at most A even before collecting like powers. -/
def Expansion (n : ℕ) (A : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℕ) (c : I → ℝ),
    (∀ i, e i ≤ n) ∧ (∑ i, |c i|) ≤ A ∧ ∀ y, f y = ∑ i, c i * y ^ e i

namespace Expansion

/-- Increase the degree or coefficient budget. -/
theorem mono (h : Expansion n A f) (hd : n ≤ m) (hb : A ≤ B) : Expansion m B f := by
  obtain ⟨I, inst, e, c, he, hc, hf⟩ := h
  exact ⟨I, inst, e, c, fun i => (he i).trans hd, hc.trans hb, hf⟩

/-- A single monomial with its exact cost. -/
theorem term (c : ℝ) (d : ℕ) : Expansion d |c| (fun y => c * y ^ d) :=
  ⟨Unit, inferInstance, fun _ => d, fun _ => c, fun _ => le_rfl, by simp, by simp⟩

/-- A constant polynomial. -/
theorem const (c : ℝ) : Expansion 0 |c| (fun _ => c) := by
  simpa using term c 0

/-- Add the coefficient budgets under addition. -/
theorem add (h : Expansion n A f) (h' : Expansion n B g) :
    Expansion n (A + B) (fun y => f y + g y) := by
  obtain ⟨I, iI, e, c, he, hc, hf⟩ := h
  obtain ⟨J, iJ, e', c', he', hc', hg⟩ := h'
  refine ⟨I ⊕ J, inferInstance, Sum.elim e e', Sum.elim c c', ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact he i
    · exact he' j
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using add_le_add hc hc'
  · intro y
    simp [Fintype.sum_sum_type, hf, hg]

/-- Multiplication by a scalar. -/
theorem scale (h : Expansion n A f) (a : ℝ) :
    Expansion n (|a| * A) (fun y => a * f y) := by
  obtain ⟨I, inst, e, c, he, hc, hf⟩ := h
  refine ⟨I, inst, e, fun i => a * c i, he, ?_, ?_⟩
  · simp only [abs_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  · intro y
    dsimp only
    rw [hf, mul_sum]
    simp only [mul_assoc]

/-- Subtract two expansions on the same degree budget. -/
theorem sub (h : Expansion n A f) (h' : Expansion n B g) :
    Expansion n (A + B) (fun y => f y - g y) := by
  simpa [sub_eq_add_neg] using h.add (h'.scale (-1))

/-- The product expansion is indexed by pairs of terms. -/
theorem mul (h : Expansion n A f) (h' : Expansion m B g) :
    Expansion (n + m) (A * B) (fun y => f y * g y) := by
  obtain ⟨I, iI, e, c, he, hc, hf⟩ := h
  obtain ⟨J, iJ, e', c', he', hc', hg⟩ := h'
  refine ⟨I × J, inferInstance, fun p => e p.1 + e' p.2, fun p => c p.1 * c' p.2,
    fun p => Nat.add_le_add (he _) (he' _), ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, abs_mul, ← mul_sum, ← sum_mul]
    exact mul_le_mul hc hc' (sum_nonneg fun _ _ => abs_nonneg _)
      ((sum_nonneg fun _ _ => abs_nonneg _).trans hc)
  · intro y
    dsimp only
    rw [hf, hg, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring

/-- A product of normalized factors has multiplicative coefficient cost. -/
theorem pow (h : Expansion n A f) (k : ℕ) :
    Expansion (k * n) (A ^ k) (fun y => f y ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact ih.mul h

/-- Affine substitution with absolute coefficient sum at most three. -/
theorem affine (a b : ℝ) (h : |a| + |b| ≤ 3) :
    Expansion 1 3 (fun y => a + b * y) := by
  have h' := ((const a).mono (by decide : 0 ≤ 1) le_rfl).add (term b 1)
  simpa using h'.mono le_rfl h

/-- A Chebyshev factor applied to an affine function costs at most 8^n. -/
theorem chebyshev (h : Expansion 1 3 f) (n : ℕ) :
    Expansion n (8 ^ n) (fun y => cheb n (f y)) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using const 1
  | one =>
    simp only [cheb_one, pow_one]
    exact h.mono le_rfl (by norm_num)
  | more n ih ih' =>
    have hp := ((h.scale 2).mul ih').mono (by omega : 1 + (n + 1) ≤ n + 2) le_rfl
    have hq := hp.sub (ih.mono (by omega) le_rfl)
    simp_rw [cheb_step]
    apply hq.mono le_rfl
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ, pow_succ, pow_succ]
    linarith [show 0 ≤ (8 : ℝ) ^ n by positivity]

/-- Apply an expansion to approximate powers. The degree of the resulting
list polynomial is bounded by the common degree of the power approximants. -/
theorem apply_powers {α ι : Type} {v : ι → α → ℝ} {y : α → ℝ} {d : ℕ} {δ : ℝ}
    (h : Expansion n A f) (hp : Powers v y d n δ) (hδ : 0 ≤ δ) :
    ∃ p, Low v d p ∧ ∀ x, |p x - f (y x)| ≤ A * δ := by
  classical
  obtain ⟨I, inst, e, c, he, hc, hf⟩ := h
  choose p hlow ha using fun i => hp (e i) (he i)
  refine ⟨_, Low.sum (s := univ) (p := fun i x => c i * p i x)
    (fun i _ => (hlow i).scale _), fun x => ?_⟩
  rw [hf, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ i, |c i| * δ)
  · apply sum_le_sum
    intro i _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (ha i x) (abs_nonneg _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hc hδ

end Expansion

end
end QuantumQueryProblems.Surjectivity.SmallError
