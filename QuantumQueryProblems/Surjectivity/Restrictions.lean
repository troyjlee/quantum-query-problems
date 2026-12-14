import QuantumQueryProblems.Surjectivity.Lower.Counts
import QuantumQueryProblems.KDistinctness.ApproxDegree.PairReduction
import QuantumQueryComplexity.Polynomial.IntegerGrid

set_option linter.style.header false

/-! # Element distinctness and OR as restrictions of surjectivity

The simplex reduction lets us freeze counts rather than individual positions.
The lower bounds apply to unrestricted real polynomial approximants on lists.
-/

namespace QuantumQueryProblems.Surjectivity

open Finset Polynomial Function Lower
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R d : ℕ} {ε : ℝ}

/-- At equal list and alphabet sizes a surjection has no repeated value.
The KDistinctness sign is positive in this case. -/
theorem signK_two_eq (x : Fin N → Fin N) :
    signK 2 x = 2 * QuantumQueryComplexity.bit (surjFun x) - 1 := by
  have hi : (∀ a, #{i | x i = a} < 2) ↔ Injective x := by
    constructor
    · intro h i j hij
      apply card_le_one.mp (Nat.le_of_lt_succ (h (x j))) i _ j _ <;> simp [hij]
    · intro h a
      apply Nat.lt_succ_of_le
      apply card_le_one.mpr
      intro i hi j hj
      exact h (((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2.symm))
  classical
  simp only [signK_eq, hi, Finite.injective_iff_surjective, QuantumQueryComplexity.bit,
    surjFun_eq_true]
  split <;> norm_num

/-- The square instance inherits the element-distinctness bound, with the
signed error twice the Boolean error. -/
theorem square_lower (hN : 2 ≤ N) (he : 0 ≤ ε) (he' : ε < 1 / 2) :
    Real.sqrt (1 - 2 * ε) / 16 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ approxDegree N N ε := by
  obtain ⟨p, hp, ha⟩ := approxDegree_low N N he
  apply signed_pair hN le_rfl (by positivity : 0 ≤ 2 * ε) (by linarith)
    ((hp.scale 2).sub (Low.const _ 1))
  intro x
  rw [signK_two_eq]
  rw [abs_le]
  obtain ⟨hl, hu⟩ := abs_le.mp (ha x)
  constructor <;> linarith

private theorem counts_size (x : Fin N → Fin R) : size (counts x) = N := by
  apply Nat.cast_injective (R := ℝ)
  simp only [size, Nat.cast_sum, ← freq_counts, freq]
  rw [sum_comm]
  simp [bit]

private theorem full_counts (x : Fin N → Fin R) :
    full (counts x) = QuantumQueryComplexity.bit (surjFun x) := by
  classical
  simp [full_eq, QuantumQueryComplexity.bit, counts, card_pos, Finset.Nonempty,
    Surjective]

/-- Reserve a label for padding. An approximant on N entries now gives one on
R-1 entries over R-1 labels at the same error and degree. -/
theorem square_le (hR : 1 ≤ R) (hN : R ≤ N) (he : 0 ≤ ε) :
    approxDegree (R - 1) (R - 1) ε ≤ approxDegree N R ε := by
  obtain ⟨f, hf, ha⟩ := count_approximation (ι := Fin (R - 1)) N
    (show R = Fintype.card (Fin (R - 1)) + 1 by simp; omega) he
  have hc : Low ind (approxDegree N R ε)
      (fun x : Fin (R - 1) → Fin (R - 1) => f (counts x)) := by
    apply hf.comp counts
    intro a
    have h := Low.sum (s := univ) (p := fun i =>
      ind (I := Fin (R - 1)) (A := Fin (R - 1)) (i, a)) (fun i _ => Low.coord _ (i, a))
    simpa only [coord, ← freq_counts, freq, ind] using h
  apply approxDegree_le hc
  intro x
  rw [← full_counts]
  exact ha _ (by rw [counts_size]; omega)

/-- The lower bound obtained from the element-distinctness restriction. -/
theorem element_lower (hR : 3 ≤ R) (hN : R ≤ N) (he : 0 ≤ ε) (he' : ε < 1 / 2) :
    Real.sqrt (1 - 2 * ε) / 16 * ((R - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤
      approxDegree N R ε :=
  (square_lower (by omega : 2 ≤ R - 1) he he').trans
    (Nat.cast_le.mpr (square_le (by omega) hN he))

private def line (r i : ℕ) : Fin r ⊕ Unit → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => i)

/-- A polynomial in the counts remains a polynomial in one free count
when all the others are set to one. Use grid index i+1 for count i. -/
private theorem onLine {r : ℕ} {f : (Fin r ⊕ Unit → ℕ) → ℝ} (hf : Low coord d f) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ i : ℕ, p.eval ((i : ℝ) + 1) = f (line r i) := by
  induction hf with
  | const d c => exact ⟨C c, by simp, by simp⟩
  | add _ _ h k =>
    obtain ⟨p, hp, ep⟩ := h
    obtain ⟨q, hq, eq⟩ := k
    exact ⟨p + q, (natDegree_add_le ..).trans (max_le hp hq), by simp [ep, eq]⟩
  | @step d f i _ h =>
    obtain ⟨p, hp, ep⟩ := h
    cases i with
    | inl j => exact ⟨p, by omega, by simp [ep, coord, line]⟩
    | inr j =>
      refine ⟨p * (X - 1), (natDegree_mul_le ..).trans ?_, ?_⟩
      · exact Nat.add_le_add hp ((natDegree_sub_le ..).trans (by simp))
      · intro i
        simp [ep, coord, line, mul_comm]

/-- An approximant to the presence bit on the count grid 0,...,m
has degree squared at least m/32. The grid starts at one after shifting. -/
theorem presence_degree {m : ℕ} (hm₀ : 0 < m) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (h : ∀ i ≤ m, |p.eval ((i : ℝ) + 1) - present i| ≤ 1 / 3) :
    (m : ℝ) / 32 ≤ (d : ℝ) ^ 2 := by
  have hb (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ m + 1) : |p.eval (i : ℝ)| ≤ 4 / 3 := by
    obtain _ | i := i
    · omega
    rw [Nat.cast_succ]
    have hh := abs_le.mp (h i (by omega))
    have hm : present i ∈ Set.Icc (0 : ℝ) 1 := by unfold present; split <;> simp
    rw [abs_le]
    constructor <;> linarith [hm.1, hm.2]
  have hj : 1 / 3 ≤ |p.eval 2 - p.eval 1| := by
    have h0 := abs_le.mp (h 0 (by omega))
    have h1 := abs_le.mp (h 1 (by omega))
    norm_num [present] at h0 h1
    exact le_trans (by linarith) (le_abs_self _)
  have hdeg := QuantumQueryComplexity.sq_natDegree_ge_of_endpoint_jump
    (by omega : 2 ≤ m + 1) (by norm_num : (0 : ℝ) < 1 / 3) hb hj
  push_cast at hdeg
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hp) 2)
  refine le_trans ?_ hdeg
  apply le_min
  · linarith [Nat.cast_nonneg (α := ℝ) m]
  · exact le_of_eq (by ring)

/-- The OR restriction. One count varies from 0 to N-R+1. A single jump
at the left end of that grid forces a square-root degree bound. -/
theorem or_lower (hR : 2 ≤ R) (hN : R ≤ N) :
    ((N - R : ℕ) + 1 : ℝ) / 32 ≤ (approxDegree N R (1 / 3) : ℝ) ^ 2 := by
  obtain ⟨f, hf, ha⟩ := count_approximation (ι := Fin (R - 2) ⊕ Unit) N
    (show R = Fintype.card (Fin (R - 2) ⊕ Unit) + 1 by simp; omega)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  obtain ⟨p, hp, ep⟩ := onLine hf
  have h (i : ℕ) (hi : i ≤ N - R + 1) :
      |p.eval ((i : ℝ) + 1) - present i| ≤ 1 / 3 := by
    rw [ep]
    have ht : size (line (R - 2) i) < N := by
      simp [size, line, Fintype.sum_sum_type]
      omega
    have heq : full (line (R - 2) i) = present i := by
      by_cases hi0 : 0 < i <;> simp [line, full, Fintype.prod_sum_type, present, hi0]
    rw [← heq]
    exact ha _ ht
  simpa using presence_degree (by omega : 0 < N - R + 1) hp h

end
end QuantumQueryProblems.Surjectivity
