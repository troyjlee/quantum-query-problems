import QuantumQueryProblems.Surjectivity.SmallError.Blocks

set_option linter.style.header false

/-! # Products of zero tests on the OR restriction -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R j k m d : ℕ}

open Polynomial Lower

private def value (_ : Unit) (x : Fin (m + 1)) : ℝ := x.val

private def zeroBit (x : Fin (m + 1)) : ℝ := if x.val = 0 then 1 else 0

private theorem grid_poly {f : Fin (m + 1) → ℝ} (hf : Low value d f) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ i, p.eval ((i.val : ℝ) + 1) = f i := by
  induction hf with
  | const d c => exact ⟨C c, by simp, by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨q, hq, eq⟩ := ih'
    exact ⟨p + q, (natDegree_add_le ..).trans (max_le hp hq), by simp [ep, eq]⟩
  | @step d f i _ ih =>
    obtain ⟨p, hp, ep⟩ := ih
    refine ⟨p * (X - 1), (natDegree_mul_le ..).trans ?_, ?_⟩
    · exact Nat.add_le_add hp ((natDegree_sub_le ..).trans (by simp))
    · intro i
      simp [ep, value, mul_comm]

private theorem zero_degree (hm : 0 < m) (g : Fin (m + 1) → ℝ)
    (hg : Low value d g) (ha : ∀ x, |g x - zeroBit x| ≤ 1 / 3) :
    ⌈√((m : ℝ) / 32)⌉₊ ≤ d := by
  obtain ⟨p, hp, ep⟩ := grid_poly ((Low.const d 1).sub hg)
  apply Nat.ceil_le.mpr
  rw [sqrt_le_left (Nat.cast_nonneg _)]
  apply presence_degree hm hp
  intro i hi
  let a : Fin (m + 1) := ⟨i, by omega⟩
  have hz : zeroBit a = 1 - present i := by
    by_cases h : i = 0
    · simp [a, h, zeroBit, present]
    · simp [a, h, zeroBit, present, Nat.pos_of_ne_zero h]
  have hh := ha a
  rw [hz] at hh
  change |p.eval ((a.val : ℝ) + 1) - present i| ≤ _
  rw [ep, abs_le]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hh
  constructor <;> linarith

private def testCounts (r : ℕ) (x : Fin j → Fin (m + 1)) : Fin r ⊕ Unit → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => ∑ i, (x i).val)

private theorem all_zero (r : ℕ) (x : Fin j → Fin (m + 1)) :
    1 - full (testCounts r x) = ∏ i, zeroBit (x i) := by
  have he : full (testCounts r x) = present (∑ i, (x i).val) := by
    rw [testCounts, full_sum]
    have ho : full (fun _ : Fin r => 1) = 1 := by simp [full, present]
    rw [ho, one_mul]
    simp only [full, Fintype.prod_unique]
  rw [he]
  have hz : (∑ i, (x i).val) = 0 ↔ ∀ i, (x i).val = 0 := by
    simp
  simp only [zeroBit, prod_boole, mem_univ, true_implies, ← hz]
  by_cases h : (∑ i, (x i).val) = 0
  · rw [ite_eq_left h, h]
    simp [present]
  · rw [ite_eq_right h, present, ite_eq_left (Nat.pos_of_ne_zero h), sub_self]

/-- Section 7, the complement of the OR restriction is a product of j
zero tests, each on a grid of m+1 possible counts. -/
theorem zero_blocks (hR : 2 ≤ R) (hN : R ≤ N) (hj : 0 < j) (hjk : j ≤ k)
    (hm : 0 < m) (hfit : j * m ≤ N - R + 1) :
    j * ⌈√((m : ℝ) / 32)⌉₊ ≤ approxDegree N R (err k) := by
  obtain ⟨f, hf, ha⟩ := count_approximation (ι := Fin (R - 2) ⊕ Unit) N
    (show R = Fintype.card (Fin (R - 2) ⊕ Unit) + 1 by simp; omega)
    (by unfold err; positivity : 0 ≤ err k)
  have h : Low (block value) (approxDegree N R (err k))
      (fun x : Fin j → Fin (m + 1) => f (testCounts (R - 2) x)) := by
    apply hf.comp (testCounts (R - 2))
    intro a
    cases a with
    | inl a => exact Low.const 1 ((1 : ℕ) : ℝ)
    | inr a =>
      simp only [coord, testCounts, Sum.elim_inr, Nat.cast_sum]
      exact Low.sum (p := fun i (x : Fin j → Fin (m + 1)) => ((x i).val : ℝ))
        (fun i _ => Low.coord _ (i, ()))
  apply tensor (f := zeroBit) hj (fun _ => zero_degree hm) ((Low.const _ 1).sub h)
  intro x
  have hsum : ∑ i, (x i).val ≤ j * m := by
    simpa using sum_le_sum (s := univ) (fun i _ => Nat.le_of_lt_succ (x i).isLt)
  have hs : size (testCounts (R - 2) x) < N := by
    simp [size, testCounts, Fintype.sum_sum_type]
    omega
  rw [← all_zero (R - 2), sub_sub_sub_cancel_left, abs_sub_comm]
  exact (ha _ hs).trans (err_anti hjk)

end
end QuantumQueryProblems.Surjectivity.SmallError
