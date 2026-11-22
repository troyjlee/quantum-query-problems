import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.MixedTrace

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Finite Rademacher trace-moment recurrence
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem signAverage_mono_symmetric (As : List (Matrix V V ℝ))
    (hAs : ∀ A ∈ As, Aᵀ = A) {f g : Matrix V V ℝ → ℝ}
    (hfg : ∀ S, Sᵀ = S → f S ≤ g S) : signAverage As f ≤ signAverage As g := by
  induction As generalizing f g with
  | nil => exact hfg 0 (by simp)
  | cons A As ih =>
    have hA := hAs A (by simp)
    have hAs' : ∀ B ∈ As, Bᵀ = B := fun B hB => hAs B (by simp [hB])
    simp only [signAverage_cons]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add
      (ih hAs' fun S hS => hfg (S + A) (by simp [hS, hA]))
      (ih hAs' fun S hS => hfg (S - A) (by simp [hS, hA]))

/-- Bound the signed contribution of one coordinate, averaging over all other signs. -/
theorem coordinate_trace_moment_le (As : List (Matrix V V ℝ)) (A : Matrix V V ℝ)
    (hAs : ∀ B ∈ As, Bᵀ = B) (hA : Aᵀ = A) (D : ℕ) :
    (signAverage As (fun S => trace (A * (S + A) ^ (2 * D + 1))) -
      signAverage As (fun S => trace (A * (S - A) ^ (2 * D + 1)))) / 2 ≤
    ((2 * D + 1 : ℕ) : ℝ) *
      signAverage (A :: As) (fun S => trace (A ^ 2 * S ^ (2 * D))) := by
  rw [signAverage_trace_sign_difference]
  have bound (j : Fin (2 * D + 1)) :
      signAverage As (fun S => trace (A * (S + A) ^ j.val * A *
        (S - A) ^ (2 * D + 1 - 1 - j.val))) ≤
      signAverage (A :: As) (fun S => trace (A ^ 2 * S ^ (2 * D))) := by
    have hj := j.isLt
    let k := j.val
    let l := 2 * D + 1 - 1 - j.val
    have hkl : k + l = 2 * D := by dsimp [k, l]; omega
    by_cases h0 : D = 0
    · subst D
      have hk : k = 0 := by omega
      have hl : l = 0 := by omega
      change signAverage As (fun S => trace (A * (S + A) ^ k * A * (S - A) ^ l)) ≤ _
      simp [hk, hl, pow_two]
    · have hD : (0 : ℝ) < ↑(2 * D : ℕ) := by exact_mod_cast (show 0 < 2 * D by omega)
      have h := signAverage_mono_symmetric As hAs
        (f := fun S => ((2 * D : ℕ) : ℝ) *
          trace (A * (S + A) ^ k * A * (S - A) ^ l))
        (g := fun S => (k : ℝ) * trace (A ^ 2 * (S + A) ^ (2 * D)) +
          (l : ℝ) * trace (A ^ 2 * (S - A) ^ (2 * D))) (fun S hS =>
          (mul_le_mul_of_nonneg_left (le_abs_self _) hD.le).trans
            (mixed_trace_abs_le (S + A) (S - A) A (by simp [hS, hA])
              (by simp [hS, hA]) hA D k l hkl))
      rw [signAverage_mul, signAverage_add, signAverage_mul, signAverage_mul,
        ← signAverage_trace_even_shift As A (A ^ 2) D, ← add_mul,
        ← Nat.cast_add, hkl] at h
      have hm := le_of_mul_le_mul_left h hD
      rw [signAverage_cons, ← signAverage_trace_even_shift As A (A ^ 2) D]
      linarith only [hm]
  calc
    _ ≤ ∑ _ : Fin (2 * D + 1),
        signAverage (A :: As) (fun S => trace (A ^ 2 * S ^ (2 * D))) :=
      sum_le_sum fun j _ => bound j
    _ = _ := by simp [nsmul_eq_mul]

/-- Split the independent signs according to a concatenation of lists. -/
theorem signAverage_append (Bs As : List (Matrix V V ℝ)) (f : Matrix V V ℝ → ℝ) :
    signAverage (Bs ++ As) f =
      signAverage Bs (fun T => signAverage As (fun S => f (T + S))) := by
  induction Bs generalizing f with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.cons_append, signAverage_cons, ih]
    congr 1
    congr 1
    · apply signAverage_congr
      intro T
      apply signAverage_congr
      intro S
      congr 1
      abel
    · apply signAverage_congr
      intro T
      apply signAverage_congr
      intro S
      congr 1
      abel

/-- Exact averaging is independent of the order in which signs are exposed. -/
theorem signAverage_perm {Bs As : List (Matrix V V ℝ)} (h : Bs.Perm As)
    (f : Matrix V V ℝ → ℝ) : signAverage Bs f = signAverage As f := by
  induction h generalizing f with
  | nil => rfl
  | cons A _ ih => simp only [signAverage_cons, ih]
  | swap A B As =>
    simp only [signAverage_cons, sub_eq_add_neg]
    simp only [add_assoc, add_left_comm, add_comm]
    ring
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

private theorem signAverage_trace_split (Bs As : List (Matrix V V ℝ)) (A : Matrix V V ℝ)
    (F : Matrix V V ℝ → Matrix V V ℝ) :
    signAverage Bs (fun T => signAverage (A :: As) (fun S => trace (S * F (T + S)))) =
      signAverage (Bs ++ [A]) (fun T => signAverage As (fun S => trace (S * F (T + S)))) +
        (signAverage (Bs ++ As) (fun S => trace (A * F (S + A))) -
          signAverage (Bs ++ As) (fun S => trace (A * F (S - A)))) / 2 := by
  rw [signAverage_append Bs [A], signAverage_append Bs As, signAverage_append Bs As]
  suffices hs : ∀ T : Matrix V V ℝ,
      signAverage (A :: As) (fun S => trace (S * F (T + S))) =
        signAverage [A] (fun P => signAverage As (fun S => trace (S * F (T + (P + S))))) +
        (2 : ℝ)⁻¹ * (signAverage As (fun S => trace (A * F (T + S + A))) -
          signAverage As (fun S => trace (A * F (T + S - A)))) by
    rw [signAverage_congr Bs hs, signAverage_add, signAverage_mul, signAverage_sub]
    congr 1
    · apply signAverage_congr
      intro T
      apply signAverage_congr
      intro P
      apply signAverage_congr
      intro S
      simp only [add_assoc]
    · ring
  intro T
  simp only [signAverage_cons, signAverage_nil, zero_add, zero_sub,
    add_mul, sub_mul, trace_add, trace_sub, signAverage_add, signAverage_sub]
  simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  ring

/-- Sum of the squared matrices in a sign experiment. -/
def signVariance (As : List (Matrix V V ℝ)) : Matrix V V ℝ :=
  (As.map fun A => A ^ 2).sum

@[simp] theorem signVariance_nil : signVariance ([] : List (Matrix V V ℝ)) = 0 := rfl

@[simp] theorem signVariance_cons (A : Matrix V V ℝ) (As : List (Matrix V V ℝ)) :
    signVariance (A :: As) = A ^ 2 + signVariance As := rfl

private theorem trace_moment_partial_le (Bs As : List (Matrix V V ℝ))
    (hBs : ∀ B ∈ Bs, Bᵀ = B) (hAs : ∀ A ∈ As, Aᵀ = A) (D : ℕ) :
    signAverage Bs (fun T => signAverage As (fun S => trace (S * (T + S) ^ (2 * D + 1)))) ≤
      ((2 * D + 1 : ℕ) : ℝ) *
        signAverage (Bs ++ As) (fun S => trace (signVariance As * S ^ (2 * D))) := by
  induction As generalizing Bs with
  | nil => simp
  | cons A As ih =>
    have hA := hAs A (by simp)
    have hAs' : ∀ B ∈ As, Bᵀ = B := fun B hB => hAs B (by simp [hB])
    have hBs' : ∀ B ∈ Bs ++ [A], Bᵀ = B := by
      intro B hB
      simp only [List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hBs B hB
      · exact hA
    have hOthers : ∀ B ∈ Bs ++ As, Bᵀ = B := by
      intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · exact hBs B hB
      · exact hAs' B hB
    have h1 := ih (Bs ++ [A]) hBs' hAs'
    rw [List.append_assoc] at h1
    have h2 := coordinate_trace_moment_le (Bs ++ As) A hOthers hA D
    rw [← signAverage_perm List.perm_middle] at h2
    rw [signAverage_trace_split Bs As A (fun U => U ^ (2 * D + 1))]
    simp only [signVariance_cons, add_mul, trace_add, signAverage_add, mul_add]
    simpa only [List.singleton_append, add_comm] using add_le_add h1 h2

/-- The finite Rademacher trace recurrence, with no matrix dimension factors. -/
theorem signAverage_trace_moment_le (As : List (Matrix V V ℝ))
    (hAs : ∀ A ∈ As, Aᵀ = A) (D : ℕ) :
    signAverage As (fun S => trace (S ^ (2 * (D + 1)))) ≤
      ((2 * D + 1 : ℕ) : ℝ) *
        signAverage As (fun S => trace (signVariance As * S ^ (2 * D))) := by
  have h := trace_moment_partial_le [] As (by simp) hAs D
  simpa only [signAverage_nil, List.nil_append, zero_add,
    show 2 * (D + 1) = (2 * D + 1) + 1 by omega, pow_succ' _ (2 * D + 1)] using h

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
