import QuantumQueryProblems.KDistinctness.ApproxDegree.Binomial
import QuantumQueryProblems.KDistinctness.ApproxDegree.Interpolation

set_option linter.style.header false

/-! # Transport by quadratic interpolation

The factorial ratio controls the tail of the weights. Splitting them by
sign produces two positive measures which agree on low-order moments
after adding the initial measure to one side.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

open Scaling

def ratio (J j : ℕ) :=
  (J.factorial : ℝ) ^ 2 / (((J - j).factorial : ℝ) * ((J + j).factorial : ℝ))

theorem ratio_decay {J j : ℕ} (hJ : 0 < J) (hj : j ≤ J) :
    ratio J j * exp ((j : ℝ) ^ 2 / (2 * J)) ≤ 1 := by
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  induction j with
  | zero => simp [ratio, pow_two, Nat.factorial_ne_zero]
  | succ j ih =>
    have hj' : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    let y := (2 * (j : ℝ) + 1) / (2 * J)
    have r : ratio J (j + 1) = ratio J j * (((J : ℝ) - j) / (J + j + 1)) := by
      unfold ratio
      rw [show J - j = J - (j + 1) + 1 by omega, show J + (j + 1) = J + j + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast [Nat.cast_sub hj]
      rw [show (J : ℝ) - (j + 1) + 1 = J - j by ring]
      have h₀ : 0 < (J : ℝ) - j := by linarith
      field_simp
    have h₁ : ((J : ℝ) - j) / (J + j + 1) ≤ exp (-y) := by
      apply le_trans _ (one_sub_le_exp_neg y)
      unfold y
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ 2 * (j : ℝ) + 1 by positivity)
        (show 0 ≤ (J : ℝ) - j - 1 by linarith)]
    rw [r, Nat.cast_succ]
    have hp : 0 ≤ ratio J j := by unfold ratio; positivity
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hp) (exp_pos _).le).trans
    rw [mul_assoc, ← exp_add, show -y + ((j : ℝ) + 1) ^ 2 / (2 * J) = j ^ 2 / (2 * (J : ℝ)) by
      unfold y; ring]
    exact ih (by omega)

theorem square_sum (J : ℕ) :
    (∑ k ∈ range J, 1 / ((k : ℝ) + 1) ^ 2) ≤ 2 := by
  suffices (∑ k ∈ range J, 1 / ((k : ℝ) + 1) ^ 2) ≤ 2 - 2 / ((J : ℝ) + 1) by
    exact this.trans (sub_le_self _ (by positivity))
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ, Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) J]

theorem initial_weight {s h : ℝ} (hs : 0 < s) (hh : 1 ≤ s * h) (J : ℕ) :
    partialWeight (idealQuad s) J 0 ≤ exp (2 * h) := by
  rw [ideal_endpoint_finite hs]
  have h₀ : 0 < h := by nlinarith
  calc
    _ ≤ ∏ k ∈ range J, exp (h * (1 / ((k : ℝ) + 1) ^ 2)) := by
      gcongr with k hk
      apply le_trans _ (add_one_le_exp _)
      rw [add_comm]
      apply add_le_add_left
      field_simp
      exact hh
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, exp_le_exp, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (square_sum J) h₀.le

def jump (a R j : ℕ) := a * (1 + R * j ^ 2)
def wt (J : ℕ) (s : ℝ) (j : ℕ) := partialWeight (idealQuad s) J j

theorem wt_nn {s : ℝ} (hs : 0 < s) (J j) : 0 ≤ wt J s j :=
  partialWeight_nonneg (fun _ _ => by unfold idealQuad; positivity) j

variable {t s h : ℝ} {J a R : ℕ}

theorem wt_cost (hs : 0 < s) (hh : 1 ≤ s * h) (hj : 0 < J)
    (ht : t * a ≤ h) (hr : t * a * R * (J : ℝ) ≤ 1 / 2) {j : ℕ} (hj₀ : 0 < j) (hj₁ : j ≤ J) :
    wt J s j * growth t (jump a R j) ≤
      2 * h * exp (3 * h) * (1 / (j : ℝ) ^ 2) := by
  have hh' : 0 < h := by nlinarith
  have hj' : 0 < (j : ℝ) := by positivity
  have he : growth t (jump a R j) ≤ exp h * exp ((j : ℝ) ^ 2 / (2 * J)) := by
    unfold growth jump
    rw [← exp_add, exp_le_exp]
    push_cast
    rw [show t * ((a : ℝ) * (1 + R * (j : ℝ) ^ 2)) = t * a + t * a * R * (j : ℝ) ^ 2 by ring]
    apply add_le_add ht
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (j : ℝ))]
  have hc : 2 * partialWeight (idealQuad s) J 0 / (1 + s * (j : ℝ) ^ 2) ≤
      2 * exp (2 * h) * (h / (j : ℝ) ^ 2) := by
    calc
      _ ≤ 2 * exp (2 * h) / (1 + s * (j : ℝ) ^ 2) := by gcongr; exact initial_weight hs hh J
      _ = 2 * exp (2 * h) * (1 / (1 + s * (j : ℝ) ^ 2)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (j : ℝ))]
  apply (mul_le_mul_of_nonneg_left he (wt_nn hs J j)).trans
  unfold wt
  rw [ideal_weight_finite hs hj₀ hj₁]
  let u := 2 * partialWeight (idealQuad s) J 0 / (1 + s * (j : ℝ) ^ 2)
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) (wt_nn hs J 0)) (by positivity)
  change u * ratio J j * _ ≤ _
  rw [mul_mul_mul_comm]
  apply (mul_le_mul_of_nonneg_left (ratio_decay hj hj₁)
    (mul_nonneg hu (exp_pos h).le)).trans
  rw [mul_one]
  apply (mul_le_mul_of_nonneg_right hc (exp_pos h).le).trans
  rw [show 3 * h = 2 * h + h by ring, exp_add]
  exact le_of_eq (by ring)

def weightsAt (J a R : ℕ) (s : ℝ) : NL :=
  ∑ j ∈ range (J + 1), ((-1 : ℝ) ^ j * wt J s j) • atom (jump a R j)
def cover (J a R : ℕ) (s : ℝ) : NL :=
  ∑ j ∈ range J, wt J s (j + 1) • atom (jump a R (j + 1))

theorem weightsAt_eval (J a R : ℕ) (s : ℝ) (f : ℕ → ℝ) :
    weightsAt J a R s f =
      ∑ j ∈ range (J + 1), ((-1 : ℝ) ^ j * wt J s j) * f (jump a R j) := by
  simp [weightsAt, LinearMap.sum_apply]
theorem cover_eval (J a R : ℕ) (s : ℝ) (f : ℕ → ℝ) :
    cover J a R s f =
      ∑ j ∈ range J, wt J s (j + 1) * f (jump a R (j + 1)) := by
  simp [cover, LinearMap.sum_apply]

theorem jump_ge (a R j : ℕ) : a ≤ jump a R j := by
  unfold jump; rw [mul_add, mul_one]; omega

theorem cover_pos (hs : 0 < s) (J a R : ℕ) : Above a (cover J a R s) := by
  intro f hf
  rw [cover_eval]
  exact sum_nonneg fun j _ => mul_nonneg (wt_nn hs _ _) (hf _ (jump_ge ..))

theorem covered_pos (hs : 0 < s) (J a R : ℕ) :
    Above a (weightsAt J a R s + cover J a R s) := by
  intro f hf
  rw [LinearMap.add_apply, weightsAt_eval, cover_eval, sum_range_succ', add_right_comm,
    ← sum_add_distrib]
  apply add_nonneg
  · apply sum_nonneg
    intro j _
    rw [← add_mul, ← add_one_mul]
    apply mul_nonneg _ (hf _ (jump_ge ..))
    exact mul_nonneg (by linarith [(abs_le.mp (abs_neg_one_pow (α := ℝ) (j + 1)).le).1])
      (wt_nn hs _ _)
  · simp only [pow_zero, one_mul]; exact mul_nonneg (wt_nn hs _ _) (hf _ (jump_ge ..))

theorem cover_bound (hs : 0 < s) (hh : 1 ≤ s * h) (hj : 0 < J)
    (ht : t * a ≤ h) (hr : t * a * R * (J : ℝ) ≤ 1 / 2) :
    cover J a R s (growth t) ≤ 4 * h * exp (3 * h) := by
  have hh' : 0 < h := by nlinarith
  rw [cover_eval]
  calc
    _ ≤ ∑ j ∈ range J, 2 * h * exp (3 * h) * (1 / ((j : ℝ) + 1) ^ 2) := by
      apply sum_le_sum
      intro j hj'
      simpa using wt_cost hs hh hj ht hr (Nat.succ_pos j) (mem_range.mp hj')
    _ ≤ _ := by
      rw [← mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left (square_sum J)
        (show 0 ≤ 2 * h * exp (3 * h) by positivity)]

theorem covered_bound (hs : 0 < s) (hh : 1 ≤ s * h) (hj : 0 < J)
    (ht : t * a ≤ h) (hr : t * a * R * (J : ℝ) ≤ 1 / 2) :
    (weightsAt J a R s + cover J a R s) (growth t) ≤ exp (11 * h) ∧
      cover J a R s (growth t) ≤ exp (11 * h) := by
  have hh' : 0 < h := by nlinarith
  have hd := cover_bound hs hh hj ht hr
  have he : exp (3 * h) + 8 * h * exp (3 * h) ≤ exp (11 * h) := by
    rw [show 11 * h = 8 * h + 3 * h by ring, exp_add]
    linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (8 * h)) (exp_pos (3 * h)).le]
  have hp : 0 < exp (3 * h) := exp_pos _
  refine ⟨?_, by nlinarith⟩
  have head : wt J s 0 * growth t (jump a R 0) ≤ exp (3 * h) := by
    rw [show 3 * h = 2 * h + h by ring, exp_add]
    apply mul_le_mul (initial_weight hs hh J) _ (exp_pos _).le (exp_pos _).le
    simpa [growth, jump] using ht
  have htail : weightsAt J a R s (growth t) ≤ cover J a R s (growth t) + exp (3 * h) := by
    rw [weightsAt_eval, cover_eval, sum_range_succ', pow_zero, one_mul]
    apply add_le_add _ head
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact mul_le_of_le_one_left (wt_nn hs _ _) (by
      simpa using (le_abs_self ((-1 : ℝ) ^ (j + 1))))
  rw [LinearMap.add_apply]
  linarith

theorem weightsAt_moment {v : ℕ} (hs : 0 < s)
    (he : ((a : ℝ) - v) * s = a * R) {k : ℕ} (hk : k ≤ J) :
    weightsAt J a R s (fun x => (x : ℝ) ^ k) = (v : ℝ) ^ k := by
  let p : ℝ[X] := (C (a : ℝ) + C ((a : ℝ) - v) * X) ^ k
  have hd : p.natDegree ≤ J := by
    unfold p
    rw [natDegree_pow]
    have hl : (C (a : ℝ) + C ((a : ℝ) - v) * X).natDegree ≤ 1 :=
      (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
    nlinarith
  have inc (i : ℕ) (_ : i < J) : idealQuad s i < idealQuad s (i + 1) := by
    unfold idealQuad; push_cast
    apply mul_lt_mul_of_pos_left _ hs
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have ev (j : ℕ) : p.eval (idealQuad s j) = ((jump a R j : ℕ) : ℝ) ^ k := by
    simp only [p, eval_mul, eval_pow, eval_add, eval_C, eval_X, idealQuad, jump]
    push_cast
    congr 1
    rw [← mul_assoc, he]; ring
  have l := left_interpolation inc (fun _ _ => by unfold idealQuad; positivity) hd
  have ep : p.eval (-1) = (v : ℝ) ^ k := by simp [p]
  rw [weightsAt_eval, ← ep, l]
  apply sum_congr rfl
  intro j _
  rw [ev, mul_comm]
  rfl

def bindLaw (E : NL) (F : ℕ → NL) : NL where
  toFun f := E fun x => F x f
  map_add' := by intros; simp [eadd]
  map_smul' := by intros; simp [escale]

theorem bind_apply (E : NL) (F : ℕ → NL) (f : ℕ → ℝ) :
    bindLaw E F f = E (fun x => F x f) := rfl

/-- Raise the minimum multiplicity to a, preserving moments by adding
the same positive correction D to the old law. -/
theorem transport (a R J : ℕ) (ha : 0 < a) (hR : 0 < R) (hJ : 0 < J)
    (ht : 0 < t) (ht' : t * a * R * (J : ℝ) ≤ 1 / 2) {l : ℕ} {B : NL} (hb : Above l B) :
    ∃ P D : NL, Above a P ∧ Above a D ∧
      P (growth t) ≤ exp (11 * (1 / (R : ℝ))) * B (growth t) ∧
      D (growth t) ≤ exp (11 * (1 / (R : ℝ))) * B (growth t) ∧
      ∀ k ≤ J, P (fun x => (x : ℝ) ^ k) = B (fun x => (x : ℝ) ^ k) + D (fun x => (x : ℝ) ^ k) := by
  let h := 1 / (R : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hcost : t * a ≤ h := by
    apply (le_div_iff₀ (by positivity : 0 < (R : ℝ))).mpr
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith only [ht', le_mul_of_one_le_right (by positivity : 0 ≤ t * a * R) hJ']
  have hw (v : ℕ) : ∃ P D : NL, Above a P ∧ Above a D ∧
      P (growth t) ≤ exp (11 * h) * growth t v ∧ D (growth t) ≤ exp (11 * h) * growth t v ∧
      ∀ k ≤ J, P (fun x => (x : ℝ) ^ k) = (v : ℝ) ^ k + D (fun x => (x : ℝ) ^ k) := by
    by_cases hv : v < a
    · let s := (a : ℝ) * R / ((a : ℝ) - v)
      have hm : 0 < (a : ℝ) - v := sub_pos.mpr (by exact_mod_cast hv)
      have hs : 0 < s := by unfold s; positivity
      have he : ((a : ℝ) - v) * s = a * R := by unfold s; field_simp
      have hhs : 1 ≤ s * h := by
        unfold s h; field_simp; simp
      have hl := covered_bound hs hhs hJ hcost ht'
      have hu := le_mul_of_one_le_right (exp_pos (11 * h)).le (growth_ge ht.le v)
      refine ⟨_, _, covered_pos hs J a R, cover_pos hs J a R, hl.1.trans hu, hl.2.trans hu, ?_⟩
      intro k hk
      rw [LinearMap.add_apply, weightsAt_moment hs he hk]
    refine ⟨atom v, 0, fun f hf => hf _ (le_of_not_gt hv), fun _ _ => le_rfl, ?_, ?_, ?_⟩
    · exact le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by positivity))
    · exact mul_nonneg (exp_pos _).le (exp_pos _).le
    · simp
  choose P D hP hD hP' hD' he using hw
  refine ⟨bindLaw B P, bindLaw B D, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun f hf => hb.pos _ fun v => hP v f hf
  · exact fun f hf => hb.pos _ fun v => hD v f hf
  · rw [← escale]
    exact hb.pos.mono hP'
  · rw [← escale]
    exact hb.pos.mono hD'
  · intro k hk
    simp only [bind_apply, he _ k hk, eadd]

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
