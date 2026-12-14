import QuantumQueryProblems.ImageSize.Counts
import QuantumQueryProblems.Surjectivity.Lower.Laws

set_option linter.style.header false

/-! # Controlling the squared error outside the count simplex

The interpolation argument needs a second moment even when some counts
are fixed to zero. The extrapolation estimate is used at half the rate
of the exponential tail. This leaves room for squaring the polynomial.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
open QuantumQueryProblems.Surjectivity.Lower

noncomputable section

variable {m d B L : ℕ} {t : ℝ} {E : NL}
variable {F : (Fin m → ℕ) → ℝ} {G : ℕ → ℝ}

/-- Pass from a tilted second moment to a usable tail bound on the total. -/
theorem iid_tail_of_tilt (hp : Positive E) (hm : E 1 = 1) (ht : 0 ≤ t)
    (hb : E (tilted t) ≤ 224) (hc : m * (2 * t * 224) ≤ t * L - 40) :
    iid E m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40) := by
  have h (i : ℕ) : exp (2 * t * i) ≤ 1 + 2 * t * tilted t i := by
    let a := 2 * t * (i : ℝ)
    have hi : (i : ℝ) ≤ (i : ℝ) ^ 2 := by
      exact_mod_cast (show i ≤ i ^ 2 by cases i <;> nlinarith)
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-a)) (exp_pos a).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (exp_pos a).le)
      (show 0 ≤ 2 * t by positivity)
    unfold tilted
    dsimp [a] at *
    linarith
  have hE : E (fun i => exp (2 * t * i)) ≤ exp (2 * t * 224) := by
    apply (hp.mono h).trans
    rw [eadd, econst, hm, escale]
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * t by positivity),
      add_one_le_exp (2 * t * 224)]
  rw [iid_exp]
  apply (pow_le_pow_left₀ (hp _ fun _ => (exp_pos _).le) hE m).trans
  rw [← exp_nat_mul, exp_le_exp]
  exact hc

private theorem small_tail :
    (1 / 10000 : ℝ) ^ 2 + 9 * exp (-40) ≤ (1 / 5000) ^ 2 := by
  have h : exp (-40) ≤ ((1 : ℝ) / 2) ^ 40 := by
    rw [show (-40 : ℝ) = (40 : ℕ) * (-1 : ℝ) by norm_num, exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos 1) (by norm_num)).mpr (by linarith [add_one_le_exp 1])
  linarith

/-- Uniform mean-square estimate. This includes arbitrary values of the
count polynomial on totals that no longer fit in the list. -/
private theorem iid_error_sq_general {J : (Fin m → ℕ) → ℝ}
    (hF : Low coord d F) (hJ : ∀ j, |J j| ≤ 1)
    (ha : ∀ x, size x ≤ L → |F x - J x| ≤ 1 / 10000)
    (hd : d * B ≤ L) (hB : 0 < B) (ht : 0 ≤ t) (htB : 4 ≤ t * B)
    (hp : Positive E) (hm : E 1 = 1)
    (he : iid E m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40)) :
    iid E m (fun x => (F x - J x) ^ 2) ≤ (1 / 5000) ^ 2 := by
  have hb (x : Fin m → ℕ) (hx : size x ≤ d * B) : |F x| ≤ 2 := by
    have h := abs_sub_le (F x) (J x) 0
    rw [sub_zero, sub_zero] at h
    linarith [ha x (hx.trans hd), hJ x]
  have hpoint (x : Fin m → ℕ) :
      (F x - J x) ^ 2 ≤ (1 / 10000) ^ 2 +
        9 * exp (-(t * L)) * exp (2 * t * size x) := by
    rw [← sq_abs]
    by_cases hx : size x ≤ L
    · exact (pow_le_pow_left₀ (abs_nonneg _) (ha x hx) 2).trans
        (le_add_of_nonneg_right (by positivity))
    have hx' : (L : ℝ) ≤ size x := Nat.cast_le.mpr (by omega)
    have hr : 3 ≤ exp (t / 2 * B) := by linarith [add_one_le_exp (t / 2 * B)]
    have hh := extrapolate hB (by positivity : 0 ≤ t / 2) hr x hF (by norm_num) hb
    have ht' : |F x - J x| ≤ 3 * exp (t / 2 * size x) := by
      linarith [abs_sub (F x) (J x), hJ x,
        one_le_exp (by positivity : 0 ≤ t / 2 * size x)]
    apply (pow_le_pow_left₀ (abs_nonneg _) ht' 2).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_pow, sq (exp _), ← exp_add, mul_assoc (9 : ℝ), ← exp_add,
      show (3 : ℝ) ^ 2 = 9 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hx' ht]
  apply ((iid_pos hp m).mono hpoint).trans
  rw [eadd, econst, iid_one hm, mul_one, escale]
  have ht' := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 9 * exp (-(t * L)))
  rw [mul_assoc _ _ (exp _), ← exp_add, show -(t * L) + (t * L - 40) = -40 by ring] at ht'
  exact (add_le_add le_rfl ht').trans small_tail

/-- Estimate for a target depending only on the number of zeros. -/
theorem iid_error_sq (hF : Low coord d F) (hG : ∀ j, |G j| ≤ 1)
    (ha : ∀ x, size x ≤ L → |F x - G (zeros x)| ≤ 1 / 10000)
    (hd : d * B ≤ L) (hB : 0 < B) (ht : 0 ≤ t) (htB : 4 ≤ t * B)
    (hp : Positive E) (hm : E 1 = 1)
    (he : iid E m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40)) :
    iid E m (fun x => (F x - G (zeros x)) ^ 2) ≤ (1 / 5000) ^ 2 :=
  iid_error_sq_general hF (J := fun x => G (zeros x)) (fun _ => hG _) ha hd hB ht htB hp hm he

/-- Uniform second moment of the polynomial itself. -/
theorem iid_approximant_sq (hF : Low coord d F) (hG : ∀ j, |G j| ≤ 1)
    (ha : ∀ x, size x ≤ L → |F x - G (zeros x)| ≤ 1 / 10000)
    (hd : d * B ≤ L) (hB : 0 < B) (ht : 0 ≤ t) (htB : 4 ≤ t * B)
    (hp : Positive E) (hm : E 1 = 1)
    (he : iid E m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40)) :
    iid E m (fun x => F x ^ 2) ≤ 2 ^ 2 := by
  have hpoint (x : Fin m → ℕ) : F x ^ 2 ≤ 2 * (F x - G (zeros x)) ^ 2 + 2 := by
    have hg := pow_le_pow_left₀ (abs_nonneg _) (hG (zeros x)) 2
    rw [sq_abs] at hg
    nlinarith [sq_nonneg (F x - 2 * G (zeros x))]
  apply ((iid_pos hp m).mono hpoint).trans
  rw [eadd, econst, iid_one hm, escale]
  linarith [iid_error_sq hF hG ha hd hB ht htB hp hm he]

private theorem eq_of_present (hm : E 1 = 1) (hz : E present = 1)
    (f g : ℕ → ℝ) (h : ∀ i, 0 < i → f i = g i) : E f = E g := by
  have hfg : (fun x => f x - g x) =
      (fun x => (f 0 - g 0) * (1 - present x)) := by
    funext x
    cases x with
    | zero => simp [present]
    | succ n => simp [present, h _ (Nat.succ_pos n)]
  apply sub_eq_zero.mp
  rw [← esub, hfg, escale, esub, econst, hm, hz]
  ring

/-- If the one-count law has no atom at zero, changing a test on samples
with a zero coordinate leaves its expectation unchanged. -/
theorem iid_eq_of_present (hm : E 1 = 1) (hz : E present = 1)
    (f g : (Fin m → ℕ) → ℝ) (h : ∀ x, (∀ i, 0 < x i) → f x = g x) :
    iid E m f = iid E m g := by
  induction m with
  | zero => exact h _ (fun i => Fin.elim0 i)
  | succ m ih =>
    change E (fun x => iid E m (fun y => f (Fin.cons x y))) =
      E (fun x => iid E m (fun y => g (Fin.cons x y)))
    apply eq_of_present hm hz
    intro x hx
    apply ih
    intro y hy
    apply h
    intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using hy i

/-- The same error bound after freezing a prescribed subset of coordinates
at zero. Every surviving input then has the indicated number of zero counts. -/
theorem iid_frozen_error_sq (hF : Low coord d F) (hG : ∀ j, |G j| ≤ 1)
    (ha : ∀ x, size x ≤ L → |F x - G (zeros x)| ≤ 1 / 10000)
    (hd : d * B ≤ L) (hB : 0 < B) (ht : 0 ≤ t) (htB : 4 ≤ t * B)
    (hp : Positive E) (hm : E 1 = 1)
    (he : iid E m (fun x => exp (2 * t * size x)) ≤ exp (t * L - 40))
    (hpres : E present = 1) (T : Finset (Fin m)) :
    iid E m (fun x => (F (fun i => if i ∈ T then 0 else x i) - G T.card) ^ 2) ≤
      (1 / 5000) ^ 2 := by
  let y := fun (x : Fin m → ℕ) (i : Fin m) => if i ∈ T then 0 else x i
  have hy (i : Fin m) : Low coord 1 (fun x => coord i (y x)) := by
    by_cases hi : i ∈ T
    · simpa [coord, y, hi] using (Low.const (v := coord (ι := Fin m)) 1 0)
    · have h : (fun x => coord i (y x)) = coord i := by
        funext x
        simp [coord, y, hi]
      rw [h]
      exact Low.coord _ _
  have hs (x : Fin m → ℕ) : size (y x) ≤ size x := by
    apply sum_le_sum
    intro i _
    unfold y
    split <;> omega
  have hz (x : Fin m → ℕ) (hx : ∀ i, 0 < x i) : zeros (y x) = T.card := by
    have hiff (i : Fin m) : y x i = 0 ↔ i ∈ T := by
      by_cases hi : i ∈ T <;> simp [hi, y, (hx i).ne']
    simp [zeros, hiff]
  apply le_trans (b := iid E m (fun x => (F (y x) - G (zeros (y x))) ^ 2))
  · exact le_of_eq (iid_eq_of_present hm hpres _ _ (fun x hx => by rw [hz x hx]))
  · exact iid_error_sq_general (hF.comp y hy) (J := fun x => G (zeros (y x)))
      (fun _ => hG _) (fun x hx => ha _ ((hs x).trans hx)) hd hB ht htB hp hm he

end
end QuantumQueryProblems.ImageSize.Lower
