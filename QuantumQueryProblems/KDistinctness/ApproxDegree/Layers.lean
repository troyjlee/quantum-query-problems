import QuantumQueryProblems.KDistinctness.ApproxDegree.Kernels
import QuantumQueryProblems.KDistinctness.ApproxDegree.Transport

set_option linter.style.header false

/-! # A sequence of moment-matching measures

The parameters p, a and l are the base-two logarithms of the binomial
length, target scale and initial support cutoff. The index i runs in
reverse order, with the final cutoff reached at zero.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

def loss (i : ℕ) := 2 ^ i + 4 * i + 8
def cutoff (k i : ℕ) := 2 ^ (k - loss i)

def cost (i : ℕ) := 1 / (2 : ℝ) ^ i

def uniformCost := exp 12

theorem cost_pos (i : ℕ) : 0 < cost i := by unfold cost; positivity
theorem cost_le (i : ℕ) : cost i ≤ 1 := by
  unfold cost
  rw [div_le_iff₀ (by positivity), one_mul]
  exact one_le_pow₀ (by norm_num)
theorem cost_step (i : ℕ) : cost i = cost (i + 1) + cost (i + 1) := by
  unfold cost; rw [pow_succ]; ring
theorem cost_nat (i : ℕ) : 1 / ((2 ^ i : ℕ) : ℝ) = cost i := by simp [cost]
theorem loss_next (i : ℕ) : loss (i + 1) + 4 * (i + 1) = 2 * loss i := by
  unfold loss; rw [pow_succ]; ring

theorem cutoff_pos (k i : ℕ) : 1 ≤ cutoff k i := by
  unfold cutoff; exact Nat.one_le_pow _ _ (by decide)

def motionCost := 512 * uniformCost

theorem motionCost_pos : 0 < motionCost := by unfold motionCost uniformCost; positivity

def tick (p : ℕ) : ℝ := 1 / (16 * 2 ^ p)
def order (p a l i : ℕ) := min (p - l - 1) (p - a + loss i - (i + 1))
def factor (p a : ℕ) := (2 : ℝ) ^ (2 * p - a)

variable {p a l i : ℕ} {H : ℝ} {I A B D : NL} {M : ℝ → NL}

theorem tick_pos (p : ℕ) : 0 < tick p := by unfold tick; positivity

theorem order_step (p a l i : ℕ) : order p a l i ≤ order p a l (i + 1) := by
  unfold order loss
  rw [pow_succ]; omega

theorem order_eq (hap : a ≤ p) (h : loss i + l < a) :
    order p a l i = p - a + loss i - (i + 1) := min_eq_right (by omega)

theorem step_size (hap : a ≤ p) (h : loss i + l < a) :
    tick p * (cutoff a i : ℝ) * ((2 ^ (i + 1) : ℕ) : ℝ) *
      ((2 ^ order p a l i : ℕ) : ℝ) ≤ 1 / 2 := by
  have hi : i + 1 ≤ loss i := by unfold loss; have := Nat.zero_le (2 ^ i); omega
  have he : a - loss i + (i + 1) + order p a l i = p := by rw [order_eq hap h]; omega
  unfold tick cutoff
  push_cast
  rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← Nat.add_assoc, he]
  field_simp
  norm_num

theorem step_cost (hap : a ≤ p) (h : loss i + l < a) :
    factor p a * (1 / ((2 : ℝ) ^ order p a l i) ^ 2) *
      (1 / (cutoff a (i + 1) : ℝ)) ≤ cost (i + 1) := by
  have he : 2 * p - a + (i + 1) ≤ order p a l i * 2 + (a - loss (i + 1)) := by
    rw [order_eq hap h]; have := loss_next i
    unfold loss at *; omega
  unfold factor cutoff cost
  push_cast
  rw [← pow_mul]
  field_simp
  have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
  rwa [pow_add _ (2 * p - a), pow_add _ (order p a l i * 2)] at hh

structure Step (p a l i : ℕ) (H : ℝ) (I B : NL) (M : ℝ → NL) : Prop where
  above : Above (cutoff a i) B
  bound : B (growth (tick p)) ≤ exp (11 * cost i) * H
  moments : Moments M
  support : ∀ z, ∀ f g : ℕ → ℝ, (∀ x, 1 ≤ x → f x = g x) → M z f = M z g
  lower : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ f : ℕ → ℝ, (∀ x, 1 ≤ x → 0 ≤ f x) →
    (kernel (p - l - 1)).eval z * I f + (1 - (kernel (order p a l i)).eval z) * B f ≤ M z f
  close : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ f : ℕ → ℝ,
    (∀ x, 1 ≤ x → |f x| ≤ recip (tick p) x) →
    |factor p a * z * (M z f - B f)| ≤ 3 * (uniformCost * H) * cost i

theorem start (hi : Above (2 ^ l) I) (hH : 0 < H) (hb : I (growth (tick p)) ≤ H)
    (hk : a ≤ loss i + l) : Step p a l i H I I (fun _ => I) := by
  have h₁ := hi.weaken (show 1 ≤ 2 ^ l from Nat.one_le_pow _ _ (by decide))
  refine ⟨hi.weaken (Nat.pow_le_pow_right (by decide) (by omega : a - loss i ≤ l)),
    hb.trans (le_mul_of_one_le_left hH.le (one_le_exp (by have := cost_pos i; positivity))),
    fun _ => Poly.const .., fun _ _ _ h => h₁.eq h, ?_, ?_⟩
  · intro z hz f hf
    have h := kernel_antitone hz (show order p a l i ≤ p - l - 1 from min_le_left ..)
    nlinarith [mul_le_mul_of_nonneg_right h (h₁ f hf)]
  · intro z _ f _
    simp only [sub_self, mul_zero, abs_zero]
    have := cost_pos i
    unfold uniformCost; positivity

theorem norm_limit (hH : 0 < H) (i : ℕ) :
    exp (11 * cost i) * H ≤ uniformCost * H := by
  apply mul_le_mul_of_nonneg_right _ hH.le
  unfold uniformCost; rw [exp_le_exp]; linarith [cost_le i]

theorem test {m : ℕ} (hl : 1 ≤ m) (hab : Above m A)
    (hg : A (growth (tick p)) ≤ uniformCost * H)
    {f : ℕ → ℝ} (hf : ∀ x, 1 ≤ x → |f x| ≤ recip (tick p) x) :
    |A f| ≤ (1 / (m : ℝ)) * (uniformCost * H) := by
  have hl' : 0 < (m : ℝ) := by exact_mod_cast hl
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1 / (m : ℝ)))
  rw [← escale]
  apply hab.abs
  intro x hx
  apply (hf x (hl.trans hx)).trans
  rw [recip, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (exp_pos _).le hl' (Nat.cast_le.mpr hx)

theorem change_bound (hap : a ≤ p) (hH : 0 < H) (hk : loss i + l < a)
    (hs : Step p a l (i + 1) H I B M)
    (ha : Above (cutoff a i) A) (hd : Above (cutoff a i) D)
    (hab : A (growth (tick p)) ≤ (uniformCost * H)) (hdb : D (growth (tick p)) ≤ (uniformCost * H))
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ)
    (hf : ∀ x, 1 ≤ x → |f x| ≤ recip (tick p) x) :
    |factor p a * z * (nextLaw (order p a l i) B A D M z f - A f)| ≤
      3 * (uniformCost * H) * cost i := by
  let w := order p a l i
  have cut : cutoff a (i + 1) ≤ cutoff a i := by
    unfold cutoff
    apply Nat.pow_le_pow_right (by decide)
    have hl : loss i ≤ loss (i + 1) := by unfold loss; rw [pow_succ]; omega
    omega
  have hb := test (cutoff_pos a (i + 1)) hs.above
    (hs.bound.trans (norm_limit hH _)) hf
  have h₁ := test (cutoff_pos a (i + 1)) (ha.weaken cut) hab hf
  have h₂ := test (cutoff_pos a (i + 1)) (hd.weaken cut) hdb hf
  have ha' : |B f + D f - A f| ≤ 3 * (uniformCost * H) * (1 / (cutoff a (i + 1) : ℝ)) := by
    linarith only [abs_sub (B f + D f) (A f), abs_add_le (B f) (D f), hb, h₁, h₂]
  have hh : factor p a * z * (nextLaw w B A D M z f - A f) =
      factor p a * z * (M z f - B f) +
        factor p a * (z * (kernel w).eval z) * (B f + D f - A f) := by
    rw [next_eval]; ring
  rw [hh, cost_step i, mul_add]
  apply (abs_add_le ..).trans
  refine add_le_add (hs.close z hz f hf) ?_
  have hfac : 0 < factor p a := by unfold factor; positivity
  have hpos := mul_nonneg hz.1 (kernel_nonneg hz w)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hpos)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (kernel_decay hz w) (by positivity))
    ha' (abs_nonneg _) (by positivity)).trans
  have he := mul_le_mul_of_nonneg_left (step_cost hap hk)
    (by unfold uniformCost; positivity : 0 ≤ 3 * (uniformCost * H))
  unfold w
  linarith only [he]

theorem one_step (hap : a ≤ p) (hH : 0 < H) (hk : loss i + l < a)
    (hs : Step p a l (i + 1) H I B M) :
    ∃ A N, Step p a l i H I A N := by
  obtain ⟨A, D, ha, hd, hb, hd', he⟩ := transport (cutoff a i) (2 ^ (i + 1)) (2 ^ order p a l i)
    (cutoff_pos ..) (by positivity) (by positivity) (tick_pos p) ((step_size hap hk).trans
      (by norm_num)) hs.above
  have hbudget : exp (11 * (1 / ((2 ^ (i + 1) : ℕ) : ℝ))) * B (growth (tick p)) ≤
      exp (11 * cost i) * H := by
    apply (mul_le_mul_of_nonneg_left hs.bound (exp_pos _).le).trans
    rw [← mul_assoc, ← exp_add, cost_nat, cost_step i, mul_add]
  have ha' := hb.trans hbudget
  have a1 := ha.weaken (cutoff_pos ..)
  have b1 := hs.above.weaken (cutoff_pos ..)
  have d1 := hd.weaken (cutoff_pos ..)
  refine ⟨A, nextLaw (order p a l i) B A D M, ha, ha', next_moments hs.moments he, ?_, ?_,
    change_bound hap hH hk hs ha hd (ha'.trans (norm_limit hH _))
    ((hd'.trans hbudget).trans (norm_limit hH _))⟩
  · intro z f g hfg
    rw [next_eval, next_eval, hs.support _ f g hfg, a1.eq hfg, b1.eq hfg, d1.eq hfg]
  · intro z hz f hf
    rw [next_eval]
    have hh := mul_le_mul_of_nonneg_right (kernel_antitone hz (order_step p a l i)) (b1 f hf)
    have hpos := mul_nonneg (kernel_nonneg hz (order p a l i)) (d1 f hf)
    linarith only [hh, hpos, hs.lower z hz f hf]

theorem interpolate (hap : a ≤ p) (hi : Above (2 ^ l) I) (hH : 0 < H)
    (hb : I (growth (tick p)) ≤ H) (i : ℕ) : ∃ B M, Step p a l i H I B M := by
  by_cases h : a ≤ loss i + l
  · exact ⟨_, _, start hi hH hb h⟩
  obtain ⟨B, M, hs⟩ := interpolate hap hi hH hb (i + 1)
  exact one_step hap hH (by omega) hs
termination_by a - i
decreasing_by
  have : i + 1 ≤ loss i := by unfold loss; have := Nat.zero_le (2 ^ i); omega
  omega

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
