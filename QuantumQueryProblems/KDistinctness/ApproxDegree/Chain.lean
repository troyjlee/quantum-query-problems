import QuantumQueryProblems.KDistinctness.ApproxDegree.Weights

set_option linter.style.header false

/-! # Joining the layers

The outgoing measure divided by its coordinate starts the next layer.
Since the shift increases that coordinate, the negative part of one
layer is dominated by the positive part of the next. The induction
also controls the exponential moment.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {s p a l : ℕ} {r C H z : ℝ} {I B : NL} {W M : ℝ → NL}

def Lower (p l : ℕ) (r : ℝ) (I : NL) (W : ℝ → NL) :=
  ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ f : ℕ → ℝ, (∀ x, 1 ≤ x → 0 ≤ f x) →
    (kernel (p - l - 1)).eval z * divide (shift p r z I) f ≤ W z f

theorem Lower.pos (h : Lower p l r I W) (hi : Above 1 I) (hr : 0 < r)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : Above 1 (W z) := by
  intro f hf
  apply le_trans _ (h z hz f hf)
  exact mul_nonneg (kernel_nonneg hz _)
    (shift_pos hr hz hi _ fun x hx => div_nonneg (hf _ hx) (by positivity))

theorem step_lower (hs : Step p a l 0 H I B M) (hr : 0 < r) (ha : l + 9 ≤ a) (hap : a ≤ p)
    (hn : Lower p (a - 9) r (divide B) W) :
    Lower p l r I (join (fun z => shift p r z (M z - B)) W) := by
  intro z hz f hf
  have hB := hs.above.weaken (cutoff_pos ..)
  have hi : p - (a - 9) - 1 ≤ order p a l 0 := by unfold order; norm_num [loss]; omega
  have hComparison (y : ℕ) :
      (kernel (p - l - 1)).eval z * I (fun x => f (x + y) / (↑(x + y) : ℝ)) ≤
      (M z - B) (fun x => f (x + y) / (↑(x + y) : ℝ)) +
      (kernel (p - (a - 9) - 1)).eval z *
        divide B (fun x => ((↑(x + y) : ℝ) * f (x + y)) / (↑(x + y) : ℝ)) := by
    let g (x : ℕ) := f (x + y) / (↑(x + y) : ℝ)
    have hg (x : ℕ) (hx : 1 ≤ x) : 0 ≤ g x :=
      div_nonneg (hf _ (by omega)) (by positivity)
    have hb : B g ≤ divide B (fun x => ((↑(x + y) : ℝ) * f (x + y)) / (↑(x + y) : ℝ)) := by
      rw [divide_apply]
      apply hB.mono
      intro x hx
      have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
      have hu : 0 < (↑(x + y) : ℝ) := by positivity
      rw [mul_div_cancel_left₀ _ hu.ne']
      exact div_le_div_of_nonneg_left (hf _ (by omega)) hx' (by simp)
    have hw := mul_le_mul (kernel_antitone hz hi) hb (hB _ hg) (kernel_nonneg hz _)
    rw [LinearMap.sub_apply]
    have hu := hs.lower z hz g hg
    unfold g at hu hw
    linarith only [hu, hw]
  have hn' := hn z hz (fun x => (x : ℝ) * f x) (fun x hx =>
    mul_nonneg (by positivity) (hf x hx))
  rw [join_apply]
  apply le_trans _ (add_le_add le_rfl hn')
  simp only [divide_apply, shift_apply]
  have h := bin_mono hz (2 ^ p) (fun y _ => hComparison y)
  rw [escale, eadd, escale] at h
  simp only [divide_apply] at h
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hr.le hz.1)]

theorem shift_zero (p : ℕ) (r : ℝ) (E : NL) : shift p r 0 E = 0 := by
  ext f
  rw [shift_apply]; simp

def budget : ℕ → ℝ
  | 0 => 2
  | s + 1 => 6 * uniformCost + ((s : ℝ) + 2) * (budget s * motionCost)

theorem budget_pos (s : ℕ) : 0 < budget s := by
  induction s with
  | zero => norm_num [budget]
  | succ s ih =>
    rw [budget]
    have := motionCost_pos
    have : 0 < uniformCost := exp_pos _
    positivity

theorem transfer_cost (ha : 9 ≤ a) (hap : a + a ≤ p)
    (hc : r * H ≤ C * factor p a) :
    r * (1 / (cutoff a 0 : ℝ) * (uniformCost * H)) ≤
      (motionCost * C) * factor p (a + a) := by
  have he : factor p a = (cutoff a 0 : ℝ) * (512 * factor p (a + a)) := by
    unfold factor cutoff
    push_cast
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, ← pow_add, ← pow_add]
    congr 1
    norm_num [loss]; omega
  have hl : 0 < (cutoff a 0 : ℝ) := by exact_mod_cast cutoff_pos a 0
  have hu : 0 < uniformCost := exp_pos _
  rw [he] at hc
  unfold motionCost
  field_simp
  linarith only [hc]

theorem chain (s : ℕ) (hr : 0 < r) (ha : l + 9 ≤ a) (hp : a * 2 ^ s = p)
    (hI : Above (2 ^ l) I) (hH : 0 < H) (hb : I (growth (tick p)) ≤ H)
    (hC : 0 < C) (hc : r * H ≤ C * factor p a) :
    ∃ W, Bounds s (tick p) (budget s * C) W ∧ Lower p l r I W ∧ W 0 = 0 := by
  have hi := hI.weaken (show 1 ≤ 2 ^ l from Nat.one_le_pow _ _ (by decide))
  induction s generalizing a l I H C with
  | zero =>
    rw [pow_zero, mul_one] at hp
    subst a
    refine ⟨_, last_bounds hi hr (fun z hz => terminal_small hi hb hr hC hc hz), ?_, ?_⟩
    · intro z hz f hf
      apply mul_le_of_le_one_left _ (kernel_le_one hz _)
      exact shift_pos hr hz hi _ fun x hx => div_nonneg (hf _ hx) (by positivity)
    · rw [shift_zero]; ext f; rfl
  | succ s ih =>
    have hp' : (a + a) * 2 ^ s = p := by rw [← hp, pow_succ]; ring
    have hap : a + a ≤ p := hp' ▸ Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ s)
    obtain ⟨B, M, hs⟩ := interpolate (by omega : a ≤ p) hI hH hb 0
    have hb' := hs.bound.trans (norm_limit hH _)
    have hl : 0 < (cutoff a 0 : ℝ) := by exact_mod_cast cutoff_pos a 0
    have hdiv : Above (2 ^ (a - 9)) (divide B) := by
      intro f hf
      apply hs.above
      exact fun x hx => div_nonneg (hf x (by simpa [cutoff, loss] using hx)) (by positivity)
    have hdiv' : divide B (growth (tick p)) ≤ 1 / (cutoff a 0 : ℝ) * (uniformCost * H) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 1 / (cutoff a 0 : ℝ)))
      rw [divide_apply, ← escale]
      apply hs.above.mono
      intro x hx
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (exp_pos _).le hl (Nat.cast_le.mpr hx)
    have hu : 0 < uniformCost := exp_pos _
    have hm := motionCost_pos
    obtain ⟨W, hw, hw', hzero⟩ := ih (by omega) hp' hdiv (by positivity) hdiv'
      (by positivity) (transfer_cost (by omega) hap hc)
      (hdiv.weaken (Nat.one_le_pow _ _ (by decide)))
    have hlow := step_lower hs hr ha (by omega) hw'
    refine ⟨_, ?_, hlow, ?_⟩
    · rw [budget, add_mul, mul_assoc ((s : ℝ) + 2), mul_assoc (budget s)]
      refine join_bound hw (tick_pos _) (mul_pos (budget_pos _) (by positivity))
        (hlow.pos hi hr) ?_ (fun z hz f hf => shift_small hs hr hc hz f hf)
      intro j
      have hsup (z) (f g : ℕ → ℝ) (he : ∀ x, 1 ≤ x → f x = g x) : (M z - B) f = (M z - B) g := by
        rw [LinearMap.sub_apply, LinearMap.sub_apply, hs.support _ _ _ he,
          (hs.above.weaken (cutoff_pos ..)).eq he]
      have he (z) := unweight (shift_support (p := p) (r := r) (z := z) (hsup z)) j
      simp only [he]
      apply shift_moment (M := fun z => M z - B)
      intro i
      exact (hs.moments i).sub (Poly.const i _)
    · ext f
      rw [join_apply, shift_zero, hzero]
      simp

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
