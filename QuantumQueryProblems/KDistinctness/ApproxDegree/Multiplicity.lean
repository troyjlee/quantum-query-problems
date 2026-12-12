import QuantumQueryProblems.KDistinctness.ApproxDegree.Chain

set_option linter.style.header false

/-! # The law of a single multiplicity

Each lift shifts mass up by one and divides it by its new coordinate.
An atom at one corrects the moment of order zero. Iterating moves the
distinguished mass to the first forbidden multiplicity k.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {s i : ℕ} {t C z : ℝ} {W : ℝ → NL} {E : NL}

def up (E : NL) (r : ℝ) : NL where
  toFun f := E (fun x => f (x + 1) / ((x : ℝ) + 1)) + r * f 1
  map_add' := by intros; simp [add_div, eadd, mul_add]; ring
  map_smul' := by intros; simp [mul_div_assoc, escale]; ring

theorem up_apply (E : NL) (r : ℝ) (f : ℕ → ℝ) :
    up E r f = E (fun x => f (x + 1) / ((x : ℝ) + 1)) + r * f 1 := rfl

theorem up_pos (he : Above 1 E) {r : ℝ} (hr : 0 ≤ r) : Above 1 (up E r) :=
  fun f hf => add_nonneg (he _ fun x _ => div_nonneg (hf _ (by omega)) (by positivity))
    (mul_nonneg hr (hf _ le_rfl))

def corrected (W : ℝ → NL) (P : ℝ → ℝ) (C z : ℝ) := up (W z) (P z + C - W z 1)

theorem corrected_powers (h : Bounds s t C W) {P : ℝ → ℝ} (hp : Poly s P) (j : ℕ) :
    Poly (s + j) (fun z => corrected W P C z (fun x => (x : ℝ) ^ (j + 1))) := by
  have he (x : ℕ) :
      (↑(x + 1) : ℝ) ^ (j + 1) / ((x : ℝ) + 1) =
        1 + ∑ i ∈ range j, (j.choose (i + 1) : ℝ) * (x : ℝ) ^ (i + 1) := by
    rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_div_cancel_right₀ _ (by positivity),
      add_pow, sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have hh : Poly (s + j) (fun z => ∑ i ∈ range j, (j.choose (i + 1) : ℝ) *
      W z (fun x => (x : ℝ) ^ (i + 1))) := by
    apply Poly.sum (p := fun i z => (j.choose (i + 1) : ℝ) *
      W z (fun x => (x : ℝ) ^ (i + 1)))
    exact fun i hi => ((h.powers i).mono (by have := mem_range.mp hi; omega)).scale _
  convert hh.add ((hp.mono (by omega : s ≤ s + j)).add (Poly.const _ C)) using 1
  ext z
  simp only [corrected, up_apply, he, eadd, esum, escale, Nat.cast_one, one_pow, mul_one,
    show (fun _ : ℕ => (1 : ℝ)) = 1 by rfl]
  ring

theorem reduce_bounds (h : Bounds (s + 1) t C W) (ht : 0 < t) (hu : t ≤ 1 / 2)
    (hc : 0 < C) : ∃ P, Bounds s t (6 * C) (corrected W P C) := by
  obtain ⟨P, hp, he⟩ := h.approx 0 (by omega)
  have hb (z) (hz : z ∈ Set.Icc (0 : ℝ) 1) : P z + C - W z 1 ∈ Set.Icc (0 : ℝ) (2 * C) := by
    obtain ⟨hl, hr⟩ := abs_le.mp (he z hz)
    rw [show invProd 0 = 1 by rfl] at hl hr
    constructor <;> linarith
  refine ⟨P, fun z hz => up_pos (h.pos z hz) (hb z hz).1,
    fun j => (corrected_powers h hp j).mono (by omega), ?_, ?_⟩
  · intro l hl
    obtain ⟨Q, hq, eq⟩ := h.approx (l + 1) (by omega)
    refine ⟨Q, hq.mono (by omega), fun z hz => ?_⟩
    rw [corrected, up_apply]
    have he' := eq z hz
    rw [invProd] at he'
    obtain ⟨hs, hs'⟩ := abs_le.mp he'
    have ha := mul_nonneg (hb z hz).1 (inv_bounds l 1).1
    have hu' := mul_le_of_le_one_right (hb z hz).1 (inv_bounds l 1).2
    rw [abs_le]; constructor <;> linarith only [hs, hs', ha, hu', hc, (hb z hz).2]
  · intro z hz
    rw [corrected, up_apply]
    have h₁ : W z (fun x => growth t (x + 1) * invProd s (x + 1) / ((x : ℝ) + 1)) ≤ 2 * C := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (h.tail z hz) (by norm_num : (0 : ℝ) ≤ 2))
      rw [← escale]
      apply (h.pos z hz).mono
      intro x _
      have hh := growth_shift ht.le (b := 1) (by simpa using hu) x 1 le_rfl
      rw [invProd, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (inv_bounds _ _).1) (by positivity)
    have h₂ : growth t 1 * invProd s 1 ≤ 2 := by
      apply (mul_le_of_le_one_right (exp_pos _).le (inv_bounds _ _).2).trans
      simpa [growth] using exp_half ht.le hu
    linarith only [h₁, (hb z hz).2, mul_le_mul_of_nonneg_left h₂ (hb z hz).1]

def bad (i x : ℕ) : ℝ := if i ≤ x then 1 else 0
def hit (i x : ℕ) : ℝ := if x = i then 1 else 0

theorem up_hit (E : NL) (r : ℝ) (hi : 1 ≤ i) :
    up E r (hit (i + 1)) = (1 / ((i : ℝ) + 1)) * E (hit i) := by
  rw [up_apply, ← escale, show hit (i + 1) 1 = 0 by simp [hit]; omega,
    mul_zero, add_zero]
  congr 1
  ext x
  by_cases hx : x = i <;> simp [hit, hx]

theorem up_bad {r : ℝ} (hi : 1 ≤ i) (he : Above 1 E) (hz : E (bad i) = 0) :
    up E r (bad (i + 1)) = 0 := by
  rw [up_apply, show bad (i + 1) 1 = 0 by simp [bad]; omega, mul_zero, add_zero]
  refine le_antisymm (le_trans (he.mono ?_) hz.le) (he _ ?_)
  · intro x _
    simp only [bad, Nat.add_le_add_iff_right]
    split
    · exact div_le_self (by norm_num) (by simp)
    · simp
  · intro x _
    exact div_nonneg (by unfold bad; split <;> norm_num) (by positivity)

def normalize (E : NL) (a : ℝ) : NL := a • E + (1 - a * E 1) • atom 0

theorem norm_eval (E : NL) (a : ℝ) (f : ℕ → ℝ) :
    normalize E a f = a * E f + (1 - a * E 1) * f 0 := by simp [normalize]

theorem norm_mass (E : NL) (a : ℝ) : normalize E a 1 = 1 := by
  rw [norm_eval]; simp

theorem finish_bounds (h : Bounds 0 t C W) (ht : 0 < t) (hu : t ≤ 1 / 2)
    (hc : 0 < C) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let F := up (W z) (C - W z 1)
    let G := normalize F (1 / (16 * C))
    Positive G ∧ G (growth t) ≤ exp (t / 4) := by
  intro F G
  have hw := h.pos z hz
  have hb : W z (growth t) ≤ C := by simpa [invProd] using h.tail z hz
  have hm : W z 1 ≤ C := (hw.mono fun x _ => growth_ge ht.le x).trans hb
  have hm' : 0 ≤ W z 1 := hw _ (fun _ _ => zero_le_one)
  have hf : Above 1 F := up_pos hw (sub_nonneg.mpr hm)
  have hex : F (fun x => (x : ℝ) * growth t x) ≤ 4 * C := by
    have h1 : W z (fun x => growth t (x + 1)) ≤ 2 * C := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
      rw [← escale]
      exact hw.mono fun x _ => growth_shift ht.le (b := 1) (by simpa using hu) x 1 le_rfl
    have h2 : growth t 1 ≤ 2 := by simpa [growth] using exp_half ht.le hu
    have he (x : ℕ) : (↑(x + 1) : ℝ) * growth t (x + 1) / ((x : ℝ) + 1) = growth t (x + 1) := by
      rw [Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]
    simp only [F, up_apply, he, Nat.cast_one, one_mul]
    linarith only [h1, hm', mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hm)]
  have hmass : F 1 ≤ 4 * C := by
    apply le_trans _ hex
    apply hf.mono
    intro x hx
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hx) (growth_ge ht.le x)
  have hp : Positive G := by
    intro f h'
    rw [show G = normalize F (1 / (16 * C)) by rfl, norm_eval]
    have hh : 0 ≤ 1 - 1 / (16 * C) * F 1 := by
      rw [sub_nonneg, one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    exact add_nonneg (mul_nonneg (by positivity) (hf.pos f h')) (mul_nonneg hh (h' 0))
  have hsmall : G (fun x => (x : ℝ) * growth t x) ≤ 1 / 4 := by
    simp only [G, norm_eval, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  refine ⟨hp, ?_⟩
  have he := hp.mono (f := growth t) (g := fun x => 1 + t * ((x : ℝ) * growth t x))
    (fun x => by simpa only [growth, mul_assoc] using exp_cost (t * x))
  rw [eadd, econst, escale, show G 1 = 1 from norm_mass ..] at he
  nlinarith [add_one_le_exp (t / 4)]

end

noncomputable section

def coeff : ℕ → ℕ → ℝ → ℝ
  | 0, i, C => (1 / (16 * C)) * (1 / ((i : ℝ) + 1))
  | s + 1, i, C => coeff s (i + 1) (6 * C) * (1 / ((i : ℝ) + 1))

variable {s i p a : ℕ} {t C r z : ℝ} {W : ℝ → NL}

theorem coeff_pos (s i : ℕ) (hc : 0 < C) : 0 < coeff s i C := by
  induction s generalizing i C with
  | zero => rw [coeff]; positivity
  | succ s ih =>
    rw [coeff]
    exact mul_pos (ih _ (by positivity)) (by positivity)

structure Slot (t : ℝ) (E : ℝ → NL) : Prop where
  moments : Moments E
  positive : ∀ z ∈ Set.Icc (0 : ℝ) 1, Positive (E z)
  mass : ∀ z, E z 1 = 1
  bound : ∀ z ∈ Set.Icc (0 : ℝ) 1, E z (growth t) ≤ exp (t / 4)

theorem build_slot (h : Bounds s t C W) (ht : 0 < t) (hu : t ≤ 1 / 2)
    (hc : 0 < C) (hi : 1 ≤ i) (hz : W 0 (bad i) = 0) :
    ∃ E, Slot t E ∧ E 0 (bad (i + s + 1)) = 0 ∧
      ∀ z, E z (hit (i + s + 1)) = coeff s i C * W z (hit i) := by
  induction s generalizing i C W with
  | zero =>
    let E z := normalize (up (W z) (C - W z 1)) (1 / (16 * C))
    refine ⟨E, ⟨?_, fun z hh => (finish_bounds h ht hu hc hh).1,
      fun z => norm_mass .., fun z hh => (finish_bounds h ht hu hc hh).2⟩, ?_, ?_⟩
    · intro j
      cases j with
      | zero =>
        simp only [pow_zero, show (fun _ : ℕ => (1 : ℝ)) = 1 by rfl, E, norm_mass]
        exact Poly.const ..
      | succ j =>
        have hm := corrected_powers h (Poly.const 0 0) j
        simp only [corrected, zero_add] at hm
        simp only [E, norm_eval, Nat.cast_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero]
        exact (hm.mono (by omega : j ≤ j + 1)).scale _
    · simp only [E, Nat.add_zero, norm_eval, up_bad hi (h.pos 0 (by simp)) hz]
      simp [bad]
    · intro z
      rw [Nat.add_zero, coeff]
      simp only [E, norm_eval, up_hit _ _ hi, mul_assoc]
      simp [hit]
  | succ s ih =>
    obtain ⟨P, hp⟩ := reduce_bounds h ht hu hc
    have hz' : corrected W P C 0 (bad (i + 1)) = 0 :=
      up_bad hi (h.pos 0 (by simp)) hz
    obtain ⟨E, he, he', hm⟩ := ih hp (by positivity) (by omega : 1 ≤ i + 1) hz'
    rw [show i + (s + 1) = i + 1 + s by omega]
    refine ⟨E, he, he', ?_⟩
    intro z
    rw [hm, corrected, up_hit _ _ hi, coeff, mul_assoc]

theorem tick_short (p : ℕ) : tick p ≤ 1 / 2 := by
  apply le_trans _ (grow_short p)
  exact le_mul_of_one_le_right (tick_pos p).le (by exact_mod_cast (Nat.one_le_pow p 2 (by decide)))

theorem lower_hit (h : Lower p 0 r (atom 1) W) (hr : 0 < r) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hs : 2 * ((2 : ℝ) ^ p) ^ 2 * z ≤ 1) : r * z / 4 ≤ W z (hit 1) := by
  let b := (2 : ℝ) ^ p
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hz0 := hz.1
  have hk : 1 / 2 ≤ (kernel (p - 0 - 1)).eval z := by
    apply le_trans _ (kernel_antitone hz (by omega : p - 0 - 1 ≤ p))
    have hh := kernel_near hz p
    rw [show (4 : ℝ) ^ p = ((2 : ℝ) ^ p) ^ 2 by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num] at hh
    linarith
  have he : 1 / 2 ≤ 1 - ((2 ^ p : ℕ) : ℝ) * z := by
    push_cast
    have hh : b ≤ b ^ 2 := by nlinarith
    unfold b at hh
    linarith only [mul_le_mul_of_nonneg_right hh hz0, hs]
  apply le_trans _ (h z hz (hit 1) (by intros; unfold hit; split <;> norm_num))
  rw [divide_apply, shift_apply]
  simp only [atom_eval]
  let g (y : ℕ) := hit 1 (1 + y) / (↑(1 + y) : ℝ)
  have hg : 1 / 2 ≤ bin z (2 ^ p) g := by
    apply le_trans _ (bin_lower hz _ (f := g) (by
      intro y; unfold g hit; split <;> positivity))
    simpa [g, hit] using he
  change r * z / 4 ≤ _ * (r * z * bin z (2 ^ p) g)
  have hh := mul_le_mul hk hg (by norm_num) (kernel_nonneg hz _)
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hr.le hz0)]

def gain (s : ℕ) := coeff s 1 (budget s * 2) / 4

theorem gain_pos (s : ℕ) : 0 < gain s :=
  div_pos (coeff_pos _ _ (mul_pos (budget_pos _) (by norm_num))) (by norm_num)

def allowed (k x : ℕ) : ℝ := if x < k then 1 else 0

theorem law (s : ℕ) (ha : 9 ≤ a) (hp : a * 2 ^ s = p) :
    ∃ E, Slot (tick p) E ∧ E 0 (allowed (s + 2)) = 1 ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1, 2 * ((2 : ℝ) ^ p) ^ 2 * z ≤ 1 →
      gain s * factor p a * z ≤ 1 - E z (allowed (s + 2)) := by
  have hI : Above (2 ^ 0) (atom 1) := fun _ hf => hf _ (by simp)
  have hr : 0 < factor p a := by unfold factor; positivity
  have hb : atom 1 (growth (tick p)) ≤ 2 := by
    simpa [growth] using exp_half (tick_pos p).le (tick_short p)
  obtain ⟨W, hw, hlow, hzero⟩ := chain s hr (by omega : 0 + 9 ≤ a) hp hI
    (by norm_num : (0 : ℝ) < 2) hb (by norm_num : (0 : ℝ) < 2) (by linarith)
  have hc : 0 < budget s * 2 := mul_pos (budget_pos _) (by norm_num)
  obtain ⟨E, he, h0, hh⟩ := build_slot hw (tick_pos p) (tick_short p) hc
    (le_refl 1) (by rw [hzero]; rfl)
  rw [show 1 + s + 1 = s + 2 by omega] at h0 hh
  have hd (z : ℝ) : 1 - E z (allowed (s + 2)) = E z (bad (s + 2)) := by
    rw [← he.mass z, ← map_sub]
    congr 1
    ext x
    simp only [Pi.sub_apply, Pi.one_apply, allowed, bad]
    split_ifs <;> norm_num <;> omega
  refine ⟨E, he, by linarith [hd 0], ?_⟩
  intro z hz hs
  rw [hd]
  have hh' : E z (hit (s + 2)) ≤ E z (bad (s + 2)) := by
    apply (he.positive _ hz).mono
    intro x
    unfold hit bad
    split_ifs <;> norm_num
    omega
  apply le_trans _ hh'
  rw [hh, gain]
  linarith only [mul_le_mul_of_nonneg_left (lower_hit hlow hr hz hs) (coeff_pos s 1 hc).le]

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
