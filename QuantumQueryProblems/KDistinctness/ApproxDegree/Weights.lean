import QuantumQueryProblems.KDistinctness.ApproxDegree.Layers

set_option linter.style.header false

/-! # Shifted differences and reciprocal products

The signed difference from a layer is shifted by a common binomial.
The reciprocal products track the moments needed when the final weights
are converted into the law of one multiplicity.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {p a l : ℕ} {H r z : ℝ} {I B : NL} {M : ℝ → NL}

def divide (E : NL) : NL where
  toFun f := E fun x => f x / x
  map_add' := by intros; simp [add_div, eadd]
  map_smul' := by intros; simp [mul_div_assoc, escale]

theorem divide_apply (E : NL) (f : ℕ → ℝ) :
    divide E f = E (fun x => f x / x) := rfl

def times (E : NL) : NL where
  toFun f := E fun x => (x : ℝ) * f x
  map_add' := by intros; simp [mul_add, eadd]
  map_smul' := by
    intro c f
    simp [mul_left_comm _ c, escale]

theorem times_apply (E : NL) (f : ℕ → ℝ) :
    times E f = E (fun x => (x : ℝ) * f x) := rfl

def shift (p : ℕ) (r z : ℝ) (E : NL) : NL :=
  (r * z) • bindLaw (bin z (2 ^ p)) (fun y => bindLaw E (fun x => atom (x + y)))

theorem shift_apply (p : ℕ) (r z : ℝ) (E : NL) (f : ℕ → ℝ) :
    shift p r z E f = r * z * bin z (2 ^ p) (fun y => E (fun x => f (x + y))) := by
  simp [shift, bind_apply]

theorem shift_pos (hr : 0 < r) (hz : z ∈ Set.Icc (0 : ℝ) 1) (h : Above 1 I) :
    Above 1 (shift p r z I) := by
  intro f hf
  rw [shift_apply]
  exact mul_nonneg (mul_nonneg hr.le hz.1) (bin_pos hz _ _ fun y _ =>
    h _ fun x hx => hf _ (by omega))

theorem shift_moment (p : ℕ) (r : ℝ) (h : Moments M) (j : ℕ) :
    Poly (j + 1) (fun z => shift p r z (M z) (fun x => (x : ℝ) ^ j)) := by
  have he (x y : ℕ) : (↑(x + y) : ℝ) ^ j = ∑ i ∈ range (j + 1),
      ((j.choose i : ℝ) * (y : ℝ) ^ (j - i)) * (x : ℝ) ^ i := by
    rw [Nat.cast_add, add_pow]
    exact sum_congr rfl fun i _ => by ring
  simp only [shift_apply, he, esum, escale, mul_right_comm (Nat.cast _) (_ ^ _) (M _ _)]
  rw [Nat.add_comm]
  apply (Poly.id.scale r).mul
  have hterm (i : ℕ) (hi : i ∈ range (j + 1)) : Poly j (fun z =>
      (j.choose i : ℝ) * M z (fun x => (x : ℝ) ^ i) *
        bin z (2 ^ p) (fun y => (y : ℝ) ^ (j - i))) :=
    (((h i).scale _).mul (bin_moments _ (j - i))).mono (by have := mem_range.mp hi; omega)
  rw [Nat.add_comm 1 j]
  exact Poly.sum _ _ hterm

theorem shift_support {E : NL}
    (h : ∀ f g : ℕ → ℝ, (∀ x, 1 ≤ x → f x = g x) → E f = E g)
    (f g : ℕ → ℝ) (he : ∀ x, 1 ≤ x → f x = g x) :
    shift p r z E f = shift p r z E g := by
  rw [shift_apply, shift_apply]
  congr 2
  ext y
  exact h _ _ fun x hx => he _ (by omega)

theorem grow_short (p : ℕ) : tick p * ((2 ^ p : ℕ) : ℝ) ≤ 1 / 2 := by
  unfold tick; push_cast; field_simp; norm_num

theorem shift_small (hs : Step p a l 0 H I B M) (hr : 0 < r)
    {C : ℝ} (hc : r * H ≤ C * factor p a)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ) (hf : ∀ x, 1 ≤ x → |f x| ≤ recip (tick p) x) :
    |shift p r z (M z - B) f| ≤ 6 * uniformCost * C := by
  have hfct : 0 < factor p a := by unfold factor; positivity
  have hg (y : ℕ) (hy : y ≤ 2 ^ p) :
      |r * z * ((M z - B) fun x => f (x + y))| ≤ 6 * uniformCost * C := by
    have he := hs.close z hz (fun x => (1 / 2) * f (x + y)) (by
      intro x hx
      have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      apply (mul_le_mul_of_nonneg_left (hf _ (by omega)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      unfold recip
      rw [Nat.cast_add]
      have hh := growth_shift (tick_pos p).le (grow_short p) x y hy
      have ht : 0 < growth (tick p) x := exp_pos _
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hh hx'.le, Nat.cast_nonneg (α := ℝ) y])
    rw [escale, escale, cost, pow_zero, div_one, mul_one] at he
    rw [LinearMap.sub_apply]
    apply le_of_mul_le_mul_left _ hfct
    rw [← abs_of_pos hfct, ← abs_mul, abs_of_pos hfct]
    rw [show factor p a * (r * z * (M z (fun x => f (x + y)) - B (fun x => f (x + y)))) =
      (2 * r) * (factor p a * z * ((1 / 2) * M z (fun x => f (x + y)) -
        (1 / 2) * B (fun x => f (x + y)))) by ring, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
    have hu : 0 < uniformCost := exp_pos _
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * r by positivity),
      mul_le_mul_of_nonneg_left hc hu.le]
  rw [shift_apply, ← escale, abs_le]
  constructor
  · rw [neg_le, ← map_neg]
    exact bin_upper hz _ (fun y hy => (neg_le_abs _).trans (hg y hy))
  · exact bin_upper hz _ (fun y hy => (le_abs_self _).trans (hg y hy))

theorem terminal_small (hi : Above 1 I) (hb : I (growth (tick p)) ≤ H) (hr : 0 < r)
    {C : ℝ} (hC : 0 < C) (hc : r * H ≤ C * factor p p)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    shift p r z I (recip (tick p)) ≤ 2 * C := by
  let b : ℕ := 2 ^ p
  have hbound (y : ℕ) (hy : y ≤ b) : I (fun x => recip (tick p) (x + y)) ≤
      2 * H * (1 / ((y : ℝ) + 1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)) (by positivity :
        0 ≤ 1 / ((y : ℝ) + 1)))
    rw [mul_right_comm, ← escale]
    apply hi.mono
    intro x hx
    have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have ht : 0 < (x : ℝ) := by linarith
    have hg := growth_shift (tick_pos p).le (grow_short p) x y hy
    unfold recip
    rw [Nat.cast_add]
    apply (div_le_div_of_nonneg_right hg (by positivity)).trans
    rw [show 2 * (1 / ((y : ℝ) + 1)) * growth (tick p) x =
        2 * growth (tick p) x / ((y : ℝ) + 1) by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (exp_pos _).le)
      (by positivity) (by linarith)
  rw [shift_apply]
  apply (mul_le_mul_of_nonneg_left (bin_mono hz b hbound) (mul_nonneg hr.le hz.1)).trans
  rw [escale]
  have h := bin_recip hz b
  have he : factor p p = (b : ℝ) := by simp [factor, b, show 2 * p - p = p by omega]
  rw [he] at hc
  have hp := mul_nonneg hz.1 (bin_pos hz b (fun y => 1 / ((y : ℝ) + 1)) (by intros; positivity))
  linarith only [mul_le_mul_of_nonneg_right hc hp, mul_le_mul_of_nonneg_left h hC.le,
    mul_nonneg hC.le hp]

end

noncomputable section

def invProd : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | j + 1 => fun x => invProd j (x + 1) / ((x : ℝ) + 1)

theorem inv_bounds (j x : ℕ) : invProd j x ∈ Set.Icc (0 : ℝ) 1 := by
  induction j generalizing x with
  | zero => simp [invProd]
  | succ j ih =>
    obtain ⟨hl, hu⟩ := ih (x + 1)
    rw [invProd]
    exact ⟨div_nonneg hl (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem inv_step (j x : ℕ) :
    ((x : ℝ) + (j + 1)) * invProd (j + 1) x = invProd j x := by
  induction j generalizing x with
  | zero => simp only [invProd, Nat.cast_zero, zero_add]; field_simp
  | succ j ih =>
    rw [invProd, ← mul_div_assoc, show (x : ℝ) + ((↑(j + 1) : ℝ) + 1) =
        (↑(x + 1) : ℝ) + (j + 1) by push_cast; ring, ih (x + 1)]
    rfl

theorem inv_reduce (j x : ℕ) :
    (x : ℝ) * invProd (j + 1) x = invProd j x - ((j : ℝ) + 1) * invProd (j + 1) x := by
  linarith [inv_step j x]

structure Bounds (s : ℕ) (t C : ℝ) (W : ℝ → NL) : Prop where
  pos : ∀ z ∈ Set.Icc (0 : ℝ) 1, Above 1 (W z)
  powers : ∀ j : ℕ, Poly (s + j + 1) (fun z => W z (fun x => (x : ℝ) ^ (j + 1)))
  approx : ∀ l ≤ s, ∃ P : ℝ → ℝ, Poly (s - l) P ∧ ∀ z ∈ Set.Icc (0 : ℝ) 1,
    |W z (invProd l) - P z| ≤ C
  tail : ∀ z ∈ Set.Icc (0 : ℝ) 1, W z (fun x => growth t x * invProd s x) ≤ C

variable {s p : ℕ} {r t C L z : ℝ} {I : NL} {W U : ℝ → NL}

theorem unweight {E : NL} (h : ∀ f g : ℕ → ℝ, (∀ x, 1 ≤ x → f x = g x) → E f = E g)
    (j : ℕ) :
    divide E (fun x => (x : ℝ) ^ (j + 1)) = E (fun x => (x : ℝ) ^ j) := by
  rw [divide_apply]
  apply h
  intro x hx
  rw [pow_succ, mul_div_cancel_right₀ _ (by positivity)]

theorem last_bounds (hi : Above 1 I) (hr : 0 < r)
    (hc : ∀ z ∈ Set.Icc (0 : ℝ) 1, shift p r z I (recip (tick p)) ≤ C) :
    Bounds 0 (tick p) C (fun z => divide (shift p r z I)) := by
  have pos (z) (hz : z ∈ Set.Icc (0 : ℝ) 1) : Above 1 (divide (shift p r z I)) :=
    fun f hf => shift_pos hr hz hi _ fun x hx => div_nonneg (hf x hx) (by positivity)
  refine ⟨pos, ?_, ?_, ?_⟩
  · intro j
    have he (z) := unweight (shift_support (z := z) (p := p) (r := r)
      (fun _ _ h => hi.eq h)) j
    simp only [he, zero_add]
    exact shift_moment (M := fun _ => I) p r (fun _ => Poly.const ..) j
  · intro l hl
    have : l = 0 := by omega
    subst l
    refine ⟨_, Poly.const _ 0, fun z hz => ?_⟩
    rw [sub_zero, abs_of_nonneg (pos z hz _ (fun x _ => (inv_bounds 0 x).1))]
    apply le_trans _ (hc z hz)
    rw [divide_apply]
    apply (shift_pos hr hz hi).mono
    exact fun x _ => div_le_div_of_nonneg_right (growth_ge (tick_pos p).le x) (by positivity)
  · intro z hz
    simp only [invProd, mul_one, divide_apply]
    exact hc z hz

def join (U W : ℝ → NL) (z : ℝ) : NL := divide (U z) + times (W z)

theorem join_apply (U W : ℝ → NL) (z : ℝ) (f : ℕ → ℝ) :
    join U W z f = U z (fun x => f x / x) + W z (fun x => (x : ℝ) * f x) := rfl

theorem join_bound (h : Bounds s t C W) (ht : 0 < t) (hc : 0 < C)
    (hp : ∀ z ∈ Set.Icc (0 : ℝ) 1, Above 1 (join U W z))
    (hu : ∀ j : ℕ, Poly (j + 1) (fun z => divide (U z) (fun x => (x : ℝ) ^ (j + 1))))
    (hv : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ f : ℕ → ℝ,
      (∀ x, 1 ≤ x → |f x| ≤ recip t x) → |U z f| ≤ L) :
    Bounds (s + 1) t (L + ((s : ℝ) + 2) * C) (join U W) := by
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro j
    have hw := h.powers (j + 1)
    simp only [join, LinearMap.add_apply, times_apply, ← pow_succ']
    exact ((hu j).mono (by omega)).add (hw.mono (by omega))
  · intro l hk
    have hsmall (z) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
        |U z (fun x => invProd l x / x)| ≤ L := by
      apply hv z hz
      intro x _
      rw [abs_of_nonneg (div_nonneg (inv_bounds _ _).1 (by positivity))]
      exact div_le_div_of_nonneg_right
        ((inv_bounds l x).2.trans (growth_ge ht.le x)) (by positivity)
    cases l with
    | zero =>
      refine ⟨_, (h.powers 0).mono (by omega), ?_⟩
      intro z hz
      rw [join_apply]
      simp only [invProd, mul_one, zero_add, pow_one, add_sub_cancel_right] at hsmall ⊢
      exact (hsmall z hz).trans (le_add_of_nonneg_right (by positivity))
    | succ l =>
      obtain ⟨P, hp', hP⟩ := h.approx l (by omega)
      have hnext : ∃ Q : ℝ → ℝ, Poly (s - l) Q ∧ ∀ z ∈ Set.Icc (0 : ℝ) 1,
          |W z (invProd (l + 1)) - Q z| ≤ C := by
        by_cases he : l + 1 ≤ s
        · obtain ⟨Q, hq, hQ⟩ := h.approx (l + 1) he
          exact ⟨Q, hq.mono (by omega), hQ⟩
        have : l = s := by omega
        subst l
        refine ⟨_, Poly.const _ 0, fun z hz => ?_⟩
        rw [sub_zero, abs_of_nonneg (h.pos z hz _ (fun x _ => (inv_bounds _ _).1))]
        apply le_trans _ (h.tail z hz)
        apply (h.pos z hz).mono
        intro x hx
        have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
        rw [← inv_step s x]
        have := (inv_bounds (s + 1) x).1
        have := growth_ge ht.le x
        nlinarith [mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ (x : ℝ) + (s + 1) by linarith) (inv_bounds (s + 1) x).1]
      obtain ⟨Q, hq, hQ⟩ := hnext
      refine ⟨_, (hp'.sub (hq.scale ((l : ℝ) + 1))).mono (by omega), ?_⟩
      intro z hz
      rw [join_apply]
      simp only [inv_reduce, esub, escale]
      have hle : (l : ℝ) ≤ s := by exact_mod_cast (by omega : l ≤ s)
      have hq' := mul_le_mul_of_nonneg_left (abs_le.mp (hQ z hz)).1
        (by positivity : (0 : ℝ) ≤ l + 1)
      have hq'' := mul_le_mul_of_nonneg_left (abs_le.mp (hQ z hz)).2
        (by positivity : (0 : ℝ) ≤ l + 1)
      obtain ⟨hp₁, hp₂⟩ := abs_le.mp (hP z hz)
      obtain ⟨hs₁, hs₂⟩ := abs_le.mp (hsmall z hz)
      rw [abs_le]; constructor <;> linarith only [hq', hq'', hp₁, hp₂, hs₁, hs₂,
        mul_le_mul_of_nonneg_right hle hc.le]
  · intro z hz
    rw [join_apply]
    have h₁ := hv z hz (fun x => growth t x * invProd (s + 1) x / x) (by
      intro x hx
      have hg : 0 ≤ growth t x := (exp_pos _).le
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hg (inv_bounds _ _).1) (by positivity))]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hg (inv_bounds _ _).2) (by positivity))
    have h₂ := (h.pos z hz).mono (f := fun x => (x : ℝ) * (growth t x * invProd (s + 1) x))
      (g := fun x => growth t x * invProd s x) (by
        intro x hx
        rw [← inv_step s x, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (inv_bounds _ _).1) (exp_pos _).le)
    nlinarith [le_abs_self (U z (fun x => growth t x * invProd (s + 1) x / x)), h.tail z hz,
      Nat.cast_nonneg (α := ℝ) s]

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
