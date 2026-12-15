import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.PreliminaryFit

set_option linter.style.header false

/-!
# Applying the first fit after rectangle pruning

The stronger accuracy for the cubic branch changes only a fixed power
of the logarithmic overhead.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths QuantumQueryComplexity Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {a n k L l : ℕ} {P t s m q θ e ε d D C : ℝ}

def previewQuota (P t : ℝ) := ⌈P ^ 4200 * t⌉₊

theorem preview_budget (o : Overhead n P ε 400 L l)
    (ht : 1 ≤ t) (ha : (a : ℝ) ≤ t ^ 2) (hs : 0 < s)
    (hθ : θ = a * s / t) (hθ' : 0 < θ) (he : 0 < e) :
    sharpEstimateBudget n a (a * (P * s ^ 2)) ((e / θ) ^ 2 * (e ^ 2 / θ))
        (e ^ 2 / θ / 104) ε +
      sharpEstimateBudget n a (a * (P * s ^ 2)) (4 * (e ^ 2 / θ)) (e / P ^ 2000) ε ≤
      previewQuota P t := by
  have hp := o.pos
  have h1 := o.one
  have h1' := one_le_pow₀ (n := 34) h1
  have hc : P ≤ P ^ 34 := le_self_pow₀ h1 (by decide)
  have hroot : Real.sqrt (a * (a * (P * s ^ 2))) ≤ P ^ 34 * θ * t := by
    rw [hθ]
    exact (sqrt_rows h1 hs (zero_lt_one.trans_le ht)).trans (by gcongr)
  have h₂ : θ * ((e / θ) ^ 2 * (e ^ 2 / θ)) / (e ^ 2 / θ / 104) ^ 2 ≤
      4 * (P ^ 34) ^ 120 := by
    field_simp
    have hlarge := (pow_le_pow_left₀ (by norm_num) o.large 2).trans
      (pow_le_pow_right₀ h1 (show 2 ≤ 4080 by decide))
    linarith only [hlarge]
  have h₃ : θ * (4 * (e ^ 2 / θ)) / (e / P ^ 2000) ^ 2 ≤ 4 * (P ^ 34) ^ 120 := by
    rw [show θ * (4 * (e ^ 2 / θ)) / (e / P ^ 2000) ^ 2 = 4 * (P ^ 2000) ^ 2
      by field_simp,← pow_mul,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) (by norm_num)
  have first := estimate_le ha h1' ht o.error o.error_one hroot
    (by positivity) (by positivity) h₂ (o.log.trans hc) (o.log_error.trans hc)
  have second := estimate_le ha h1' ht o.error o.error_one hroot
    (by positivity) (by positivity) h₃ (o.log.trans hc) (o.log_error.trans hc)
  have h₄ : (1000002 : ℝ) ≤ P ^ 18 :=
    (by norm_num : (1000002 : ℝ) ≤ 128 ^ 18).trans
      (pow_le_pow_left₀ (by norm_num) o.large 18)
  rw [← Nat.cast_le (α := ℝ),Nat.cast_add]
  refine le_trans (add_le_add first second) (le_trans ?_ (Nat.le_ceil _))
  calc
    _ = 1000002 * (P ^ 34) ^ 123 * t := by ring
    _ ≤ P ^ 18 * (P ^ 34) ^ 123 * t := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add]

theorem preview_conditions (hp : 128 ≤ P) (he : 0 < e) (ht : P ^ 4100 ≤ θ) :
    (e / θ) ^ 2 * (e ^ 2 / θ) ≤ (e ^ 2 / θ / 104) ^ 2 ∧
    4 * (e ^ 2 / θ) ≤ (e / P ^ 2000) ^ 2 := by
  have hp' : 1 ≤ P := by linarith
  have ht' : 0 < θ := lt_of_lt_of_le (by positivity) ht
  constructor
  · field_simp
    have h := (pow_le_pow_left₀ (by norm_num) hp 2).trans
      ((pow_le_pow_right₀ hp' (show 2 ≤ 4100 by decide)).trans ht)
    linarith
  · field_simp
    have h := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ P)
      (by positivity : 0 ≤ P ^ 4000)
    rw [← pow_succ'] at h
    exact h.trans ((pow_le_pow_right₀ hp' (by decide)).trans ht)

theorem Pruned.first_tail (p : Pruned G A P d C s θ e) (pre : Preliminary d D C s θ e)
    (hp : 128 ≤ P) (hθ : 0 < θ) {i : V} (hi : i ∈ A) :
    ∑ j ∈ A with e / θ ≤ rowCodegree G i j, rowCodegree G i j ≤ e / P ^ 2000 := by
  have hp' : 1 ≤ P := by linarith
  have he := pre.pos
  have h0 : C ≤ e / θ := (le_div_iff₀ hθ).mpr (by rw [mul_comm]; exact pre.threshold)
  have h1 : d ^ 2 * s ^ 2 * C ^ 3 / (e / θ) ^ 2 ≤ e := by
    field_simp
    linarith only [pre.tail_two]
  refine (p.tail i hi _ h0).trans
    ((div_le_div_of_nonneg_right (add_le_add pre.tail_one h1) (by positivity)).trans ?_)
  calc
    _ ≤ P * e / P ^ 2500 := by gcongr; nlinarith
    _ = e / P ^ 2499 := by field_simp
    _ ≤ e / P ^ 2000 := by gcongr; norm_num

def PreviewGood (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (m s t P e : ℝ) (x : V → Bool) (o : Finset V × Finset V) :=
  let θ := A.card * s / t
  o.1 ⊆ A ∧ (o.1.card : ℝ) ≤ A.card / P ^ 500 ∧
    (∀ i ∈ A, i ∉ o.1 → smallEnergy G A x (e / θ) i ≤ 4 * (e ^ 2 / θ)) ∧
    Preview (isolate G o.1) A B (P * s ^ 2) (cutoff B.card m s P) (P * (m / B.card))
      (errorCap A.card (P * s ^ 2) (e / P ^ 2000)) x o.2

theorem Context.first (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 4100 ≤ k)
    (pre : Preliminary (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e)
    (pr : Pruned G A P (m / A.card) (m / t ^ 2) s (A.card * s / t) e) :
    Procedure (previewQuota P t) (ε + ε) (LocalInput G A B k P m s q t)
      (fun x y => ¬HasCollision G x → PreviewGood G A B m s t P e x y) := by
  have hp := o.pos
  have he := pre.pos
  have ht := c.scale.ht
  have hs := c.scale.hs
  have hm := c.scale.hm
  have hb := c.scale.hb
  have hθ := c.sample
  have hθ' : P ^ 4100 ≤ A.card * s / t := by
    rw [sampleTime,mul_comm (P ^ _),← div_div] at hθ
    have h1 : 1 ≤ 4 * P ^ 120 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ o.one)
    exact (pow_le_pow_right₀ o.one (show 4100 ≤ k + 10 by omega)).trans
      ((one_le_div (by positivity)).mp (h1.trans hθ))
  have hθp : 0 < A.card * s / t := lt_of_lt_of_le (by positivity) hθ'
  obtain ⟨h1,h2⟩ := preview_conditions o.large he hθ'
  have ht' : 0 < cutoff B.card m s P := by unfold cutoff; positivity
  have fit := preliminary_fit c.sides (by positivity : 0 ≤ P * s ^ 2) ht'
    (by positivity : 0 ≤ P * (m / B.card)) c.degrees.col
    (by positivity) (by positivity) (by positivity) (by positivity) h1 h2 pr.energy
    (fun _ hi => pr.first_tail pre o.large hθp hi) o.error
  refine fit.weaken (fun _ hx => ⟨hx.1.1,hx.2.1⟩) ?_
    (preview_budget o c.one c.scale.size hs rfl hθp he) le_rfl
  intro x _ y hy hn
  obtain ⟨⟨hsub,hcard,hsmall⟩,hfit⟩ := hy hn
  refine ⟨hsub,?_,hsmall,hfit⟩
  apply le_of_mul_le_mul_right _ (show 0 < e ^ 2 / (A.card * s / t) by positivity)
  exact hcard.trans_eq (by field_simp)

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
