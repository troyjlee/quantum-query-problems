import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Rows
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Existence of a sparse regular design

All events are charged through the same space of row choices. The last
family of tests counts agreements of two fixed rows over the terminal slots.
-/

open Finset Real
open scoped BigOperators
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

theorem Risk.weaken {Ω : Type} [Fintype Ω] {P Q : Ω → Prop} {a b : ℝ}
    (h : Risk P a) (h₁ : ∀ w, P w → Q w) (h₂ : a ≤ b) : Risk Q b := by
  unfold Risk at *
  apply le_trans _ (h.trans h₂)
  apply expect_le_expect
  intro w _
  by_cases hp : P w
  · simp [hp,h₁ w hp]
  · by_cases hq : Q w <;> simp [hp,hq]

theorem risk_imp {Ω : Type} [Fintype Ω] {Q : Ω → Prop} {p : Prop} {a : ℝ}
    (ha : 0 ≤ a) (h : p → Risk Q a) : Risk (fun w => p → Q w) a := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simpa [Risk,hp] using ha

theorem small_failure {N L : ℝ} (hL : 1000000 ≤ L) (hn : N = L ^ 3) :
    N * exp (-L/6) + (N * (N * (N * exp (-L/6))) +
      (N * (N * exp (-L/6)) + N * (N * exp (-L/6)))) < 1 := by
  have hp : 0 < L := by linarith
  have h₁ : 1 ≤ N := by rw [hn]; exact one_le_pow₀ (by linarith)
  have h₂ : 0 < N := zero_lt_one.trans_le h₁
  have hh : log L ≤ L / 500 := by
    have hs : √L ≤ L / 1000 := by
      rw [sqrt_le_iff]
      exact ⟨by positivity,by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hL)]⟩
    have hr := log_le_rpow_div hp.le (show (0 : ℝ) < 1/2 by norm_num)
    rw [← sqrt_eq_rpow] at hr
    linarith
  let E := exp (-L/6)
  have he : 0 < E := exp_pos _
  have hne : N * E ≤ N * (N * E) := le_mul_of_one_le_left (by positivity) h₁
  have hne' : N * (N * E) ≤ N * (N * (N * E)) :=
    mul_le_mul_of_nonneg_left hne h₂.le
  have hb : 4 * N ^ 3 * E < 1 := by
    rw [← log_lt_log_iff (by positivity) zero_lt_one,log_one,
      log_mul (by positivity) he.ne',log_mul (by norm_num) (by positivity),log_pow,
      hn,log_pow,show log E = -L/6 by exact log_exp _]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  change N * E + (N * (N * (N * E)) + (N * (N * E) + N * (N * E))) < 1
  linarith

variable {k z d : ℕ} {X : Fin k → Type} {Y : Type}
variable [∀ i, Fintype (X i)] [Fintype Y] [∀ i, Nonempty (X i)] [Nonempty Y]
  [∀ i, DecidableEq (X i)] [DecidableEq Y]

theorem density_identity (X : Fin k → Type) (Y : Type)
    [∀ i, Fintype (X i)] [Fintype Y] [∀ i, Nonempty (X i)] [Nonempty Y] (z d : ℕ) :
    (Fintype.card (Columns X Y z d) : ℝ) * density X Y = (z : ℝ) ^ k * d := by
  have h : ∀ i, (0 : ℝ) < Fintype.card (X i) := fun _ => by exact_mod_cast Fintype.card_pos
  have hp : 0 < ∏ i, (Fintype.card (X i) : ℝ) := prod_pos (fun i _ => h i)
  have hy : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  simp only [Columns,Tree.Path,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_prod,prod_mul_distrib,prod_const,card_univ,density,prod_div_distrib,
    one_pow,Nat.cast_pow]
  field_simp

/-- It is enough to have at most L groups per slot, at least L² terminal
slots, and exactly L³ possible columns in the complete tree. -/
theorem exists_sparse {A : Type} [Fintype A]
    (L : ℝ) (hl : 1000000 ≤ L)
    (hcard : Fintype.card (Columns X Y z d) = Fintype.card A)
    (hn : (Fintype.card A : ℝ) = L ^ 3)
    (hz : 1 ≤ z) (hd : L ^ 2 ≤ d) (hk : (k : ℝ) ≤ Fintype.card A)
    (hx : ∀ i, (Fintype.card (X i) : ℝ) ≤ L) (hy : (Fintype.card Y : ℝ) ≤ L)
    (hsx : ∀ i, (z : ℝ) * Fintype.card (X i) ≤ Fintype.card A)
    (hsy : (d : ℝ) * Fintype.card Y ≤ Fintype.card A) :
    ∃ D : Tree.Design A (fun i => Fin z × X i) (Fin d × Y), D.Regular z d ∧ D.Sparse z d := by
  classical
  let N : ℝ := Fintype.card A
  let E := exp (-L/6)
  let Δ := (z : ℝ) ^ k * d
  have hL : 0 < L := by linarith
  have hp : 0 < E := exp_pos _
  have hz' : 1 ≤ (z : ℝ) := by exact_mod_cast hz
  have hz0 : 0 < (z : ℝ) := zero_lt_one.trans_le hz'
  have hd0 : 0 < (d : ℝ) := lt_of_lt_of_le (by positivity) hd
  have hD : L ^ 2 ≤ Δ := hd.trans (le_mul_of_one_le_left hd0.le (one_le_pow₀ hz'))
  have hlD : L ≤ Δ := (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 2 ≠ 0)).trans hD
  have heq : (Fintype.card A : ℝ) * density X Y = Δ := by
    rw [← hcard]; exact density_identity X Y z d
  have hY : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlY : L ≤ (d : ℝ) / Fintype.card Y := by
    rw [le_div_iff₀ hY]; nlinarith
  have h₁ (y : Columns X Y z d) : Risk (fun f : A → Row X Y z d =>
      (((design f).points y).card : ℝ) ≤ 2 * Δ) E := by
    refine (risk_at (A := A) (matchRow y) (avg_match y).le heq.le hlD).weaken ?_ le_rfl
    intro f h
    change (∑ a, bit ((design f).Hit a y)) ≤ _ at h
    rwa [bit_sum] at h
  have h₂ (y : Columns X Y z d) (i : Fin k) : Risk (fun f : A → Row X Y z d =>
      ∀ g : Fin z × X i, g ≠ y.1 i →
        ((((design f).points y).filter fun a => g ∈ (design f).pick i a).card : ℝ) ≤
          2 * Δ * z / Fintype.card (Fin z × X i)) (N * E) := by
    have hm : (Fintype.card (Fin z × X i) : ℝ) ≤ N := by simpa using hsx i
    apply Risk.weaken (a := Fintype.card (Fin z × X i) * E) _
      (fun _ => id) (mul_le_mul_of_nonneg_right hm hp.le)
    apply Risk.all
    intro g
    apply risk_imp hp.le
    intro hne
    have hX : 0 < (Fintype.card (X i) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hlow : L ≤ Δ / Fintype.card (X i) := by
      rw [le_div_iff₀ hX]; nlinarith [hx i]
    have hμ : (Fintype.card A : ℝ) * (density X Y * (1 / Fintype.card (X i))) =
        Δ / Fintype.card (X i) := by rw [← mul_assoc,heq,mul_one_div]
    refine (risk_at (A := A) _ (avg_sibling y i g hne) hμ.le hlow).weaken ?_ le_rfl
    intro f h
    change (∑ a, bit ((design f).Hit a y ∧ g ∈ (design f).pick i a)) ≤ _ at h
    rw [bit_sum,← filter_filter] at h
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact h.trans_eq (by field_simp)
  have h₃ (y : Columns X Y z d) : Risk (fun f : A → Row X Y z d =>
      ∀ g : Fin d × Y, g ≠ y.2 →
        ((((design f).points y).filter fun a => g ∈ (design f).last a).card : ℝ) ≤
          2 * Δ * d / Fintype.card (Fin d × Y)) (N * E) := by
    have hm : (Fintype.card (Fin d × Y) : ℝ) ≤ N := by simpa using hsy
    apply Risk.weaken (a := Fintype.card (Fin d × Y) * E) _
      (fun _ => id) (mul_le_mul_of_nonneg_right hm hp.le)
    apply Risk.all
    intro g
    apply risk_imp hp.le
    intro hne
    have hlow : L ≤ Δ / Fintype.card Y := by rw [le_div_iff₀ hY]; nlinarith
    have hμ : (Fintype.card A : ℝ) * (density X Y * (1 / Fintype.card Y)) =
        Δ / Fintype.card Y := by rw [← mul_assoc,heq,mul_one_div]
    refine (risk_at (A := A) _ (avg_other y g hne) hμ.le hlow).weaken ?_ le_rfl
    intro f h
    change (∑ a, bit ((design f).Hit a y ∧ g ∈ (design f).last a)) ≤ _ at h
    rw [bit_sum,← filter_filter] at h
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact h.trans_eq (by field_simp)
  have h₄ (a u : A) : Risk (fun f : A → Row X Y z d => a ≠ u →
      (((design f).last a ∩ (design f).last u).card : ℝ) ≤
        2 * (d : ℝ)^2 / Fintype.card (Fin d × Y)) E := by
    apply risk_imp hp.le
    intro hne
    refine (risk_overlap (X := X) (Y := Y) (z := z) (d := d) a u hne le_rfl).weaken ?_
      (exp_le_exp.mpr (by linarith))
    intro f h
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact h.trans_eq (by field_simp)
  have h := (Risk.all h₁).and ((Risk.all (fun y => Risk.all (h₂ y))).and
    ((Risk.all h₃).and (Risk.all (fun a => Risk.all (h₄ a)))))
  obtain ⟨f,hf,hg,hi,hj⟩ := h.exists (by
    rw [hcard,Fintype.card_fin]
    refine lt_of_le_of_lt ?_ (small_failure hl hn)
    unfold N E
    gcongr)
  exact ⟨design f,regular f,hf,hg,hi,hj⟩

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
