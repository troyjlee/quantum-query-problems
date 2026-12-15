import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Invocation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Rectangular scaling and the cost of a recursive call

Shrinking the row set by a factor P^400/2 allows us to reduce the query
target by P^50. This works whichever side becomes larger.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V] {A B S T : Finset V}
variable {P t X Y x y : ℝ}

theorem power_four (hp : 128 ≤ P) : 4 ≤ P ^ 400 :=
  (by linarith : (4 : ℝ) ≤ P).trans (le_self_pow₀ (by linarith) (by decide))

theorem child_strict (hp : 128 ≤ P) (ha : 1 ≤ A.card)
    (hS : (S.card : ℝ) ≤ 2 * A.card / P ^ 400) : S.card < A.card := by
  have hp' : 0 < P := by linarith
  have ha' : 0 < (A.card : ℝ) := by exact_mod_cast ha
  rw [← Nat.cast_lt (α := ℝ)]
  refine hS.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
  rw [mul_comm]
  exact mul_lt_mul_of_pos_left (by linarith [power_four hp]) ha'

theorem child_power (hp : 128 ≤ P) (ht : Target X Y P t 400)
    (hx : x ≤ X) (hx' : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x * y ≤ (2 * (X * Y)) / P ^ 400) :
    x ^ 3 * y ^ 2 * (P ^ 400) ^ 2 ≤ (t / P ^ 50) ^ 8 := by
  have hp' : 0 < P := by linarith
  have hX := hx'.trans hx
  have hY := zero_le_one.trans ht.small
  calc
    _ = x * (x * y) ^ 2 * (P ^ 400) ^ 2 := by ring
    _ ≤ X * (2 * (X * Y) / P ^ 400) ^ 2 * (P ^ 400) ^ 2 := by gcongr
    _ = 4 * (X ^ 3 * Y ^ 2 * (P ^ 400) ^ 2) / (P ^ 400) ^ 2 := by field_simp; ring
    _ ≤ P ^ 400 * t ^ 8 / (P ^ 400) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul (power_four hp) ht.power (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem child_target (hp : 128 ≤ P) (ht : Target X Y P t 400)
    (hxy : y ≤ x) (hx : x ≤ X) (hy : t < y)
    (hprod : x * y ≤ 2 * (X * Y) / P ^ 400) :
    Target x y P (t / P ^ 50) 400 := by
  have hp' : 0 < P := by linarith
  have ht' := zero_lt_one.trans_le ht.one
  have hty := ht'.trans hy
  have htx := hty.trans_le hxy
  have h8 := child_power hp ht hx htx.le hty.le hprod
  have hb : t / P ^ 50 < y := by
    exact lt_of_le_of_lt (div_le_self ht'.le (one_le_pow₀ (by linarith))) hy
  have hsize : x ≤ (t / P ^ 50) ^ 2 := by
    by_contra! h
    have hlow : (t / P ^ 50) ^ 8 < x ^ 3 * y ^ 2 := by
      calc
        _ = ((t / P ^ 50) ^ 2) ^ 3 * (t / P ^ 50) ^ 2 := by ring
        _ < _ := by gcongr
    exact (not_lt_of_ge (le_trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ x ^ 3 * y ^ 2)
        (one_le_pow₀ (one_le_pow₀ (by linarith)))) h8)) hlow
  have h1 : 1 ≤ t / P ^ 50 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow]
    exact ht.one.trans (hy.le.trans (hxy.trans hsize))
  exact ⟨ht.one.trans hy.le,hxy,hx.trans (ht.size.trans (pow_le_pow_left₀ ht'.le hy.le 2)),
    h1,hsize,h8⟩

theorem FitsSides.child (h : FitsSides A B X Y) (hp : 128 ≤ P) (ht : Target X Y P t 400)
    (hsa : S ⊆ A) (hs : (S.card : ℝ) ≤ 2 * A.card / P ^ 400) (htb : T ⊆ B)
    (hS : t < S.card) (hT : t < T.card) :
    ∃ x y, FitsSides S T x y ∧ Target x y P (t / P ^ 50) 400 := by
  have hp' : 0 < P := by linarith
  have ht' := zero_lt_one.trans_le ht.one
  have hy := zero_le_one.trans ht.small
  have hx := hy.trans ht.order
  have hA := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsa)
  have hB := Nat.cast_le (α := ℝ) |>.mpr (card_le_card htb)
  have hAB : (A.card : ℝ) * B.card ≤ X * Y := by
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · gcongr
    · rw [mul_comm]
      gcongr
  have hprod : (S.card : ℝ) * T.card ≤ 2 * (X * Y) / P ^ 400 := by
    calc
      _ ≤ 2 * A.card / P ^ 400 * B.card := by gcongr
      _ = 2 * ((A.card : ℝ) * B.card) / P ^ 400 := by ring
      _ ≤ _ := by gcongr
  have hAX : (A.card : ℝ) ≤ X := h.elim And.left fun k => k.1.trans ht.order
  have hBX : (B.card : ℝ) ≤ X := h.elim (fun k => k.2.trans ht.order) And.right
  rcases le_total (T.card : ℝ) S.card with hle | hle
  · exact ⟨S.card,T.card,Or.inl ⟨le_rfl,le_rfl⟩,
      child_target hp ht hle (hA.trans hAX) hT hprod⟩
  · rw [mul_comm (S.card : ℝ)] at hprod
    exact ⟨T.card,S.card,Or.inr ⟨le_rfl,le_rfl⟩,
      child_target hp ht hle (hB.trans hBX) hS hprod⟩

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
