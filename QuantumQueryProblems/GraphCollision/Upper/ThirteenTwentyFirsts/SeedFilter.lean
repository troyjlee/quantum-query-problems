import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.SeedDraw

set_option linter.style.header false

/-!
# A simultaneous public filter

The median of the miss indicators passes all rows below the lower
threshold and rejects all rows above the upper one. All the draws are
public and their generation uses no oracle queries.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths FiveEighths.Signed Finset

namespace Seed

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Finset V} {ρ L R U : ℝ} {p : V → V → ℝ}

open Variance

variable {n j : ℕ}

abbrev Draws (V : Type) (n j : ℕ) := Fin (2 * j + 1) → Batch V n

def keep (w : Draws V n j) (x : V → Bool) (i : V) :=
  decide (median (fun k => read x i (w k)) = 1)

def Valid (A : Finset V) (p : V → V → ℝ) (L : ℝ) (w : Draws V n j)
    (x : V → Bool) (i : V) :=
  (n * (mass A p x i / L) ≤ 1 / 6 → keep w x i = true) ∧
  (6 ≤ n * (mass A p x i / L) → keep w x i = false)

def prob (A : Finset V) (p : V → V → ℝ) (L : ℝ) (w : Draws V n j) :=
  ∏ k, law A p L (w k)

theorem prob_mass (A : Finset V) (p : V → V → ℝ) (L : ℝ) (n j : ℕ) :
    ∑ w : Draws V n j, prob A p L w = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun (_ : Fin (2 * j + 1)) (w : Batch V n) => law A p L w)]
  simp only [law_mass,prod_const_one]

theorem high_miss {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (h : 6 ≤ n * a) :
    (1 - a) ^ n ≤ 1 / 6 := by
  have h1 : 6 ≤ (1 + a) ^ n :=
    (by linarith : (6 : ℝ) ≤ 1 + n * a).trans (one_add_mul_le_pow (by linarith) n)
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ ≤ (1 - a) ^ n * (1 + a) ^ n :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg (sub_nonneg.mpr hb) _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hb) (by positivity)) (by nlinarith)

theorem low_miss {a : ℝ} (hb : a ≤ 1) (h : n * a ≤ 1 / 6) :
    1 - (1 - a) ^ n ≤ 1 / 6 := by
  have h' := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  rw [← sub_eq_add_neg] at h'
  linarith

variable (d : Rates A p ρ L) (hL : 0 < L) (h : ∀ i, ∑ j ∈ A, p j i ≤ L)
include d hL h

open Classical in
theorem per_label (x : V → Bool) (i : V) (n j : ℕ) :
    (∑ w : Draws V n j, if ¬ Valid A p L w x i then prob A p L w else 0) ≤
      (2 / 3 : ℝ) ^ j := by
  have hb : mass A p x i / L ≤ 1 := (div_le_one hL).mpr (le_trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => d.rate k i)) (h i))
  have hp : 0 ≤ mass A p x i / L :=
    div_nonneg (sum_nonneg (fun k _ => d.rate k i)) hL.le
  have hd := law_nonneg (n := n) d hL h
  have hn : ∀ w : Draws V n j, 0 ≤ prob A p L w := fun w => prod_nonneg fun _ _ => hd _
  have aux (z : ℝ) (hz : (∑ w : Batch V n, if 0 < 1 * |read x i w - z| then
        law A p L w else 0) ≤ 1 / 6)
      (good : ∀ w : Draws V n j, median (fun k => read x i (w k)) = z → Valid A p L w x i) :
      (∑ w : Draws V n j, if ¬ Valid A p L w x i then prob A p L w else 0) ≤
        (2 / 3 : ℝ) ^ j := by
    refine le_trans ?_ (median_bad _ hd (law_mass A p L n) (read x i) z 0 zero_lt_one hz j)
    refine sum_le_sum fun w _ => ?_
    split
    next hw =>
      have hm : 0 < 1 * |median (fun k => read x i (w k)) - z| := by
        rw [one_mul,abs_pos]
        exact sub_ne_zero.mpr fun he => hw (good w he)
      rw [ite_eq_left hm]
      exact le_rfl
    · split
      · exact hn _
      · exact le_rfl
  rcases le_or_gt (n * (mass A p x i / L)) (1 / 6) with lo | lo
  · refine aux 1 ?_ ?_
    · refine le_trans ?_ (low_miss hb lo)
      conv_rhs => rw [← read_mean,← law_mass A p L n,← sum_sub_distrib]
      refine sum_le_sum fun w _ => ?_
      rcases read_bit x i w with hw | hw <;> simp [hw]
    · intro w hw
      exact ⟨fun _ => by simp [keep,hw],fun h' => by linarith⟩
  rcases le_or_gt 6 (n * (mass A p x i / L)) with hi | hi
  · refine aux 0 ?_ ?_
    · refine le_trans ?_ (high_miss hp hb hi)
      rw [← read_mean]
      refine sum_le_sum fun w _ => ?_
      rcases read_bit x i w with hw | hw <;> simp [hw]
    · intro w hw
      exact ⟨fun h' => by linarith,fun _ => by simp [keep,hw]⟩
  have hv : ∀ w : Draws V n j, Valid A p L w x i :=
    fun _ => ⟨fun h' => (lo.not_ge h').elim, fun h' => (hi.not_ge h').elim⟩
  simp only [hv,not_true_eq_false,ite_false,sum_const_zero]
  positivity

open Classical in
theorem public_filter (n : ℕ) {P ε : ℝ} {N l : ℕ}
    (o : Overhead (Fintype.card V) P ε 400 N l) :
    Procedure 0 ε (fun _ => True)
      (fun x (w : Draws V n (repeats N l)) => ∀ i ∈ A, Valid A p L w x i) := by
  let j := repeats N l
  have hn : ∀ w : Draws V n j, 0 ≤ prob A p L w :=
    fun w => prod_nonneg fun _ _ => law_nonneg d hL h _
  have run := public_coins (V := V) _ hn (prob_mass A p L n j)
  rw [← Nat.add_zero 0,← add_zero ε]
  refine Procedure.call run (fun x w => ∀ i ∈ A, Valid A p L w x i)
    le_rfl ?_ (fun w => Procedure.ret w (fun _ hx => hx.2) le_rfl)
  intro x _
  exact (union_bad _ hn A (fun w i => Valid A p L w x i)
    (fun i _ => per_label d hL h x i n j)).trans (median_error o A)

end Seed

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
