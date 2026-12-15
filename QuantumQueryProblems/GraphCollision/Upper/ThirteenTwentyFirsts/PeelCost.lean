import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CenterProcedure
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.LocalReduction

set_option linter.style.header false

/-!
# Peeling costs and the low edge-count case

Both orientations of the rectangle reduction use the smaller row density.
When the enlarged query time already covers the entire graph, a direct
cover test removes the need for any pruning.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {m s q t P ε : ℝ} {k L l : ℕ}

def peelQuota (P t : ℝ) := ⌈P ^ 2000 * t⌉₊

omit [DecidableEq V] in
theorem Context.rectangles (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l)
    (hc : 1 ≤ reducedScale P (m / t ^ 2)) :
    RectangleParams A B P (m / A.card) (m / B.card)
      (reducedScale P (m / t ^ 2)) (s ^ 2) 402 L ∧
    RectangleParams B A P (m / B.card) (m / A.card)
      (reducedScale P (m / t ^ 2)) (s ^ 2) 402 L := by
  have ha := c.scale.ha
  have hb := c.scale.hb
  have ht := c.scale.ht
  have hm := (one_le_div (by positivity)).mp c.one_scale
  have hd := (one_le_div ha).mpr (c.scale.size.trans hm)
  have hD := (one_le_div hb).mpr (c.cols.trans hm)
  have hp : 8 ≤ P := by linarith [o.large]
  have hl : (L : ℝ) ≤ P := by linarith [o.levels]
  have hA := card_le_univ A
  have hB := card_le_univ B
  constructor
  · exact ⟨hp,hl,o.level,lt_of_le_of_lt (by gcongr) o.events,hd,hD,sq_nonneg _,hc,
      by field_simp⟩
  · exact ⟨hp,hl,o.level,lt_of_le_of_lt (by gcongr) o.events,hD,hd,sq_nonneg _,hc,
      by field_simp⟩

open Classical in
omit [DecidableEq V] in
theorem Context.reverse_frame (c : Context G A B k P m s q t) :
    RectangleFrame G B A P (m / B.card) (m / A.card) :=
  ⟨fun _ hu _ hv => c.sides.col hu ((G.mem_neighborFinset _ _).mp hv),
    c.degrees.col,c.degrees.row⟩

omit [DecidableEq V] in
theorem peel_budget (o : Overhead (Fintype.card V) P ε 400 L l)
    (params : RectangleParams A B P (m / A.card) (m / B.card)
      (reducedScale P (m / t ^ 2)) (s ^ 2) 402 L)
    (ha : 0 < (A.card : ℝ)) (hm : 0 < m) (ht : 1 ≤ t) :
    rectangleTestBudget (Fintype.card V) L l
      (rectangleBudget A P (m / A.card) (reducedScale P (m / t ^ 2)) 402) ≤ peelQuota P t := by
  have hp := o.pos
  have hp1 := o.one
  have hl := o.amp_le
  classical
  have h := params.testBudget_le (s := l) hm
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1 (n := 1500)) ht)
    (by field_simp) (reduced_eq _ _ _)
  have hc : (10 : ℝ) ^ 22 ≤ P ^ 90 :=
    (by norm_num : (10 : ℝ) ^ 22 ≤ 128 ^ 90).trans (pow_le_pow_left₀ (by norm_num) o.large 90)
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  exact h.trans ((show 10 ^ 22 * l * P ^ (402 + 7) * (P ^ 1500 * t) ≤
    P ^ 90 * P * P ^ (402 + 7) * (P ^ 1500 * t) by gcongr).trans_eq (by ring))

theorem combined_budget (hp : 128 ≤ P) (ht : 1 ≤ t) (hk : 4100 ≤ k) :
    peelQuota P t + (peelQuota P t + interiorQuota P t) ≤ coreBudget k P t := by
  have hp1 : 1 ≤ P := by linarith
  have ht' := zero_lt_one.trans_le ht
  have hcap : (peelQuota P t : ℝ) ≤ 2 * P ^ 4200 * t := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ P ^ 2000 * t)).le.trans ?_
    have h1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1 (n := 4200)) ht
    have h2 : P ^ 2000 * t ≤ P ^ 4200 * t := by gcongr; norm_num
    linarith only [h1,h2]
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  calc
    _ ≤ 8 * P ^ 4200 * t := by linarith only [hcap,interior_budget hp ht]
    _ ≤ P * P ^ 4200 * t := by gcongr; linarith
    _ = P ^ 4201 * t := by ring
    _ ≤ _ := by gcongr; omega

theorem combined_error (hp : 128 ≤ P) (he : 0 < ε) :
    P ^ 2 * ε + (P ^ 2 * ε + 5 * ε) ≤ P ^ 3 * ε := by
  have h1 : 1 ≤ P ^ 2 := one_le_pow₀ (by linarith)
  have h2 := mul_le_mul_of_nonneg_right (by linarith : (7 : ℝ) ≤ P) (sq_nonneg P)
  convert mul_le_mul_of_nonneg_right (by linarith : P ^ 2 + (P ^ 2 + 5) ≤ P ^ 3) he.le
    using 1
  ring

open Classical in
theorem Context.cover_small (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 4100 ≤ k)
    (hc : reducedScale P (m / t ^ 2) ≤ 1) :
    LocalGoal G A B k P m s q t ε := by
  have hp := o.pos
  have hp1 := o.one
  have ht := c.scale.ht
  have hm := c.scale.hm
  have hq := c.scale.hq
  have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1 (n := 1500)) c.one
  rw [reduced_eq] at hc
  have hm' := (div_le_one (by positivity)).mp hc
  have hA : (A.card : ℝ) ≤ (P ^ 1500 * t) ^ 2 := c.scale.size.trans (by
    gcongr
    exact le_mul_of_one_le_left ht.le (one_le_pow₀ hp1))
  have p := c.sides.exists_cover o.large h hA o.error o.log o.log_error
  have hb : elementaryBudget P (P ^ 1500 * t) ≤ coreBudget k P t := by
    have hc : (10 : ℝ) ^ 31 ≤ P ^ 20 := (by norm_num : (10 : ℝ) ^ 31 ≤ 128 ^ 20).trans
      (pow_le_pow_left₀ (by norm_num) o.large 20)
    rw [← Nat.cast_le (α := ℝ)]
    refine le_trans ?_ (Nat.le_ceil _)
    refine (elementaryBudget_le o.large h).trans ?_
    calc
      _ ≤ P ^ 20 * P ^ 10 * (P ^ 1500 * t) := by gcongr
      _ = P ^ 1530 * t := by ring
      _ ≤ _ := by gcongr; omega
  refine Procedure.map (p.weaken ?_ (fun _ _ _ => id) hb
    (le_mul_of_one_le_left o.error.le (one_le_pow₀ hp1)))
    (accepted V) (fun _ _ _ ho => accepted_good (by positivity) (by positivity) ho)
  intro x hx hn
  exact (hx.1.2 hn).2.2.1.trans
    ((mul_le_of_le_one_left hm.le (c.scale.order.trans c.scale.hq1)).trans hm')

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
