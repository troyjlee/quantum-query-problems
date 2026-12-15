import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.FitBudget

set_option linter.style.header false

/-!
# Operational quadratic branch after rectangle pruning

The known comparison of the two tolerances determines whether the high
columns are tested immediately or returned as a second child.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {P s m q t e ε : ℝ} {k L l : ℕ}

open Classical in
theorem Context.pruned_quadratic (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 4100 ≤ k)
    (pre : Preliminary (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e)
    (et : e ≤ tolerance A.card B.card m s q t)
    (pr : Pruned G A P (m / A.card) (m / t ^ 2) s (A.card * s / t) e) :
    Procedure (interiorQuota P t) (5 * ε) (LocalInput G A B k P m s q t)
      (Narrow G A B P (s ^ 2 * m) (q * m)) := by
  have hε := o.error
  have hp := o.pos
  have hp1 := o.one
  have hm := c.scale.hm
  have hs := c.scale.hs
  have hq := c.scale.hq
  have ht := c.scale.ht
  have ha := c.scale.ha
  have hb := c.scale.hb
  have he := pre.pos
  let test := readHigh A.card B.card m s q t
  let τ := cutoff B.card m s P
  have hτ : 0 < τ := by unfold τ cutoff; positivity
  have hθ : 1 ≤ A.card * s / t := by
    have h1 : 1 ≤ 4 * P ^ 120 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp1)
    exact (h1.trans c.sample).trans
      (div_le_div_of_nonneg_left (by positivity) ht (sampleTime_le k hp1 ht))
  have first := c.first o hk pre pr
  rw [interiorQuota,show 5 * ε = ε + ε + (ε + ε + ε) by ring]
  refine first.bind (by positivity) ?_
  rintro ⟨Y,S⟩
  let H := isolate G Y
  have sub : H ≤ G := fun _ _ e => e.1
  by_cases good : Y ⊆ A ∧ (Y.card : ℝ) ≤ A.card / P ^ 500
  swap
  · refine Procedure.ret none ?_ (by positivity)
    intro x hx
    change HasCollision G x
    by_contra hn
    exact good ⟨(hx.2 hn).1,(hx.2 hn).2.1⟩
  let B₀ := lowSet H S B τ
  let F := isolate H (B \ B₀)
  let J := if test then (⊥ : SimpleGraph V) else isolate H B₀
  have subF : F ≤ G := fun _ _ e => sub e.1
  have subJ : J ≤ G := by unfold J; split <;> first | exact bot_le | exact fun _ _ e => sub e.1
  let pre' := fun x => LocalInput G A B k P m s q t x ∧
    (¬HasCollision G x → PreviewGood G A B m s t P e x (Y, S))
  have test' := highTest H G sub A B S test (by positivity : 0 ≤ A.card * (P * s ^ 2))
    (by positivity) hτ (zero_le_one.trans hθ)
    (by unfold fitError errorCap; positivity : 0 ≤ fitError A.card s P e)
    (by positivity : 0 < 1 / (A.card * s / t))
    ((one_div_le_one_div_of_le zero_lt_one hθ).trans (by norm_num))
    (c.mono sub).degrees.col o.amp
  have run := test'.weaken (pre' := pre')
    (fun _ hx => ⟨hx.1.2.1,fun hn =>
      ⟨c.count_cap hp1 hx.1 hn sub,(hx.2 hn).2.2.2.2.2⟩⟩)
    (fun _ _ _ => id) (c.scale.fit_budget o c.one c.cols he et)
    (show (1 / 2 : ℝ) ^ l ≤ ε + ε + ε by linarith only [o.amp_small,hε])
  refine run.map (fun hit => if hit then none else some (Y,∅,F,J)) ?_
  intro x hx hit ok
  split
  next hy =>
    change HasCollision G x
    by_contra hn
    exact Bool.false_ne_true ((ok.1 hn).symm.trans hy)
  next hy =>
    refine ⟨good.1,good.2.trans (by gcongr; norm_num),empty_subset _,?_,subF,subJ,?_,?_⟩
    · simp only [card_empty, Nat.cast_zero]
      positivity
    · intro hn
      have pred := (hx.2 hn).2.2.2.2.2
      have vol := (hx.1.1.2 hn).2.2
      refine ⟨?_,(volume_mono subF B x).trans vol.2,
        (volume_mono subJ A x).trans vol.1,?_⟩
      · rw [volume_eq]
        exact pred.low.trans (c.scale.fit_low o.large he et c.high)
      · unfold J
        split
        · rw [bottom_volume]; positivity
        next no =>
          rw [volume_eq]
          exact pred.high.trans (c.scale.fit_high o.large he et no)
    · intro hc
      rcases c.sides.keep_collision hx.1.1.1 Y B₀ (filter_subset _ _) hc with hi | hF | hj
      · exact .inl hi
      · exact .inr (.inr (.inl hF))
      · have hnot : ¬test = true := fun h => hy (ok.2 h hj)
        exact .inr (.inr (.inr (by simp only [J,ite_eq_right hnot]; exact hj.hasCollision)))

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
