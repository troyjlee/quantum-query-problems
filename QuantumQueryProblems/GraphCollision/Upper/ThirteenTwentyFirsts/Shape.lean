import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Local

set_option linter.style.header false

/-!
# Changing the rectangular scale in recursive calls

Writing the monomial as X³(XY)⁵ before taking the twenty-first root
makes the scaling independent of the orientation or which side shrank.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset

variable {V : Type} {A B S T : Finset V}
variable {X Y P t x y U W m : ℝ}

structure Shape (X Y t : ℝ) : Prop where
  small : 1 ≤ Y
  order : Y ≤ X
  one : 1 ≤ t
  size : X ≤ t ^ 2
  power : X ^ 8 * Y ^ 5 ≤ t ^ 21

theorem Shape.caps (s : Shape X Y t) (sizes : FitsSides A B X Y)
    (ha : 0 < (A.card : ℝ)) (hb : 0 < (B.card : ℝ)) (ho : U ≤ W)
    (hu : t ^ 2 < U) (hm : t ^ 2 < m) :
    ∃ r q, Scale A.card B.card m r q t ∧ r ^ 2 * m = min U m ∧ q * m = min W m := by
  have ht := zero_lt_one.trans_le s.one
  have hm' : 0 < m := lt_trans (by positivity) hm
  have hu' : 0 < min U m := lt_trans (by positivity) (lt_min hu hm)
  have hw' := hu'.trans_le (min_le_min_right m ho)
  let r := Real.sqrt (min U m / m)
  let q := min W m / m
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := by unfold q; positivity
  have h1 : r ^ 2 * m = min U m := by
    unfold r
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hm'.ne']
  have h2 : q * m = min W m := div_mul_cancel₀ _ hm'.ne'
  refine ⟨r,q,scale_of_sizes ha hb hm' hr hq ht ?_ ?_ ?_
    (zero_lt_one.trans_le s.small) s.order s.size sizes s.power,h1,h2⟩
  · apply le_of_mul_le_mul_right _ hm'
    rw [h1,h2]
    exact min_le_min_right _ ho
  · exact (div_le_one hm').mpr (min_le_right _ _)
  · rw [h1]
    exact le_min hu.le hm.le

theorem Shape.child (s : Shape X Y t) (hp : 1 ≤ P) (hxy : y ≤ x) (hx : x ≤ X)
    (hy : t < y) (hprod : x * y ≤ X * Y / P ^ 400) : Shape x y (t / P ^ 50) := by
  have hp' := zero_lt_one.trans_le hp
  have ht := zero_lt_one.trans_le s.one
  have hty := ht.trans hy
  have htx := hty.trans_le hxy
  have hY := zero_lt_one.trans_le s.small
  have hX := hY.trans_le s.order
  have power : x ^ 8 * y ^ 5 ≤ (t / P ^ 50) ^ 21 := by
    calc
      _ = x ^ 3 * (x * y) ^ 5 := by ring
      _ ≤ X ^ 3 * (X * Y / P ^ 400) ^ 5 := by gcongr
      _ = X ^ 8 * Y ^ 5 / P ^ 2000 := by ring
      _ ≤ t ^ 21 / P ^ 1050 := by have := s.power; gcongr; norm_num
      _ = _ := by ring
  have hb : t / P ^ 50 < y :=
    lt_of_le_of_lt (div_le_self ht.le (one_le_pow₀ hp)) hy
  have hsize : x ≤ (t / P ^ 50) ^ 2 := by
    by_contra! h
    have hlow : (t / P ^ 50) ^ 21 < x ^ 8 * y ^ 5 := by
      calc
        _ = ((t / P ^ 50) ^ 2) ^ 8 * (t / P ^ 50) ^ 5 := by ring
        _ < _ := by gcongr
    exact (not_lt_of_ge power) hlow
  have h1 : 1 ≤ t / P ^ 50 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow]
    exact s.one.trans (hy.le.trans (hxy.trans hsize))
  exact ⟨s.one.trans hy.le,hxy,h1,hsize,power⟩

theorem Shape.shrink (s : Shape X Y t) (h : FitsSides A B X Y) (hp : 1 ≤ P)
    (hs : S ⊆ A) (ht : T ⊆ B)
    (hprod : (S.card : ℝ) * T.card ≤ A.card * (B.card : ℝ) / P ^ 400)
    (hS : t < S.card) (hT : t < T.card) :
    ∃ x y, Shape x y (t / P ^ 50) ∧ FitsSides S T x y := by
  have hA := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  have hB := Nat.cast_le (α := ℝ) |>.mpr (card_le_card ht)
  have hAB : (A.card : ℝ) * B.card ≤ X * Y := by
    have hy := zero_le_one.trans s.small
    have hx := hy.trans s.order
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · gcongr
    · rw [mul_comm]
      gcongr
  have prod := hprod.trans (div_le_div_of_nonneg_right hAB (by positivity))
  have hAX : (A.card : ℝ) ≤ X := h.elim And.left fun k => k.1.trans s.order
  have hBX : (B.card : ℝ) ≤ X := h.elim (fun k => k.2.trans s.order) And.right
  rcases le_total (T.card : ℝ) S.card with hle | hle
  · exact ⟨S.card,T.card,s.child hp hle (hA.trans hAX) hT prod,Or.inl ⟨le_rfl,le_rfl⟩⟩
  · rw [mul_comm (S.card : ℝ)] at prod
    exact ⟨T.card,S.card,s.child hp hle (hB.trans hBX) hS prod,Or.inr ⟨le_rfl,le_rfl⟩⟩

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
