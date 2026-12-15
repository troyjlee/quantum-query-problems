import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Peeled

set_option linter.style.header false

/-!
# Counting row occurrences in selected rectangles

The sampled centers must hit every edge with many candidate centers. At
the same time we control the number of lists in which any one row occurs.
This lets the average-mark test use the smaller of the two densities.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset

namespace Transpose

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {P d d' c r p q C : ℝ} {J L : ℕ}

/-- A transposed test uses the row sampling rate and row multiplicity only.
No equality between the row and column mass bounds is needed. -/
structure RowParams (n : ℕ) (P d C q : ℝ) (J L : ℕ) : Prop where
  large : 8 ≤ P
  logarithm : (L : ℝ) ≤ P
  levels : (n : ℝ) < 2 ^ L
  row_degree : 1 ≤ d
  density : 0 ≤ q
  scale : 1 ≤ C

def flip (F : RectangleFamily V) : RectangleFamily V := ⟨F.centers,F.cols,F.rows⟩

theorem rate_large (param : RowParams (Fintype.card V) P d C q J L)
    (fr : RectangleFrame G A B P d d') (hr : 0 < r) (hc : 0 < c)
    {u : V} (hu : u ∈ A) (hu' : r ≤ ((rectangleRows G A u c).card : ℝ)) :
    1 ≤ rectangleRate P d J r c * r := by
  have hp : 1 ≤ P := by linarith [param.large]
  have hd := param.row_degree
  have hne : 0 < (rectangleRows G A u c).card := by exact_mod_cast hr.trans_le hu'
  obtain ⟨v,hv⟩ := card_pos.mp hne
  have h := (mem_filter.mp hv).2.trans ((rowCodegree_le_degree _ _).trans (fr.row u hu))
  rw [rectangleRate,div_mul_eq_mul_div,one_le_div (by positivity)]
  calc
    _ ≤ r * (P * d) := by gcongr
    _ ≤ r * (P ^ (J + 5) * d) := by gcongr; exact le_self_pow₀ hp (by omega)
    _ = _ := by ring

theorem sample (G : SimpleGraph V) [DecidableRel G.Adj]
    (old : ∀ u ∈ A, ((rectangleRows G A u c).card : ℝ) < 2 * r)
    (hr : 0 < r) (hp : 0 < p) (hP : 8 ≤ P) (hpA : 1 ≤ p * A.card) (hpR : 1 ≤ p * r)
    (events : (A.card : ℝ) + 1 + A.card * B.card < Real.exp P) :
    ∃ S : Finset V,
      ((A ∩ S).card : ℝ) ≤ 4 * P * p * A.card ∧
      (∀ w ∈ A, ((rectangleRows G A w c ∩ S).card : ℝ) ≤ 4 * P * p * r) ∧
      (∀ e ∈ A ×ˢ B, 2 * P / p ≤ ((centersFor G A c r e).card : ℝ) →
        (centersFor G A c r e ∩ S).Nonempty) := by
  have hP0 : 0 < P := by linarith
  by_cases hp1 : 1 ≤ p
  · refine ⟨univ,?_,?_,?_⟩
    · rw [inter_univ]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by nlinarith)
    · intro w hw
      rw [inter_univ]
      exact (old w hw).le.trans (mul_le_mul_of_nonneg_right (by nlinarith) hr.le)
    · intro e _ he
      rw [inter_univ,card_pos.symm]
      exact_mod_cast lt_of_lt_of_le (show 0 < 2 * P / p by positivity) he
  let I := insert (none : Option V) (A.image some)
  let U : Option V → Finset V
    | none => A
    | some w => rectangleRows G A w c
  have bound : (I.card : ℝ) + (A ×ˢ B).card < Real.exp P := by
    apply lt_of_le_of_lt _ events
    have hI : I.card ≤ A.card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    rw [card_product]
    exact_mod_cast Nat.add_le_add_right hI (A.card * B.card)
  obtain ⟨S,hU,hW⟩ := exists_balancedCenters I U (A ×ˢ B) (centersFor G A c r)
    hp.le (le_of_not_ge hp1) bound
  refine ⟨S,?_,?_,?_⟩
  · have hs := hU none (by simp [I])
    change ((A ∩ S).card : ℝ) ≤ 2 * (p * A.card + P) at hs
    nlinarith [mul_le_mul_of_nonneg_left hpA hP0.le,
      mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ p * A.card)]
  · intro w hw
    have hs := hU (some w) (by simp [I,hw])
    change ((rectangleRows G A w c ∩ S).card : ℝ) ≤
      2 * (p * (rectangleRows G A w c).card + P) at hs
    nlinarith only [hs,mul_le_mul_of_nonneg_left (old w hw).le hp.le,
      mul_le_mul_of_nonneg_left hpR hP0.le,mul_le_mul_of_nonneg_right hP
        (by positivity : 0 ≤ p * r)]
  · intro e he hw
    apply hW e he
    rw [mul_comm p]
    exact (div_le_iff₀ hp).mp hw

theorem mark_sum (x : V → Bool) {S : Finset V} {M : ℝ}
    (mult : ∀ w ∈ A, ((rectangleRows G A w c ∩ S).card : ℝ) ≤ M) :
    ∑ u ∈ (rectangleFamily G A S c r).centers, ((rectangleRows G A u c ∩ marked x).card : ℝ) ≤
      ((A ∩ marked x).card : ℝ) * M := by
  let F := rectangleFamily G A S c r
  have hx (u : V) (_ : u ∈ F.centers) :
      ((rectangleRows G A u c ∩ marked x).card : ℝ) =
      ∑ w ∈ A ∩ marked x, if c ≤ rowCodegree G u w then (1 : ℝ) else 0 := by
    rw [sum_boole]
    congr 2
    ext w
    simp only [rectangleRows,mem_filter,mem_inter]
    tauto
  rw [sum_congr rfl hx,sum_comm]
  apply le_trans _ (show ∑ _ ∈ A ∩ marked x, M ≤ ((A ∩ marked x).card : ℝ) * M by simp)
  refine sum_le_sum fun w hw => le_trans ?_ (mult w (mem_inter.mp hw).1)
  rw [sum_boole]
  refine Nat.cast_le.mpr (card_le_card fun u hu => ?_)
  obtain ⟨hu',huw⟩ := mem_filter.mp hu
  obtain ⟨huA,huS⟩ := mem_inter.mp hu'
  rw [Variance.codegree_symm G u w] at huw
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp huA).1,huw⟩,huS⟩

end Transpose

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
