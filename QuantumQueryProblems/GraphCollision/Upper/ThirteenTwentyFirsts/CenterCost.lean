import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CenterSample

set_option linter.style.header false

/-!
# Average-mark cost with transposed lists

Both the center count and the multiplicity of an original row are controlled
by the same sampling rate. The resulting cubic cost inequality is unchanged
up to one power of P, absorbed in the existing rectangle budget.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset

namespace Transpose

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {P d d' c r p q C : ℝ} {J L : ℕ}

private theorem rectangleCost_aux {n a : ℝ}
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hP : 1 ≤ P) (hd : 0 < d) (hq : 0 ≤ q)
    (hC : 0 < C) (hr : 0 < r) (hc : C ≤ c)
    (hc1 : d * C / c ≤ r) (hc2 : d ^ 2 * q * C ^ 3 / c ^ 3 ≤ r)
    (hp : p = rectangleRate P d J r c) (hn' : n ≤ 4 * P * p * a) :
    let T := 8 * P ^ 2 * (P ^ (J + 5) * (a * d / C))
    n * (2 * r) ≤ T ∧ n * (P * d) ≤ T ∧
      n ^ 2 * (P * d) ^ 2 * (2 * r) * (4 * P ^ 2 * p * a * r * q) ≤ T ^ 3 := by
  have hc0 : 0 < c := hC.trans_le hc
  have pp : 0 < p := by rw [hp]; unfold rectangleRate; positivity
  let U := P ^ (J + 5) * (a * d / C)
  let N := 4 * P * p * a
  have hN : 0 ≤ N := by unfold N; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hbase : N * (r * c / C) = 4 * P * U := by
    unfold N U
    rw [hp]
    unfold rectangleRate
    field_simp
  have hx : r ≤ r * c / C := (le_div_iff₀ hC).mpr (by gcongr)
  have hy : d ≤ r * c / C := (le_div_iff₀ hC).mpr ((div_le_iff₀ hc0).mp hc1)
  have hz : r ^ 2 * d ^ 2 * q ≤ (r * c / C) ^ 3 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hmix := (div_le_iff₀ (by positivity : 0 < c ^ 3)).mp hc2
    linarith only [mul_le_mul_of_nonneg_left hmix (sq_nonneg r)]
  have hP2 : P ≤ P ^ 2 := le_self_pow₀ hP (by norm_num)
  dsimp only
  change n * (2 * r) ≤ 8 * P ^ 2 * U ∧ n * (P * d) ≤ 8 * P ^ 2 * U ∧ _ ≤ (8 * P ^ 2 * U) ^ 3
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ N * (2 * (r * c / C)) := by gcongr
      _ = 2 * (N * (r * c / C)) := by ring
      _ = 8 * P * U := by rw [hbase]; ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ N * (P * (r * c / C)) := by gcongr
      _ = P * (N * (r * c / C)) := by ring
      _ = 4 * P ^ 2 * U := by rw [hbase]; ring
      _ ≤ _ := by gcongr; norm_num
  · calc
      _ ≤ N ^ 2 * (P * d) ^ 2 * (2 * r) * (4 * P ^ 2 * p * a * r * q) := by gcongr
      _ = 2 * P ^ 3 * N ^ 3 * (r ^ 2 * d ^ 2 * q) := by unfold N; ring
      _ ≤ 2 * P ^ 3 * N ^ 3 * (r * c / C) ^ 3 := by gcongr
      _ = 2 * P ^ 3 * (N * (r * c / C)) ^ 3 := by ring
      _ = 128 * P ^ 6 * U ^ 3 := by rw [hbase]; ring
      _ ≤ 512 * P ^ 6 * U ^ 3 := by gcongr; norm_num
      _ = _ := by ring

/-- The selected family satisfies the average-count test budget. -/
theorem family_fits (param : RowParams (Fintype.card V) P d C q J L)
    (fr : RectangleFrame G A B P d d') (hr : 1 ≤ r) (hc : C ≤ c)
    (cut : rectangleCut d C q c ≤ r)
    (old : ∀ u ∈ A, ((rectangleRows G A u c).card : ℝ) < 2 * r)
    (hp : p = rectangleRate P d J r c)
    {S : Finset V} (size : ((A ∩ S).card : ℝ) ≤ 4 * P * p * A.card)
    (mult : ∀ w ∈ A, ((rectangleRows G A w c ∩ S).card : ℝ) ≤ 4 * P * p * r) :
    (flip (rectangleFamily G A S c r)).Fits B A P q (rectangleBudget A P d C J) := by
  have hp1 : 1 ≤ P := by linarith [param.large]
  have hd := param.row_degree
  have hq := param.density
  have hC := param.scale
  have hc0 : 0 < c := by linarith
  have pp : 0 < p := by rw [hp]; unfold rectangleRate; positivity
  let F := rectangleFamily G A S c r
  have huA : ∀ u ∈ F.centers, u ∈ A :=
    fun _ hu => (mem_filter.mp (mem_inter.mp hu).1).1
  have hcount : (F.centers.card : ℝ) ≤ 4 * P * p * A.card :=
    le_trans (Nat.cast_le.mpr (card_le_card fun u hu =>
      mem_inter.mpr ⟨huA u hu, (mem_inter.mp hu).2⟩)) size
  obtain ⟨cut₁, cut₂⟩ := max_le_iff.mp cut
  obtain ⟨cx, cy, cz⟩ := rectangleCost_aux (Nat.cast_nonneg F.centers.card)
    (Nat.cast_nonneg A.card) hp1 (by linarith : 0 < d) hq
    (by linarith : 0 < C) (by linarith : 0 < r) hc cut₁ cut₂ hp hcount
  refine ⟨P * d, 2 * r, 4 * P ^ 2 * p * A.card * r * q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    cy, cx, cz⟩
  · exact one_le_mul_of_one_le_of_one_le hp1 hd
  · linarith
  · positivity
  · exact fun u hu => fr.nbrs u (huA u hu)
  · exact fun _ _ => filter_subset _ _
  · intro u hu
    simpa [flip,rectangleFamily] using fr.row u (huA u hu)
  · exact fun u hu => (old u (huA u hu)).le
  · intro x hx
    apply le_trans (mark_sum x mult)
    calc
      _ ≤ (P * A.card * q) * (4 * P * p * r) := by gcongr
      _ = _ := by ring

end Transpose

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
