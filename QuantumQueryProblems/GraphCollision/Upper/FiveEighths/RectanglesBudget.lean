import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesIncidence

/-!
# Budget of the families used in rectangle deletion

Each family is described with a total mark bound. The cost inequalities
use the actual number of selected centers, so no dummy labels are required
in their statement.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B : Finset V} {d d' P C q c r p T : ℝ} {J L : ℕ}

/-- Cost parameters for one family, with M bounding the total number of
marked column occurrences. T is a squared query budget up to logarithms. -/
structure RectangleFamily.Budget (F : RectangleFamily V) (A B : Finset V)
    (P q T R D M : ℝ) : Prop where
  one_le_rows : 1 ≤ R
  one_le_cols : 1 ≤ D
  marks_nonneg : 0 ≤ M
  rows_sub : ∀ u ∈ F.centers, F.rows u ⊆ A
  cols_sub : ∀ u ∈ F.centers, F.cols u ⊆ B
  rows_card : ∀ u ∈ F.centers, ((F.rows u).card : ℝ) ≤ R
  cols_card : ∀ u ∈ F.centers, ((F.cols u).card : ℝ) ≤ D
  marks_sum : ∀ x : V → Bool, ((B ∩ marked x).card : ℝ) ≤ P * B.card * q →
      ∑ u ∈ F.centers, ((F.cols u ∩ marked x).card : ℝ) ≤ M
  rows_cost : F.centers.card * R ≤ T
  cols_cost : F.centers.card * D ≤ T
  mixed_cost : (F.centers.card : ℝ) ^ 2 * R ^ 2 * D * M ≤ T ^ 3

def RectangleFamily.Fits (F : RectangleFamily V) (A B : Finset V) (P q T : ℝ) : Prop :=
  ∃ R D M : ℝ, F.Budget A B P q T R D M

/-- Initial parameters. L bounds the binary lengths of both sizes and codegrees. -/
structure RectangleParams (A B : Finset V) (P d d' C q : ℝ) (J L : ℕ) : Prop where
  large : 8 ≤ P
  logarithm : (L : ℝ) ≤ P
  levels : (Fintype.card V : ℝ) < 2 ^ L
  events : (B.card : ℝ) + 1 + A.card * B.card < Real.exp P
  row_degree : 1 ≤ d
  col_degree : 1 ≤ d'
  density : 0 ≤ q
  scale : 1 ≤ C
  mass : (A.card : ℝ) * d = B.card * d'

/-- Squared cost up to logarithmic factors, in terms of m/C = t². -/
def rectangleBudget (A : Finset V) (P d C : ℝ) (J : ℕ) : ℝ :=
  8 * P ^ 2 * (P ^ (J + 5) * (A.card * d / C))

/-- The rate before capping at one. -/
def rectangleRate (P d : ℝ) (J : ℕ) (r c : ℝ) : ℝ :=
  P ^ (J + 5) * d / (r * c)

theorem RectangleParams.rate_large (param : RectangleParams A B P d d' C q J L)
    (fr : RectangleFrame G A B P d d') (hr : 0 < r) (hc : 0 < c)
    {u : V} (hu : u ∈ A) (hu' : r ≤ ((rectangleRows G A u c).card : ℝ)) :
    1 ≤ rectangleRate P d J r c * A.card ∧ 1 ≤ rectangleRate P d J r c * d' := by
  have hp : 1 ≤ P := by linarith [param.large]
  have hd : 0 < d := by linarith [param.row_degree]
  have hd' : 0 < d' := by linarith [param.col_degree]
  have hmass := (mul_le_mul_of_nonneg_right hu' hc.le).trans (rectangleRows_mass G A u c)
  have hpower : P ^ 2 ≤ P ^ (J + 5) := pow_le_pow_right₀ hp (by omega)
  have hrc : 0 < r * c := by positivity
  unfold rectangleRate
  constructor
  · rw [div_mul_eq_mul_div, one_le_div hrc]
    apply le_trans hmass
    calc
      _ ≤ ∑ _ ∈ A, P * d := sum_le_sum fun v _ =>
        (rowCodegree_le_degree u v).trans (fr.row u hu)
      _ = P * d * A.card := by simp [mul_comm]
      _ ≤ _ := by gcongr; exact le_self_pow₀ hp (by omega)
  · rw [div_mul_eq_mul_div, one_le_div hrc]
    calc
      _ ≤ (P * d) * (P * d') := hmass.trans (fr.twoStep (by positivity) hu)
      _ = P ^ 2 * d * d' := by ring
      _ ≤ _ := by gcongr

private theorem rectangleCost_aux {n a : ℝ}
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hP : 1 ≤ P) (hd : 0 < d) (hq : 0 ≤ q)
    (hC : 0 < C) (hr : 0 < r) (hc : C ≤ c)
    (hc1 : d * C / c ≤ r) (hc2 : d ^ 2 * q * C ^ 3 / c ^ 3 ≤ r)
    (hp : p = rectangleRate P d J r c) (hn' : n ≤ 4 * P * p * a) :
    let T := 8 * P ^ 2 * (P ^ (J + 5) * (a * d / C))
    n * (2 * r) ≤ T ∧ n * (P * d) ≤ T ∧
      n ^ 2 * (2 * r) ^ 2 * (P * d) * (4 * P ^ 2 * p * a * d * q) ≤ T ^ 3 := by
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
  have hP5 : P ^ 5 ≤ P ^ 6 := pow_le_pow_right₀ hP (by norm_num)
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
      _ ≤ N ^ 2 * (2 * r) ^ 2 * (P * d) * (4 * P ^ 2 * p * a * d * q) := by gcongr
      _ = 4 * P ^ 2 * N ^ 3 * (r ^ 2 * d ^ 2 * q) := by unfold N; ring
      _ ≤ 4 * P ^ 2 * N ^ 3 * (r * c / C) ^ 3 := by gcongr
      _ = 4 * P ^ 2 * (N * (r * c / C)) ^ 3 := by ring
      _ = 256 * P ^ 5 * U ^ 3 := by rw [hbase]; ring
      _ ≤ 512 * P ^ 6 * U ^ 3 := by gcongr; norm_num
      _ = _ := by ring

/-- The selected family satisfies the average-count test budget. -/
theorem RectangleParams.family_fits (param : RectangleParams A B P d d' C q J L)
    (fr : RectangleFrame G A B P d d') (hr : 1 ≤ r) (hc : C ≤ c)
    (cut : rectangleCut d C q c ≤ r)
    (old : ∀ u ∈ A, ((rectangleRows G A u c).card : ℝ) < 2 * r)
    (hp : p = rectangleRate P d J r c)
    {S : Finset V} (size : ((A ∩ S).card : ℝ) ≤ 4 * P * p * A.card)
    (mult : ∀ w ∈ B, ((A ∩ G.neighborFinset w ∩ S).card : ℝ) ≤ 4 * P * p * d') :
    (rectangleFamily G A S c r).Fits A B P q (rectangleBudget A P d C J) := by
  have hp1 : 1 ≤ P := by linarith [param.large]
  have hd := param.row_degree
  have hd' := param.col_degree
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
  refine ⟨2 * r, P * d, 4 * P ^ 2 * p * A.card * d * q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cx, cy, cz⟩
  · linarith
  · exact one_le_mul_of_one_le_of_one_le hp1 hd
  · positivity
  · exact fun _ _ => filter_subset _ _
  · exact fun u hu => fr.nbrs u (huA u hu)
  · exact fun u hu => (old u (huA u hu)).le
  · intro u hu
    simpa [rectangleFamily] using fr.row u (huA u hu)
  · intro x hx
    apply le_trans (rectangle_mark_sum_le fr x mult)
    calc
      _ ≤ (P * B.card * q) * (4 * P * p * d') := by gcongr
      _ = 4 * P ^ 2 * p * (B.card * d') * q := by ring
      _ = _ := by rw [← param.mass]; ring

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
