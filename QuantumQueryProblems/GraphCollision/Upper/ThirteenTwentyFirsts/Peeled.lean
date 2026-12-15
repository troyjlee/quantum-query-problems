import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.PrunedCubic
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.PrunedQuadratic

set_option linter.style.header false

/-!
# Transferring rectangle bounds to the two estimators

Rectangle peeling runs at the enlarged time P^1500 t. Its improved scale
provides room for both the exceptional row test and the dyadic estimates.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {d D C θ m s q t P ε e : ℝ} {k L l : ℕ}

/-- Codegree parameter at the enlarged time. -/
def reducedScale (P C : ℝ) := C / P ^ 3000

theorem reduced_eq (m t P : ℝ) : reducedScale P (m / t ^ 2) = m / (P ^ 1500 * t) ^ 2 := by
  unfold reducedScale
  ring

theorem reduced_half (hp : 128 ≤ P) (hC : 0 < C) : 2 * reducedScale P C ≤ C := by
  have hp' : 1 ≤ P := by linarith
  have hp2 : 2 ≤ P ^ 3000 := (by linarith : (2 : ℝ) ≤ P).trans (le_self_pow₀ hp' (by decide))
  unfold reducedScale
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
  gcongr

theorem reduced_tail (hp : 128 ≤ P) (hd : 0 ≤ d) (hC : 0 < C) (s z : ℝ) :
    P ^ 3 * (d * reducedScale P C + d ^ 2 * s ^ 2 * reducedScale P C ^ 3 / z ^ 2) ≤
      (d * C + d ^ 2 * s ^ 2 * C ^ 3 / z ^ 2) / P ^ 2500 := by
  have hp' : 1 ≤ P := by linarith
  have he : reducedScale P C ^ 3 ≤ C ^ 3 / P ^ 3000 := by
    rw [reducedScale,div_pow,← pow_mul]
    gcongr; norm_num
  calc
    _ ≤ P ^ 3 * (d * reducedScale P C + d ^ 2 * s ^ 2 * (C ^ 3 / P ^ 3000) / z ^ 2) := by
      gcongr
    _ = (d * C + d ^ 2 * s ^ 2 * C ^ 3 / z ^ 2) / P ^ 2997 := by
      unfold reducedScale
      field_simp
    _ ≤ _ := by gcongr; norm_num

theorem Preliminary.reduced_energy (pre : Preliminary d D C s θ e)
    (hp : 128 ≤ P) (hd : 0 ≤ d) (hD : 0 ≤ D) (hC : 0 < C) (hs : 0 < s) (hθ : 0 < θ) :
    P ^ 6 * (d * D * reducedScale P C + d ^ 2 * reducedScale P C +
      Real.sqrt (d ^ 3 * D * s ^ 2 * reducedScale P C ^ 3)) ≤ (e ^ 2 / θ) / (s ^ 2 * P ^ 501) := by
  have hp' : 1 ≤ P := by linarith
  have he := pre.pos
  let U := e ^ 2 / (s ^ 2 * θ * P ^ 3000)
  have h1 : d * D * reducedScale P C ≤ U := by
    unfold reducedScale U
    field_simp
    linarith only [pre.energy_one]
  have h2 : d ^ 2 * reducedScale P C ≤ U := by
    unfold reducedScale U
    field_simp
    linarith only [pre.energy_two]
  have h3 : Real.sqrt (d ^ 3 * D * s ^ 2 * reducedScale P C ^ 3) ≤ U := by
    unfold reducedScale U
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,← pow_mul]
    calc
      _ ≤ d ^ 3 * D * s ^ 2 * (C ^ 3 / P ^ 6000) := by gcongr; norm_num
      _ ≤ _ := by field_simp; linarith only [pre.energy_three]
  have h4 := mul_le_mul_of_nonneg_right (by linarith only [hp] : 3 ≤ P)
    (by unfold U; positivity : 0 ≤ U)
  calc
    _ ≤ P ^ 6 * (P * U) := mul_le_mul_of_nonneg_left
      (by linarith only [h1,h2,h3,h4]) (by positivity)
    _ = (e ^ 2 / θ) / (s ^ 2 * P ^ 2993) := by unfold U; field_simp
    _ ≤ _ := by gcongr; norm_num

/-- The remaining graph has quantitative bounds at every threshold above C. -/
def Peeled (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (d D C s P : ℝ) :=
  ∀ u ∈ A,
    (∑ v ∈ A, rowCodegree G u v ^ 2 ≤ P ^ 6 * (d * D * reducedScale P C +
      d ^ 2 * reducedScale P C + Real.sqrt (d ^ 3 * D * s ^ 2 * reducedScale P C ^ 3))) ∧
    ∀ z : ℝ, 2 * reducedScale P C ≤ z →
      ∑ v ∈ A with z ≤ rowCodegree G u v, rowCodegree G u v ≤
        P ^ 3 * (d * reducedScale P C + d ^ 2 * s ^ 2 * reducedScale P C ^ 3 / z ^ 2)

theorem Peeled.mono {H : SimpleGraph V} [DecidableRel H.Adj]
    (h : Peeled G A d D C s P) (sub : H ≤ G) : Peeled H A d D C s P := by
  intro u hu
  obtain ⟨hen,ht⟩ := h u hu
  constructor
  · exact le_trans (sum_le_sum fun v _ => pow_le_pow_left₀
      (Nat.cast_nonneg _) (Model.codegree_mono sub u v) _) hen
  · intro z hz
    refine le_trans ?_ (ht z hz)
    rw [sum_filter,sum_filter]
    refine sum_le_sum fun v _ => ?_
    have le := Model.codegree_mono sub u v
    split_ifs with h1 h2
    · exact le
    · exact (h2 (h1.trans le)).elim
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem Peeled.pruned (h : Peeled G A d D C s P)
    (pre : Preliminary d D C s θ e) (hp : 128 ≤ P)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hC : 0 < C) (hs : 0 < s) (hθ : 0 < θ) :
    Pruned G A P d C s θ e := by
  refine ⟨fun i hi => (h i hi).1.trans (pre.reduced_energy hp hd hD hC hs hθ),?_⟩
  exact fun i hi z hz => ((h i hi).2 z ((reduced_half hp hC).trans hz)).trans
    (reduced_tail hp hd hC s z)

theorem Peeled.column_bound (h : Peeled G B (m / B.card) (m / A.card) (m / t ^ 2) s P)
    (hc : Cubic (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e
      (cubicTolerance A.card B.card m s t))
    (hp : 128 ≤ P) (ht : 0 < t) (hm : 0 < m) (he : 0 < e) (hθ : 0 < A.card * s / t) :
    ColumnBound G A B m s t P e := by
  have hp' : 1 ≤ P := by linarith
  have hC : 0 < m / t ^ 2 := by positivity
  let z := boundary A.card B.card m s t e
  have hz : m / t ^ 2 ≤ z := split_ge hc hθ he
  intro u hu
  unfold large
  rw [← sum_filter]
  refine ((h u hu).2 z ((reduced_half hp hC).trans hz)).trans
    ((reduced_tail hp (by positivity) hC s z).trans ?_)
  exact (div_le_self (by positivity) (one_le_pow₀ hp')).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp'))

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
