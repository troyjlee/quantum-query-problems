import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceLocal
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesBounds
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Split

set_option linter.style.header false

/-!
# Summing the column-pair variance across rows

Each pair of columns contributes once per common neighbor. The chosen
share cancels the second term of the tail bound in the graph-wide sum.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {P θ M H A₀ B₀ h L d D C s e : ℝ}

/-- The existing rectangle reduction gives the required column tail. -/
theorem tail_of_rectangles {ℓ : ℕ} (caps : RectangleCaps G B D C (s ^ 2) ℓ)
    (hd : 0 ≤ D) (hC : 0 < C) (hP : 8 ≤ P) (hLP : (ℓ : ℝ) ≤ P)
    (hL : (Fintype.card V : ℝ) < C * 2 ^ ℓ) (hh : 2 * C ≤ L) :
    Tail B (rowCodegree G) L (P ^ 3) (D * C) (D ^ 2 * s ^ 2 * C ^ 3) := by
  intro u hu
  simpa only [sum_filter, large] using caps.tail hd hC (sq_nonneg _) hP hLP hL hu hh

theorem sum_neighbor_pair (bip : Sides G A B) (f : V → V → ℝ) :
    (∑ i ∈ A, ∑ u ∈ G.neighborFinset i, ∑ v ∈ G.neighborFinset i, f u v) =
      ∑ u ∈ B, ∑ v ∈ B, rowCodegree G u v * f u v := by
  have aux (i : V) (hi : i ∈ A) (g : V → ℝ) :
      ∑ u ∈ G.neighborFinset i, g u = ∑ u ∈ B, if G.Adj u i then g u else 0 := by
    rw [← sum_filter]
    have h : B.filter (fun u => G.Adj u i) = G.neighborFinset i := by
      ext u
      simp only [mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun e => e.2.symm, fun e => ⟨bip.row hi e,e.symm⟩⟩
    rw [h]
  calc
    _ = ∑ i ∈ A, ∑ u ∈ B, ∑ v ∈ B, if G.Adj u i ∧ G.Adj v i then f u v else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [aux i hi]
      refine sum_congr rfl fun u _ => ?_
      rw [aux i hi]
      by_cases he : G.Adj u i <;> simp [he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h : A.filter (fun i => G.Adj u i ∧ G.Adj v i) = commonNeighbors G u v := by
        ext i
        simp only [mem_filter, commonNeighbors, mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun e => e.2,fun e => ⟨bip.col hu e.1,e⟩⟩
      rw [h]

omit [DecidableEq V] in
theorem sum_local_error (bip : Sides G A B)
    (degree : ∀ u ∈ B, (G.degree u : ℝ) ≤ D) (y : V → ℝ) :
    (∑ i ∈ A, ∑ u ∈ G.neighborFinset i, y u ^ 2) ≤ D * ∑ u ∈ B, y u ^ 2 := by
  classical
  have h := sum_neighbor_pair bip (fun u v => if u = v then y u ^ 2 else 0)
  simp only [mul_ite,mul_zero,sum_ite_eq] at h
  have hh (S : Finset V) (f : V → ℝ) :
      (∑ u ∈ S, if u ∈ S then f u else 0) = ∑ u ∈ S, f u :=
    sum_congr rfl fun _ hu => ite_eq_left hu
  simp only [hh] at h
  rw [h,mul_sum]
  exact sum_le_sum fun u hu =>
    mul_le_mul_of_nonneg_right ((rowCodegree_le_degree _ _).trans (degree u hu)) (sq_nonneg _)

theorem sum_pairs (bip : Sides G A B) (t : Tail B (rowCodegree G) L P A₀ B₀) (y : V → ℝ) :
    (∑ i ∈ A, pairs (G.neighborFinset i) (rowCodegree G) L y) ≤
      P * (A₀ + B₀ / L ^ 2) * ∑ u ∈ B, y u ^ 2 := by
  unfold pairs
  rw [sum_neighbor_pair bip (fun u v => if L ≤ rowCodegree G u v then y u ^ 2 else 0),mul_sum]
  refine sum_le_sum fun u hu => le_trans ?_ (mul_le_mul_of_nonneg_right (t u hu) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  unfold large
  split <;> simp

theorem sum_globalPart (bip : Sides G A B) (t : Tail B (rowCodegree G) L P A₀ B₀)
    (ha : 0 < A₀) (hb : 0 < B₀) (θ : ℝ) (y : V → ℝ) :
    (∑ i ∈ A, globalPart (G.neighborFinset i) (rowCodegree G) θ A₀ B₀ L y) ≤
      P * (θ ^ 2 * A₀) * ∑ u ∈ B, y u ^ 2 := by
  unfold globalPart
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_pairs bip t y)
    (mul_nonneg (sq_nonneg θ) (share_nonneg ha hb))) ?_
  conv_rhs => rw [← share_mul (L := L) ha hb]
  exact le_of_eq (by ring)

theorem global_error {R : ℝ} (bip : Sides G A B) (hc : Cubic d D C s θ e h)
    (t : Tail B (rowCodegree G) L P (D * C) (D ^ 2 * s ^ 2 * C ^ 3))
    (hD : 0 < D) (hC : 0 < C) (hs : 0 < s) (hp : 0 ≤ P) (hr : 0 ≤ R)
    {y : V → ℝ} (he : ∑ u ∈ B, y u ^ 2 ≤ R * e) :
    (∑ i ∈ A, globalPart (G.neighborFinset i) (rowCodegree G) θ (D * C)
      (D ^ 2 * s ^ 2 * C ^ 3) L y) ≤ P * R * h ^ 2 := by
  refine le_trans (sum_globalPart bip t (by positivity) (by positivity) θ y) ?_
  calc
    _ ≤ P * (θ ^ 2 * (D * C)) * (R * e) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = P * R * (θ ^ 2 * (D * C) * e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc.ae (by positivity)

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
