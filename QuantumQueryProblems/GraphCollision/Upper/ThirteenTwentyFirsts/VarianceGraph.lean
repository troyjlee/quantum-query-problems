import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceBernoulli
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceGlobal
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CubicFit

set_option linter.style.header false

/-!
# The truncated quadratic estimator on a graph

The earlier graph and residuals stay fixed throughout the two estimates.
Monotonicity of the marked rows and the edges allows the second estimate
to use exactly the same error bounds after the final row deletions.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]

def entry (G : SimpleGraph V) [DecidableRel G.Adj] (j u : V) : ℝ :=
  if G.Adj u j then 1 else 0

def overlap (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (u v : V) : ℝ :=
  ∑ j ∈ J, entry G j u * entry G j v

omit [Fintype V] [DecidableEq V] in
theorem entry_nonneg (u v : V) : 0 ≤ entry G u v := by
  unfold entry
  split <;> norm_num

theorem count_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (u : V) :
    prediction G J u = ∑ j ∈ J, entry G j u := by
  unfold entry prediction nbrCount
  rw [sum_boole]
  have he : J.filter (G.Adj u) = G.neighborFinset u ∩ J := by
    ext j
    simp [and_comm]
  rw [he]

theorem count_mono {J J₀ : Finset V} (h : G ≤ G₀) (hj : J ⊆ J₀) (u : V) :
    prediction G J u ≤ prediction G₀ J₀ u :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter (rect_neighbors_mono h u) hj))

theorem codegree_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    rowCodegree G u v = rowCodegree G v u := by
  simp only [rowCodegree,commonNeighbors,inter_comm]

theorem codegree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    rowCodegree G i j = ∑ u ∈ G.neighborFinset i, entry G j u := by
  rw [show rowCodegree G i j = prediction G (G.neighborFinset i) j by
    rw [codegree_symm]; rfl, count_eq_sum]
  exact sum_congr rfl fun u _ => by simp [entry,G.adj_comm]

omit [Fintype V] [DecidableEq V] in
theorem overlap_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (u v : V) :
    0 ≤ overlap G J u v :=
  sum_nonneg fun _ _ => mul_nonneg (entry_nonneg _ _) (entry_nonneg _ _)

omit [Fintype V] [DecidableEq V] in
theorem overlap_symm (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (u v : V) :
    overlap G J u v = overlap G J v u :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem overlap_count (J : Finset V) (u v : V) :
    overlap G J u v ≤ prediction G J u := by
  rw [count_eq_sum]
  refine sum_le_sum fun j _ => mul_le_of_le_one_right (entry_nonneg _ _) ?_
  unfold entry
  split <;> norm_num

theorem overlap_codegree (sub : G ≤ G₀) (J : Finset V) (u v : V) :
    overlap G J u v ≤ rowCodegree G₀ u v := by
  have he : overlap G J u v = ((J.filter (fun j => G.Adj u j ∧ G.Adj v j)).card : ℝ) := by
    rw [overlap, ← sum_boole]
    refine sum_congr rfl fun j _ => ?_
    unfold entry
    split_ifs <;> simp_all
  rw [he]
  refine Nat.cast_le.mpr (card_le_card fun j hj => ?_)
  obtain ⟨_,hju,hjv⟩ := mem_filter.mp hj
  exact mem_inter.mpr ⟨by simpa using sub hju,by simpa using sub hjv⟩

theorem overlap_mass (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (i : V) :
    (∑ u ∈ G.neighborFinset i, ∑ v ∈ G.neighborFinset i, overlap G J u v) =
      ∑ j ∈ J, rowCodegree G i j ^ 2 := by
  simp only [codegree_sum,sq,sum_mul_sum,overlap]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem omitted_mass {J W : Finset V} (sub : J ⊆ W) (i : V) :
    (∑ u ∈ G.neighborFinset i, (prediction G W u - prediction G J u)) =
      ∑ j ∈ W \ J, rowCodegree G i j := by
  simp only [count_eq_sum,codegree_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  exact (sum_sdiff_eq_sub sub).symm

theorem omission_bias {J W : Finset V} (sub : J ⊆ W) (i : V)
    (z : V → ℝ) {θ : ℝ}
    (hk : ∀ u ∈ G.neighborFinset i, prediction G W u ≤ θ)
    (hz : ∀ u ∈ G.neighborFinset i, 0 ≤ z u ∧ z u ≤ θ) :
    |(∑ u ∈ G.neighborFinset i, (prediction G J u - z u) ^ 2) -
      ∑ u ∈ G.neighborFinset i, (prediction G W u - z u) ^ 2| ≤
        2 * θ * ∑ j ∈ W \ J, rowCodegree G i j := by
  rw [← omitted_mass sub,← sum_sub_distrib,mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun u hu => ?_)
  have hmn := count_mono (le_refl G) sub u
  have h0 := prediction_nonneg G J u
  have hz' := hz u hu
  have hk' := hk u hu
  rw [show (prediction G J u - z u) ^ 2 - (prediction G W u - z u) ^ 2 =
    (2 * z u - prediction G W u - prediction G J u) *
      (prediction G W u - prediction G J u) by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hmn)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩)
    (sub_nonneg.mpr hmn)

variable {θ M H A₀ B₀ h P R Z ρ : ℝ}

/-- Locality at a surviving row. The tail and the preliminary counts both
refer to the graph before the last deletion. The center may be zero. -/
theorem graph_local (sub : G ≤ G₀) {W B : Finset V}
    {J : Finset V} (hj : J ⊆ W) {i : V} (hi : G₀.neighborFinset i ⊆ B)
    {z z₀ : V → ℝ} (hz : ∀ u ∈ B, 0 ≤ z u ∧ z u ≤ Z)
    (hz₀ : ∀ u ∈ B, z₀ u ≤ Z)
    (bounds : Bounds θ M H A₀ B₀ h) (hp : 1 ≤ P)
    (hzp : 0 ≤ Z) (hz1 : Z ≤ P * H) (hz2 : Z ^ 2 ≤ P * H ^ 2)
    (tail : Tail B (rowCodegree G₀) (split θ M h) P A₀ B₀)
    (mass : ∑ j ∈ J, rowCodegree G i j ^ 2 ≤ 5 * M) :
    Local (G.neighborFinset i) (overlap G J) (rowCodegree G₀)
      (fun u => prediction G J u - z u) (fun u => |prediction G₀ W u - z₀ u|)
      θ M H A₀ B₀ h P Z := by
  have hsub := (rect_neighbors_mono sub i).trans hi
  refine ⟨bounds,hp,hzp,hz1,hz2,overlap_nonneg G J,overlap_symm G J,
    codegree_symm G₀,overlap_codegree sub J,positive_gram _ J (entry G),
    (overlap_mass G J i).le.trans mass,tail.mono hsub bounds.split_pos,?_,?_⟩
  · intro u hu
    have h1 := hz u (hsub hu)
    have h2 := hz₀ u (hsub hu)
    have h3 := count_mono sub hj u
    have h4 := prediction_nonneg G J u
    have h5 := le_abs_self (prediction G₀ W u - z₀ u)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro u hu v _
    refine (overlap_count J u v).trans ((count_mono sub hj u).trans ?_)
    linarith only [le_abs_self (prediction G₀ W u - z₀ u),hz₀ u (hsub hu)]

theorem graph_variance (sub : G ≤ G₀) {W B : Finset V}
    {J : Finset V} (hj : J ⊆ W) {i : V} (hi : G₀.neighborFinset i ⊆ B)
    {z z₀ : V → ℝ} (hz : ∀ u ∈ B, 0 ≤ z u ∧ z u ≤ Z)
    (hz₀ : ∀ u ∈ B, z₀ u ≤ Z)
    (bounds : Bounds θ M H A₀ B₀ h) (hp : 1 ≤ P)
    (hzp : 0 ≤ Z) (hz1 : Z ≤ P * H) (hz2 : Z ^ 2 ≤ P * H ^ 2)
    (tail : Tail B (rowCodegree G₀) (split θ M h) P A₀ B₀)
    (mass : ∑ j ∈ J, rowCodegree G i j ^ 2 ≤ 5 * M)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hR : 1 ≤ R) (hr : R ≤ θ * ρ) :
    R * avg (twice (law ρ)) (fun w =>
      (batch (G.neighborFinset i) (estimate ρ J (entry G) z) w -
        ∑ u ∈ G.neighborFinset i, (prediction G J u - z u) ^ 2) ^ 2) ≤
      100 * P * (h * (h + ∑ u ∈ G.neighborFinset i, |prediction G₀ W u - z₀ u| ^ 2)) +
        4 * globalPart (G.neighborFinset i) (rowCodegree G₀) θ A₀ B₀
          (split θ M h) (fun u => |prediction G₀ W u - z₀ u|) := by
  have loc := graph_local sub hj hi hz hz₀ bounds hp hzp hz1 hz2 tail mass
  simp only [count_eq_sum] at loc ⊢
  exact estimate_variance J (entry G) z loc hρ hρ' hR hr

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
